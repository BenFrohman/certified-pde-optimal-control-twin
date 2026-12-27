#!/usr/bin/env python3
"""Certified 1D Thermal PDE & Discrete-Time LQR Digital Twin CLI.

Provides exact rational (fractions.Fraction), 80-digit Decimal, and float64
simulation and certification routines matching CertifiedTwin/*.lean and
cpp/include/certified_thermal_twin.hpp.
"""

from __future__ import annotations

import argparse
import decimal
import json
import math
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from typing import Iterable, Sequence

decimal.getcontext().prec = 80


def ftcs_step_exact(T: Sequence[Fraction], r: Fraction, bc: str = "neumann") -> list[Fraction]:
    n = len(T)
    out: list[Fraction] = []
    for i in range(n):
        left = T[i - 1] if i > 0 else (T[i] if bc == "neumann" else Fraction(0))
        right = T[i + 1] if i + 1 < n else (T[i] if bc == "neumann" else Fraction(0))
        out.append((1 - 2 * r) * T[i] + r * left + r * right)
    return out


def ftcs_evolve_exact(
    T0: Sequence[Fraction], r: Fraction, steps: int, bc: str = "neumann"
) -> list[Fraction]:
    cur = list(T0)
    for _ in range(steps):
        cur = ftcs_step_exact(cur, r, bc=bc)
    return cur


def ftcs_step_float(T: Sequence[float], r: float, bc: str = "neumann") -> list[float]:
    n = len(T)
    out: list[float] = []
    for i in range(n):
        left = T[i - 1] if i > 0 else (T[i] if bc == "neumann" else 0.0)
        right = T[i + 1] if i + 1 < n else (T[i] if bc == "neumann" else 0.0)
        out.append((1.0 - 2.0 * r) * T[i] + r * left + r * right)
    return out


def ftcs_evolve_float(
    T0: Sequence[float], r: float, steps: int, bc: str = "neumann"
) -> list[float]:
    cur = list(T0)
    for _ in range(steps):
        cur = ftcs_step_float(cur, r, bc=bc)
    return cur


def discrete_energy(T: Iterable[Fraction | float]) -> Fraction | float:
    vals = list(T)
    if not vals:
        return 0
    acc = vals[0] * vals[0]
    for v in vals[1:]:
        acc = acc + v * v
    return acc


def verify_exact_dare(
    a: Fraction, b: Fraction, q: Fraction, r_u: Fraction, P: Fraction
) -> dict[str, str | bool]:
    denom = r_u + b * b * P
    rhs = q + a * a * P - (a * b * P) ** 2 / denom
    K = (a * b * P) / denom
    a_cl = a - b * K
    contraction_bound = Fraction(1) - q / P
    return {
        "dare_exact": (P > 0 and P == rhs),
        "P": str(P),
        "K": str(K),
        "a_cl": str(a_cl),
        "a_cl_sq_le_bound": (a_cl * a_cl <= contraction_bound),
        "contraction_strict": (abs(a_cl) < 1),
    }


def solve_dare_decimal80(
    a_str: str, b_str: str, q_str: str, r_u_str: str, tol: str = "1e-65", max_iter: int = 5000
) -> dict[str, str | bool | int]:
    a = decimal.Decimal(a_str)
    b = decimal.Decimal(b_str)
    q = decimal.Decimal(q_str)
    r_u = decimal.Decimal(r_u_str)
    eps = decimal.Decimal(tol)
    P = q
    converged = False
    iters = 0
    for iters in range(1, max_iter + 1):
        denom = r_u + b * b * P
        P_next = q + a * a * P - (a * b * P) ** 2 / denom
        if abs(P_next - P) <= eps * (decimal.Decimal(1) + abs(P_next)):
            P = P_next
            converged = True
            break
        P = P_next
    denom = r_u + b * b * P
    K = (a * b * P) / denom
    a_cl = a - b * K
    residual = abs(P - (q + a * a * P - (a * b * P) ** 2 / denom))
    return {
        "converged": converged,
        "iterations": iters,
        "P": str(+P),
        "K": str(+K),
        "a_cl": str(+a_cl),
        "residual": f"{residual:.3e}",
    }


def run_cpp_diff(cpp_bin: Path, bc: str, n: int, r: float, steps: int) -> dict[str, float | bool]:
    T0 = [20.0 + 10.0 * math.sin(math.pi * (i + 1) / (n + 1)) for i in range(n)]
    py_out = ftcs_evolve_float(T0, r, steps, bc=bc)
    py_mass = sum(py_out)
    py_energy = sum(v * v for v in py_out)
    py_min = min(py_out)
    py_max = max(py_out)

    proc = subprocess.run(
        [str(cpp_bin), "--diff", bc, str(n), repr(r), str(steps)],
        check=True,
        capture_output=True,
        text=True,
    )
    c_mass, c_energy, c_min, c_max = (float(tok) for tok in proc.stdout.strip().split())
    max_err = max(
        abs(py_mass - c_mass),
        abs(py_energy - c_energy),
        abs(py_min - c_min),
        abs(py_max - c_max),
    )
    return {
        "bc": bc,
        "n": n,
        "r": r,
        "steps": steps,
        "max_abs_diff": max_err,
        "passed": max_err <= 1e-10,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Certified 1D Thermal PDE & LQR Digital Twin CLI")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_sim = sub.add_parser("simulate", help="Simulate 1D FTCS thermal diffusion with exact rationals")
    p_sim.add_argument("--n", type=int, default=8)
    p_sim.add_argument("--r", type=str, default="1/4")
    p_sim.add_argument("--steps", type=int, default=10)
    p_sim.add_argument("--bc", choices=["dirichlet", "neumann"], default="neumann")

    p_lqr = sub.add_parser("lqr-cert", help="Certify exact rational + 80-digit Decimal DARE benchmark")
    p_lqr.add_argument("--a", type=str, default="3/4")
    p_lqr.add_argument("--b", type=str, default="1")
    p_lqr.add_argument("--q", type=str, default="13/8")
    p_lqr.add_argument("--ru", type=str, default="1")
    p_lqr.add_argument("--P", type=str, default="2")

    p_diff = sub.add_parser("diff-test", help="Run C++17 vs Python differential test")
    p_diff.add_argument("--cpp-bin", type=Path, required=True)
    p_diff.add_argument("--bc", choices=["dirichlet", "neumann"], default="neumann")
    p_diff.add_argument("--n", type=int, default=16)
    p_diff.add_argument("--r", type=float, default=0.25)
    p_diff.add_argument("--steps", type=int, default=20)

    args = parser.parse_args(argv)
    if args.cmd == "simulate":
        r = Fraction(args.r)
        T0 = [Fraction(20 + (i % 4) * 5) for i in range(args.n)]
        Tk = ftcs_evolve_exact(T0, r, args.steps, bc=args.bc)
        out = {
            "bc": args.bc,
            "n": args.n,
            "r": str(r),
            "steps": args.steps,
            "mass_initial": str(sum(T0)),
            "mass_final": str(sum(Tk)),
            "energy_initial": str(discrete_energy(T0)),
            "energy_final": str(discrete_energy(Tk)),
            "energy_dissipated": bool(discrete_energy(Tk) <= discrete_energy(T0)),
            "min_final": str(min(Tk)),
            "max_final": str(max(Tk)),
        }
        print(json.dumps(out, indent=2))
        return 0

    if args.cmd == "lqr-cert":
        exact = verify_exact_dare(
            Fraction(args.a), Fraction(args.b), Fraction(args.q), Fraction(args.ru), Fraction(args.P)
        )
        dec80 = solve_dare_decimal80(
            str(decimal.Decimal(Fraction(args.a).numerator) / decimal.Decimal(Fraction(args.a).denominator)),
            str(decimal.Decimal(Fraction(args.b).numerator) / decimal.Decimal(Fraction(args.b).denominator)),
            str(decimal.Decimal(Fraction(args.q).numerator) / decimal.Decimal(Fraction(args.q).denominator)),
            str(decimal.Decimal(Fraction(args.ru).numerator) / decimal.Decimal(Fraction(args.ru).denominator)),
        )
        print(json.dumps({"exact_rational": exact, "decimal80": dec80}, indent=2))
        return 0

    res = run_cpp_diff(args.cpp_bin, args.bc, args.n, args.r, args.steps)
    print(json.dumps(res, indent=2))
    return 0 if res["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
