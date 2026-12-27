#!/usr/bin/env python3
"""Unit, exact-rational, 80-digit Decimal, and C++17 differential tests."""

from __future__ import annotations

import decimal
import json
import os
import subprocess
import unittest
from fractions import Fraction
from pathlib import Path

from thermal_twin import (
    discrete_energy,
    ftcs_evolve_exact,
    run_cpp_diff,
    solve_dare_decimal80,
    verify_exact_dare,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


class TestCertifiedThermalTwin(unittest.TestCase):
    def test_exact_neumann_invariants(self) -> None:
        T0 = [Fraction(10 + 3 * i, 1) for i in range(12)]
        lo, hi = min(T0), max(T0)
        m0 = sum(T0)
        e0 = discrete_energy(T0)
        for r in [Fraction(0), Fraction(1, 8), Fraction(1, 4), Fraction(1, 2)]:
            Tk = ftcs_evolve_exact(T0, r, 15, bc="neumann")
            self.assertEqual(sum(Tk), m0)
            self.assertLessEqual(discrete_energy(Tk), e0)
            for v in Tk:
                self.assertGreaterEqual(v, lo)
                self.assertLessEqual(v, hi)

    def test_exact_dirichlet_invariants(self) -> None:
        T0 = [Fraction(5 + 2 * (i % 5), 1) for i in range(10)]
        hi = max(T0)
        e0 = discrete_energy(T0)
        for r in [Fraction(0), Fraction(1, 10), Fraction(1, 4), Fraction(1, 2)]:
            Tk = ftcs_evolve_exact(T0, r, 15, bc="dirichlet")
            self.assertLessEqual(discrete_energy(Tk), e0)
            for v in Tk:
                self.assertGreaterEqual(v, Fraction(0))
                self.assertLessEqual(v, hi)

    def test_exact_dare_benchmark_1(self) -> None:
        cert = verify_exact_dare(
            Fraction(3, 4), Fraction(1), Fraction(13, 8), Fraction(1), Fraction(2)
        )
        self.assertTrue(cert["dare_exact"])
        self.assertEqual(cert["K"], "1/2")
        self.assertEqual(cert["a_cl"], "1/4")
        self.assertTrue(cert["a_cl_sq_le_bound"])
        self.assertTrue(cert["contraction_strict"])

    def test_exact_dare_benchmark_2(self) -> None:
        cert = verify_exact_dare(
            Fraction(4, 5), Fraction(1, 2), Fraction(86, 75), Fraction(1), Fraction(2)
        )
        self.assertTrue(cert["dare_exact"])
        self.assertEqual(cert["K"], "8/15")
        self.assertEqual(cert["a_cl"], "8/15")
        self.assertTrue(cert["a_cl_sq_le_bound"])
        self.assertTrue(cert["contraction_strict"])

    def test_decimal80_dare_convergence(self) -> None:
        d1 = solve_dare_decimal80("0.75", "1", "1.625", "1")
        self.assertTrue(d1["converged"])
        self.assertLess(abs(decimal.Decimal(d1["P"]) - decimal.Decimal("2")), decimal.Decimal("1e-60"))
        self.assertLess(abs(decimal.Decimal(d1["K"]) - decimal.Decimal("0.5")), decimal.Decimal("1e-60"))
        self.assertLess(abs(decimal.Decimal(d1["a_cl"]) - decimal.Decimal("0.25")), decimal.Decimal("1e-60"))

    def test_examples_json_valid(self) -> None:
        data = json.loads((REPO_ROOT / "examples" / "benchmarks.json").read_text(encoding="utf-8"))
        self.assertGreaterEqual(len(data["dare_benchmarks"]), 2)
        for bm in data["dare_benchmarks"]:
            cert = verify_exact_dare(
                Fraction(bm["a"]),
                Fraction(bm["b"]),
                Fraction(bm["q"]),
                Fraction(bm["r_u"]),
                Fraction(bm["P"]),
            )
            self.assertTrue(cert["dare_exact"])
            self.assertEqual(cert["K"], bm["expected_K"])
            self.assertEqual(cert["a_cl"], bm["expected_a_cl"])

    def test_cpp_python_differential_matrix(self) -> None:
        cpp_bin = Path(os.environ.get("CPP_TWIN_BIN", str(REPO_ROOT / "cpp" / "test_twin")))
        if not cpp_bin.exists():
            subprocess.run(
                [
                    "g++",
                    "-std=c++17",
                    "-O2",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-I",
                    str(REPO_ROOT / "cpp" / "include"),
                    str(REPO_ROOT / "cpp" / "tests" / "test_twin.cpp"),
                    "-o",
                    str(cpp_bin),
                ],
                check=True,
            )
        cases = 0
        for bc in ("dirichlet", "neumann"):
            for n in (8, 16, 32, 64):
                for r in (0.05, 0.25, 0.5):
                    for steps in (10, 40):
                        res = run_cpp_diff(cpp_bin, bc, n, r, steps)
                        self.assertTrue(res["passed"], f"Differential mismatch: {res}")
                        cases += 1
        self.assertEqual(cases, 48)


if __name__ == "__main__":
    unittest.main(verbosity=2)
