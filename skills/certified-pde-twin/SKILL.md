---
name: certified-pde-twin
description: Run and verify the certified 1D thermal PDE FTCS solver, control-barrier filter, and exact discrete-time LQR digital twin in Lean 4, C++17, and Python.
---

# Certified PDE & Optimal-Control Digital Twin

Use this skill when simulating or certifying 1D thermal diffusion (Dirichlet or zero-flux Neumann FTCS) and discrete-time scalar/modal LQR controllers.

## Quick Commands

1. **Exact-rational PDE simulation:**
   ```bash
   python3 python/thermal_twin.py simulate --n 16 --r 1/4 --steps 20 --bc neumann
   ```
2. **Exact-rational + 80-digit Decimal LQR certificate:**
   ```bash
   python3 python/thermal_twin.py lqr-cert --a 3/4 --b 1 --q 13/8 --ru 1 --P 2
   ```
3. **Compile and run C++17 tests + Python differential verification:**
   ```bash
   g++ -std=c++17 -O2 -Wall -Wextra -Werror -I cpp/include cpp/tests/test_twin.cpp -o cpp/test_twin
   ./cpp/test_twin
   python3 -m unittest discover -s python -v
   ```
4. **Full Lean 4 + Truth Gate verification:**
   ```bash
   ./scripts/verify-lock.sh
   ```
