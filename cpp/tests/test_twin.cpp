#include "certified_thermal_twin.hpp"

#include <cmath>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace certified_twin;

namespace {

int g_assertions = 0;

void expect(bool cond, const std::string& msg) {
    ++g_assertions;
    if (!cond) {
        std::cerr << "[FAIL] " << msg << "\n";
        std::exit(1);
    }
}

void expect_near(double a, double b, double tol, const std::string& msg) {
    ++g_assertions;
    if (std::abs(a - b) > tol) {
        std::cerr << "[FAIL] " << msg << " (got " << std::setprecision(17) << a
                  << ", expected " << b << ", diff=" << std::abs(a - b) << ")\n";
        std::exit(1);
    }
}

int run_cli_diff_mode(int argc, char** argv) {
    // --diff <bc:dirichlet|neumann> <n> <r> <steps>
    if (argc < 6) {
        std::cerr << "Usage: --diff <dirichlet|neumann> <n> <r> <steps>\n";
        return 2;
    }
    const std::string bc_str = argv[2];
    const BoundaryCondition bc = (bc_str == "neumann") ? BoundaryCondition::Neumann : BoundaryCondition::Dirichlet;
    const std::size_t n = static_cast<std::size_t>(std::stoul(argv[3]));
    const double r = std::stod(argv[4]);
    const std::size_t steps = static_cast<std::size_t>(std::stoul(argv[5]));

    std::vector<double> T(n, 0.0);
    for (std::size_t i = 0; i < n; ++i) {
        T[i] = 20.0 + 10.0 * std::sin(3.14159265358979323846 * static_cast<double>(i + 1) / static_cast<double>(n + 1));
    }
    const std::vector<double> out = ftcs_evolve(T, r, steps, bc);
    std::cout << std::setprecision(17)
              << discrete_mass(out) << " "
              << discrete_energy(out) << " "
              << *std::min_element(out.begin(), out.end()) << " "
              << *std::max_element(out.begin(), out.end()) << "\n";
    return 0;
}

}  // namespace

int main(int argc, char** argv) {
    if (argc >= 2 && std::string(argv[1]) == "--diff") {
        return run_cli_diff_mode(argc, argv);
    }

    // 1. FTCS Dirichlet & Neumann invariance across grid sizes and CFL values
    const std::vector<std::size_t> grid_sizes = {4, 8, 16, 32, 64};
    const std::vector<double> cfl_values = {0.0, 0.1, 0.25, 0.4, 0.5};

    for (std::size_t n : grid_sizes) {
        std::vector<double> T0(n, 0.0);
        for (std::size_t i = 0; i < n; ++i) {
            T0[i] = 15.0 + 25.0 * static_cast<double>(i % 5) / 4.0;
        }
        const double m0 = discrete_mass(T0);
        const double e0 = discrete_energy(T0);

        for (double r : cfl_values) {
            // Neumann
            const StepCertificate cert_n = certify_step(T0, r, BoundaryCondition::Neumann, 15.0, 40.0);
            expect(cert_n.cfl_valid, "Neumann CFL valid");
            expect(cert_n.envelope_preserved, "Neumann envelope preserved");
            expect(cert_n.energy_dissipated, "Neumann energy dissipated");
            expect(cert_n.mass_conserved, "Neumann mass conserved");

            const std::vector<double> Tn = ftcs_evolve(T0, r, 20, BoundaryCondition::Neumann);
            expect_near(discrete_mass(Tn), m0, 1e-9, "Neumann 20-step mass conservation");
            expect(discrete_energy(Tn) <= e0 + 1e-9, "Neumann 20-step energy dissipation");

            // Dirichlet (0 <= lo <= hi => [0, 40])
            const StepCertificate cert_d = certify_step(T0, r, BoundaryCondition::Dirichlet, 0.0, 40.0);
            expect(cert_d.cfl_valid, "Dirichlet CFL valid");
            expect(cert_d.envelope_preserved, "Dirichlet envelope preserved");
            expect(cert_d.energy_dissipated, "Dirichlet energy dissipated");

            const std::vector<double> Td = ftcs_evolve(T0, r, 20, BoundaryCondition::Dirichlet);
            expect(discrete_energy(Td) <= e0 + 1e-9, "Dirichlet 20-step energy dissipation");
        }
    }

    // 2. Actuated control-barrier safe-envelope invariance
    {
        std::vector<double> T(16, 25.0);
        std::vector<double> aggressive_u(16, 500.0);
        for (std::size_t i = 0; i < 16; i += 2) {
            aggressive_u[i] = -500.0;
        }
        for (int step = 0; step < 30; ++step) {
            T = actuated_neumann_step(T, 0.25, 0.1, aggressive_u, 10.0, 50.0, true);
            for (double v : T) {
                expect(v >= 10.0 - 1e-12 && v <= 50.0 + 1e-12, "Barrier keeps actuated state in [10, 50]");
            }
        }
    }

    // 3. Exact rational DARE benchmarks matching CertifiedTwin/DigitalTwinCert.lean
    {
        // Benchmark 1: a = 3/4, b = 1, q = 13/8, r_u = 1 => P = 2, K = 1/2, a_cl = 1/4
        const DAREParameters p1{0.75, 1.0, 13.0 / 8.0, 1.0};
        const DARECertificate c1 = solve_scalar_dare(p1);
        expect(c1.converged, "Benchmark 1 DARE converged");
        expect_near(c1.P, 2.0, 1e-12, "Benchmark 1 P == 2");
        expect_near(c1.K, 0.5, 1e-12, "Benchmark 1 K == 1/2");
        expect_near(c1.a_cl, 0.25, 1e-12, "Benchmark 1 a_cl == 1/4");
        expect(c1.residual < 1e-13, "Benchmark 1 residual < 1e-13");
        expect(c1.a_cl * c1.a_cl <= c1.contraction_bound + 1e-12, "Benchmark 1 contraction bound");

        // Verify Bellman optimality against suboptimal perturbations
        const double x0 = 12.5;
        std::vector<double> u_opt(25, 0.0);
        double x = x0;
        for (std::size_t k = 0; k < u_opt.size(); ++k) {
            u_opt[k] = -c1.K * x;
            x = p1.a * x + p1.b * u_opt[k];
        }
        const double opt_cost = lqr_horizon_total_cost(p1, c1.P, x0, u_opt);
        expect_near(opt_cost, c1.P * x0 * x0, 1e-10, "Benchmark 1 optimal cost == P * x0^2");

        for (double delta : {-1.0, -0.25, 0.1, 0.5, 2.0}) {
            std::vector<double> u_sub = u_opt;
            u_sub[0] += delta;
            const double sub_cost = lqr_horizon_total_cost(p1, c1.P, x0, u_sub);
            expect(sub_cost > opt_cost + 1e-6, "Suboptimal control strictly exceeds Bellman lower bound");
        }
    }

    {
        // Benchmark 2: a = 4/5, b = 1/2, q = 86/75, r_u = 1 => P = 2, K = 8/15, a_cl = 8/15
        const DAREParameters p2{0.8, 0.5, 86.0 / 75.0, 1.0};
        const DARECertificate c2 = solve_scalar_dare(p2);
        expect(c2.converged, "Benchmark 2 DARE converged");
        expect_near(c2.P, 2.0, 1e-12, "Benchmark 2 P == 2");
        expect_near(c2.K, 8.0 / 15.0, 1e-12, "Benchmark 2 K == 8/15");
        expect_near(c2.a_cl, 8.0 / 15.0, 1e-12, "Benchmark 2 a_cl == 8/15");
        expect(c2.residual < 1e-13, "Benchmark 2 residual < 1e-13");
        expect(std::abs(c2.a_cl) < 1.0, "Benchmark 2 strict contraction");
    }

    std::cout << "[PASS] C++17 certified_thermal_twin tests: " << g_assertions << "/" << g_assertions
              << " assertions passed.\n";
    return 0;
}
