#pragma once

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <stdexcept>
#include <string>
#include <vector>

namespace certified_twin {

enum class BoundaryCondition {
    Dirichlet,
    Neumann
};

struct StepCertificate {
    bool cfl_valid;
    bool envelope_preserved;
    bool energy_dissipated;
    bool mass_conserved;
    double energy_before;
    double energy_after;
    double mass_before;
    double mass_after;
};

struct DAREParameters {
    double a;
    double b;
    double q;
    double r_u;
};

struct DARECertificate {
    double P;
    double K;
    double a_cl;
    double residual;
    double contraction_bound;
    bool converged;
    int iterations;
};

inline bool is_cfl_valid(double r) {
    return r >= 0.0 && 2.0 * r <= 1.0 + 1e-15;
}

inline double discrete_energy(const std::vector<double>& T) {
    double sum = 0.0;
    for (double v : T) {
        sum += v * v;
    }
    return sum;
}

inline double discrete_mass(const std::vector<double>& T) {
    double sum = 0.0;
    for (double v : T) {
        sum += v;
    }
    return sum;
}

inline std::vector<double> ftcs_step(const std::vector<double>& T, double r, BoundaryCondition bc) {
    const std::size_t n = T.size();
    std::vector<double> next(n, 0.0);
    for (std::size_t i = 0; i < n; ++i) {
        const double left = (i > 0) ? T[i - 1] : (bc == BoundaryCondition::Neumann ? T[i] : 0.0);
        const double right = (i + 1 < n) ? T[i + 1] : (bc == BoundaryCondition::Neumann ? T[i] : 0.0);
        next[i] = (1.0 - 2.0 * r) * T[i] + r * left + r * right;
    }
    return next;
}

inline std::vector<double> ftcs_evolve(
    const std::vector<double>& T0, double r, std::size_t steps, BoundaryCondition bc) {
    std::vector<double> cur = T0;
    for (std::size_t k = 0; k < steps; ++k) {
        cur = ftcs_step(cur, r, bc);
    }
    return cur;
}

inline std::vector<double> actuated_neumann_step(
    const std::vector<double>& T, double r, double dt, const std::vector<double>& u,
    double lo, double hi, bool enforce_barrier) {
    if (T.size() != u.size()) {
        throw std::invalid_argument("State and control vectors must have identical length");
    }
    std::vector<double> base = ftcs_step(T, r, BoundaryCondition::Neumann);
    std::vector<double> next(T.size(), 0.0);
    for (std::size_t i = 0; i < T.size(); ++i) {
        double du = dt * u[i];
        if (enforce_barrier) {
            const double min_du = lo - base[i];
            const double max_du = hi - base[i];
            du = std::clamp(du, min_du, max_du);
        }
        next[i] = base[i] + du;
    }
    return next;
}

inline StepCertificate certify_step(
    const std::vector<double>& T, double r, BoundaryCondition bc, double lo, double hi,
    double tol = 1e-11) {
    const std::vector<double> next = ftcs_step(T, r, bc);
    const double e0 = discrete_energy(T);
    const double e1 = discrete_energy(next);
    const double m0 = discrete_mass(T);
    const double m1 = discrete_mass(next);
    bool env = true;
    for (double v : next) {
        if (v < lo - tol || v > hi + tol) {
            env = false;
            break;
        }
    }
    const bool mass_ok = (bc == BoundaryCondition::Dirichlet) || (std::abs(m1 - m0) <= tol * (1.0 + std::abs(m0)));
    return StepCertificate{
        is_cfl_valid(r),
        env,
        e1 <= e0 + tol * (1.0 + e0),
        mass_ok,
        e0,
        e1,
        m0,
        m1
    };
}

inline DARECertificate solve_scalar_dare(
    const DAREParameters& params, double tol = 1e-14, int max_iter = 10000) {
    if (params.q <= 0.0 || params.r_u <= 0.0) {
        throw std::invalid_argument("LQR weights q and r_u must be strictly positive");
    }
    double P = params.q;
    bool converged = false;
    int iter = 0;
    for (iter = 1; iter <= max_iter; ++iter) {
        const double denom = params.r_u + params.b * params.b * P;
        const double P_next =
            params.q + params.a * params.a * P -
            (params.a * params.b * P) * (params.a * params.b * P) / denom;
        if (std::abs(P_next - P) <= tol * (1.0 + std::abs(P_next))) {
            P = P_next;
            converged = true;
            break;
        }
        P = P_next;
    }
    const double denom = params.r_u + params.b * params.b * P;
    const double K = (params.a * params.b * P) / denom;
    const double a_cl = params.a - params.b * K;
    const double rhs = params.q + params.a * params.a * P -
        (params.a * params.b * P) * (params.a * params.b * P) / denom;
    return DARECertificate{
        P,
        K,
        a_cl,
        std::abs(P - rhs),
        1.0 - params.q / P,
        converged,
        iter
    };
}

inline double lqr_horizon_total_cost(
    const DAREParameters& params, double P, double x0, const std::vector<double>& controls) {
    double x = x0;
    double cost = 0.0;
    for (double u : controls) {
        cost += params.q * x * x + params.r_u * u * u;
        x = params.a * x + params.b * u;
    }
    return cost + P * x * x;
}

}  // namespace certified_twin
