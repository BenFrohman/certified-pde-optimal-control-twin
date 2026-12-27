import CertifiedTwin.HeatPDE
import CertifiedTwin.LQR
import CertifiedTwin.DigitalTwinCert

/-!
# Truth Gate Semantics Lock for CertifiedTwin

Establishes an explicit, non-vacuous logical equivalence between `formal_claim`
and the independently transcribed `paper_claim` matching Section 2 of
`paper/main.tex` (SHA-256: `e10005f3da3effe83b77f88a4cd2cbc56ed4e13a1903408663661e6900ed2dca`).
-/

namespace CertifiedTwin

open scoped BigOperators

/-- Formal claim assembling the ten Section 2 invariants together with the Section 3 interior-band actuator clamp, single-step barrier invariance, and non-negativity preservation, and the Section 4 exact and strict closed-loop Lyapunov decrease theorems, optimality theorems,
    and exact rational digital-twin certificates across HeatPDE, LQR, and DigitalTwinCert. -/
def formal_claim : Prop :=
  (∀ {n : ℕ} (r lo hi : ℝ), 0 ≤ r → 2 * r ≤ 1 → lo ≤ 0 → 0 ≤ hi →
    ∀ (T : Fin n → ℝ), (∀ j, lo ≤ T j ∧ T j ≤ hi) →
    ∀ (k : ℕ) (i : Fin n), lo ≤ ftcsDirichletIter r k T i ∧ ftcsDirichletIter r k T i ≤ hi) ∧
  (∀ {n : ℕ} (r lo hi : ℝ), 0 ≤ r → 2 * r ≤ 1 →
    ∀ (T : Fin n → ℝ), (∀ j, lo ≤ T j ∧ T j ≤ hi) →
    ∀ (k : ℕ) (i : Fin n), lo ≤ ftcsNeumannIter r k T i ∧ ftcsNeumannIter r k T i ≤ hi) ∧
  (∀ {n : ℕ} (r : ℝ) (T : Fin n → ℝ) (k : ℕ),
    ∑ i : Fin n, ftcsNeumannIter r k T i = ∑ i : Fin n, T i) ∧
  (∀ {n : ℕ} (r : ℝ), 0 ≤ r → 2 * r ≤ 1 →
    ∀ (T : Fin n → ℝ) (k : ℕ), energy (ftcsNeumannIter r k T) ≤ energy T) ∧
  (∀ {n : ℕ} (r : ℝ), 0 ≤ r → 2 * r ≤ 1 →
    ∀ (T : Fin n → ℝ) (k : ℕ), energy (ftcsDirichletIter r k T) ≤ energy T) ∧
  (∀ {n : ℕ} (r dt lo hi : ℝ) (T0 : Fin n → ℝ) (U : ℕ → Fin n → ℝ),
    (∀ i, lo ≤ T0 i ∧ T0 i ≤ hi) →
    ∀ (k : ℕ), (∀ t < k, BarrierSafe r dt lo hi (actuatedNeumannTraj r dt T0 U t) (U t)) →
    ∀ i, lo ≤ actuatedNeumannTraj r dt T0 U k i ∧ actuatedNeumannTraj r dt T0 U k i ≤ hi) ∧
  (∀ (a b q r_u P : ℝ), 0 < r_u → IsDARE a b q r_u P →
    ∀ (x u : ℝ),
      (q * x ^ 2 + r_u * u ^ 2 + P * (a * x + b * u) ^ 2 =
        P * x ^ 2 + (r_u + b ^ 2 * P) * (u + lqrGain a b r_u P * x) ^ 2) ∧
      (q * x ^ 2 + r_u * u ^ 2 + P * (a * x + b * u) ^ 2 = P * x ^ 2 ↔
        u = -lqrGain a b r_u P * x)) ∧
  (∀ (a b q r_u P : ℝ), 0 < q → 0 < r_u → IsDARE a b q r_u P →
    (lqrClosedLoop a b r_u P) ^ 2 ≤ 1 - q / P ∧ |lqrClosedLoop a b r_u P| < 1) ∧
  (∀ (a b q r_u P : ℝ), 0 < r_u → IsDARE a b q r_u P →
    ∀ (x0 : ℝ) (N : ℕ),
      (∀ (u : ℕ → ℝ), P * x0 ^ 2 ≤ lqrHorizonCost a b q r_u x0 u N + P * (lqrState a b x0 u N) ^ 2) ∧
      (lqrHorizonCost a b q r_u x0 (lqrOptimalControl a b r_u P x0) N +
        P * (lqrState a b x0 (lqrOptimalControl a b r_u P x0) N) ^ 2 = P * x0 ^ 2)) ∧
  (IsDARE (3 / 4) 1 (13 / 8) 1 2 ∧
    lqrGain (3 / 4) 1 1 2 = 1 / 2 ∧
    lqrClosedLoop (3 / 4) 1 1 2 = 1 / 4 ∧
    |lqrClosedLoop (3 / 4) 1 1 2| < 1 ∧
    IsDARE (4 / 5) (1 / 2) (86 / 75) 1 2 ∧
    lqrGain (4 / 5) (1 / 2) 1 2 = 8 / 15 ∧
    lqrClosedLoop (4 / 5) (1 / 2) 1 2 = 8 / 15 ∧
    |lqrClosedLoop (4 / 5) (1 / 2) 1 2| < 1 ∧
    (∀ {n : ℕ} (T : Fin n → ℝ) (x0 : ℝ) (k : ℕ),
      (0 ≤ (1 / 4 : ℝ) ∧ 2 * (1 / 4 : ℝ) ≤ 1) ∧
      (∑ i : Fin n, ftcsNeumannIter (1 / 4) k T i = ∑ i : Fin n, T i) ∧
      (energy (ftcsNeumannIter (1 / 4) k T) ≤ energy T) ∧
      (energy (ftcsDirichletIter (1 / 4) k T) ≤ energy T) ∧
      (lqrClosedLoop (1 - 1 / 4) 1 1 2 = 1 / 4) ∧
      (|lqrState (1 - 1 / 4) 1 x0 (lqrOptimalControl (1 - 1 / 4) 1 1 2 x0) k| ≤ |x0|))) ∧
  (∀ {n : ℕ} (r dt lo hi m : ℝ), 0 ≤ r → 2 * r ≤ 1 →
    ∀ (T u : Fin n → ℝ),
      (∀ j : Fin n, lo + m ≤ T j ∧ T j ≤ hi - m) →
      (∀ i : Fin n, |dt * u i| ≤ m) →
      ∀ i : Fin n, lo ≤ actuatedNeumannStep r dt T u i ∧ actuatedNeumannStep r dt T u i ≤ hi) ∧
  (∀ (a b q r_u P : ℝ), 0 < r_u → IsDARE a b q r_u P →
    ∀ x : ℝ,
      P * (lqrClosedLoop a b r_u P * x) ^ 2 - P * x ^ 2 =
        -(q + r_u * (lqrGain a b r_u P) ^ 2) * x ^ 2) ∧
  (∀ (a b q r_u P : ℝ), 0 < q → 0 < r_u → IsDARE a b q r_u P →
    ∀ x : ℝ, x ≠ 0 →
      P * (lqrClosedLoop a b r_u P * x) ^ 2 < P * x ^ 2) ∧
  ((∀ {n : ℕ} (r : ℝ), 0 ≤ r → 2 * r ≤ 1 →
      ∀ (T : Fin n → ℝ), (∀ j : Fin n, 0 ≤ T j) →
      ∀ i : Fin n, 0 ≤ ftcsDirichlet r T i) ∧
   (∀ {n : ℕ} (r : ℝ), 0 ≤ r → 2 * r ≤ 1 →
      ∀ (T : Fin n → ℝ), (∀ j : Fin n, 0 ≤ T j) →
      ∀ i : Fin n, 0 ≤ ftcsNeumann r T i)) ∧
  (∀ {n : ℕ} (r dt lo hi : ℝ) (T u : Fin n → ℝ),
    BarrierSafe r dt lo hi T u →
    ∀ i : Fin n, lo ≤ actuatedNeumannStep r dt T u i ∧ actuatedNeumannStep r dt T u i ≤ hi)

/--
Independent literal Lean transcription of the locked claim from:
- Paper file: `paper/main.tex`
- Paper SHA-256: `e10005f3da3effe83b77f88a4cd2cbc56ed4e13a1903408663661e6900ed2dca`
- Section: Section 2 (Locked Formal Claim)

Verbatim English quote:
"For every grid size n in N, horizon k in N, and Fourier number r in R satisfying
0 <= r and 2r <= 1: (1) Dirichlet FTCS iteration preserves any interval [lo, hi]
containing 0; (2) Neumann FTCS iteration preserves any interval [lo, hi];
(3) Neumann FTCS iteration conserves total thermal mass sum_i T_i identically for
all r in R; (4) Neumann FTCS iteration dissipates discrete L^2 energy sum_i T_i^2;
(5) Dirichlet FTCS iteration dissipates discrete L^2 energy sum_i T_i^2; and
(6) actuated Neumann trajectories satisfying the per-step control-barrier
inequalities remain inside [lo, hi] for all steps k. Furthermore, for every scalar
LQR system (a, b, q, r_u, P) with q > 0, r_u > 0, and positive DARE solution P:
(7) the exact Bellman completion-of-squares identity holds and the stage-plus-terminal
quadratic cost attains P x^2 if and only if u = -K x with K = a b P / (r_u + b^2 P);
(8) the closed-loop factor a_cl = a - b K satisfies a_cl^2 <= 1 - q / P and |a_cl| < 1;
(9) every N-step control sequence incurs total cost plus terminal P x_N^2 at least
P x_0^2, with equality achieved by the optimal feedback policy u_k = -K a_cl^k x_0;
and (10) the exact rational benchmarks (a, b, q, r_u, P) = (3/4, 1, 13/8, 1, 2)
(giving K = 1/2, a_cl = 1/4, coupled to FTCS at r = 1/4 with modal decay 1 - r = 3/4
and envelope |x_k| <= |x_0|) and (4/5, 1/2, 86/75, 1, 2) (giving K = 8/15, a_cl = 8/15)
satisfy the DARE and strict contraction identically."

Additional verbatim claims transcribed from later sections of the same paper,
without changing paper/main.tex:
- Section 3: "Pointwise convexity yields single-step interval invariance, and
  induction on k in N yields multi-step invariance ... as well as non-negativity
  preservation."
- Section 3: "We prove both single-step and multi-step safe-envelope invariance
  (actuatedNeumannTraj_mem_Icc) and show that an interior-band actuator clamp
  satisfies BarrierSafe automatically under CFL
  (actuatedNeumannStep_clamped_mem_Icc)."
- Section 4: "exact Lyapunov decrease P(a_cl x)^2 - P x^2 = -(q + r_u K^2) x^2
  (lqr_lyapunov_decrease)".
- Abstract: "strict closed-loop Lyapunov decrease".
-/
def paper_claim : Prop :=
  (∀ (n : ℕ) (k : ℕ) (r lo hi : ℝ), 0 ≤ r ∧ 2 * r ≤ 1 → lo ≤ 0 ∧ 0 ≤ hi →
    ∀ (T : Fin n → ℝ), (∀ j : Fin n, lo ≤ T j ∧ T j ≤ hi) →
    ∀ i : Fin n, lo ≤ ftcsDirichletIter r k T i ∧ ftcsDirichletIter r k T i ≤ hi) ∧
  (∀ (n : ℕ) (k : ℕ) (r lo hi : ℝ), 0 ≤ r ∧ 2 * r ≤ 1 →
    ∀ (T : Fin n → ℝ), (∀ j : Fin n, lo ≤ T j ∧ T j ≤ hi) →
    ∀ i : Fin n, lo ≤ ftcsNeumannIter r k T i ∧ ftcsNeumannIter r k T i ≤ hi) ∧
  (∀ (n : ℕ) (k : ℕ) (r : ℝ) (T : Fin n → ℝ),
    ∑ i : Fin n, ftcsNeumannIter r k T i = ∑ i : Fin n, T i) ∧
  (∀ (n : ℕ) (k : ℕ) (r : ℝ), 0 ≤ r ∧ 2 * r ≤ 1 →
    ∀ (T : Fin n → ℝ), ∑ i : Fin n, (ftcsNeumannIter r k T i) ^ 2 ≤ ∑ i : Fin n, (T i) ^ 2) ∧
  (∀ (n : ℕ) (k : ℕ) (r : ℝ), 0 ≤ r ∧ 2 * r ≤ 1 →
    ∀ (T : Fin n → ℝ), ∑ i : Fin n, (ftcsDirichletIter r k T i) ^ 2 ≤ ∑ i : Fin n, (T i) ^ 2) ∧
  (∀ (n : ℕ) (k : ℕ) (r dt lo hi : ℝ) (T0 : Fin n → ℝ) (U : ℕ → Fin n → ℝ),
    (∀ i : Fin n, lo ≤ T0 i ∧ T0 i ≤ hi) →
    (∀ t < k, ∀ i : Fin n,
      lo - ftcsNeumann r (actuatedNeumannTraj r dt T0 U t) i ≤ dt * U t i ∧
      dt * U t i ≤ hi - ftcsNeumann r (actuatedNeumannTraj r dt T0 U t) i) →
    ∀ i : Fin n, lo ≤ actuatedNeumannTraj r dt T0 U k i ∧ actuatedNeumannTraj r dt T0 U k i ≤ hi) ∧
  (∀ (a b q r_u P : ℝ), 0 < r_u ∧ IsDARE a b q r_u P →
    ∀ (x u : ℝ),
      (q * x ^ 2 + r_u * u ^ 2 + P * (a * x + b * u) ^ 2 =
        P * x ^ 2 + (r_u + b ^ 2 * P) * (u + ((a * b * P) / (r_u + b ^ 2 * P)) * x) ^ 2) ∧
      (q * x ^ 2 + r_u * u ^ 2 + P * (a * x + b * u) ^ 2 = P * x ^ 2 ↔
        u = -((a * b * P) / (r_u + b ^ 2 * P)) * x)) ∧
  (∀ (a b q r_u P : ℝ), 0 < q ∧ 0 < r_u ∧ IsDARE a b q r_u P →
    (a - b * ((a * b * P) / (r_u + b ^ 2 * P))) ^ 2 ≤ 1 - q / P ∧
    |a - b * ((a * b * P) / (r_u + b ^ 2 * P))| < 1) ∧
  (∀ (a b q r_u P : ℝ), 0 < r_u ∧ IsDARE a b q r_u P →
    ∀ (x0 : ℝ) (N : ℕ),
      (∀ (u : ℕ → ℝ),
        P * x0 ^ 2 ≤
          lqrHorizonCost a b q r_u x0 u N + P * (lqrState a b x0 u N) ^ 2) ∧
      (lqrHorizonCost a b q r_u x0 (lqrOptimalControl a b r_u P x0) N +
        P * (lqrState a b x0 (lqrOptimalControl a b r_u P x0) N) ^ 2 = P * x0 ^ 2)) ∧
  ((IsDARE (3 / 4) 1 (13 / 8) 1 2 ∧
      lqrGain (3 / 4) 1 1 2 = 1 / 2 ∧
      lqrClosedLoop (3 / 4) 1 1 2 = 1 / 4 ∧
      |lqrClosedLoop (3 / 4) 1 1 2| < 1) ∧
    (IsDARE (4 / 5) (1 / 2) (86 / 75) 1 2 ∧
      lqrGain (4 / 5) (1 / 2) 1 2 = 8 / 15 ∧
      lqrClosedLoop (4 / 5) (1 / 2) 1 2 = 8 / 15 ∧
      |lqrClosedLoop (4 / 5) (1 / 2) 1 2| < 1) ∧
    (∀ (n : ℕ) (k : ℕ) (T : Fin n → ℝ) (x0 : ℝ),
      (0 ≤ (1 / 4 : ℝ) ∧ 2 * (1 / 4 : ℝ) ≤ 1) ∧
      (∑ i : Fin n, ftcsNeumannIter (1 / 4) k T i = ∑ i : Fin n, T i) ∧
      (∑ i : Fin n, (ftcsNeumannIter (1 / 4) k T i) ^ 2 ≤ ∑ i : Fin n, (T i) ^ 2) ∧
      (∑ i : Fin n, (ftcsDirichletIter (1 / 4) k T i) ^ 2 ≤ ∑ i : Fin n, (T i) ^ 2) ∧
      (lqrClosedLoop (1 - 1 / 4) 1 1 2 = 1 / 4) ∧
      (|lqrState (1 - 1 / 4) 1 x0 (lqrOptimalControl (1 - 1 / 4) 1 1 2 x0) k| ≤ |x0|))) ∧
  (∀ (n : ℕ) (r dt lo hi m : ℝ), 0 ≤ r ∧ 2 * r ≤ 1 →
    ∀ (T u : Fin n → ℝ),
      (∀ j : Fin n, lo + m ≤ T j ∧ T j ≤ hi - m) →
      (∀ i : Fin n, |dt * u i| ≤ m) →
      ∀ i : Fin n,
        lo ≤ ftcsNeumann r T i + dt * u i ∧ ftcsNeumann r T i + dt * u i ≤ hi) ∧
  (∀ (a b q r_u P : ℝ), 0 < r_u ∧ IsDARE a b q r_u P →
    ∀ x : ℝ,
      P * ((a - b * ((a * b * P) / (r_u + b ^ 2 * P))) * x) ^ 2 - P * x ^ 2 =
        -(q + r_u * ((a * b * P) / (r_u + b ^ 2 * P)) ^ 2) * x ^ 2) ∧
  (∀ (a b q r_u P : ℝ), 0 < q ∧ 0 < r_u ∧ IsDARE a b q r_u P →
    ∀ x : ℝ, x ≠ 0 →
      P * ((a - b * ((a * b * P) / (r_u + b ^ 2 * P))) * x) ^ 2 < P * x ^ 2) ∧
  ((∀ (n : ℕ) (r : ℝ), 0 ≤ r ∧ 2 * r ≤ 1 →
      ∀ (T : Fin n → ℝ), (∀ j : Fin n, 0 ≤ T j) →
      ∀ i : Fin n, 0 ≤ ftcsDirichlet r T i) ∧
   (∀ (n : ℕ) (r : ℝ), 0 ≤ r ∧ 2 * r ≤ 1 →
      ∀ (T : Fin n → ℝ), (∀ j : Fin n, 0 ≤ T j) →
      ∀ i : Fin n, 0 ≤ ftcsNeumann r T i)) ∧
  (∀ (n : ℕ) (r dt lo hi : ℝ) (T u : Fin n → ℝ),
    (∀ i : Fin n,
      lo - ftcsNeumann r T i ≤ dt * u i ∧ dt * u i ≤ hi - ftcsNeumann r T i) →
    ∀ i : Fin n,
      lo ≤ ftcsNeumann r T i + dt * u i ∧ ftcsNeumann r T i + dt * u i ≤ hi)

/-- Non-vacuous logical equivalence between `formal_claim` and `paper_claim`. -/
theorem intended_correspondence : formal_claim ↔ paper_claim := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    rcases h10 with ⟨m1d, m1g, m1cl, m1c, m2d, m2g, m2cl, m2c, hcoupled⟩
    rcases h14 with ⟨hdn, hnn⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n k r lo hi ⟨hr0, hr1⟩ ⟨hlo, hhi⟩ T hT i
      exact h1 r lo hi hr0 hr1 hlo hhi T hT k i
    · intro n k r lo hi ⟨hr0, hr1⟩ T hT i
      exact h2 r lo hi hr0 hr1 T hT k i
    · intro n k r T
      exact h3 r T k
    · intro n k r ⟨hr0, hr1⟩ T
      exact h4 r hr0 hr1 T k
    · intro n k r ⟨hr0, hr1⟩ T
      exact h5 r hr0 hr1 T k
    · intro n k r dt lo hi T0 U hT0 hbar i
      exact h6 r dt lo hi T0 U hT0 k hbar i
    · intro a b q r_u P ⟨hru, hdare⟩ x u
      exact h7 a b q r_u P hru hdare x u
    · intro a b q r_u P ⟨hq, hru, hdare⟩
      exact h8 a b q r_u P hq hru hdare
    · intro a b q r_u P ⟨hru, hdare⟩ x0 N
      exact h9 a b q r_u P hru hdare x0 N
    · refine ⟨⟨m1d, m1g, m1cl, m1c⟩, ⟨m2d, m2g, m2cl, m2c⟩, ?_⟩
      intro n k T x0
      exact hcoupled T x0 k
    · intro n r dt lo hi m ⟨hr0, hr1⟩ T u hT hu i
      exact h11 r dt lo hi m hr0 hr1 T u hT hu i
    · intro a b q r_u P ⟨hru, hdare⟩ x
      exact h12 a b q r_u P hru hdare x
    · intro a b q r_u P ⟨hq, hru, hdare⟩ x hx
      exact h13 a b q r_u P hq hru hdare x hx
    · refine ⟨?_, ?_⟩
      · intro n r ⟨hr0, hr1⟩ T hT i
        exact hdn r hr0 hr1 T hT i
      · intro n r ⟨hr0, hr1⟩ T hT i
        exact hnn r hr0 hr1 T hT i
    · intro n r dt lo hi T u hbar i
      exact h15 r dt lo hi T u hbar i
  · rintro ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15⟩
    rcases p10 with ⟨⟨m1d, m1g, m1cl, m1c⟩, ⟨m2d, m2g, m2cl, m2c⟩, hcoupled⟩
    rcases p14 with ⟨pdn, pnn⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n r lo hi hr0 hr1 hlo hhi T hT k i
      exact p1 n k r lo hi ⟨hr0, hr1⟩ ⟨hlo, hhi⟩ T hT i
    · intro n r lo hi hr0 hr1 T hT k i
      exact p2 n k r lo hi ⟨hr0, hr1⟩ T hT i
    · intro n r T k
      exact p3 n k r T
    · intro n r hr0 hr1 T k
      exact p4 n k r ⟨hr0, hr1⟩ T
    · intro n r hr0 hr1 T k
      exact p5 n k r ⟨hr0, hr1⟩ T
    · intro n r dt lo hi T0 U hT0 k hbar i
      exact p6 n k r dt lo hi T0 U hT0 hbar i
    · intro a b q r_u P hru hdare x u
      exact p7 a b q r_u P ⟨hru, hdare⟩ x u
    · intro a b q r_u P hq hru hdare
      exact p8 a b q r_u P ⟨hq, hru, hdare⟩
    · intro a b q r_u P hru hdare x0 N
      exact p9 a b q r_u P ⟨hru, hdare⟩ x0 N
    · refine ⟨m1d, m1g, m1cl, m1c, m2d, m2g, m2cl, m2c, ?_⟩
      intro n T x0 k
      exact hcoupled n k T x0
    · intro n r dt lo hi m hr0 hr1 T u hT hu i
      exact p11 n r dt lo hi m ⟨hr0, hr1⟩ T u hT hu i
    · intro a b q r_u P hru hdare x
      exact p12 a b q r_u P ⟨hru, hdare⟩ x
    · intro a b q r_u P hq hru hdare x hx
      exact p13 a b q r_u P ⟨hq, hru, hdare⟩ x hx
    · refine ⟨?_, ?_⟩
      · intro n r hr0 hr1 T hT i
        exact pdn n r ⟨hr0, hr1⟩ T hT i
      · intro n r hr0 hr1 T hT i
        exact pnn n r ⟨hr0, hr1⟩ T hT i
    · intro n r dt lo hi T u hbar i
      exact p15 n r dt lo hi T u hbar i

/-- Kernel-checked proof of `formal_claim`. -/
theorem formal_claim_proved : formal_claim := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n r lo hi hr0 hr1 hlo hhi T hT k i
    exact ftcsDirichletIter_mem_Icc hr0 hr1 hlo hhi hT k i
  · intro n r lo hi hr0 hr1 T hT k i
    exact ftcsNeumannIter_mem_Icc hr0 hr1 hT k i
  · intro n r T k
    exact ftcsNeumannIter_mass_conserved r T k
  · intro n r hr0 hr1 T k
    exact ftcsNeumannIter_energy_le hr0 hr1 T k
  · intro n r hr0 hr1 T k
    exact ftcsDirichletIter_energy_le hr0 hr1 T k
  · intro n r dt lo hi T0 U hT0 k hbar i
    exact actuatedNeumannTraj_mem_Icc hT0 k hbar i
  · intro a b q r_u P hru hdare x u
    exact ⟨bellman_completion_of_squares hru hdare x u, bellman_optimality_eq_iff hru hdare x u⟩
  · intro a b q r_u P hq hru hdare
    exact ⟨lqr_closed_loop_sq_le hru hdare, lqr_closed_loop_contraction hq hru hdare⟩
  · intro a b q r_u P hru hdare x0 N
    exact ⟨fun u => lqr_horizon_cost_lower_bound hru hdare x0 u N,
           lqr_optimal_policy_achieves_bound hru hdare x0 N⟩
  · exact ⟨cert_mode1_dare, cert_mode1_gain, cert_mode1_closed_loop, cert_mode1_contraction,
           cert_mode2_dare, cert_mode2_gain, cert_mode2_closed_loop, cert_mode2_contraction,
           fun T x0 k => cert_coupled_thermal_twin T x0 k⟩
  · intro n r dt lo hi m hr0 hr1 T u hT hu i
    exact actuatedNeumannStep_clamped_mem_Icc hr0 hr1 hT hu i
  · intro a b q r_u P hru hdare x
    exact lqr_lyapunov_decrease hru hdare x
  · intro a b q r_u P hq hru hdare x hx
    exact lqr_lyapunov_strict_decrease hq hru hdare hx
  · exact ⟨fun r hr0 hr1 T hT i => ftcsDirichlet_nonneg hr0 hr1 hT i,
           fun r hr0 hr1 T hT i => ftcsNeumann_nonneg hr0 hr1 hT i⟩
  · intro n r dt lo hi T u hbar i
    exact actuatedNeumannStep_mem_Icc hbar i

/-- Kernel-checked proof of `formal_claim`, under the name requested by the lock audit. -/
theorem formal_claim_holds : formal_claim :=
  formal_claim_proved

/-- Kernel-checked proof of `paper_claim` transported via `intended_correspondence`. -/
theorem paper_claim_proved : paper_claim :=
  intended_correspondence.mp formal_claim_proved

end CertifiedTwin
