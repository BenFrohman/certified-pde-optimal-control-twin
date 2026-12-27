import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Certified Discrete-Time LQR Optimality & Closed-Loop Stability

Exact Bellman completion-of-squares identity, global optimality of the feedback
gain `K = (a * b * P) / (r_u + b² * P)`, strict closed-loop Lyapunov decrease,
exponential contraction `|a - b * K| < 1`, and finite-horizon optimality over
arbitrary horizons `N : ℕ`.
-/

namespace CertifiedTwin

open scoped BigOperators

noncomputable section

/-- Scalar discrete-time algebraic Riccati equation (DARE) predicate. -/
def IsDARE (a b q r_u P : ℝ) : Prop :=
  0 < P ∧ P = q + a ^ 2 * P - (a * b * P) ^ 2 / (r_u + b ^ 2 * P)

/-- Optimal discrete-time LQR feedback gain `K`. -/
def lqrGain (a b r_u P : ℝ) : ℝ :=
  (a * b * P) / (r_u + b ^ 2 * P)

/-- Closed-loop transition factor `a_cl = a - b * K`. -/
def lqrClosedLoop (a b r_u P : ℝ) : ℝ :=
  a - b * lqrGain a b r_u P

/-- Discrete-time state trajectory `x_{k+1} = a * x_k + b * u_k`. -/
def lqrState (a b x0 : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => x0
  | k + 1 => a * lqrState a b x0 u k + b * u k

/-- Finite-horizon quadratic stage cost `∑_{k=0}^{N-1} (q * x_k² + r_u * u_k²)`. -/
def lqrHorizonCost (a b q r_u x0 : ℝ) (u : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (q * (lqrState a b x0 u k) ^ 2 + r_u * (u k) ^ 2)

/-- Optimal LQR feedback control sequence starting from `x0`. -/
def lqrOptimalControl (a b r_u P x0 : ℝ) (k : ℕ) : ℝ :=
  -lqrGain a b r_u P * ((lqrClosedLoop a b r_u P) ^ k * x0)

/-- Denominator `r_u + b² * P` is strictly positive whenever `r_u > 0` and `P > 0`. -/
lemma lqr_denom_pos {b r_u P : ℝ} (hr : 0 < r_u) (hP : 0 < P) :
    0 < r_u + b ^ 2 * P := by
  have hb : 0 ≤ b ^ 2 * P := mul_nonneg (sq_nonneg b) (le_of_lt hP)
  linarith

/-- Exact Bellman completion-of-squares identity for the DARE solution `P`. -/
theorem bellman_completion_of_squares {a b q r_u P : ℝ}
    (hr : 0 < r_u) (hdare : IsDARE a b q r_u P) (x u : ℝ) :
    q * x ^ 2 + r_u * u ^ 2 + P * (a * x + b * u) ^ 2 =
      P * x ^ 2 + (r_u + b ^ 2 * P) * (u + lqrGain a b r_u P * x) ^ 2 := by
  have hden : r_u + b ^ 2 * P ≠ 0 := ne_of_gt (lqr_denom_pos hr hdare.1)
  have hq : q = P - a ^ 2 * P + (a * b * P) ^ 2 / (r_u + b ^ 2 * P) := by linarith [hdare.2]
  unfold lqrGain
  rw [hq]
  have hK : (r_u + b ^ 2 * P) * (u + a * b * P / (r_u + b ^ 2 * P) * x) ^ 2 =
      (r_u + b ^ 2 * P) * u ^ 2 + 2 * a * b * P * x * u +
        (a * b * P) ^ 2 / (r_u + b ^ 2 * P) * x ^ 2 := by
    have h1 : (r_u + b ^ 2 * P) * (a * b * P / (r_u + b ^ 2 * P)) = a * b * P :=
      mul_div_cancel₀ _ hden
    have h2 : (r_u + b ^ 2 * P) * (a * b * P / (r_u + b ^ 2 * P)) ^ 2 =
        (a * b * P) ^ 2 / (r_u + b ^ 2 * P) := by
      rw [div_pow, sq (r_u + b ^ 2 * P), ← mul_div_assoc, mul_div_mul_left _ _ hden]
    calc
      (r_u + b ^ 2 * P) * (u + a * b * P / (r_u + b ^ 2 * P) * x) ^ 2
          = (r_u + b ^ 2 * P) * u ^ 2 +
            2 * ((r_u + b ^ 2 * P) * (a * b * P / (r_u + b ^ 2 * P))) * x * u +
            ((r_u + b ^ 2 * P) * (a * b * P / (r_u + b ^ 2 * P)) ^ 2) * x ^ 2 := by ring
      _ = (r_u + b ^ 2 * P) * u ^ 2 + 2 * a * b * P * x * u +
            (a * b * P) ^ 2 / (r_u + b ^ 2 * P) * x ^ 2 := by rw [h1, h2]; ring
  rw [hK]
  ring

/-- Global Bellman optimality lower bound for all `x, u : ℝ`. -/
theorem bellman_optimality_le {a b q r_u P : ℝ}
    (hr : 0 < r_u) (hdare : IsDARE a b q r_u P) (x u : ℝ) :
    P * x ^ 2 ≤ q * x ^ 2 + r_u * u ^ 2 + P * (a * x + b * u) ^ 2 := by
  rw [bellman_completion_of_squares hr hdare x u]
  have hden : 0 < r_u + b ^ 2 * P := lqr_denom_pos hr hdare.1
  have hsq : 0 ≤ (r_u + b ^ 2 * P) * (u + lqrGain a b r_u P * x) ^ 2 :=
    mul_nonneg (le_of_lt hden) (sq_nonneg _)
  linarith

/-- Exact uniqueness of the Bellman minimizer: equality holds iff `u = -K * x`. -/
theorem bellman_optimality_eq_iff {a b q r_u P : ℝ}
    (hr : 0 < r_u) (hdare : IsDARE a b q r_u P) (x u : ℝ) :
    q * x ^ 2 + r_u * u ^ 2 + P * (a * x + b * u) ^ 2 = P * x ^ 2 ↔
      u = -lqrGain a b r_u P * x := by
  rw [bellman_completion_of_squares hr hdare x u]
  have hden : 0 < r_u + b ^ 2 * P := lqr_denom_pos hr hdare.1
  constructor
  · intro h
    have hzero : (r_u + b ^ 2 * P) * (u + lqrGain a b r_u P * x) ^ 2 = 0 := by linarith
    have hsq0 : (u + lqrGain a b r_u P * x) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hden)
    have hlin : u + lqrGain a b r_u P * x = 0 := sq_eq_zero_iff.mp hsq0
    linarith
  · intro hu
    rw [hu]
    ring

/-- Exact closed-loop Lyapunov decrease identity under `u = -K * x`. -/
theorem lqr_lyapunov_decrease {a b q r_u P : ℝ}
    (hr : 0 < r_u) (hdare : IsDARE a b q r_u P) (x : ℝ) :
    P * (lqrClosedLoop a b r_u P * x) ^ 2 - P * x ^ 2 =
      -(q + r_u * (lqrGain a b r_u P) ^ 2) * x ^ 2 := by
  have hbell := bellman_completion_of_squares hr hdare x (-lqrGain a b r_u P * x)
  have hcl : a * x + b * (-lqrGain a b r_u P * x) = lqrClosedLoop a b r_u P * x := by
    unfold lqrClosedLoop; ring
  rw [hcl] at hbell
  have hzero : -lqrGain a b r_u P * x + lqrGain a b r_u P * x = 0 := by ring
  rw [hzero] at hbell
  linarith

/-- Strict closed-loop Lyapunov decrease for any nonzero state `x ≠ 0`. -/
theorem lqr_lyapunov_strict_decrease {a b q r_u P : ℝ}
    (hq : 0 < q) (hr : 0 < r_u) (hdare : IsDARE a b q r_u P) {x : ℝ} (hx : x ≠ 0) :
    P * (lqrClosedLoop a b r_u P * x) ^ 2 < P * x ^ 2 := by
  have hdec := lqr_lyapunov_decrease hr hdare x
  have hpos1 : 0 < q + r_u * (lqrGain a b r_u P) ^ 2 := by
    have : 0 ≤ r_u * (lqrGain a b r_u P) ^ 2 := mul_nonneg (le_of_lt hr) (sq_nonneg _)
    linarith
  have hpos2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hprod : 0 < (q + r_u * (lqrGain a b r_u P) ^ 2) * x ^ 2 := mul_pos hpos1 hpos2
  linarith

/-- Exact quantitative closed-loop contraction bound `(a - b * K)² ≤ 1 - q / P`. -/
theorem lqr_closed_loop_sq_le {a b q r_u P : ℝ}
    (hr : 0 < r_u) (hdare : IsDARE a b q r_u P) :
    (lqrClosedLoop a b r_u P) ^ 2 ≤ 1 - q / P := by
  have hdec := lqr_lyapunov_decrease hr hdare 1
  have hP : 0 < P := hdare.1
  have hPne : P ≠ 0 := ne_of_gt hP
  have hruK : 0 ≤ r_u * (lqrGain a b r_u P) ^ 2 := mul_nonneg (le_of_lt hr) (sq_nonneg _)
  have hineq : P * (lqrClosedLoop a b r_u P) ^ 2 ≤ P - q := by
    have : P * (lqrClosedLoop a b r_u P) ^ 2 - P = -(q + r_u * (lqrGain a b r_u P) ^ 2) := by
      simpa using hdec
    linarith
  have hdiv : (P * (lqrClosedLoop a b r_u P) ^ 2) / P ≤ (P - q) / P :=
    div_le_div_of_nonneg_right hineq (le_of_lt hP)
  have h1 : (P * (lqrClosedLoop a b r_u P) ^ 2) / P = (lqrClosedLoop a b r_u P) ^ 2 := by
    field_simp [hPne]
  have h2 : (P - q) / P = 1 - q / P := by
    field_simp [hPne]
  linarith

/-- Strict exponential stability of the closed-loop mode: `|a - b * K| < 1`. -/
theorem lqr_closed_loop_contraction {a b q r_u P : ℝ}
    (hq : 0 < q) (hr : 0 < r_u) (hdare : IsDARE a b q r_u P) :
    |lqrClosedLoop a b r_u P| < 1 := by
  have hsq : (lqrClosedLoop a b r_u P) ^ 2 < 1 := by
    have hle := lqr_closed_loop_sq_le hr hdare
    have hqP : 0 < q / P := div_pos hq hdare.1
    linarith
  have habs_sq : |lqrClosedLoop a b r_u P| ^ 2 < 1 ^ 2 := by
    simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (lqrClosedLoop a b r_u P)]

/-- Closed-loop state trajectory under `lqrOptimalControl` equals `(a - b * K)^k * x0`. -/
theorem lqrState_optimal {a b r_u P x0 : ℝ} (k : ℕ) :
    lqrState a b x0 (lqrOptimalControl a b r_u P x0) k =
      (lqrClosedLoop a b r_u P) ^ k * x0 := by
  induction k with
  | zero => simp [lqrState]
  | succ k ih =>
    simp only [lqrState, ih, lqrOptimalControl, lqrClosedLoop, pow_succ]
    ring

/-- Safe-envelope invariance for the optimal closed-loop LQR mode: `|x_k| ≤ |x0|`. -/
theorem lqr_optimal_envelope_le {a b q r_u P x0 : ℝ}
    (hq : 0 < q) (hr : 0 < r_u) (hdare : IsDARE a b q r_u P) (k : ℕ) :
    |lqrState a b x0 (lqrOptimalControl a b r_u P x0) k| ≤ |x0| := by
  rw [lqrState_optimal, abs_mul, abs_pow]
  have hlt : |lqrClosedLoop a b r_u P| ≤ 1 := le_of_lt (lqr_closed_loop_contraction hq hr hdare)
  have hpow : |lqrClosedLoop a b r_u P| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hlt
  calc
    |lqrClosedLoop a b r_u P| ^ k * |x0| ≤ 1 * |x0| :=
      mul_le_mul_of_nonneg_right hpow (abs_nonneg x0)
    _ = |x0| := one_mul _

/-- Finite-horizon LQR cost lower bound for any control sequence `u : ℕ → ℝ`. -/
theorem lqr_horizon_cost_lower_bound {a b q r_u P : ℝ}
    (hr : 0 < r_u) (hdare : IsDARE a b q r_u P) (x0 : ℝ) (u : ℕ → ℝ) (N : ℕ) :
    P * x0 ^ 2 ≤ lqrHorizonCost a b q r_u x0 u N + P * (lqrState a b x0 u N) ^ 2 := by
  induction N with
  | zero =>
    simp [lqrHorizonCost, lqrState]
  | succ N ih =>
    simp only [lqrHorizonCost, Finset.sum_range_succ, lqrState] at ih ⊢
    have hstep := bellman_optimality_le hr hdare (lqrState a b x0 u N) (u N)
    linarith

/-- The optimal feedback policy `lqrOptimalControl` achieves the exact Bellman lower bound. -/
theorem lqr_optimal_policy_achieves_bound {a b q r_u P : ℝ}
    (hr : 0 < r_u) (hdare : IsDARE a b q r_u P) (x0 : ℝ) (N : ℕ) :
    lqrHorizonCost a b q r_u x0 (lqrOptimalControl a b r_u P x0) N +
      P * (lqrState a b x0 (lqrOptimalControl a b r_u P x0) N) ^ 2 = P * x0 ^ 2 := by
  induction N with
  | zero =>
    simp [lqrHorizonCost, lqrState]
  | succ N ih =>
    simp only [lqrHorizonCost, Finset.sum_range_succ, lqrState] at ih ⊢
    have hstate := lqrState_optimal (a := a) (b := b) (r_u := r_u) (P := P) (x0 := x0) N
    have hu : lqrOptimalControl a b r_u P x0 N =
        -lqrGain a b r_u P * lqrState a b x0 (lqrOptimalControl a b r_u P x0) N := by
      rw [hstate]; rfl
    have heq := (bellman_optimality_eq_iff hr hdare
      (lqrState a b x0 (lqrOptimalControl a b r_u P x0) N)
      (lqrOptimalControl a b r_u P x0 N)).mpr hu
    linarith

end

end CertifiedTwin
