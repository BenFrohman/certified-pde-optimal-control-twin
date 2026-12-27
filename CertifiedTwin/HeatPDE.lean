import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Certified 1D Thermal Diffusion FTCS PDE Stencils

Machine-checked discrete maximum/minimum principle, exact Neumann thermal-mass
conservation, discrete L² energy dissipation (Lyapunov stability), and actuated
control-barrier safe-envelope invariance for the 1D Forward-Time Central-Space
(FTCS) heat equation under the Courant–Friedrichs–Lewy (CFL) condition
`0 ≤ r ∧ 2 * r ≤ 1`.
-/

namespace CertifiedTwin

open scoped BigOperators

section Stencils

variable {n : ℕ}

/-- Left neighbor under homogeneous Dirichlet boundary conditions (0 outside grid). -/
def leftDirichlet (T : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : 0 < i.val then T ⟨i.val - 1, by omega⟩ else 0

/-- Right neighbor under homogeneous Dirichlet boundary conditions (0 outside grid). -/
def rightDirichlet (T : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.val + 1 < n then T ⟨i.val + 1, h⟩ else 0

/-- Left neighbor under zero-flux Neumann boundary conditions (reflecting left edge). -/
def leftNeumann (T : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : 0 < i.val then T ⟨i.val - 1, by omega⟩ else T i

/-- Right neighbor under zero-flux Neumann boundary conditions (reflecting right edge). -/
def rightNeumann (T : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.val + 1 < n then T ⟨i.val + 1, h⟩ else T i

/-- One FTCS step with homogeneous Dirichlet boundary conditions. -/
def ftcsDirichlet (r : ℝ) (T : Fin n → ℝ) (i : Fin n) : ℝ :=
  (1 - 2 * r) * T i + r * leftDirichlet T i + r * rightDirichlet T i

/-- One FTCS step with zero-flux Neumann boundary conditions. -/
def ftcsNeumann (r : ℝ) (T : Fin n → ℝ) (i : Fin n) : ℝ :=
  (1 - 2 * r) * T i + r * leftNeumann T i + r * rightNeumann T i

/-- Multi-step FTCS evolution with homogeneous Dirichlet boundary conditions. -/
def ftcsDirichletIter (r : ℝ) : ℕ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, T => T
  | k + 1, T => ftcsDirichlet r (ftcsDirichletIter r k T)

/-- Multi-step FTCS evolution with zero-flux Neumann boundary conditions. -/
def ftcsNeumannIter (r : ℝ) : ℕ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, T => T
  | k + 1, T => ftcsNeumann r (ftcsNeumannIter r k T)

/-- Discrete L² thermal energy `∑ i, (T i)²`. -/
def energy (T : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (T i) ^ 2

/-- Actuated Neumann FTCS update `T' i = ftcsNeumann r T i + dt * u i`. -/
def actuatedNeumannStep (r dt : ℝ) (T u : Fin n → ℝ) (i : Fin n) : ℝ :=
  ftcsNeumann r T i + dt * u i

/-- Control-barrier safety condition keeping the actuated step inside `[lo, hi]`. -/
def BarrierSafe (r dt lo hi : ℝ) (T u : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, lo - ftcsNeumann r T i ≤ dt * u i ∧ dt * u i ≤ hi - ftcsNeumann r T i

/-- Multi-step actuated Neumann trajectory for a time-indexed control sequence `U`. -/
def actuatedNeumannTraj (r dt : ℝ) (T0 : Fin n → ℝ) (U : ℕ → Fin n → ℝ) : ℕ → (Fin n → ℝ)
  | 0 => T0
  | k + 1 => actuatedNeumannStep r dt (actuatedNeumannTraj r dt T0 U k) (U k)

end Stencils

section ConvexityLemmas

/-- Three-term convex-combination lower bound. -/
lemma convex3_lower {r a b c lo : ℝ} (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ 1)
    (ha : lo ≤ a) (hb : lo ≤ b) (hc : lo ≤ c) :
    lo ≤ (1 - 2 * r) * a + r * b + r * c := by
  have h1 : 0 ≤ 1 - 2 * r := by linarith
  nlinarith

/-- Three-term convex-combination upper bound. -/
lemma convex3_upper {r a b c hi : ℝ} (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ 1)
    (ha : a ≤ hi) (hb : b ≤ hi) (hc : c ≤ hi) :
    (1 - 2 * r) * a + r * b + r * c ≤ hi := by
  have h1 : 0 ≤ 1 - 2 * r := by linarith
  nlinarith

/-- Exact algebraic convexity identity for the square function on a 3-point FTCS stencil. -/
lemma convex3_sq_diff (r a b c : ℝ) :
    ((1 - 2 * r) * a ^ 2 + r * b ^ 2 + r * c ^ 2) -
      ((1 - 2 * r) * a + r * b + r * c) ^ 2 =
    (1 - 2 * r) * r * (a - b) ^ 2 + (1 - 2 * r) * r * (a - c) ^ 2 + r ^ 2 * (b - c) ^ 2 := by
  ring

/-- Pointwise Jensen inequality for the 3-point FTCS stencil under CFL `0 ≤ r ∧ 2 * r ≤ 1`. -/
lemma convex3_sq_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ 1) (a b c : ℝ) :
    ((1 - 2 * r) * a + r * b + r * c) ^ 2 ≤ (1 - 2 * r) * a ^ 2 + r * b ^ 2 + r * c ^ 2 := by
  have h1 : 0 ≤ 1 - 2 * r := by linarith
  have hdiff := convex3_sq_diff r a b c
  have hnn : 0 ≤ (1 - 2 * r) * r * (a - b) ^ 2 + (1 - 2 * r) * r * (a - c) ^ 2 +
      r ^ 2 * (b - c) ^ 2 := by
    positivity
  linarith

end ConvexityLemmas

section MaximumPrinciple

variable {n : ℕ}

/-- Single-step discrete maximum/minimum principle for Dirichlet FTCS under CFL. -/
theorem ftcsDirichlet_mem_Icc {r lo hi : ℝ} (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ 1)
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi) {T : Fin n → ℝ}
    (hT : ∀ j : Fin n, lo ≤ T j ∧ T j ≤ hi) :
    ∀ i : Fin n, lo ≤ ftcsDirichlet r T i ∧ ftcsDirichlet r T i ≤ hi := by
  intro i
  have hl : lo ≤ leftDirichlet T i ∧ leftDirichlet T i ≤ hi := by
    unfold leftDirichlet
    split_ifs with h
    · exact hT ⟨i.val - 1, by omega⟩
    · exact ⟨hlo, hhi⟩
  have hr : lo ≤ rightDirichlet T i ∧ rightDirichlet T i ≤ hi := by
    unfold rightDirichlet
    split_ifs with h
    · exact hT ⟨i.val + 1, h⟩
    · exact ⟨hlo, hhi⟩
  exact ⟨convex3_lower hr0 hr1 (hT i).1 hl.1 hr.1,
         convex3_upper hr0 hr1 (hT i).2 hl.2 hr.2⟩

/-- Single-step discrete maximum/minimum principle for Neumann FTCS under CFL. -/
theorem ftcsNeumann_mem_Icc {r lo hi : ℝ} (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ 1)
    {T : Fin n → ℝ} (hT : ∀ j : Fin n, lo ≤ T j ∧ T j ≤ hi) :
    ∀ i : Fin n, lo ≤ ftcsNeumann r T i ∧ ftcsNeumann r T i ≤ hi := by
  intro i
  have hl : lo ≤ leftNeumann T i ∧ leftNeumann T i ≤ hi := by
    unfold leftNeumann
    split_ifs with h
    · exact hT ⟨i.val - 1, by omega⟩
    · exact hT i
  have hr : lo ≤ rightNeumann T i ∧ rightNeumann T i ≤ hi := by
    unfold rightNeumann
    split_ifs with h
    · exact hT ⟨i.val + 1, h⟩
    · exact hT i
  exact ⟨convex3_lower hr0 hr1 (hT i).1 hl.1 hr.1,
         convex3_upper hr0 hr1 (hT i).2 hl.2 hr.2⟩

/-- Non-negativity preservation for Dirichlet FTCS under CFL. -/
theorem ftcsDirichlet_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ 1)
    {T : Fin n → ℝ} (hT : ∀ j : Fin n, 0 ≤ T j) :
    ∀ i : Fin n, 0 ≤ ftcsDirichlet r T i := by
  intro i
  have hl : 0 ≤ leftDirichlet T i := by
    unfold leftDirichlet
    split_ifs with h
    · exact hT ⟨i.val - 1, by omega⟩
    · exact le_rfl
  have hr : 0 ≤ rightDirichlet T i := by
    unfold rightDirichlet
    split_ifs with h
    · exact hT ⟨i.val + 1, h⟩
    · exact le_rfl
  exact convex3_lower hr0 hr1 (hT i) hl hr

/-- Non-negativity preservation for Neumann FTCS under CFL. -/
theorem ftcsNeumann_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ 1)
    {T : Fin n → ℝ} (hT : ∀ j : Fin n, 0 ≤ T j) :
    ∀ i : Fin n, 0 ≤ ftcsNeumann r T i := by
  intro i
  have hl : 0 ≤ leftNeumann T i := by
    unfold leftNeumann
    split_ifs with h
    · exact hT ⟨i.val - 1, by omega⟩
    · exact hT i
  have hr : 0 ≤ rightNeumann T i := by
    unfold rightNeumann
    split_ifs with h
    · exact hT ⟨i.val + 1, h⟩
    · exact hT i
  exact convex3_lower hr0 hr1 (hT i) hl hr

/-- Multi-step discrete maximum/minimum principle for Dirichlet FTCS over any horizon `k`. -/
theorem ftcsDirichletIter_mem_Icc {r lo hi : ℝ} (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ 1)
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi) {T : Fin n → ℝ}
    (hT : ∀ j : Fin n, lo ≤ T j ∧ T j ≤ hi) (k : ℕ) :
    ∀ i : Fin n, lo ≤ ftcsDirichletIter r k T i ∧ ftcsDirichletIter r k T i ≤ hi := by
  induction k with
  | zero => exact hT
  | succ k ih => exact ftcsDirichlet_mem_Icc hr0 hr1 hlo hhi ih

/-- Multi-step discrete maximum/minimum principle for Neumann FTCS over any horizon `k`. -/
theorem ftcsNeumannIter_mem_Icc {r lo hi : ℝ} (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ 1)
    {T : Fin n → ℝ} (hT : ∀ j : Fin n, lo ≤ T j ∧ T j ≤ hi) (k : ℕ) :
    ∀ i : Fin n, lo ≤ ftcsNeumannIter r k T i ∧ ftcsNeumannIter r k T i ≤ hi := by
  induction k with
  | zero => exact hT
  | succ k ih => exact ftcsNeumann_mem_Icc hr0 hr1 ih

end MaximumPrinciple

section NeighborSums

/-- Exact sum of left and right Neumann neighbors equals twice the field sum. -/
lemma sum_leftNeumann_add_rightNeumann :
    ∀ {n : ℕ} (f : Fin n → ℝ),
      (∑ i : Fin n, leftNeumann f i) + (∑ i : Fin n, rightNeumann f i) =
      2 * ∑ i : Fin n, f i
  | 0, f => by simp
  | m + 1, f => by
    have hL : ∑ i : Fin (m + 1), leftNeumann f i = f 0 + ∑ j : Fin m, f j.castSucc := by
      rw [Fin.sum_univ_succ]
      refine congrArg₂ (· + ·) (by simp [leftNeumann]) ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [leftNeumann]
      rfl
    have hR : ∑ i : Fin (m + 1), rightNeumann f i =
        (∑ j : Fin m, f j.succ) + f (Fin.last m) := by
      rw [Fin.sum_univ_castSucc]
      refine congrArg₂ (· + ·) ?_ (by simp [rightNeumann])
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.val + 1 < m + 1 := by omega
      simp [rightNeumann, hj]
      rfl
    have hS1 : ∑ i : Fin (m + 1), f i = f 0 + ∑ j : Fin m, f j.succ := Fin.sum_univ_succ f
    have hS2 : ∑ i : Fin (m + 1), f i = (∑ j : Fin m, f j.castSucc) + f (Fin.last m) :=
      Fin.sum_univ_castSucc f
    linarith

/-- Sum of squared Dirichlet neighbors is bounded above by twice the field energy. -/
lemma sum_leftDirichlet_sq_add_rightDirichlet_sq_le :
    ∀ {n : ℕ} (T : Fin n → ℝ),
      (∑ i : Fin n, (leftDirichlet T i) ^ 2) + (∑ i : Fin n, (rightDirichlet T i) ^ 2) ≤
      2 * energy T
  | 0, T => by simp [energy]
  | m + 1, T => by
    have hL : ∑ i : Fin (m + 1), (leftDirichlet T i) ^ 2 =
        ∑ j : Fin m, (T j.castSucc) ^ 2 := by
      rw [Fin.sum_univ_succ]
      have h0 : (leftDirichlet T 0) ^ 2 = 0 := by simp [leftDirichlet]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [leftDirichlet]
      rfl
    have hR : ∑ i : Fin (m + 1), (rightDirichlet T i) ^ 2 =
        ∑ j : Fin m, (T j.succ) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (rightDirichlet T (Fin.last m)) ^ 2 = 0 := by simp [rightDirichlet]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.val + 1 < m + 1 := by omega
      simp [rightDirichlet, hj]
      rfl
    have hS1 : energy T = (T 0) ^ 2 + ∑ j : Fin m, (T j.succ) ^ 2 := by
      simpa [energy] using Fin.sum_univ_succ (fun i : Fin (m + 1) => (T i) ^ 2)
    have hS2 : energy T = (∑ j : Fin m, (T j.castSucc) ^ 2) + (T (Fin.last m)) ^ 2 := by
      simpa [energy] using Fin.sum_univ_castSucc (fun i : Fin (m + 1) => (T i) ^ 2)
    have h0sq : 0 ≤ (T 0) ^ 2 := sq_nonneg _
    have hlsq : 0 ≤ (T (Fin.last m)) ^ 2 := sq_nonneg _
    linarith

/-- Pointwise identity: squaring `leftNeumann T` commutes with `leftNeumann`. -/
lemma leftNeumann_sq {n : ℕ} (T : Fin n → ℝ) (i : Fin n) :
    (leftNeumann T i) ^ 2 = leftNeumann (fun j => (T j) ^ 2) i := by
  unfold leftNeumann
  split_ifs <;> rfl

/-- Pointwise identity: squaring `rightNeumann T` commutes with `rightNeumann`. -/
lemma rightNeumann_sq {n : ℕ} (T : Fin n → ℝ) (i : Fin n) :
    (rightNeumann T i) ^ 2 = rightNeumann (fun j => (T j) ^ 2) i := by
  unfold rightNeumann
  split_ifs <;> rfl

end NeighborSums

section ConservationAndEnergy

variable {n : ℕ}

/-- Exact single-step thermal-mass conservation for zero-flux Neumann FTCS. -/
theorem ftcsNeumann_mass_conserved (r : ℝ) (T : Fin n → ℝ) :
    ∑ i : Fin n, ftcsNeumann r T i = ∑ i : Fin n, T i := by
  unfold ftcsNeumann
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum := sum_leftNeumann_add_rightNeumann T
  calc
    (1 - 2 * r) * ∑ i : Fin n, T i + r * ∑ i : Fin n, leftNeumann T i +
        r * ∑ i : Fin n, rightNeumann T i
        = (1 - 2 * r) * ∑ i : Fin n, T i +
          r * ((∑ i : Fin n, leftNeumann T i) + ∑ i : Fin n, rightNeumann T i) := by ring
    _ = (1 - 2 * r) * ∑ i : Fin n, T i + r * (2 * ∑ i : Fin n, T i) := by rw [hsum]
    _ = ∑ i : Fin n, T i := by ring

/-- Exact multi-step thermal-mass conservation for zero-flux Neumann FTCS over any horizon `k`. -/
theorem ftcsNeumannIter_mass_conserved (r : ℝ) (T : Fin n → ℝ) (k : ℕ) :
    ∑ i : Fin n, ftcsNeumannIter r k T i = ∑ i : Fin n, T i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa [ftcsNeumannIter, ih] using ftcsNeumann_mass_conserved r (ftcsNeumannIter r k T)

/-- Single-step discrete L² energy dissipation (Lyapunov stability) for Neumann FTCS under CFL. -/
theorem ftcsNeumann_energy_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ 1) (T : Fin n → ℝ) :
    energy (ftcsNeumann r T) ≤ energy T := by
  unfold energy
  calc
    ∑ i : Fin n, (ftcsNeumann r T i) ^ 2
        ≤ ∑ i : Fin n, ((1 - 2 * r) * (T i) ^ 2 +
            r * (leftNeumann T i) ^ 2 + r * (rightNeumann T i) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact convex3_sq_le hr0 hr1 (T i) (leftNeumann T i) (rightNeumann T i)
    _ = (1 - 2 * r) * (∑ i : Fin n, (T i) ^ 2) +
          r * (∑ i : Fin n, leftNeumann (fun j => (T j) ^ 2) i) +
          r * (∑ i : Fin n, rightNeumann (fun j => (T j) ^ 2) i) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, leftNeumann_sq, rightNeumann_sq]
    _ = ∑ i : Fin n, (T i) ^ 2 := by
          have hsum := sum_leftNeumann_add_rightNeumann (fun j : Fin n => (T j) ^ 2)
          calc
            (1 - 2 * r) * ∑ i : Fin n, (T i) ^ 2 +
                r * ∑ i : Fin n, leftNeumann (fun j => (T j) ^ 2) i +
                r * ∑ i : Fin n, rightNeumann (fun j => (T j) ^ 2) i
                = (1 - 2 * r) * ∑ i : Fin n, (T i) ^ 2 +
                  r * ((∑ i : Fin n, leftNeumann (fun j => (T j) ^ 2) i) +
                       ∑ i : Fin n, rightNeumann (fun j => (T j) ^ 2) i) := by ring
            _ = (1 - 2 * r) * ∑ i : Fin n, (T i) ^ 2 +
                  r * (2 * ∑ i : Fin n, (T i) ^ 2) := by rw [hsum]
            _ = ∑ i : Fin n, (T i) ^ 2 := by ring

/-- Single-step discrete L² energy dissipation (Lyapunov stability) for Dirichlet FTCS under CFL. -/
theorem ftcsDirichlet_energy_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ 1) (T : Fin n → ℝ) :
    energy (ftcsDirichlet r T) ≤ energy T := by
  have hbound := sum_leftDirichlet_sq_add_rightDirichlet_sq_le T
  unfold energy at hbound ⊢
  calc
    ∑ i : Fin n, (ftcsDirichlet r T i) ^ 2
        ≤ ∑ i : Fin n, ((1 - 2 * r) * (T i) ^ 2 +
            r * (leftDirichlet T i) ^ 2 + r * (rightDirichlet T i) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact convex3_sq_le hr0 hr1 (T i) (leftDirichlet T i) (rightDirichlet T i)
    _ = (1 - 2 * r) * (∑ i : Fin n, (T i) ^ 2) +
          r * ((∑ i : Fin n, (leftDirichlet T i) ^ 2) +
               (∑ i : Fin n, (rightDirichlet T i) ^ 2)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
    _ ≤ (1 - 2 * r) * (∑ i : Fin n, (T i) ^ 2) + r * (2 * ∑ i : Fin n, (T i) ^ 2) := by
          have hmul : r * ((∑ i : Fin n, (leftDirichlet T i) ^ 2) +
              (∑ i : Fin n, (rightDirichlet T i) ^ 2)) ≤ r * (2 * ∑ i : Fin n, (T i) ^ 2) :=
            mul_le_mul_of_nonneg_left hbound hr0
          linarith
    _ = ∑ i : Fin n, (T i) ^ 2 := by ring

/-- Multi-step L² energy monotonicity for Neumann FTCS over any horizon `k`. -/
theorem ftcsNeumannIter_energy_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ 1)
    (T : Fin n → ℝ) (k : ℕ) :
    energy (ftcsNeumannIter r k T) ≤ energy T := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact le_trans (ftcsNeumann_energy_le hr0 hr1 _) ih

/-- Multi-step L² energy monotonicity for Dirichlet FTCS over any horizon `k`. -/
theorem ftcsDirichletIter_energy_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ 1)
    (T : Fin n → ℝ) (k : ℕ) :
    energy (ftcsDirichletIter r k T) ≤ energy T := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact le_trans (ftcsDirichlet_energy_le hr0 hr1 _) ih

end ConservationAndEnergy

section ControlBarrier

variable {n : ℕ}

/-- Single-step control-barrier safe-envelope invariance for actuated Neumann FTCS. -/
theorem actuatedNeumannStep_mem_Icc {r dt lo hi : ℝ} {T u : Fin n → ℝ}
    (hbar : BarrierSafe r dt lo hi T u) :
    ∀ i : Fin n, lo ≤ actuatedNeumannStep r dt T u i ∧ actuatedNeumannStep r dt T u i ≤ hi := by
  intro i
  have hi_bar := hbar i
  unfold actuatedNeumannStep
  constructor <;> linarith

/-- Conservative interior-band actuator clamp implies `BarrierSafe` under CFL. -/
theorem actuatedNeumannStep_clamped_mem_Icc {r dt lo hi m : ℝ}
    (hr0 : 0 ≤ r) (hr1 : 2 * r ≤ 1)
    {T u : Fin n → ℝ}
    (hT : ∀ j : Fin n, lo + m ≤ T j ∧ T j ≤ hi - m)
    (hu : ∀ i : Fin n, |dt * u i| ≤ m) :
    ∀ i : Fin n, lo ≤ actuatedNeumannStep r dt T u i ∧ actuatedNeumannStep r dt T u i ≤ hi := by
  have hstep := ftcsNeumann_mem_Icc hr0 hr1 hT
  refine actuatedNeumannStep_mem_Icc ?_
  intro i
  have hbi := abs_le.mp (hu i)
  have hsi := hstep i
  constructor <;> linarith

/-- Multi-step control-barrier safe-envelope invariance for any horizon `k`. -/
theorem actuatedNeumannTraj_mem_Icc {r dt lo hi : ℝ} {T0 : Fin n → ℝ} {U : ℕ → Fin n → ℝ}
    (hT0 : ∀ i : Fin n, lo ≤ T0 i ∧ T0 i ≤ hi)
    (k : ℕ)
    (hbar : ∀ t < k, BarrierSafe r dt lo hi (actuatedNeumannTraj r dt T0 U t) (U t)) :
    ∀ i : Fin n, lo ≤ actuatedNeumannTraj r dt T0 U k i ∧ actuatedNeumannTraj r dt T0 U k i ≤ hi := by
  induction k with
  | zero => exact hT0
  | succ k ih =>
    exact actuatedNeumannStep_mem_Icc (hbar k (Nat.lt_succ_self k))

end ControlBarrier

end CertifiedTwin
