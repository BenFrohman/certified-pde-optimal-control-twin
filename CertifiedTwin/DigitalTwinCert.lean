import CertifiedTwin.HeatPDE
import CertifiedTwin.LQR
import Mathlib.Tactic

/-!
# Certified Modal Thermal Digital Twin Benchmarks

Exact rational DARE certificates and coupled PDE–LQR modal stability guarantees
verified by Lean 4's kernel without floating-point approximation.
-/

namespace CertifiedTwin

/-- Benchmark 1: Fundamental thermal diffusion mode `a = 3/4, b = 1, q = 13/8, r_u = 1, P = 2`. -/
theorem cert_mode1_dare : IsDARE (3 / 4) 1 (13 / 8) 1 2 := by
  unfold IsDARE
  norm_num

/-- Benchmark 1 optimal feedback gain is exactly `K = 1/2`. -/
theorem cert_mode1_gain : lqrGain (3 / 4) 1 1 2 = 1 / 2 := by
  unfold lqrGain
  norm_num

/-- Benchmark 1 closed-loop contraction factor is exactly `a_cl = 1/4`. -/
theorem cert_mode1_closed_loop : lqrClosedLoop (3 / 4) 1 1 2 = 1 / 4 := by
  unfold lqrClosedLoop lqrGain
  norm_num

/-- Benchmark 1 satisfies `|a_cl| < 1`. -/
theorem cert_mode1_contraction : |lqrClosedLoop (3 / 4) 1 1 2| < 1 :=
  lqr_closed_loop_contraction (by norm_num) (by norm_num) cert_mode1_dare

/-- Benchmark 2: Slow diffusion mode `a = 4/5, b = 1/2, q = 86/75, r_u = 1, P = 2`. -/
theorem cert_mode2_dare : IsDARE (4 / 5) (1 / 2) (86 / 75) 1 2 := by
  unfold IsDARE
  norm_num

/-- Benchmark 2 optimal feedback gain is exactly `K = 8/15`. -/
theorem cert_mode2_gain : lqrGain (4 / 5) (1 / 2) 1 2 = 8 / 15 := by
  unfold lqrGain
  norm_num

/-- Benchmark 2 closed-loop contraction factor is exactly `a_cl = 8/15`. -/
theorem cert_mode2_closed_loop : lqrClosedLoop (4 / 5) (1 / 2) 1 2 = 8 / 15 := by
  unfold lqrClosedLoop lqrGain
  norm_num

/-- Benchmark 2 satisfies `|a_cl| < 1`. -/
theorem cert_mode2_contraction : |lqrClosedLoop (4 / 5) (1 / 2) 1 2| < 1 :=
  lqr_closed_loop_contraction (by norm_num) (by norm_num) cert_mode2_dare

/-- Coupled PDE–LQR certificate at Fourier number `r = 1/4`:
    (1) `r = 1/4` satisfies the CFL bound `0 ≤ r ∧ 2 * r ≤ 1`,
    (2) any FTCS Dirichlet/Neumann grid at `r = 1/4` dissipates L² energy and preserves mass (Neumann),
    (3) the open-loop modal decay factor `a = 1 - r = 3/4` coupled with the certified LQR
        controller achieves closed-loop factor `1/4` and keeps `|x_k| ≤ |x0|` for all `k`. -/
theorem cert_coupled_thermal_twin {n : ℕ} (T : Fin n → ℝ) (x0 : ℝ) (k : ℕ) :
    (0 ≤ (1 / 4 : ℝ) ∧ 2 * (1 / 4 : ℝ) ≤ 1) ∧
    (∑ i : Fin n, ftcsNeumannIter (1 / 4) k T i = ∑ i : Fin n, T i) ∧
    (energy (ftcsNeumannIter (1 / 4) k T) ≤ energy T) ∧
    (energy (ftcsDirichletIter (1 / 4) k T) ≤ energy T) ∧
    (lqrClosedLoop (1 - 1 / 4) 1 1 2 = 1 / 4) ∧
    (|lqrState (1 - 1 / 4) 1 x0 (lqrOptimalControl (1 - 1 / 4) 1 1 2 x0) k| ≤ |x0|) := by
  have hr0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hr1 : 2 * (1 / 4 : ℝ) ≤ 1 := by norm_num
  have ha : (1 - 1 / 4 : ℝ) = 3 / 4 := by norm_num
  refine ⟨⟨hr0, hr1⟩, ftcsNeumannIter_mass_conserved (1 / 4) T k,
    ftcsNeumannIter_energy_le hr0 hr1 T k,
    ftcsDirichletIter_energy_le hr0 hr1 T k, ?_, ?_⟩
  · rw [ha]; exact cert_mode1_closed_loop
  · rw [ha]; exact lqr_optimal_envelope_le (by norm_num) (by norm_num) cert_mode1_dare k

end CertifiedTwin
