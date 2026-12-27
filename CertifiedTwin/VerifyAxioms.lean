import CertifiedTwin.HeatPDE
import CertifiedTwin.LQR
import CertifiedTwin.DigitalTwinCert
import CertifiedTwin.Semantics

-- HeatPDE (19 theorems/lemmas)
#print axioms CertifiedTwin.convex3_lower
#print axioms CertifiedTwin.convex3_upper
#print axioms CertifiedTwin.convex3_sq_diff
#print axioms CertifiedTwin.convex3_sq_le
#print axioms CertifiedTwin.ftcsDirichlet_mem_Icc
#print axioms CertifiedTwin.ftcsNeumann_mem_Icc
#print axioms CertifiedTwin.ftcsDirichlet_nonneg
#print axioms CertifiedTwin.ftcsNeumann_nonneg
#print axioms CertifiedTwin.ftcsDirichletIter_mem_Icc
#print axioms CertifiedTwin.ftcsNeumannIter_mem_Icc
#print axioms CertifiedTwin.sum_leftNeumann_add_rightNeumann
#print axioms CertifiedTwin.sum_leftDirichlet_sq_add_rightDirichlet_sq_le
#print axioms CertifiedTwin.leftNeumann_sq
#print axioms CertifiedTwin.rightNeumann_sq
#print axioms CertifiedTwin.ftcsNeumann_mass_conserved
#print axioms CertifiedTwin.ftcsNeumannIter_mass_conserved
#print axioms CertifiedTwin.ftcsNeumann_energy_le
#print axioms CertifiedTwin.ftcsDirichlet_energy_le
#print axioms CertifiedTwin.ftcsNeumannIter_energy_le
#print axioms CertifiedTwin.ftcsDirichletIter_energy_le
#print axioms CertifiedTwin.actuatedNeumannStep_mem_Icc
#print axioms CertifiedTwin.actuatedNeumannStep_clamped_mem_Icc
#print axioms CertifiedTwin.actuatedNeumannTraj_mem_Icc

-- LQR (12 theorems/lemmas)
#print axioms CertifiedTwin.lqr_denom_pos
#print axioms CertifiedTwin.bellman_completion_of_squares
#print axioms CertifiedTwin.bellman_optimality_le
#print axioms CertifiedTwin.bellman_optimality_eq_iff
#print axioms CertifiedTwin.lqr_lyapunov_decrease
#print axioms CertifiedTwin.lqr_lyapunov_strict_decrease
#print axioms CertifiedTwin.lqr_closed_loop_sq_le
#print axioms CertifiedTwin.lqr_closed_loop_contraction
#print axioms CertifiedTwin.lqrState_optimal
#print axioms CertifiedTwin.lqr_optimal_envelope_le
#print axioms CertifiedTwin.lqr_horizon_cost_lower_bound
#print axioms CertifiedTwin.lqr_optimal_policy_achieves_bound

-- DigitalTwinCert (9 theorems)
#print axioms CertifiedTwin.cert_mode1_dare
#print axioms CertifiedTwin.cert_mode1_gain
#print axioms CertifiedTwin.cert_mode1_closed_loop
#print axioms CertifiedTwin.cert_mode1_contraction
#print axioms CertifiedTwin.cert_mode2_dare
#print axioms CertifiedTwin.cert_mode2_gain
#print axioms CertifiedTwin.cert_mode2_closed_loop
#print axioms CertifiedTwin.cert_mode2_contraction
#print axioms CertifiedTwin.cert_coupled_thermal_twin

-- Semantics Truth Gate (3 theorems)
#print axioms CertifiedTwin.intended_correspondence
#print axioms CertifiedTwin.formal_claim_proved
#print axioms CertifiedTwin.formal_claim_holds
#print axioms CertifiedTwin.paper_claim_proved
