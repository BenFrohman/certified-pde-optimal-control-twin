# Truth Gate

This repository enforces a machine-checked semantics lock (`CertifiedTwin/Semantics.lean` and `truth-gate.lock.json`).

## Rules
1. `paper_claim` is an independent, literal Lean 4 transcription of the verbatim claim in Section 2 of `paper/main.tex` (SHA-256: `e10005f3da3effe83b77f88a4cd2cbc56ed4e13a1903408663661e6900ed2dca`), with one conjunct for each of the ten properties listed in that quote, plus the Section 3 interior-band actuator clamp (`actuatedNeumannStep_clamped_mem_Icc`), single-step barrier invariance, and non-negativity preservation, and the Section 4 exact and strict closed-loop Lyapunov decrease theorems (15 conjuncts in all); it never references or aliases `formal_claim`.
2. `theorem intended_correspondence : formal_claim ↔ paper_claim` is proved by explicit structural reasoning (never `Iff.rfl` or `rfl`).
3. Every Lean module compiles with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms, depending only on `propext`, `Classical.choice`, and `Quot.sound`, independently replayed with `lean4checker`.
4. `scripts/verify-lock.sh` verifies the lock hashes, paper SHA-256, zero-hit wording gate, full `lake build`, and `CertifiedTwin/VerifyAxioms.lean` axiom log.
