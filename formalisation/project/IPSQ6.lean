import IPSQ5

open IspMinimal IPSQ4B IPSQ5

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

namespace IPSQ6

/--
The witnessed construction admits a limit operator
which is a contraction, has spectral radius zero,
satisfies the quantitative power bound, and has no
nontrivial closed invariant subspace.

All properties concern the same operator T.
-/
theorem exists_quantitative_quasinilpotent :
    ∃ T : ℓ2 →L[ℂ] ℓ2,
      ‖T‖ ≤ 1 ∧
      spectralRadius ℂ T = 0 ∧
      (∀ n : ℕ, 1 ≤ n →
        ‖T ^ dimN n‖ ≤
          (1 / 2 : ℝ) ^ ((n + 2) * dimN n)) ∧
      (∀ M : Submodule ℂ ℓ2,
        IsClosed (M : Set ℓ2) →
        (∀ x ∈ M, T x ∈ M) →
        M = ⊥ ∨ M = ⊤) := by

  obtain ⟨J, hJ⟩ :=
    exists_embed
      wTower.K wTower.V wTower.rank_lt

  obtain ⟨T, hT⟩ :=
    wTower.exists_limit J hJ

  refine ⟨T, hT.norm_le, ?_, ?_, ?_⟩

  · exact witness_spectral_radius_zero J T hT

  · intro n hn
    exact limit_geometric_bound J T hT n hn

  · intro M hM hinv
    exact wTower.no_invariant_subspace
      J hJ T hT M hM hinv

/--
Principal theorem:
a quasinilpotent bounded linear contraction on
complex ℓ² without nontrivial closed invariant
subspaces.
-/
theorem exists_quasinilpotent_no_invariant_subspace :
    ∃ T : ℓ2 →L[ℂ] ℓ2,
      ‖T‖ ≤ 1 ∧
      spectralRadius ℂ T = 0 ∧
      ∀ M : Submodule ℂ ℓ2,
        IsClosed (M : Set ℓ2) →
        (∀ x ∈ M, T x ∈ M) →
        M = ⊥ ∨ M = ⊤ := by

  obtain ⟨T, hn, hr, _, hi⟩ :=
    exists_quantitative_quasinilpotent

  exact ⟨T, hn, hr, hi⟩

#print exists_quasinilpotent_no_invariant_subspace
#check exists_quantitative_quasinilpotent

#print axioms exists_quantitative_quasinilpotent
#print axioms exists_quasinilpotent_no_invariant_subspace

end IPSQ6
