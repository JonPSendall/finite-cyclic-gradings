/-
IPS V8.1a: explicit square-operator corollary.
Derived from the accepted V7 mathematical baseline.
Original Anthropic construction: Apache-2.0.
No changes to the existing construction.
-/

import IPSR2C2

open Module IspMinimal IPSG2A IPSG3A1
open IPSG3B1 IPSR1A IPSR2C1
open scoped InnerProductSpace BigOperators

noncomputable section

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000

namespace IPSV8Square

/-- The order-two grading with phase minus one. -/
def squareSpec : GradeSpec :=
  ⟨2, by decide, -1, by norm_num, by simp⟩

theorem squareSpec_primitive :
    ∀ k : ℕ, 0 < k → k < squareSpec.m →
      squareSpec.ω ^ k ≠ 1 := by
  intro k hk hkm
  have hkm' : k < 2 := hkm
  have he : k = 1 := by omega
  subst k
  norm_num [squareSpec]

/--
A nonzero transitive quasinilpotent contraction whose square
has two orthogonal infinite-dimensional reducing sectors.

Internal transitivity is expressed using closed ambient
submodules contained in each sector.
-/
theorem exists_square_reducing_pair :
    ∃ T U : Op,
      T ≠ 0 ∧
      ‖T‖ ≤ 1 ∧
      spectralRadius ℂ T = 0 ∧
      InvTrivial T ∧
      U ^ 2 = 1 ∧
      (∀ x : ℓ2, ‖U x‖ = ‖x‖) ∧
      (∀ x : ℓ2, U (T x) = (-1 : ℂ) • T (U x)) ∧
      (∀ x : ℓ2, ∃ a b : ℓ2,
        a ∈ sector U 1 ∧
        b ∈ sector U (-1) ∧
        a + b = x) ∧
      (∀ x y : ℓ2,
        x ∈ sector U 1 →
        y ∈ sector U (-1) →
        ⟪x, y⟫_ℂ = 0) ∧
      (∀ z : ℂ, z = 1 ∨ z = -1 →
        IsClosed (sector U z : Set ℓ2) ∧
        (¬ FiniteDimensional ℂ (sector U z)) ∧
        (∀ x ∈ sector U z,
          (T ^ 2) x ∈ sector U z) ∧
        (∀ M : Submodule ℂ ℓ2,
          M ≤ sector U z →
          IsClosed (M : Set ℓ2) →
          (∀ x ∈ M, (T ^ 2) x ∈ M) →
          M = ⊥ ∨ M = sector U z)) := by

  obtain ⟨T, U, V, h⟩ :=
    IPSR2C1.exists_combined
      squareSpec squareSpec_primitive

  have hsector :
      ∀ j < squareSpec.m,
        IsClosed (sector U (squareSpec.ω ^ j) : Set ℓ2) ∧
        (¬ FiniteDimensional ℂ
          (sector U (squareSpec.ω ^ j))) ∧
        (∀ x ∈ sector U (squareSpec.ω ^ j),
          (T ^ 2) x ∈ sector U (squareSpec.ω ^ j)) ∧
        (∀ M : Submodule ℂ ℓ2,
          M ≤ sector U (squareSpec.ω ^ j) →
          IsClosed (M : Set ℓ2) →
          (∀ x ∈ M, (T ^ 2) x ∈ M) →
          M = ⊥ ∨ M = sector U (squareSpec.ω ^ j)) := by
    intro j hj
    refine ⟨sector_closed U _,
      h.sector_infinite j hj, ?_, ?_⟩
    · intro x hx
      exact sector_power_invariant
        U T squareSpec.ω
        (squareSpec.ω ^ j)
        squareSpec.m squareSpec.phase
        h.symmetry x hx
    · intro M hle hclosed hinv
      exact sector_transitive
        squareSpec squareSpec_primitive
        U T h.symmetry h.inv_trivial
        j M hle hclosed hinv

  refine ⟨T, U, h.generator_nonzero,
    h.norm_bound, h.radius_zero,
    h.inv_trivial, ?_, h.isometric,
    ?_, ?_, ?_, ?_⟩

  · exact h.order

  · exact h.symmetry

  · intro x
    obtain ⟨v, hv, hsum⟩ :=
      h.sector_decomposition x
    refine ⟨v 0, v 1, ?_, ?_, ?_⟩
    · simpa [squareSpec] using
        hv 0 (by decide : 0 < squareSpec.m)
    · simpa [squareSpec] using
        hv 1 (by decide : 1 < squareSpec.m)
    · simpa [squareSpec, Finset.sum_range_succ]
        using hsum

  · intro x y hx hy
    have hx' : x ∈ sector U
        (squareSpec.ω ^ (0 : ℕ)) := by
      simpa [squareSpec] using hx
    have hy' : y ∈ sector U
        (squareSpec.ω ^ (1 : ℕ)) := by
      simpa [squareSpec] using hy
    exact h.sector_orthogonal 0 1
      (by decide) (by decide)
      (by decide) x y hx' hy'

  · let P : ℂ → Prop := fun z =>
      IsClosed (sector U z : Set ℓ2) ∧
      (¬ FiniteDimensional ℂ (sector U z)) ∧
      (∀ x ∈ sector U z,
        (T ^ 2) x ∈ sector U z) ∧
      (∀ M : Submodule ℂ ℓ2,
        M ≤ sector U z →
        IsClosed (M : Set ℓ2) →
        (∀ x ∈ M, (T ^ 2) x ∈ M) →
        M = ⊥ ∨ M = sector U z)

    have e0 : squareSpec.ω ^ (0 : ℕ) = (1 : ℂ) := by
      exact pow_zero _

    have e1 : squareSpec.ω ^ (1 : ℕ) = (-1 : ℂ) := by
      change (-1 : ℂ) ^ (1 : ℕ) = -1
      exact pow_one _

    have hp0 : P (squareSpec.ω ^ (0 : ℕ)) :=
      hsector 0 (by decide : 0 < squareSpec.m)

    have hp1 : P (squareSpec.ω ^ (1 : ℕ)) :=
      hsector 1 (by decide : 1 < squareSpec.m)

    intro z hz
    change P z
    rcases hz with hpos | hneg
    · exact Eq.mp (congrArg P (e0.trans hpos.symm)) hp0
    · exact Eq.mp (congrArg P (e1.trans hneg.symm)) hp1

end IPSV8Square

#print axioms IPSV8Square.squareSpec
#print axioms IPSV8Square.squareSpec_primitive
#print axioms IPSV8Square.exists_square_reducing_pair

#check IPSV8Square.exists_square_reducing_pair
