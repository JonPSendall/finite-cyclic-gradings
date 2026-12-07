/- IPS R2c.1: combined existence for a prescribed primitive GradeSpec.
   Original Anthropic construction: Apache-2.0; LICENSE and NOTICE retained. -/
import IPSR2B2B

open IspMinimal IPSG2A IPSG3A1 IPSG3B1 IPSR1A IPSR2A IPSR2B1 IPSR2B2A IPSR2B2B
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
namespace IPSR2C1

/-- The inverse of a finite-order operator is its preceding power. -/
theorem finite_inverse (c : GradeSpec) (U : Op) (hU : U ^ c.m = 1) :
    ∃ V : Op, U * V = 1 ∧ V * U = 1 ∧ V ^ c.m = 1 := by
  let V : Op := U ^ (c.m - 1)
  have hm : c.m - 1 + 1 = c.m := by have := c.hm; omega
  refine ⟨V, ?_, ?_, ?_⟩
  · change U * U ^ (c.m - 1) = 1
    rw [← pow_succ', hm, hU]
  · change U ^ (c.m - 1) * U = 1
    rw [← pow_succ, hm, hU]
  · change (U ^ (c.m - 1)) ^ c.m = 1
    rw [← pow_mul, Nat.mul_comm (c.m - 1) c.m, pow_mul, hU, one_pow]

/-- All component conclusions refer to the same T, U and inverse V. -/
structure Combined (c : GradeSpec) (T U V : Op) : Prop where
  norm_bound : ‖T‖ ≤ 1
  radius_zero : spectralRadius ℂ T = 0
  power_bound : ∀ n : ℕ, 1 ≤ n → ‖T ^ IPSG2C.dimN c n‖ ≤
    (1 / 2 : ℝ) ^ ((n + 2) * IPSG2C.dimN c n)
  isometric : ∀ x : ℓ2, ‖U x‖ = ‖x‖
  order : U ^ c.m = 1
  exact_order : ∀ k : ℕ, 0 < k → k < c.m → U ^ k ≠ 1
  inverse_right : U * V = 1
  inverse_left : V * U = 1
  inverse_order : V ^ c.m = 1
  symmetry : ∀ x : ℓ2, U (T x) = c.ω • T (U x)
  inv_trivial : InvTrivial T
  generator_nonzero : T ≠ 0
  sector_nonzero : ∀ j < c.m, ∃ x : ℓ2, x ≠ 0 ∧ x ∈ sector U (c.ω ^ j)
  sector_infinite : ∀ j < c.m, ¬ FiniteDimensional ℂ (sector U (c.ω ^ j))
  sector_orthogonal : ∀ i j : ℕ, i < c.m → j < c.m → i ≠ j →
    ∀ x y : ℓ2, x ∈ sector U (c.ω ^ i) → y ∈ sector U (c.ω ^ j) → ⟪x, y⟫_ℂ = 0
  sector_decomposition : ∀ x : ℓ2, ∃ v : ℕ → ℓ2,
    (∀ j < c.m, v j ∈ sector U (c.ω ^ j)) ∧ (∑ j ∈ Finset.range c.m, v j) = x
  algebra_closed : IsClosed (generated T : Set Op)
  algebra_complete : CompleteSpace (generated T)
  algebra_nonzero : ∃ a : Op, a ∈ generated T ∧ a ≠ 0
  algebra_commutative : ∀ a b : Op, a ∈ generated T → b ∈ generated T → a * b = b * a
  algebra_transitive : ∀ M : Submodule ℂ ℓ2, IsClosed (M : Set ℓ2) →
    (∀ a : Op, a ∈ generated T → ∀ x ∈ M, a x ∈ M) → M = ⊥ ∨ M = ⊤
  quasiaffinity : ∀ a : Op, a ∈ generated T → a ≠ 0 → Function.Injective a ∧ DenseRange a
  no_zero_divisors : ∀ a b : Op, a ∈ generated T → a * b = 0 → a = 0 ∨ b = 0
  radical_eq : IPSR1B2.radicalImage T = generated T
  no_one : (1 : Op) ∉ generated T
  no_idempotent : ∀ a : Op, a ∈ generated T → a * a = a → a = 0
  fixed_closed : IsClosed (fixed T U : Set Op)
  fixed_nonzero : ∃ a : Op, a ∈ fixed T U ∧ a ≠ 0
  generator_not_fixed : T ∉ fixed T U
  fixed_exact : fixed T U = generated (T ^ c.m)
  fixed_preserves : ∀ a : Op, a ∈ fixed T U → ∀ j : ℕ, ∀ x ∈ sector U (c.ω ^ j),
    a x ∈ sector U (c.ω ^ j)
  fixed_faithful : ∀ a b : Op, a ∈ fixed T U → b ∈ fixed T U → ∀ j < c.m,
    (∀ x ∈ sector U (c.ω ^ j), a x = b x) → a = b
  fixed_transitive : ∀ j : ℕ, ∀ M : Submodule ℂ ℓ2, M ≤ sector U (c.ω ^ j) →
    IsClosed (M : Set ℓ2) → (∀ a ∈ fixed T U, ∀ x ∈ M, a x ∈ M) →
    M = ⊥ ∨ M = sector U (c.ω ^ j)
  grade_closed : ∀ j : ℕ, IsClosed (homogeneous T U (c.ω ^ j) : Set Op)
  grade_nonzero : ∀ j : ℕ, ∃ a ∈ homogeneous T U (c.ω ^ j), a ≠ 0
  grade_mul : ∀ a b : Op, ∀ i j : ℕ, a ∈ homogeneous T U (c.ω ^ i) →
    b ∈ homogeneous T U (c.ω ^ j) → a * b ∈ homogeneous T U (c.ω ^ ((i+j) % c.m))
  grade_exact : ∀ j < c.m, homogeneous T U (c.ω ^ j) = (gradeSpan c T j).topologicalClosure
  fourier_continuous : ∀ j : ℕ, Continuous (projection c U V j)
  grade_decomposition : ∀ a : Op, a ∈ generated T →
    (∀ j < c.m, projection c U V j a ∈ homogeneous T U (c.ω ^ j)) ∧
    (∑ j ∈ Finset.range c.m, projection c U V j a) = a ∧
    (∀ v : ℕ → Op, (∀ j < c.m, v j ∈ homogeneous T U (c.ω ^ j)) →
      (∑ j ∈ Finset.range c.m, v j) = a → ∀ j < c.m, v j = projection c U V j a)

/-- No new operator construction is used; all witnesses come from G3a.2. -/
theorem exists_combined (c : GradeSpec)
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1) :
    ∃ T U V : Op, Combined c T U V := by
  obtain ⟨T, U, hn, hr, hpow, hnorm, horder, hexact, hs, hw, hinf, hort, hdec, _, ht⟩ :=
    IPSG3A2.exists_orthogonal_infinite_sectors c hp
  have hne := IPSG3B2A.operator_ne_zero c U T hp ht hw
  obtain ⟨V, hUV, hVU, hV⟩ := finite_inverse c U horder
  refine ⟨T, U, V, ?_⟩
  exact {
    norm_bound := hn
    radius_zero := hr
    power_bound := hpow
    isometric := hnorm
    order := horder
    exact_order := hexact
    inverse_right := hUV
    inverse_left := hVU
    inverse_order := hV
    symmetry := hs
    inv_trivial := ht
    generator_nonzero := hne
    sector_nonzero := hw
    sector_infinite := hinf
    sector_orthogonal := hort
    sector_decomposition := hdec
    algebra_closed := generated_closed T
    algebra_complete := generated_complete T
    algebra_nonzero := generated_nonzero T hne
    algebra_commutative := generated_commutative T
    algebra_transitive := generated_transitive T ht
    quasiaffinity := fun a ha h => generated_quasiaffinity T a ht ha h
    no_zero_divisors := fun a b ha h => generated_no_zero_divisors T a b ht ha h
    radical_eq := IPSR1B2.radicalImage_eq_generated T hr
    no_one := IPSR1B2.one_not_mem_generated T hr
    no_idempotent := fun a ha h => IPSR1B2.generated_no_idempotent T a hr ht ha h
    fixed_closed := IPSR2A.fixed_closed T U
    fixed_nonzero := IPSR2A.fixed_nonzero c T U hs ht hne
    generator_not_fixed := IPSR2A.generator_not_fixed c T U hp hs hnorm ht hne
    fixed_exact := fixed_eq_generated_power c T U V hUV hs hp
    fixed_preserves := fun a ha j x hx => fixed_sector_preserving T U a ha _ x hx
    fixed_faithful := fun a b ha hb j hj he => fixed_sector_faithful T U a b ht ha hb _ (hw j hj) he
    fixed_transitive := fun j M hle hc hi => fixed_sector_transitive c hp T U hs ht j M hle hc hi
    grade_closed := fun j => homogeneous_closed T U _
    grade_nonzero := homogeneous_nonzero c T U hs ht hne
    grade_mul := fun a b i j ha hb => homogeneous_mul_mod c T U a b i j ha hb
    grade_exact := homogeneous_eq_gradeSpanClosure c T U V hUV hs hp
    fourier_continuous := projection_continuous c U V
    grade_decomposition := fun a ha => homogeneous_decomposition c T U V a hUV hVU horder hV hs hp ha
  }

end IPSR2C1
#print axioms IPSR2C1.finite_inverse
#print axioms IPSR2C1.Combined
#print axioms IPSR2C1.exists_combined
#check IPSR2C1.exists_combined
