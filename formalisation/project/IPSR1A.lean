/-
IPS R1a: closed singly generated nonunital operator algebra and commutant.
Original Anthropic construction: Apache-2.0; LICENSE and NOTICE retained.
R1b is reserved for spectral and intrinsic radical obligations.
-/
import IPSG3C2B
import Mathlib.Topology.Algebra.NonUnitalAlgebra

open IspMinimal IPSG3B1
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000

namespace IPSR1A

abbrev Op := ℓ2 →L[ℂ] ℓ2

/-- The smallest norm-closed nonunital complex subalgebra containing T. -/
def generated (T : Op) : NonUnitalSubalgebra ℂ Op :=
  NonUnitalAlgebra.elemental ℂ T

theorem generated_mem (T : Op) : T ∈ generated T :=
  NonUnitalAlgebra.elemental.self_mem ℂ T

theorem generated_closed (T : Op) : IsClosed (generated T : Set Op) :=
  NonUnitalAlgebra.elemental.isClosed ℂ T

theorem generated_complete (T : Op) : CompleteSpace (generated T) := by
  change CompleteSpace (NonUnitalAlgebra.elemental ℂ T)
  infer_instance

theorem generated_minimal (T : Op) (S : NonUnitalSubalgebra ℂ Op)
    (hc : IsClosed (S : Set Op)) (hm : T ∈ S) : generated T ≤ S :=
  NonUnitalAlgebra.elemental.le_of_mem hc hm

theorem generated_nonzero (T : Op) (ht : T ≠ 0) :
    ∃ a : Op, a ∈ generated T ∧ a ≠ 0 :=
  ⟨T, generated_mem T, ht⟩

/-- All strictly positive powers belong to the generated algebra. -/
theorem generated_pow_mem (T : Op) (n : ℕ) : T ^ (n + 1) ∈ generated T := by
  induction n with
  | zero => simpa using generated_mem T
  | succ n ih =>
    rw [pow_succ]
    exact (generated T).mul_mem ih (generated_mem T)

/-- Every element of the closed generated algebra commutes with the full
    commutant of T. This is stronger than merely commuting with T. -/
theorem generated_commutes_with (T a b : Op) (ha : a * T = T * a)
    (hb : b ∈ generated T) : a * b = b * a := by
  have ha' : a ∈ NonUnitalSubalgebra.centralizer ℂ ({T} : Set Op) := by
    change ∀ g ∈ ({T} : Set Op), g * a = a * g
    intro g hg
    have he : g = T := Set.mem_singleton_iff.mp hg
    subst g
    exact ha.symm
  have hb' := NonUnitalAlgebra.elemental.le_centralizer_centralizer ℂ T hb
  change ∀ g ∈ (NonUnitalSubalgebra.centralizer ℂ ({T} : Set Op) : Set Op),
    g * b = b * g at hb'
  exact hb' a ha'

theorem generated_commutes_generator (T a : Op) (ha : a ∈ generated T) :
    a * T = T * a :=
  (generated_commutes_with T T a rfl ha).symm

theorem generated_commutative (T a b : Op) (ha : a ∈ generated T)
    (hb : b ∈ generated T) : a * b = b * a :=
  generated_commutes_with T a b (generated_commutes_generator T a ha) hb

/-- The algebra is transitive because it contains the transitive generator.
    Only the exclusion of proper nonzero common invariant subspaces is used. -/
theorem generated_transitive (T : Op) (ht : InvTrivial T) (M : Submodule ℂ ℓ2)
    (hc : IsClosed (M : Set ℓ2))
    (hi : ∀ a : Op, a ∈ generated T → ∀ x ∈ M, a x ∈ M) :
    M = ⊥ ∨ M = ⊤ :=
  ht M hc (hi T (generated_mem T))

theorem commute_apply (A B : Op) (h : A * B = B * A) (x : ℓ2) :
    A (B x) = B (A x) := by
  exact congrArg (fun F : Op => F x) h

/-- Any nonzero member of the commutant of a transitive operator is injective. -/
theorem commutant_injective (T A : Op) (ht : InvTrivial T) (ha : A ≠ 0)
    (hcomm : A * T = T * A) : Function.Injective A := by
  let K := A.toLinearMap.ker
  have hc : IsClosed (K : Set ℓ2) := by
    change IsClosed {x : ℓ2 | A x = 0}
    exact isClosed_eq A.continuous continuous_const
  have hi : ∀ x ∈ K, T x ∈ K := by
    intro x hx
    change A x = 0 at hx
    change A (T x) = 0
    rw [commute_apply A T hcomm x, hx, map_zero]
  have htop : K ≠ ⊤ := by
    intro h
    apply ha
    apply ContinuousLinearMap.ext
    intro x
    have hx : x ∈ K := by rw [h]; exact Submodule.mem_top
    exact hx
  have hb : K = ⊥ := (ht K hc hi).resolve_right htop
  intro x y he
  have hxy : x - y ∈ K := by
    change A (x - y) = 0
    rw [map_sub, he, sub_self]
  rw [hb] at hxy
  have hz : x - y = 0 := by simpa using hxy
  exact sub_eq_zero.mp hz

/-- Any nonzero member of the commutant has dense range. -/
theorem commutant_dense_range (T A : Op) (ht : InvTrivial T) (ha : A ≠ 0)
    (hcomm : A * T = T * A) : DenseRange A := by
  let R := A.toLinearMap.range
  have hi : ∀ x ∈ R, T x ∈ R := by
    intro x hx
    obtain ⟨y, hy⟩ := hx
    change A y = x at hy
    exact ⟨T y, (commute_apply A T hcomm y).trans (congrArg (fun v : ℓ2 => T v) hy)⟩
  have hb : R.topologicalClosure ≠ ⊥ := by
    intro h
    apply ha
    apply ContinuousLinearMap.ext
    intro x
    have hx : A x ∈ R := ⟨x, rfl⟩
    have hx' := R.le_topologicalClosure hx
    rw [h] at hx'
    simpa using hx'
  have htop := (ht R.topologicalClosure R.isClosed_topologicalClosure
    (IPSG3B2A.closure_invariant T R hi)).resolve_left hb
  change Dense (Set.range A)
  exact (Submodule.dense_iff_topologicalClosure_eq_top (s := R)).mpr htop

theorem generated_quasiaffinity (T A : Op) (ht : InvTrivial T)
    (hm : A ∈ generated T) (ha : A ≠ 0) : Function.Injective A ∧ DenseRange A := by
  have h := generated_commutes_generator T A hm
  exact ⟨commutant_injective T A ht ha h, commutant_dense_range T A ht ha h⟩

/-- A nonzero commuting operator is not a left zero divisor even in B(H). -/
theorem commutant_no_left_zero_divisor (T A B : Op) (ht : InvTrivial T)
    (ha : A ≠ 0) (hcomm : A * T = T * A) (hz : A * B = 0) : B = 0 := by
  have hi := commutant_injective T A ht ha hcomm
  apply ContinuousLinearMap.ext
  intro x
  apply hi
  have hx := congrArg (fun F : Op => F x) hz
  change A (B x) = 0 at hx
  change A (B x) = A 0
  rw [map_zero]
  exact hx

/-- No nonzero zero divisors inside the generated algebra. -/
theorem generated_no_zero_divisors (T A B : Op) (ht : InvTrivial T)
    (ha : A ∈ generated T) (hz : A * B = 0) : A = 0 ∨ B = 0 := by
  by_cases h : A = 0
  · exact Or.inl h
  · exact Or.inr (commutant_no_left_zero_divisor T A B ht h
      (generated_commutes_generator T A ha) hz)

/-- A commuting idempotent is zero or the ambient identity. Excluding the
    identity from the generated algebra is a separate R1b obligation. -/
theorem commutant_idempotent (T A : Op) (ht : InvTrivial T)
    (hcomm : A * T = T * A) (hid : A * A = A) : A = 0 ∨ A = 1 := by
  by_cases h : A = 0
  · exact Or.inl h
  · right
    have hi := commutant_injective T A ht h hcomm
    apply ContinuousLinearMap.ext
    intro x
    change A x = x
    apply hi
    exact congrArg (fun F : Op => F x) hid

/-- The nonzero generator and its algebra have all R1a baseline properties.
    Spectral radius and intrinsic radicality are deliberately not asserted. -/
theorem generated_baseline (T : Op) (ht : InvTrivial T) (hne : T ≠ 0) :
    T ∈ generated T ∧ IsClosed (generated T : Set Op) ∧
      CompleteSpace (generated T) ∧
      (∃ a : Op, a ∈ generated T ∧ a ≠ 0) ∧
      (∀ a b : Op, a ∈ generated T → b ∈ generated T → a * b = b * a) ∧
      (∀ M : Submodule ℂ ℓ2, IsClosed (M : Set ℓ2) →
        (∀ a : Op, a ∈ generated T → ∀ x ∈ M, a x ∈ M) → M = ⊥ ∨ M = ⊤) ∧
      (∀ a : Op, a ∈ generated T → a ≠ 0 → Function.Injective a ∧ DenseRange a) := by
  refine ⟨generated_mem T, generated_closed T, generated_complete T,
    generated_nonzero T hne, ?_, ?_, ?_⟩
  · exact generated_commutative T
  · exact generated_transitive T ht
  · intro a ha hne'
    exact generated_quasiaffinity T a ht ha hne'

end IPSR1A

#check IPSR1A.generated_baseline
#print axioms IPSR1A.Op
#print axioms IPSR1A.generated
#print axioms IPSR1A.generated_mem
#print axioms IPSR1A.generated_closed
#print axioms IPSR1A.generated_complete
#print axioms IPSR1A.generated_minimal
#print axioms IPSR1A.generated_nonzero
#print axioms IPSR1A.generated_pow_mem
#print axioms IPSR1A.generated_commutes_with
#print axioms IPSR1A.generated_commutes_generator
#print axioms IPSR1A.generated_commutative
#print axioms IPSR1A.generated_transitive
#print axioms IPSR1A.commute_apply
#print axioms IPSR1A.commutant_injective
#print axioms IPSR1A.commutant_dense_range
#print axioms IPSR1A.generated_quasiaffinity
#print axioms IPSR1A.commutant_no_left_zero_divisor
#print axioms IPSR1A.generated_no_zero_divisors
#print axioms IPSR1A.commutant_idempotent
#print axioms IPSR1A.generated_baseline
