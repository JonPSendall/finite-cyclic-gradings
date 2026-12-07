/-
IPS V8.2a: fixed algebra non-ideality and invariant
subspace multiplicity.
Derived from the authenticated V7 construction.
Original Anthropic construction: Apache-2.0.
Existing mathematical sources remain unchanged.
-/

import IPSR2C2

open IspMinimal IPSG2A IPSG3A1 IPSG3B1
open IPSR1A IPSR2A IPSR2B1 IPSR2C1
open scoped InnerProductSpace BigOperators

noncomputable section

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000

namespace IPSV8Algebra

/--
The fixed algebra fails multiplicative absorption by
the generator. The witnesses are explicit positive powers.
-/
theorem fixed_not_ideal_witness
    (c : GradeSpec) (T U V : Op)
    (h : Combined c T U V)
    (hp : ∀ k : ℕ, 0 < k → k < c.m →
      c.ω ^ k ≠ 1) :
    T ∈ generated T ∧
    T ^ c.m ∈ fixed T U ∧
    T * T ^ c.m ∈ generated T ∧
    T * T ^ c.m ∉ fixed T U := by

  have hphase :
      c.ω ^ (c.m + 1) = c.ω := by
    rw [pow_succ, c.phase, one_mul]

  have hgrade :=
    positive_power_homogeneous
      T U c.ω h.symmetry c.m

  rw [hphase] at hgrade

  have hproduct :
      T * T ^ c.m = T ^ (c.m + 1) :=
    (pow_succ' T c.m).symm

  have hω : c.ω ≠ 1 := by
    simpa using hp 1 (by decide) c.hm

  have hinj := IPSG3B2A.operator_injective
    T h.inv_trivial h.generator_nonzero

  have hpowinj :=
    IPSG3B2A.power_injective T hinj (c.m + 1)

  have hne : T ^ (c.m + 1) ≠ 0 := by
    obtain ⟨x, hx⟩ := IPSG3C2B.ambient_nonzero
    intro hz
    apply hx
    apply hpowinj
    rw [hz] <;> rfl

  refine ⟨generated_mem T,
    fixed_power_mem c T U h.symmetry,
    ?_, ?_⟩

  · rw [hproduct]
    exact generated_pow_mem T c.m

  · intro hf
    rw [hproduct] at hf

    have hzero :
        T ^ (c.m + 1) ∈ homogeneous T U 1 := by
      change T ^ (c.m + 1) ∈
        (homogeneous T U 1 : Set Op)
      rw [grade_zero_eq_fixed T U]
      exact hf

    exact hne (
      homogeneous_inter_zero
        T U V (T ^ (c.m + 1))
        h.inverse_right c.ω 1 hω
        hgrade hzero)

/--
For the same Combined witnesses there is a complex-
parametrised injective family of proper nonzero closed
invariant subspaces of the corresponding operator power.

This is a continuum lower bound, rather than a formal
upper-cardinality theorem.
-/
theorem continuum_invariant_family
    (c : GradeSpec) (T U V : Op)
    (h : Combined c T U V)
    (hp : ∀ k : ℕ, 0 < k → k < c.m →
      c.ω ^ k ≠ 1) :
    ∃ G : ℂ → Submodule ℂ ℓ2,
      Function.Injective G ∧
      ∀ a : ℂ,
        IsClosed (G a : Set ℓ2) ∧
        G a ≠ ⊥ ∧
        G a ≠ ⊤ ∧
        (∀ x ∈ G a, (T ^ c.m) x ∈ G a) := by

  have hinj := IPSG3B2A.operator_injective
    T h.inv_trivial h.generator_nonzero

  have h0 : 0 < c.m := by
    have := c.hm
    omega

  obtain ⟨r, hr0, hrlt, hr, hG, hprops⟩ :=
    IPSG3B2B.sector_graphs
      c hp U T h.symmetry hinj h.sector_nonzero
      0 1 h0 c.hm (by decide)

  refine ⟨IPSG3B2B.graph
    (sector U (c.ω ^ (0 : ℕ))) (T ^ r),
    hG, ?_⟩

  intro a

  obtain ⟨hc, hb, ht, hi, _⟩ := hprops a

  exact ⟨hc, hb, ht, hi⟩

end IPSV8Algebra

#print axioms IPSV8Algebra.fixed_not_ideal_witness
#print axioms IPSV8Algebra.continuum_invariant_family

#check IPSV8Algebra.fixed_not_ideal_witness
#check IPSV8Algebra.continuum_invariant_family
