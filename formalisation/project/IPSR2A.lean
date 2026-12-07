/- IPS R2a: fixed subalgebra and faithful transitive sector actions.
   Original Anthropic construction: Apache-2.0; LICENSE and NOTICE retained. -/
import IPSR1B2

open IspMinimal IPSG2A IPSG3A1 IPSG3B1 IPSR1A
open Filter Topology
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
namespace IPSR2A

/-- The fixed subalgebra, expressed without choosing an inverse for U. -/
def fixed (T U : Op) : NonUnitalSubalgebra ℂ Op :=
  generated T ⊓ NonUnitalSubalgebra.centralizer ℂ ({U} : Set Op)

theorem fixed_mem_iff (T U a : Op) :
    a ∈ fixed T U ↔ a ∈ generated T ∧ U * a = a * U := by
  change (a ∈ generated T ∧ (∀ g ∈ ({U} : Set Op), g * a = a * g)) ↔ _
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, h U (by simp)⟩
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    intro g hg
    have he : g = U := Set.mem_singleton_iff.mp hg
    subst g
    exact h

theorem fixed_closed (T U : Op) : IsClosed (fixed T U : Set Op) := by
  have he : (fixed T U : Set Op) =
      (generated T : Set Op) ∩ {a : Op | U * a = a * U} := by
    ext a
    exact fixed_mem_iff T U a
  rw [he]
  exact (generated_closed T).inter (isClosed_eq
    (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))

theorem fixed_power_mem (c : GradeSpec) (T U : Op)
    (hs : ∀ x : ℓ2, U (T x) = c.ω • T (U x)) : T ^ c.m ∈ fixed T U := by
  apply (fixed_mem_iff T U _).2
  constructor
  · have h := generated_pow_mem T (c.m - 1)
    have hm : c.m - 1 + 1 = c.m := by have := c.hm; omega
    rw [hm] at h
    exact h
  · apply ContinuousLinearMap.ext
    intro x
    change U ((T ^ c.m) x) = (T ^ c.m) (U x)
    rw [IPSG1B2.grade_pow_apply U T c.ω hs, c.phase, one_smul]

theorem power_algebra_le_fixed (c : GradeSpec) (T U : Op)
    (hs : ∀ x : ℓ2, U (T x) = c.ω • T (U x)) :
    generated (T ^ c.m) ≤ fixed T U :=
  generated_minimal _ _ (fixed_closed T U) (fixed_power_mem c T U hs)

theorem fixed_nonzero (c : GradeSpec) (T U : Op)
    (hs : ∀ x : ℓ2, U (T x) = c.ω • T (U x)) (ht : InvTrivial T) (hne : T ≠ 0) :
    ∃ a ∈ fixed T U, a ≠ 0 := by
  refine ⟨T ^ c.m, fixed_power_mem c T U hs, ?_⟩
  have hi := IPSG3B2A.power_injective T (IPSG3B2A.operator_injective T ht hne) c.m
  obtain ⟨x, hx⟩ := IPSG3C2B.ambient_nonzero
  intro hz
  apply hx
  apply hi
  rw [hz] <;> rfl

theorem generator_not_fixed (c : GradeSpec) (T U : Op)
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (hs : ∀ x : ℓ2, U (T x) = c.ω • T (U x))
    (hn : ∀ x : ℓ2, ‖U x‖ = ‖x‖) (ht : InvTrivial T) (hne : T ≠ 0) :
    T ∉ fixed T U := by
  intro h
  have hc := (fixed_mem_iff T U T).1 h
  obtain ⟨x, hx⟩ := IPSG3C2B.ambient_nonzero
  have hUx : U x ≠ 0 := by
    intro hz
    have he := hn x
    rw [hz, norm_zero] at he
    exact hx (norm_eq_zero.mp he.symm)
  have hi := IPSG3B2A.operator_injective T ht hne
  have hy : T (U x) ≠ 0 := by
    intro hz
    exact hUx (hi (by rw [hz, map_zero]))
  have he := commute_apply U T hc.2 x
  have hh : (c.ω - 1) • T (U x) = 0 := by
    rw [sub_smul, one_smul, ← hs x, he, sub_self]
  have hw : c.ω ≠ 1 := by simpa using hp 1 (by decide) c.hm
  exact hw (sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right hy))

theorem fixed_sector_preserving (T U a : Op) (ha : a ∈ fixed T U)
    (z : ℂ) (x : ℓ2) (hx : x ∈ sector U z) : a x ∈ sector U z := by
  change U x = z • x at hx
  change U (a x) = z • a x
  rw [commute_apply U a ((fixed_mem_iff T U a).1 ha).2 x, hx, map_smul]

/-- Faithfulness stated as equality of the restricted actions, not as
    closedness or isometry of the representation image. -/
theorem fixed_sector_faithful (T U a b : Op) (ht : InvTrivial T)
    (ha : a ∈ fixed T U) (hb : b ∈ fixed T U) (z : ℂ)
    (hw : ∃ x : ℓ2, x ≠ 0 ∧ x ∈ sector U z)
    (he : ∀ x ∈ sector U z, a x = b x) : a = b := by
  by_contra hab
  have hm : a - b ∈ generated T := (generated T).sub_mem
    ((fixed_mem_iff T U a).1 ha).1 ((fixed_mem_iff T U b).1 hb).1
  have hi := (generated_quasiaffinity T (a - b) ht hm (sub_ne_zero.mpr hab)).1
  obtain ⟨x, hx, hxS⟩ := hw
  have hz : (a - b) x = 0 := by
    change a x - b x = 0
    exact sub_eq_zero.mpr (he x hxS)
  exact hx (hi (by rw [hz, map_zero]))

theorem fixed_sector_transitive (c : GradeSpec)
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (T U : Op) (hs : ∀ x : ℓ2, U (T x) = c.ω • T (U x))
    (ht : InvTrivial T) (j : ℕ) (M : Submodule ℂ ℓ2)
    (hle : M ≤ sector U (c.ω ^ j)) (hc : IsClosed (M : Set ℓ2))
    (hi : ∀ a ∈ fixed T U, ∀ x ∈ M, a x ∈ M) :
    M = ⊥ ∨ M = sector U (c.ω ^ j) :=
  sector_transitive c hp U T hs ht j M hle hc (hi _ (fixed_power_mem c T U hs))

theorem fixed_le_radicalImage (T U : Op) (hr : spectralRadius ℂ T = 0) :
    fixed T U ≤ IPSR1B2.radicalImage T := by
  rw [IPSR1B2.radicalImage_eq_generated T hr]
  intro a ha
  exact ((fixed_mem_iff T U a).1 ha).1

end IPSR2A

#print axioms IPSR2A.fixed
#print axioms IPSR2A.fixed_mem_iff
#print axioms IPSR2A.fixed_closed
#print axioms IPSR2A.fixed_power_mem
#print axioms IPSR2A.power_algebra_le_fixed
#print axioms IPSR2A.fixed_nonzero
#print axioms IPSR2A.generator_not_fixed
#print axioms IPSR2A.fixed_sector_preserving
#print axioms IPSR2A.fixed_sector_faithful
#print axioms IPSR2A.fixed_sector_transitive
#print axioms IPSR2A.fixed_le_radicalImage
#check IPSR2A.fixed_sector_faithful
#check IPSR2A.fixed_sector_transitive
