/- IPS R2b.1: homogeneous components and conjugation invariance.
   Original Anthropic construction: Apache-2.0; LICENSE and NOTICE retained. -/
import IPSR2A

open IspMinimal IPSG2A IPSG3A1 IPSG3B1 IPSR1A IPSR2A
open Filter Topology
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
namespace IPSR2B1

/-- Operator eigenspaces of the grading action, intersected with the generated algebra. -/
def homogeneous (T U : Op) (z : ℂ) : Submodule ℂ Op where
  carrier := {a | a ∈ generated T ∧ ∀ x : ℓ2, U (a x) = z • a (U x)}
  zero_mem' := by
    refine ⟨(generated T).zero_mem, ?_⟩
    intro x
    change U 0 = z • (0 : ℓ2)
    rw [map_zero, smul_zero]
  add_mem' := by
    intro a b ha hb
    change a ∈ generated T ∧ (∀ x : ℓ2, U (a x) = z • a (U x)) at ha
    change b ∈ generated T ∧ (∀ x : ℓ2, U (b x) = z • b (U x)) at hb
    refine ⟨(generated T).add_mem ha.1 hb.1, ?_⟩
    intro x
    change U (a x + b x) = z • (a (U x) + b (U x))
    rw [map_add, ha.2, hb.2, smul_add]
  smul_mem' := by
    intro d a ha
    change a ∈ generated T ∧ (∀ x : ℓ2, U (a x) = z • a (U x)) at ha
    refine ⟨(generated T).smul_mem d ha.1, ?_⟩
    intro x
    change U (d • a x) = z • (d • a (U x))
    rw [map_smul, ha.2, smul_smul, smul_smul, mul_comm d z]

theorem homogeneous_mem (T U a : Op) (z : ℂ) :
    a ∈ homogeneous T U z ↔ a ∈ generated T ∧ U * a = z • (a * U) := by
  change (a ∈ generated T ∧ ∀ x : ℓ2, U (a x) = z • a (U x)) ↔ _
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    apply ContinuousLinearMap.ext
    intro x
    exact h x
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    intro x
    exact congrArg (fun f : Op => f x) h

theorem homogeneous_closed (T U : Op) (z : ℂ) :
    IsClosed (homogeneous T U z : Set Op) := by
  have he : (homogeneous T U z : Set Op) =
      (generated T : Set Op) ∩ {a : Op | U * a = z • (a * U)} := by
    ext a
    exact homogeneous_mem T U a z
  rw [he]
  have hl : Continuous (fun a : Op => U * a) := continuous_const.mul continuous_id
  have hm : Continuous (fun a : Op => a * U) := continuous_id.mul continuous_const
  have hr : Continuous (fun a : Op => z • (a * U)) := by
    first
    | exact hm.const_smul z
    | exact (continuous_const : Continuous (fun _ : Op => z)).smul hm
    | fun_prop
  exact (generated_closed T).inter (isClosed_eq hl hr)

theorem homogeneous_mul (T U a b : Op) (z w : ℂ)
    (ha : a ∈ homogeneous T U z) (hb : b ∈ homogeneous T U w) :
    a * b ∈ homogeneous T U (z * w) := by
  change a ∈ generated T ∧ (∀ x : ℓ2, U (a x) = z • a (U x)) at ha
  change b ∈ generated T ∧ (∀ x : ℓ2, U (b x) = w • b (U x)) at hb
  refine ⟨(generated T).mul_mem ha.1 hb.1, ?_⟩
  intro x
  change U (a (b x)) = (z * w) • a (b (U x))
  rw [ha.2, hb.2, map_smul, smul_smul]

theorem phase_mod (c : GradeSpec) (n : ℕ) : c.ω ^ (n % c.m) = c.ω ^ n := by
  calc
    c.ω ^ (n % c.m) = c.ω ^ (n % c.m) * c.ω ^ (c.m * (n / c.m)) := by
      rw [pow_mul, c.phase, one_pow, mul_one]
    _ = c.ω ^ (n % c.m + c.m * (n / c.m)) := (pow_add _ _ _).symm
    _ = c.ω ^ n := by rw [Nat.mod_add_div]

theorem homogeneous_mul_mod (c : GradeSpec) (T U a b : Op) (i j : ℕ)
    (ha : a ∈ homogeneous T U (c.ω ^ i)) (hb : b ∈ homogeneous T U (c.ω ^ j)) :
    a * b ∈ homogeneous T U (c.ω ^ ((i+j) % c.m)) := by
  rw [phase_mod, pow_add]
  exact homogeneous_mul T U a b _ _ ha hb

theorem positive_power_homogeneous (T U : Op) (ω : ℂ)
    (hs : ∀ x : ℓ2, U (T x) = ω • T (U x)) (n : ℕ) :
    T ^ (n+1) ∈ homogeneous T U (ω ^ (n+1)) := by
  exact ⟨generated_pow_mem T n, IPSG1B2.grade_pow_apply U T ω hs (n+1)⟩

theorem homogeneous_nonzero (c : GradeSpec) (T U : Op)
    (hs : ∀ x : ℓ2, U (T x) = c.ω • T (U x)) (ht : InvTrivial T) (hne : T ≠ 0)
    (j : ℕ) : ∃ a ∈ homogeneous T U (c.ω ^ j), a ≠ 0 := by
  let n := if j = 0 then c.m else j
  have hn : 0 < n := by
    dsimp [n]
    split <;> have := c.hm <;> omega
  have hphase : c.ω ^ n = c.ω ^ j := by
    by_cases h : j = 0
    · simp [n, h, c.phase]
    · simp [n, h]
  have he : n - 1 + 1 = n := by omega
  have hm := positive_power_homogeneous T U c.ω hs (n-1)
  rw [he, hphase] at hm
  refine ⟨T ^ n, hm, ?_⟩
  have hi := IPSG3B2A.power_injective T (IPSG3B2A.operator_injective T ht hne) n
  obtain ⟨x, hx⟩ := IPSG3C2B.ambient_nonzero
  intro hz
  apply hx
  apply hi
  rw [hz] <;> rfl

theorem grade_zero_eq_fixed (T U : Op) :
    (homogeneous T U 1 : Set Op) = (fixed T U : Set Op) := by
  ext a
  change a ∈ homogeneous T U 1 ↔ a ∈ fixed T U
  rw [homogeneous_mem, fixed_mem_iff, one_smul]

/-- Distinct eigenspaces cannot contain the same nonzero operator. -/
theorem homogeneous_inter_zero (T U V a : Op) (hUV : U * V = 1) (z w : ℂ) (hzw : z ≠ w)
    (ha : a ∈ homogeneous T U z) (hb : a ∈ homogeneous T U w) : a = 0 := by
  change a ∈ generated T ∧ (∀ x : ℓ2, U (a x) = z • a (U x)) at ha
  change a ∈ generated T ∧ (∀ x : ℓ2, U (a x) = w • a (U x)) at hb
  apply ContinuousLinearMap.ext
  intro x
  have h : U (V x) = x := congrArg (fun f : Op => f x) hUV
  have he := (ha.2 (V x)).symm.trans (hb.2 (V x))
  rw [h] at he
  have hz : (z-w) • a x = 0 := by rw [sub_smul, he, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hzw)

/-- Conjugation by an explicitly supplied inverse. -/
def conjugate (U V a : Op) : Op := U * a * V

theorem conjugate_mul (U V a b : Op) (hVU : V * U = 1) :
    conjugate U V (a*b) = conjugate U V a * conjugate U V b := by
  have h : ∀ x : ℓ2, V (U x) = x := fun x => congrArg (fun f : Op => f x) hVU
  apply ContinuousLinearMap.ext
  intro x
  change U (a (b (V x))) = U (a (V (U (b (V x)))))
  rw [h]

theorem conjugate_generator (T U V : Op) (ω : ℂ) (hUV : U * V = 1)
    (hs : ∀ x : ℓ2, U (T x) = ω • T (U x)) : conjugate U V T = ω • T := by
  apply ContinuousLinearMap.ext
  intro x
  have h : U (V x) = x := congrArg (fun f : Op => f x) hUV
  change U (T (V x)) = ω • T x
  rw [hs, h]

theorem conjugate_mem_generated (T U V : Op) (ω : ℂ) (hUV : U * V = 1) (hVU : V * U = 1)
    (hs : ∀ x : ℓ2, U (T x) = ω • T (U x)) (a : Op) (ha : a ∈ generated T) :
    conjugate U V a ∈ generated T := by
  let S : NonUnitalSubalgebra ℂ Op := {
    carrier := {b | conjugate U V b ∈ generated T}
    zero_mem' := by
      change conjugate U V 0 ∈ generated T
      have h : conjugate U V 0 = 0 := by simp [conjugate]
      rw [h]
      exact (generated T).zero_mem
    add_mem' := by
      intro a b ha hb
      change conjugate U V a ∈ generated T at ha
      change conjugate U V b ∈ generated T at hb
      change conjugate U V (a+b) ∈ generated T
      have h : conjugate U V (a+b) = conjugate U V a + conjugate U V b := by
        simp [conjugate, mul_add, add_mul]
      rw [h]
      exact (generated T).add_mem ha hb
    mul_mem' := by
      intro a b ha hb
      change conjugate U V (a*b) ∈ generated T
      rw [conjugate_mul U V a b hVU]
      exact (generated T).mul_mem ha hb
    smul_mem' := by
      intro d a ha
      change conjugate U V (d • a) ∈ generated T
      have h : conjugate U V (d • a) = d • conjugate U V a := by
        apply ContinuousLinearMap.ext
        intro x
        change U (d • a (V x)) = d • U (a (V x))
        rw [map_smul]
      rw [h]
      exact (generated T).smul_mem d ha }
  have hc : IsClosed (S : Set Op) := by
    change IsClosed ((conjugate U V) ⁻¹' (generated T : Set Op))
    exact (generated_closed T).preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hm : T ∈ S := by
    change conjugate U V T ∈ generated T
    rw [conjugate_generator T U V ω hUV hs]
    exact (generated T).smul_mem ω (generated_mem T)
  exact generated_minimal T S hc hm ha

end IPSR2B1

#print axioms IPSR2B1.homogeneous
#print axioms IPSR2B1.homogeneous_mem
#print axioms IPSR2B1.homogeneous_closed
#print axioms IPSR2B1.homogeneous_mul
#print axioms IPSR2B1.phase_mod
#print axioms IPSR2B1.homogeneous_mul_mod
#print axioms IPSR2B1.positive_power_homogeneous
#print axioms IPSR2B1.homogeneous_nonzero
#print axioms IPSR2B1.grade_zero_eq_fixed
#print axioms IPSR2B1.homogeneous_inter_zero
#print axioms IPSR2B1.conjugate
#print axioms IPSR2B1.conjugate_mul
#print axioms IPSR2B1.conjugate_generator
#print axioms IPSR2B1.conjugate_mem_generated
