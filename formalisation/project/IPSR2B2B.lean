/- IPS R2b.2b: exact closed positive-power spans and fixed algebra.
   Original Anthropic construction: Apache-2.0; LICENSE and NOTICE retained. -/
import IPSR2B2A

open IspMinimal IPSG2A IPSG3A1 IPSR1A IPSR2A IPSR2B1 IPSR2B2A
open Set Filter Topology
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
namespace IPSR2B2B

def powerSpan (T : Op) : Submodule ℂ Op :=
  Submodule.span ℂ (Set.range (fun n : ℕ => T ^ (n+1)))

def leftMul (a : Op) : Module.End ℂ Op where
  toFun b := a * b
  map_add' b d := mul_add a b d
  map_smul' d b := by
    apply ContinuousLinearMap.ext
    intro x
    change a (d • b x) = d • a (b x)
    rw [map_smul]

def rightMul (b : Op) : Module.End ℂ Op where
  toFun a := a * b
  map_add' a d := add_mul a d b
  map_smul' d a := by
    apply ContinuousLinearMap.ext
    intro x
    rfl

theorem powerSpan_mul (T a b : Op) (ha : a ∈ powerSpan T) (hb : b ∈ powerSpan T) :
    a * b ∈ powerSpan T := by
  have hp : ∀ n k : ℕ, T ^ (n+1) * T ^ (k+1) ∈ powerSpan T := by
    intro n k
    rw [← pow_add]
    apply Submodule.subset_span
    refine ⟨n+k+1, ?_⟩
    have he : (n + k + 1) + 1 = (n + 1) + (k + 1) := by omega
    change T ^ ((n + k + 1) + 1) = T ^ ((n + 1) + (k + 1))
    rw [he]
  have hleft : ∀ n : ℕ, ∀ x ∈ powerSpan T, T ^ (n+1) * x ∈ powerSpan T := by
    intro n
    have hle : powerSpan T ≤ (powerSpan T).comap (leftMul (T ^ (n+1))) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact hp n k
    exact fun x hx => hle hx
  have hle : powerSpan T ≤ (powerSpan T).comap (rightMul b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact hleft n b hb
  exact hle ha

def powerAlgebra (T : Op) : NonUnitalSubalgebra ℂ Op where
  carrier := powerSpan T
  zero_mem' := (powerSpan T).zero_mem
  add_mem' := (powerSpan T).add_mem
  smul_mem' := by
    intro c x hx
    exact (powerSpan T).smul_mem c hx
  mul_mem' := by
    intro a b ha hb
    exact powerSpan_mul T a b ha hb

theorem generated_eq_powerClosure (T : Op) :
    (generated T : Set Op) = ((powerSpan T).topologicalClosure : Set Op) := by
  have hspan : powerSpan T ≤ (generated T).toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact generated_pow_mem T n
  have hcl : ((powerSpan T).topologicalClosure : Set Op) ⊆ (generated T : Set Op) := by
    change closure (powerSpan T : Set Op) ⊆ (generated T : Set Op)
    exact closure_minimal hspan (generated_closed T)
  have hmem : T ∈ powerSpan T := by
    apply Submodule.subset_span
    exact ⟨0, by simp⟩
  have hmem' : T ∈ powerAlgebra T := by
    change T ∈ powerSpan T
    exact hmem
  have hgen : T ∈ (powerAlgebra T).topologicalClosure :=
    NonUnitalSubalgebra.le_topologicalClosure (powerAlgebra T) hmem' 
  have hle := generated_minimal T (powerAlgebra T).topologicalClosure
    (NonUnitalSubalgebra.isClosed_topologicalClosure _) hgen
  apply le_antisymm _ hcl
  intro a ha
  have hh := hle ha
  have he : ((powerAlgebra T).topologicalClosure : Set Op) =
      closure (powerSpan T : Set Op) := by rfl
  have hh' : a ∈ ((powerAlgebra T).topologicalClosure : Set Op) := hh
  rw [he] at hh'
  exact hh' 

/-- The algebraic span contains only strictly positive powers in one residue class. -/
def gradeSpan (c : GradeSpec) (T : Op) (j : ℕ) : Submodule ℂ Op :=
  Submodule.span ℂ {a : Op | ∃ n : ℕ, (n+1) % c.m = j ∧ a = T ^ (n+1)}

theorem projection_continuous (c : GradeSpec) (U V : Op) (j : ℕ) :
    Continuous (projection c U V j) := by
  have hk : ∀ k : ℕ, Continuous (fun a : Op => ((c.ω⁻¹) ^ j) ^ k • (alpha U V ^ k) a) := by
    intro k
    simp only [alpha_pow]
    have h1 : Continuous (fun a : Op => U ^ k * a) := continuous_const.mul continuous_id
    have h2 : Continuous (fun a : Op => U ^ k * a * V ^ k) := h1.mul continuous_const
    exact h2.const_smul (((c.ω⁻¹) ^ j) ^ k : ℂ)
  have hsum : Continuous (fun a : Op => raw (alpha U V) ((c.ω⁻¹) ^ j) c.m a) := by
    unfold raw
    first
    | exact continuous_finset_sum _ (fun k _ => hk k)
    | exact continuous_finsetSum _ (fun k _ => hk k)
    | fun_prop
  change Continuous (fun a : Op => ((c.m : ℂ)⁻¹) • raw (alpha U V) ((c.ω⁻¹) ^ j) c.m a)
  exact hsum.const_smul ((c.m : ℂ)⁻¹)

theorem projection_power (c : GradeSpec) (T U V : Op) (hUV : U * V = 1)
    (hs : ∀ x : ℓ2, U (T x) = c.ω • T (U x))
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (n j : ℕ) (hj : j < c.m) :
    projection c U V j (T ^ (n+1)) = if (n+1) % c.m = j then T ^ (n+1) else 0 := by
  have hm : 0 < c.m := by have := c.hm; omega
  have hh := positive_power_homogeneous T U c.ω hs n
  rw [← phase_mod c (n+1)] at hh
  exact projection_on_eigen c U V _ _ j (Nat.mod_lt _ hm) hj hp
    (homogeneous_eigen T U V _ _ hUV hh)

theorem gradeSpanClosure_le_homogeneous (c : GradeSpec) (T U : Op)
    (hs : ∀ x : ℓ2, U (T x) = c.ω • T (U x)) (j : ℕ) :
    (gradeSpan c T j).topologicalClosure ≤ homogeneous T U (c.ω ^ j) := by
  have hle : gradeSpan c T j ≤ homogeneous T U (c.ω ^ j) := by
    apply Submodule.span_le.mpr
    rintro a ⟨n, hn, rfl⟩
    rw [← hn, phase_mod]
    exact positive_power_homogeneous T U c.ω hs n
  intro a ha
  change a ∈ closure (gradeSpan c T j : Set Op) at ha
  exact closure_minimal hle (homogeneous_closed T U (c.ω ^ j)) ha

theorem projection_mem_gradeSpanClosure (c : GradeSpec) (T U V : Op) (hUV : U * V = 1)
    (hs : ∀ x : ℓ2, U (T x) = c.ω • T (U x))
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (j : ℕ) (hj : j < c.m) (a : Op) (ha : a ∈ generated T) :
    projection c U V j a ∈ (gradeSpan c T j).topologicalClosure := by
  let S := (gradeSpan c T j).topologicalClosure
  have hle : powerSpan T ≤ S.comap (projectionLinear c U V j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    change projection c U V j (T ^ (n+1)) ∈ S
    rw [projection_power c T U V hUV hs hp n j hj]
    split
    · rename_i hn
      apply (gradeSpan c T j).le_topologicalClosure
      apply Submodule.subset_span
      exact ⟨n, hn, rfl⟩
    · exact S.zero_mem
  have hc : IsClosed (S.comap (projectionLinear c U V j) : Set Op) := by
    change IsClosed ((projection c U V j) ⁻¹' (S : Set Op))
    exact (gradeSpan c T j).isClosed_topologicalClosure.preimage (projection_continuous c U V j)
  have hmem : a ∈ ((powerSpan T).topologicalClosure : Set Op) := by
    rw [← generated_eq_powerClosure T]
    exact ha
  change a ∈ closure (powerSpan T : Set Op) at hmem
  exact (closure_minimal hle hc hmem : a ∈ S.comap (projectionLinear c U V j))

theorem homogeneous_eq_gradeSpanClosure (c : GradeSpec) (T U V : Op) (hUV : U * V = 1)
    (hs : ∀ x : ℓ2, U (T x) = c.ω • T (U x))
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1) (j : ℕ) (hj : j < c.m) :
    homogeneous T U (c.ω ^ j) = (gradeSpan c T j).topologicalClosure := by
  apply le_antisymm _ (gradeSpanClosure_le_homogeneous c T U hs j)
  intro a ha
  have he := projection_on_eigen c U V a j j hj hj hp
    (homogeneous_eigen T U V a _ hUV ha)
  have h := projection_mem_gradeSpanClosure c T U V hUV hs hp j hj a
    ((homogeneous_mem T U a _).mp ha).1
  rw [he, if_pos rfl] at h
  exact h

theorem gradeZeroClosure_le_powerAlgebra (c : GradeSpec) (T : Op) :
    ((gradeSpan c T 0).topologicalClosure : Set Op) ⊆ (generated (T ^ c.m) : Set Op) := by
  have hle : gradeSpan c T 0 ≤ (generated (T ^ c.m)).toSubmodule := by
    apply Submodule.span_le.mpr
    rintro a ⟨n, hn, rfl⟩
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hn
    have hkpos : 0 < k := by
      by_contra h
      have hz : k = 0 := by omega
      rw [hz, mul_zero] at hk
      omega
    have he : k-1+1 = k := by omega
    have hm := generated_pow_mem (T ^ c.m) (k-1)
    rw [he] at hm
    rw [hk, pow_mul]
    exact hm
  change closure (gradeSpan c T 0 : Set Op) ⊆ (generated (T ^ c.m) : Set Op)
  exact closure_minimal hle (generated_closed (T ^ c.m))

theorem fixed_eq_generated_power (c : GradeSpec) (T U V : Op) (hUV : U * V = 1)
    (hs : ∀ x : ℓ2, U (T x) = c.ω • T (U x))
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1) :
    fixed T U = generated (T ^ c.m) := by
  apply le_antisymm _ (power_algebra_le_fixed c T U hs)
  intro a ha
  have hz : 0 < c.m := by have := c.hm; omega
  have he := homogeneous_eq_gradeSpanClosure c T U V hUV hs hp 0 hz
  rw [pow_zero] at he
  have hh : a ∈ homogeneous T U 1 := by
    change a ∈ (homogeneous T U 1 : Set Op)
    rw [grade_zero_eq_fixed]
    exact ha
  rw [he] at hh
  exact gradeZeroClosure_le_powerAlgebra c T hh

end IPSR2B2B

#print axioms IPSR2B2B.powerSpan
#print axioms IPSR2B2B.leftMul
#print axioms IPSR2B2B.rightMul
#print axioms IPSR2B2B.powerSpan_mul
#print axioms IPSR2B2B.powerAlgebra
#print axioms IPSR2B2B.generated_eq_powerClosure
#print axioms IPSR2B2B.gradeSpan
#print axioms IPSR2B2B.projection_continuous
#print axioms IPSR2B2B.projection_power
#print axioms IPSR2B2B.gradeSpanClosure_le_homogeneous
#print axioms IPSR2B2B.projection_mem_gradeSpanClosure
#print axioms IPSR2B2B.homogeneous_eq_gradeSpanClosure
#print axioms IPSR2B2B.gradeZeroClosure_le_powerAlgebra
#print axioms IPSR2B2B.fixed_eq_generated_power
#check IPSR2B2B.fixed_eq_generated_power
#check IPSR2B2B.homogeneous_eq_gradeSpanClosure
