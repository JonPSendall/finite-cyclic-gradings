/- IPS R2c.2: arbitrary cyclic order and sharp Fourier norm bounds.
   Original Anthropic construction: Apache-2.0; LICENSE and NOTICE retained. -/
import IPSR2C1
import Mathlib.RingTheory.RootsOfUnity.Complex

open IspMinimal IPSG2A IPSG3A1 IPSR1A IPSR2B1 IPSR2B2A IPSR2C1
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
namespace IPSR2C2

theorem exists_primitive_spec (m : ℕ) (hm : 1 < m) :
    ∃ c : GradeSpec, c.m = m ∧ (∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1) := by
  have hm0 : m ≠ 0 := by omega
  let z : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ))
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m hm0
  have hnorm : ‖z‖ = 1 := by
    have hpow : ‖z‖ ^ m = 1 := by rw [← norm_pow, hz.pow_eq_one, norm_one]
    have hnonneg : 0 ≤ ‖z‖ := norm_nonneg _
    first
    | exact hz.norm_eq_one hm0
    | exact hz.norm_eq_one
    | exact? 
    | apply (pow_right_injective₀ (by positivity : 0 < m) hnonneg zero_le_one)
      simpa using hpow
    | by_contra h
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have hlt' : ‖z‖ ^ m < (1 : ℝ) ^ m := by
          first | exact pow_lt_pow_left₀ hlt hnonneg hm0 | exact? 
        simp [hpow] at hlt'
      · have hgt' : (1 : ℝ) ^ m < ‖z‖ ^ m := by
          first | exact pow_lt_pow_left₀ hgt zero_le_one hm0 | exact?
        simp [hpow] at hgt'
    | dsimp [z]
      rw [Complex.norm_exp]
      simp [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  let c : GradeSpec := ⟨m, hm, z, hz.pow_eq_one, hnorm⟩
  refine ⟨c, rfl, ?_⟩
  intro k hk hkm he
  exact (Nat.not_le_of_lt hkm) (Nat.le_of_dvd hk (hz.dvd_of_pow_eq_one k he))

theorem inverse_isometric (U V : Op) (hUV : U * V = 1)
    (hu : ∀ x : ℓ2, ‖U x‖ = ‖x‖) (x : ℓ2) : ‖V x‖ = ‖x‖ := by
  have h : U (V x) = x := congrArg (fun a : Op => a x) hUV
  calc
    ‖V x‖ = ‖U (V x)‖ := (hu (V x)).symm
    _ = ‖x‖ := by rw [h]

theorem power_isometric (U : Op) (hu : ∀ x : ℓ2, ‖U x‖ = ‖x‖)
    (k : ℕ) (x : ℓ2) : ‖(U ^ k) x‖ = ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' U]
    change ‖U ((U ^ k) x)‖ = ‖x‖
    rw [hu, ih]

theorem alpha_pow_contract (U V a : Op) (hUV : U * V = 1)
    (hu : ∀ x : ℓ2, ‖U x‖ = ‖x‖) (k : ℕ) : ‖(alpha U V ^ k) a‖ ≤ ‖a‖ := by
  rw [alpha_pow]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖(U ^ k) (a ((V ^ k) x))‖ ≤ ‖a‖ * ‖x‖
  rw [power_isometric U hu]
  calc
    ‖a ((V ^ k) x)‖ ≤ ‖a‖ * ‖(V ^ k) x‖ := a.le_opNorm _
    _ = _ := by rw [power_isometric V (inverse_isometric U V hUV hu)]

theorem projection_contract (c : GradeSpec) (U V a : Op) (hUV : U * V = 1)
    (hu : ∀ x : ℓ2, ‖U x‖ = ‖x‖) (j : ℕ) : ‖projection c U V j a‖ ≤ ‖a‖ := by
  have hm : 0 < (c.m : ℝ) := by exact_mod_cast (show 0 < c.m by have := c.hm; omega)
  have hcoeff : ∀ k : ℕ, ‖((c.ω⁻¹) ^ j) ^ k‖ = 1 := by
    intro k
    rw [norm_pow, norm_pow, norm_inv, c.norm_phase, inv_one, one_pow, one_pow]
  have hraw : ‖raw (alpha U V) ((c.ω⁻¹) ^ j) c.m a‖ ≤ (c.m : ℝ) * ‖a‖ := by
    unfold raw
    calc
      ‖∑ k ∈ Finset.range c.m, ((c.ω⁻¹) ^ j) ^ k • (alpha U V ^ k) a‖ ≤
          ∑ k ∈ Finset.range c.m, ‖((c.ω⁻¹) ^ j) ^ k • (alpha U V ^ k) a‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range c.m, ‖a‖ := by
        apply Finset.sum_le_sum
        intro k _
        have he : ‖(((c.ω⁻¹) ^ j) ^ k : ℂ) • ((alpha U V ^ k) a : Op)‖ = ‖(alpha U V ^ k) a‖ := by
          rw [norm_smul, hcoeff, one_mul]
        rw [he]
        exact alpha_pow_contract U V a hUV hu k
      _ = _ := by simp [nsmul_eq_mul]
  unfold projection
  have he : ‖((c.m : ℂ)⁻¹) • (raw (alpha U V) ((c.ω⁻¹) ^ j) c.m a : Op)‖ =
      (c.m : ℝ)⁻¹ * ‖raw (alpha U V) ((c.ω⁻¹) ^ j) c.m a‖ := by
    rw [norm_smul, norm_inv]
    simp
  rw [he]
  calc
    (c.m : ℝ)⁻¹ * ‖raw (alpha U V) ((c.ω⁻¹) ^ j) c.m a‖ ≤
        (c.m : ℝ)⁻¹ * ((c.m : ℝ) * ‖a‖) := mul_le_mul_of_nonneg_left hraw (by positivity)
    _ = ‖a‖ := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hm), one_mul]

/-- The continuous projection on the ambient operator space, with explicit bound. -/
def projectionCLM (c : GradeSpec) (U V : Op) (hUV : U * V = 1)
    (hu : ∀ x : ℓ2, ‖U x‖ = ‖x‖) (j : ℕ) : Op →L[ℂ] Op :=
  (projectionLinear c U V j).mkContinuous 1 (fun a => by
    rw [one_mul, projectionLinear_apply]
    exact projection_contract c U V a hUV hu j)

theorem projection_norm_one (c : GradeSpec) (T U V : Op) (h : Combined c T U V)
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1) (j : ℕ) (hj : j < c.m) :
    ‖projectionCLM c U V h.inverse_right h.isometric j‖ = 1 := by
  let P := projectionCLM c U V h.inverse_right h.isometric j
  have hle : ‖P‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    change ‖projection c U V j a‖ ≤ 1 * ‖a‖
    rw [one_mul]
    exact projection_contract c U V a h.inverse_right h.isometric j
  obtain ⟨a, ha, hane⟩ := h.grade_nonzero j
  have hfix : P a = a := by
    change projection c U V j a = a
    rw [projection_on_eigen c U V a j j hj hj hp (homogeneous_eigen T U V a _ h.inverse_right ha)]
    simp
  have hb := P.le_opNorm a
  rw [hfix] at hb
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr hane
  change ‖P‖ = 1
  exact le_antisymm hle (by nlinarith)

/-- The upper bound is sharp even when restricted to the generated algebra. -/
theorem projection_sharp_generated (c : GradeSpec) (T U V : Op) (h : Combined c T U V)
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1) (j : ℕ) (hj : j < c.m) :
    ∃ a ∈ generated T, a ≠ 0 ∧ projection c U V j a = a := by
  obtain ⟨a, ha, hane⟩ := h.grade_nonzero j
  refine ⟨a, ((homogeneous_mem T U a _).mp ha).1, hane, ?_⟩
  rw [projection_on_eigen c U V a j j hj hj hp (homogeneous_eigen T U V a _ h.inverse_right ha)]
  simp

theorem decomposition_norm_bounds (c : GradeSpec) (T U V a : Op) (h : Combined c T U V)
    (ha : a ∈ generated T) :
    (∀ j < c.m, ‖projection c U V j a‖ ≤ ‖a‖) ∧
    ‖a‖ ≤ ∑ j ∈ Finset.range c.m, ‖projection c U V j a‖ := by
  refine ⟨fun j _ => projection_contract c U V a h.inverse_right h.isometric j, ?_⟩
  calc
    ‖a‖ = ‖∑ j ∈ Finset.range c.m, projection c U V j a‖ := by rw [(h.grade_decomposition a ha).2.1]
    _ ≤ _ := norm_sum_le _ _

/-- Every prescribed integer order is realised, with simultaneous sharp norm bounds. -/
theorem exists_combined_every_order (m : ℕ) (hm : 1 < m) :
    ∃ (c : GradeSpec) (T U V : Op), c.m = m ∧
      (∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1) ∧
      Combined c T U V ∧
      (∀ j : ℕ, ∀ a : Op, ‖projection c U V j a‖ ≤ ‖a‖) ∧
      (∀ j < c.m, ∃ a ∈ generated T, a ≠ 0 ∧ projection c U V j a = a) ∧
      (∀ a ∈ generated T, ‖a‖ ≤ ∑ j ∈ Finset.range c.m, ‖projection c U V j a‖) := by
  obtain ⟨c, hc, hp⟩ := exists_primitive_spec m hm
  obtain ⟨T, U, V, h⟩ := exists_combined c hp
  exact ⟨c, T, U, V, hc, hp, h,
    fun j a => projection_contract c U V a h.inverse_right h.isometric j,
    fun j hj => projection_sharp_generated c T U V h hp j hj,
    fun a ha => (decomposition_norm_bounds c T U V a h ha).2⟩

end IPSR2C2

#print axioms IPSR2C2.exists_primitive_spec
#print axioms IPSR2C2.inverse_isometric
#print axioms IPSR2C2.power_isometric
#print axioms IPSR2C2.alpha_pow_contract
#print axioms IPSR2C2.projection_contract
#print axioms IPSR2C2.projectionCLM
#print axioms IPSR2C2.projection_norm_one
#print axioms IPSR2C2.projection_sharp_generated
#print axioms IPSR2C2.decomposition_norm_bounds
#print axioms IPSR2C2.exists_combined_every_order
#check IPSR2C2.exists_combined_every_order
