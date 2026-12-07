/- IPS R2b.2a: Fourier projections for the graded generated algebra.
   Original Anthropic construction: Apache-2.0; LICENSE and NOTICE retained. -/
import IPSR2B1

open IspMinimal IPSG2A IPSG3A1 IPSR1A IPSR2B1
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
namespace IPSR2B2A

/-- Conjugation viewed as a complex linear endomorphism of the operator space. -/
def alpha (U V : Op) : Module.End ℂ Op where
  toFun := conjugate U V
  map_add' a b := by simp [conjugate, mul_add, add_mul]
  map_smul' d a := by
    apply ContinuousLinearMap.ext
    intro x
    change U (d • a (V x)) = d • U (a (V x))
    rw [map_smul]

theorem alpha_pow (U V a : Op) (k : ℕ) :
    (alpha U V ^ k) a = U ^ k * a * V ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (alpha U V)]
    change conjugate U V ((alpha U V ^ k) a) = _
    rw [ih, conjugate, pow_succ' U, pow_succ V]
    simp only [mul_assoc]

theorem alpha_periodic (U V : Op) (m : ℕ) (hU : U ^ m = 1) (hV : V ^ m = 1) :
    alpha U V ^ m = 1 := by
  apply LinearMap.ext
  intro a
  change (alpha U V ^ m) a = a
  rw [alpha_pow, hU, hV, one_mul, mul_one]

theorem alpha_pow_mem (T U V : Op) (ω : ℂ) (hUV : U * V = 1) (hVU : V * U = 1)
    (hs : ∀ x : ℓ2, U (T x) = ω • T (U x)) (a : Op) (ha : a ∈ generated T) (k : ℕ) :
    (alpha U V ^ k) a ∈ generated T := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    rw [pow_succ' (alpha U V)]
    change conjugate U V ((alpha U V ^ k) a) ∈ generated T
    exact conjugate_mem_generated T U V ω hUV hVU hs _ ih

/-- Finite Fourier sum for an arbitrary linear endomorphism. -/
def raw (L : Module.End ℂ Op) (z : ℂ) (m : ℕ) (a : Op) : Op :=
  ∑ k ∈ Finset.range m, z ^ k • (L ^ k) a

theorem raw_eigen (L : Module.End ℂ Op) (z w : ℂ) (m : ℕ)
    (hz : z ^ m = 1) (hzw : w * z = 1) (hL : L ^ m = 1) (a : Op) :
    L (raw L z m a) = w • raw L z m a := by
  let f : ℕ → Op := fun k => z ^ k • (L ^ k) a
  have hend : f m = f 0 := by
    simp only [f, hz, hL, pow_zero, one_smul]
  have hshift : (∑ k ∈ Finset.range m, f (k+1)) = ∑ k ∈ Finset.range m, f k := by
    have h1 : (∑ k ∈ Finset.range m, f (k+1)) + f 0 =
        ∑ k ∈ Finset.range (m+1), f k := by
      first
      | exact (Finset.sum_range_succ' f m).symm
      | simpa only [add_comm] using (Finset.sum_range_succ' f m).symm
    have h2 := Finset.sum_range_succ f m
    rw [hend] at h2
    exact add_right_cancel (h1.trans h2)
  have hterm : ∀ k : ℕ, L (f k) = w • f (k+1) := by
    intro k
    change L (z ^ k • (L ^ k) a) = w • (z ^ (k+1) • (L ^ (k+1)) a)
    rw [map_smul, pow_succ' L]
    change z ^ k • L ((L ^ k) a) = w • (z ^ (k+1) • L ((L ^ k) a))
    rw [smul_smul, pow_succ' z, ← mul_assoc, hzw, one_mul]
  change L (∑ k ∈ Finset.range m, f k) = w • (∑ k ∈ Finset.range m, f k)
  rw [map_sum, Finset.smul_sum]
  calc
    (∑ k ∈ Finset.range m, L (f k)) = ∑ k ∈ Finset.range m, w • f (k+1) :=
      Finset.sum_congr rfl fun k _ => hterm k
    _ = _ := by rw [← Finset.smul_sum, hshift, Finset.smul_sum]

def projection (c : GradeSpec) (U V : Op) (j : ℕ) (a : Op) : Op :=
  (c.m : ℂ)⁻¹ • raw (alpha U V) ((c.ω⁻¹) ^ j) c.m a

theorem projection_eigen (c : GradeSpec) (U V : Op) (hU : U ^ c.m = 1)
    (hV : V ^ c.m = 1) (j : ℕ) (a : Op) :
    alpha U V (projection c U V j a) = c.ω ^ j • projection c U V j a := by
  have he := raw_eigen (alpha U V) ((c.ω⁻¹) ^ j) (c.ω ^ j) c.m
    (by rw [← pow_mul, Nat.mul_comm j c.m, pow_mul, inv_pow, c.phase, inv_one, one_pow])
    (by rw [← mul_pow, mul_inv_cancel₀ (IPSG3A2.phase_ne_zero c), one_pow])
    (alpha_periodic U V c.m hU hV) a
  unfold projection
  rw [map_smul, he, smul_smul, smul_smul, mul_comm (c.m : ℂ)⁻¹ (c.ω ^ j)]

theorem projection_mem (c : GradeSpec) (T U V : Op) (hUV : U * V = 1) (hVU : V * U = 1)
    (hU : U ^ c.m = 1) (hV : V ^ c.m = 1)
    (hs : ∀ x : ℓ2, U (T x) = c.ω • T (U x))
    (j : ℕ) (a : Op) (ha : a ∈ generated T) :
    projection c U V j a ∈ homogeneous T U (c.ω ^ j) := by
  rw [homogeneous_mem]
  constructor
  · unfold projection raw
    apply (generated T).smul_mem
    -- Use the additive submodule of the generated algebra for finite sums.
    apply (generated T).toSubmodule.sum_mem
    intro k _
    exact (generated T).smul_mem _ (alpha_pow_mem T U V c.ω hUV hVU hs a ha k)
  · have he := projection_eigen c U V hU hV j a
    change U * projection c U V j a * V = c.ω ^ j • projection c U V j a at he
    apply ContinuousLinearMap.ext
    intro x
    have hh := congrArg (fun b : Op => b (U x)) he
    have hv : V (U x) = x := congrArg (fun b : Op => b x) hVU
    change U (projection c U V j a (V (U x))) = c.ω ^ j • projection c U V j a (U x) at hh
    rw [hv] at hh
    exact hh

theorem raw_sum (c : GradeSpec)
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (L : Module.End ℂ Op) (a : Op) :
    (∑ j ∈ Finset.range c.m, raw L ((c.ω⁻¹) ^ j) c.m a) = (c.m : ℂ) • a := by
  unfold raw
  rw [Finset.sum_comm]
  calc
    (∑ k ∈ Finset.range c.m, ∑ j ∈ Finset.range c.m,
        ((c.ω⁻¹) ^ j) ^ k • (L ^ k) a) =
      ∑ k ∈ Finset.range c.m, (∑ j ∈ Finset.range c.m, ((c.ω⁻¹) ^ j) ^ k) • (L ^ k) a := by
        apply Finset.sum_congr rfl
        intro k _
        first
        | rw [← Finset.sum_smul]
        | symm; exact Finset.sum_smul _ _ _
        | apply ContinuousLinearMap.ext; intro x
          simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, Finset.sum_smul]
    _ = _ := by
      have hz : 0 ∈ Finset.range c.m := Finset.mem_range.mpr (by have := c.hm; omega)
      rw [Finset.sum_eq_single 0]
      · simp [IPSG3A2.inv_phase_sum c hp 0 (Finset.mem_range.mp hz)]
      · intro k hk hk0
        rw [IPSG3A2.inv_phase_sum c hp k (Finset.mem_range.mp hk), if_neg hk0]
        change (0 : ℂ) • (L ^ k) a = (0 : Op)
        first
        | exact (zero_smul ℂ ((L ^ k) a : Op))
        | apply ContinuousLinearMap.ext
          intro x
          change (0 : ℂ) • (((L ^ k) a) x : ℓ2) = (0 : ℓ2)
          exact (zero_smul ℂ (((L ^ k) a) x : ℓ2))
      · intro h
        exact (h hz).elim

theorem projection_sum (c : GradeSpec)
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (U V a : Op) : (∑ j ∈ Finset.range c.m, projection c U V j a) = a := by
  have hm : (c.m : ℂ) ≠ 0 := by exact_mod_cast (show c.m ≠ 0 by have := c.hm; omega)
  unfold projection
  rw [← Finset.smul_sum, raw_sum c hp, smul_smul, inv_mul_cancel₀ hm, one_smul]

theorem alpha_pow_eigen (L : Module.End ℂ Op) (z : ℂ) (a : Op) (h : L a = z • a) (k : ℕ) :
    (L ^ k) a = z ^ k • a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' L]
    change L ((L ^ k) a) = _
    rw [ih, map_smul, h, smul_smul, pow_succ]

theorem projection_on_eigen (c : GradeSpec) (U V a : Op) (i j : ℕ)
    (hi : i < c.m) (hj : j < c.m)
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (he : alpha U V a = c.ω ^ i • a) :
    projection c U V j a = if i = j then a else 0 := by
  have hω := IPSG3A2.phase_ne_zero c
  have hm : (c.m : ℂ) ≠ 0 := by exact_mod_cast (show c.m ≠ 0 by have := c.hm; omega)
  let q : ℂ := (c.ω⁻¹) ^ j * c.ω ^ i
  have hneg : ((c.ω⁻¹) ^ j) ^ c.m = 1 := by
    rw [← pow_mul, Nat.mul_comm j c.m, pow_mul, inv_pow, c.phase, inv_one, one_pow]
  have hpos : (c.ω ^ i) ^ c.m = 1 := by
    rw [← pow_mul, Nat.mul_comm i c.m, pow_mul, c.phase, one_pow]
  have hq : q ^ c.m = 1 := by
    change (((c.ω⁻¹) ^ j) * c.ω ^ i) ^ c.m = 1
    rw [mul_pow, hneg, hpos, one_mul]
  have hterm : ∀ k : ℕ, ((c.ω⁻¹) ^ j) ^ k • (alpha U V ^ k) a = q ^ k • a := by
    intro k
    rw [alpha_pow_eigen _ _ _ he, smul_smul]
    dsimp [q]
    rw [mul_pow]
  unfold projection raw
  simp only [hterm]
  rw [← Finset.sum_smul]
  by_cases hij : i = j
  · subst j
    have h1 : q = 1 := by dsimp [q]; rw [← mul_pow, inv_mul_cancel₀ hω, one_pow]
    rw [if_pos rfl, h1]
    simp [smul_smul, hm]
  · rw [if_neg hij]
    have hn : q ≠ 1 := by
      intro h
      have heq : (c.ω⁻¹) ^ j * c.ω ^ i = (c.ω⁻¹) ^ j * c.ω ^ j := by
        change q = _
        rw [h, ← mul_pow, inv_mul_cancel₀ hω, one_pow]
      exact (IPSG3A2.phase_powers_distinct c hp i j hi hj hij)
        (mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero hω)) heq)
    rw [IPSG3A2.geom_zero q c.m hq hn, zero_smul, smul_zero]

/-- A linear version of the Fourier projection, for applying it to finite sums. -/
def projectionLinear (c : GradeSpec) (U V : Op) (j : ℕ) : Module.End ℂ Op where
  toFun := projection c U V j
  map_add' a b := by
    simp only [projection, raw, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' d a := by
    change projection c U V j (d • a) = d • projection c U V j a
    unfold projection raw
    simp only [map_smul, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro k _
    congr 1 <;> ring

theorem projectionLinear_apply (c : GradeSpec) (U V : Op) (j : ℕ) (a : Op) :
    projectionLinear c U V j a = projection c U V j a := rfl

theorem homogeneous_eigen (T U V a : Op) (z : ℂ) (hUV : U * V = 1)
    (ha : a ∈ homogeneous T U z) : alpha U V a = z • a := by
  have hh := (homogeneous_mem T U a z).mp ha
  change U * a * V = z • a
  apply ContinuousLinearMap.ext
  intro x
  have h := congrArg (fun b : Op => b (V x)) hh.2
  have hv : U (V x) = x := congrArg (fun b : Op => b x) hUV
  change U (a (V x)) = z • a (U (V x)) at h
  rw [hv] at h
  exact h

theorem projection_recovers_component (c : GradeSpec) (T U V : Op)
    (hUV : U * V = 1)
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (v : ℕ → Op) (hv : ∀ i < c.m, v i ∈ homogeneous T U (c.ω ^ i))
    (j : ℕ) (hj : j < c.m) :
    projection c U V j (∑ i ∈ Finset.range c.m, v i) = v j := by
  change projectionLinear c U V j (∑ i ∈ Finset.range c.m, v i) = v j
  rw [map_sum]
  simp only [projectionLinear_apply]
  have hterm : ∀ i ∈ Finset.range c.m, projection c U V j (v i) = if i = j then v i else 0 := by
    intro i hi
    exact projection_on_eigen c U V (v i) i j (Finset.mem_range.mp hi) hj hp
      (homogeneous_eigen T U V (v i) _ hUV (hv i (Finset.mem_range.mp hi)))
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro h
    exact (h (Finset.mem_range.mpr hj)).elim

theorem homogeneous_decomposition (c : GradeSpec) (T U V a : Op)
    (hUV : U * V = 1) (hVU : V * U = 1) (hU : U ^ c.m = 1) (hV : V ^ c.m = 1)
    (hs : ∀ x : ℓ2, U (T x) = c.ω • T (U x))
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1) (ha : a ∈ generated T) :
    (∀ j < c.m, projection c U V j a ∈ homogeneous T U (c.ω ^ j)) ∧
    (∑ j ∈ Finset.range c.m, projection c U V j a) = a ∧
    (∀ v : ℕ → Op, (∀ j < c.m, v j ∈ homogeneous T U (c.ω ^ j)) →
      (∑ j ∈ Finset.range c.m, v j) = a → ∀ j < c.m, v j = projection c U V j a) := by
  refine ⟨fun j _ => projection_mem c T U V hUV hVU hU hV hs j a ha,
    projection_sum c hp U V a, ?_⟩
  intro v hv hsum j hj
  have h := projection_recovers_component c T U V hUV hp v hv j hj
  rw [hsum] at h
  exact h.symm

end IPSR2B2A

#print axioms IPSR2B2A.alpha
#print axioms IPSR2B2A.alpha_pow
#print axioms IPSR2B2A.alpha_periodic
#print axioms IPSR2B2A.alpha_pow_mem
#print axioms IPSR2B2A.raw
#print axioms IPSR2B2A.raw_eigen
#print axioms IPSR2B2A.projection
#print axioms IPSR2B2A.projection_eigen
#print axioms IPSR2B2A.projection_mem
#print axioms IPSR2B2A.raw_sum
#print axioms IPSR2B2A.projection_sum
#print axioms IPSR2B2A.alpha_pow_eigen
#print axioms IPSR2B2A.projection_on_eigen
#print axioms IPSR2B2A.projectionLinear
#print axioms IPSR2B2A.projectionLinear_apply
#print axioms IPSR2B2A.homogeneous_eigen
#print axioms IPSR2B2A.projection_recovers_component
#print axioms IPSR2B2A.homogeneous_decomposition
#check IPSR2B2A.homogeneous_decomposition
