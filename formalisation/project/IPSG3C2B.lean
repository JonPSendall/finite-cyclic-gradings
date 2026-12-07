/-
IPS G3c.2b: strongly continuous circle grading obstruction.
Original Anthropic construction: Apache-2.0; LICENSE and NOTICE retained.
Uses scalar Fourier uniqueness on AddCircle 1 and Bochner integration.
-/
import IPSG3C2A
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open IspMinimal IPSG3B1 IPSG3B2A IPSG3C2A
open MeasureTheory AddCircle
open scoped InnerProductSpace Topology BigOperators
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000

namespace IPSG3C2B

local instance positivePeriod : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

abbrev A1 := AddCircle (1 : ℝ)

/-- The Fourier monomials are characters of the additive circle. -/
theorem fourier_translate (n : ℤ) (a t : A1) :
    fourier n (a + t) = fourier n a * fourier n t := by
  simp only [_root_.fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]

/-- Scalar Fourier uniqueness, using the accepted uniform summation theorem
    only in the special case where every coefficient is zero. -/
theorem scalar_fourier_zero (f : C(A1, ℂ))
    (hz : ∀ n : ℤ, fourierCoeff f n = 0) : ∀ t : A1, f t = 0 := by
  have heq : fourierCoeff f = (fun _ : ℤ => (0 : ℂ)) := funext hz
  have hsum : Summable (fourierCoeff f) := by
    rw [heq]
    exact summable_zero
  intro t
  have h := has_pointwise_sum_fourier_series_of_summable hsum t
  simp only [hz, zero_smul] at h
  exact h.unique hasSum_zero

/-- Orbit integrand for a circle representation. -/
def orbitIntegrand (W : Circle → ℓ2 →L[ℂ] ℓ2) (x : ℓ2) (n : ℤ) (t : A1) : ℓ2 :=
  fourier n t • W (toCircle t) x

/-- Strong continuity makes each orbit integrand Bochner integrable. -/
theorem orbitIntegrand_integrable (W : Circle → ℓ2 →L[ℂ] ℓ2)
    (hc : ∀ x : ℓ2, Continuous (fun z : Circle => W z x)) (x : ℓ2) (n : ℤ) :
    Integrable (orbitIntegrand W x n) (haarAddCircle (T := (1 : ℝ))) := by
  have h : Continuous (orbitIntegrand W x n) := by
    exact (fourier n).continuous.smul ((hc x).comp continuous_toCircle)
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Fourier orbit coefficient with sign convention +n. -/
def orbitCoeff (W : Circle → ℓ2 →L[ℂ] ℓ2) (x : ℓ2) (n : ℤ) : ℓ2 :=
  ∫ t : A1, orbitIntegrand W x n t ∂haarAddCircle

/-- A coefficient transforms by the opposite character. -/
theorem orbitCoeff_weight (W : Circle → ℓ2 →L[ℂ] ℓ2)
    (hc : ∀ x : ℓ2, Continuous (fun z : Circle => W z x))
    (hmul : ∀ z w : Circle, ∀ v : ℓ2, W (z * w) v = W z (W w v))
    (x : ℓ2) (n : ℤ) (a : A1) :
    W (toCircle a) (orbitCoeff W x n) = fourier n (-a) • orbitCoeff W x n := by
  let f := orbitIntegrand W x n
  have hfi : Integrable f (haarAddCircle (T := (1 : ℝ))) := orbitIntegrand_integrable W hc x n
  have hpoint : ∀ t : A1, W (toCircle a) (f t) = fourier n (-a) • f (a + t) := by
    intro t
    change W (toCircle a) (fourier n t • W (toCircle t) x) =
      fourier n (-a) • (fourier n (a+t) • W (toCircle (a+t)) x)
    rw [map_smul, toCircle_add, hmul, smul_smul]
    have he : fourier n (-a) * fourier n (a+t) = fourier n t := by
      rw [← fourier_translate, neg_add_cancel_left]
    rw [he]
  change W (toCircle a) (∫ t : A1, f t ∂haarAddCircle) =
    fourier n (-a) • (∫ t : A1, f t ∂haarAddCircle)
  calc
    _ = ∫ t : A1, W (toCircle a) (f t) ∂haarAddCircle :=
      ((W (toCircle a)).integral_comp_comm hfi).symm
    _ = ∫ t : A1, fourier n (-a) • f (a+t) ∂haarAddCircle := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = fourier n (-a) • (∫ t : A1, f (a+t) ∂haarAddCircle) := by
      rw [integral_smul]
    _ = _ := by rw [integral_add_left_eq_self f a]

/-- Some coefficient is nonzero, detected by the scalar matrix element
    of the orbit against its nonzero starting vector. -/
theorem exists_nonzero_coeff (W : Circle → ℓ2 →L[ℂ] ℓ2)
    (hc : ∀ x : ℓ2, Continuous (fun z : Circle => W z x))
    (hOne : ∀ v : ℓ2, W 1 v = v) (x : ℓ2) (hx : x ≠ 0) :
    ∃ n : ℤ, orbitCoeff W x n ≠ 0 := by
  by_contra h
  have hz : ∀ n : ℤ, orbitCoeff W x n = 0 := by
    intro n
    by_contra hn
    exact h ⟨n, hn⟩
  let L : ℓ2 →L[ℂ] ℂ := innerSL ℂ x
  let f : C(A1, ℂ) := ⟨fun t => L (W (toCircle t) x),
    L.continuous.comp ((hc x).comp continuous_toCircle)⟩
  have hf : ∀ n : ℤ, fourierCoeff f n = 0 := by
    intro n
    have hi := orbitIntegrand_integrable W hc x (-n)
    calc
      fourierCoeff f n = ∫ t : A1, L (orbitIntegrand W x (-n) t) ∂haarAddCircle := by
        unfold fourierCoeff
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun t => (map_smul L (fourier (-n) t) (W (toCircle t) x)).symm)
      _ = L (orbitCoeff W x (-n)) := L.integral_comp_comm hi
      _ = 0 := by rw [hz, map_zero]
  have h0 := scalar_fourier_zero f hf (0 : A1)
  change L (W (toCircle (0 : A1)) x) = 0 at h0
  rw [toCircle_zero, hOne] at h0
  change ⟪x, x⟫_ℂ = 0 at h0
  exact hx (by simpa using h0)

/-- Strong continuity and the group law imply a simultaneous weight vector. -/
theorem exists_common_weight (W : Circle → ℓ2 →L[ℂ] ℓ2)
    (hc : ∀ x : ℓ2, Continuous (fun z : Circle => W z x))
    (hOne : ∀ v : ℓ2, W 1 v = v)
    (hmul : ∀ z w : Circle, ∀ v : ℓ2, W (z*w) v = W z (W w v))
    (x : ℓ2) (hx : x ≠ 0) :
    ∃ y : ℓ2, ∃ weight : Circle → ℂ, y ≠ 0 ∧ ∀ z, W z y = weight z • y := by
  obtain ⟨n, hn⟩ := exists_nonzero_coeff W hc hOne x hx
  let e : A1 ≃ₜ Circle := homeomorphCircle (T := (1 : ℝ)) (by norm_num)
  refine ⟨orbitCoeff W x n, fun z => fourier n (-(e.symm z)), hn, ?_⟩
  intro z
  have he : toCircle (e.symm z) = z := by
    rw [← homeomorphCircle_apply (show (1 : ℝ) ≠ 0 by norm_num)]
    exact e.apply_symm_apply z
  have hw := orbitCoeff_weight W hc hmul x n (e.symm z)
  rw [he] at hw
  exact hw

/-- Explicit nonzero vector in the ambient Hilbert space. -/
theorem ambient_nonzero : ∃ x : ℓ2, x ≠ 0 := by
  let x : ℓ2 := lp.single 2 (0 : ℕ) (1 : ℂ)
  refine ⟨x, ?_⟩
  intro h
  have he := congrArg (fun y : ℓ2 => y (0 : ℕ)) h
  change (lp.single 2 (0 : ℕ) (1 : ℂ) : ℓ2) 0 = (0 : ℓ2) 0 at he
  simpa [lp.single_apply] using he

/-- No strongly continuous isometric representation of the circle can
    grade an injective operator with trivial closed invariant lattice. -/
theorem no_strong_circle_grading (T : ℓ2 →L[ℂ] ℓ2) (ht : InvTrivial T)
    (hinj : Function.Injective T) :
    ¬ ∃ W : Circle → ℓ2 →L[ℂ] ℓ2,
      (∀ x : ℓ2, Continuous (fun z : Circle => W z x)) ∧
      (∀ v : ℓ2, W 1 v = v) ∧
      (∀ z w : Circle, ∀ v : ℓ2, W (z*w) v = W z (W w v)) ∧
      (∀ z : Circle, ∀ v : ℓ2, ‖W z v‖ = ‖v‖) ∧
      (∀ z : Circle, ∀ v : ℓ2, W z (T v) = (z : ℂ) • T (W z v)) := by
  rintro ⟨W, hc, hOne, hmul, hn, hs⟩
  obtain ⟨x, hx⟩ := ambient_nonzero
  exact no_circle_common_weight T ht hinj W hn hs (exists_common_weight W hc hOne hmul x hx)

/-- Nonzero transitive operators satisfy the injectivity hypothesis. -/
theorem no_strong_circle_grading_of_nonzero (T : ℓ2 →L[ℂ] ℓ2)
    (ht : InvTrivial T) (hne : T ≠ 0) :
    ¬ ∃ W : Circle → ℓ2 →L[ℂ] ℓ2,
      (∀ x : ℓ2, Continuous (fun z : Circle => W z x)) ∧
      (∀ v : ℓ2, W 1 v = v) ∧
      (∀ z w : Circle, ∀ v : ℓ2, W (z*w) v = W z (W w v)) ∧
      (∀ z : Circle, ∀ v : ℓ2, ‖W z v‖ = ‖v‖) ∧
      (∀ z : Circle, ∀ v : ℓ2, W z (T v) = (z : ℂ) • T (W z v)) :=
  no_strong_circle_grading T ht (operator_injective T ht hne)

end IPSG3C2B

#check IPSG3C2B.no_strong_circle_grading
#print axioms IPSG3C2B.A1
#print axioms IPSG3C2B.fourier_translate
#print axioms IPSG3C2B.scalar_fourier_zero
#print axioms IPSG3C2B.orbitIntegrand
#print axioms IPSG3C2B.orbitIntegrand_integrable
#print axioms IPSG3C2B.orbitCoeff
#print axioms IPSG3C2B.orbitCoeff_weight
#print axioms IPSG3C2B.exists_nonzero_coeff
#print axioms IPSG3C2B.exists_common_weight
#print axioms IPSG3C2B.ambient_nonzero
#print axioms IPSG3C2B.no_strong_circle_grading
#print axioms IPSG3C2B.no_strong_circle_grading_of_nonzero
