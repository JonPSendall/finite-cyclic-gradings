/- IPS R1b.1: spectral-radius transfer and intrinsic radical foundations.
   Generic Banach algebra lemmas; no additional hypotheses on the IPS tower.
   Prior IPS evidence and upstream Apache-2.0 notices retained. -/
import IPSR1A
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Analysis.Normed.Algebra.UnitizationL1

open Filter Topology
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace IPSR1B1

-- Transfer through any isometry of powers, not merely spectrum inclusion.
theorem radius_eq_of_pow_norm_eq {B C : Type*}
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [NormedRing C] [NormedAlgebra ℂ C] [CompleteSpace C]
    (x : B) (y : C) (h : ∀ n : ℕ, ‖x ^ n‖ = ‖y ^ n‖) :
    spectralRadius ℂ x = spectralRadius ℂ y := by
  have hx : Tendsto (fun n : ℕ => ENNReal.ofReal (‖x ^ n‖ ^ (1 / n : ℝ)))
      atTop (𝓝 (spectralRadius ℂ x)) := by
    first | exact spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius x | exact?
  have hy : Tendsto (fun n : ℕ => ENNReal.ofReal (‖y ^ n‖ ^ (1 / n : ℝ)))
      atTop (𝓝 (spectralRadius ℂ y)) := by
    first | exact spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius y | exact?
  have he : (fun n : ℕ => ENNReal.ofReal (‖x ^ n‖ ^ (1 / n : ℝ))) =
      (fun n : ℕ => ENNReal.ofReal (‖y ^ n‖ ^ (1 / n : ℝ))) := by
    funext n
    rw [h n]
  rw [he] at hx
  exact tendsto_nhds_unique hx hy

-- Quantitative extraction from Gelfand's formula.
theorem small_power {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (x : B) (hx : spectralRadius ℂ x = 0)
    (e : ℝ) (he : 0 < e) : ∃ n : ℕ, 0 < n ∧ ‖x ^ n‖ ≤ e ^ n := by
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (‖x ^ n‖ ^ (1 / n : ℝ)))
      atTop (𝓝 (spectralRadius ℂ x)) := by
    first | exact spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius x | exact?
  rw [hx] at ht
  have hp : (0 : ℝ≥0∞) < ENNReal.ofReal e := by positivity
  have h1 := (tendsto_order.1 ht).2 _ hp
  have h2 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  obtain ⟨n, hn, hlt⟩ := (h2.and h1).exists
  have hn0 : 0 < n := by omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn0)
  have hr : ‖x ^ n‖ ^ (1 / n : ℝ) < e := by
    by_contra! hbad
    exact (not_le_of_gt hlt) (ENNReal.ofReal_le_ofReal hbad)
  have hroot : (‖x ^ n‖ ^ (1 / n : ℝ)) ^ n = ‖x ^ n‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    have hc : (1 / (n : ℝ)) * (n : ℝ) = 1 := by field_simp [hnR]
    rw [hc, Real.rpow_one]
  refine ⟨n, hn0, ?_⟩
  rw [← hroot]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hr.le n

-- A commuting multiplier cannot create a nonzero spectral value.
theorem radius_zero_mul_of_commute {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] [NormOneClass B]
    (x y : B) (hc : Commute x y) (hx : spectralRadius ℂ x = 0) :
    spectralRadius ℂ (x * y) = 0 := by
  rw [spectralRadius_eq_of_unital]
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    have hz0 : z = 0 := by
      by_contra hne
      have hp : 0 < ‖z‖ := norm_pos_iff.mpr hne
      let e : ℝ := ‖z‖ / (‖y‖ + 1)
      have hd : 0 < ‖y‖ + 1 := by positivity
      have he : 0 < e := div_pos hp hd
      have heq : e * (‖y‖ + 1) = ‖z‖ := by
        dsimp [e]
        exact div_mul_cancel₀ _ (ne_of_gt hd)
      have hes : e * ‖y‖ < ‖z‖ := by linarith
      obtain ⟨n, hn, hsmall⟩ := small_power x hx e he
      have hmem := spectrum.pow_mem_pow (x * y) n hz
      have hbound : ‖z‖ ^ n ≤ (e * ‖y‖) ^ n := by
        calc
          ‖z‖ ^ n = ‖z ^ n‖ := (norm_pow z n).symm
          _ ≤ ‖(x * y) ^ n‖ * ‖(1 : B)‖ := spectrum.norm_le_norm_mul_of_mem hmem
          _ = ‖(x * y) ^ n‖ := by rw [norm_one, mul_one]
          _ = ‖x ^ n * y ^ n‖ := by rw [hc.mul_pow]
          _ ≤ ‖x ^ n‖ * ‖y ^ n‖ := norm_mul_le _ _
          _ ≤ e ^ n * ‖y‖ ^ n := by
            exact mul_le_mul hsmall (norm_pow_le _ _) (norm_nonneg _) (pow_nonneg he.le _)
          _ = (e * ‖y‖) ^ n := (mul_pow _ _ _).symm
      have hh := (pow_le_pow_iff_left₀ (norm_nonneg z)
        (mul_nonneg he.le (norm_nonneg y)) (Nat.ne_of_gt hn)).mp hbound
      exact (not_le_of_gt hes) hh
    simp [hz0]
  · exact bot_le

-- Intrinsic Jacobson radical membership, not just an ambient spectrum assertion.
theorem radius_zero_mem_jacobson {B : Type*} [NormedCommRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] [NormOneClass B]
    (x : B) (hx : spectralRadius ℂ x = 0) :
    x ∈ (⊥ : Ideal B).jacobson := by
  apply Ideal.mem_jacobson_bot.mpr
  intro y
  have hr := radius_zero_mul_of_commute x y (show Commute x y from mul_comm x y) hx
  have hlt : (↑‖(-1 : ℂ)‖₊ : ℝ≥0∞) < (spectralRadius ℂ (x * y))⁻¹ := by
    simp [hr]
  have hu : IsUnit (1 - (-1 : ℂ) • (x * y)) := by
    first | exact spectrum.isUnit_one_sub_smul_of_lt_inv_radius hlt | exact?
  simpa [sub_neg_eq_add, add_comm] using hu

end IPSR1B1
#check IPSR1B1.radius_zero_mem_jacobson
#print axioms IPSR1B1.radius_eq_of_pow_norm_eq
#print axioms IPSR1B1.small_power
#print axioms IPSR1B1.radius_zero_mul_of_commute
#print axioms IPSR1B1.radius_zero_mem_jacobson
