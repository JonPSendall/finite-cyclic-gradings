import Minimal.Main

open Polynomial
open IspMinimal

noncomputable section

namespace IPSQ2

variable {K : Type}
  [NormedAddCommGroup K]
  [InnerProductSpace ℂ K]
  [FiniteDimensional ℂ K]

-- Q2a: powers below the nilpotency index are nonzero.

theorem block_power_ne_zero
    (t : K →L[ℂ] K)
    (d k : ℕ)
    (ht : IsBlock t d)
    (hk : k < d) :
    t ^ k ≠ 0 := by
  obtain ⟨e, _, hann⟩ := ht
  intro hz
  have he : aeval t ((X : ℂ[X]) ^ k) e = 0 := by
    rw [map_pow, aeval_X, hz]
    simp
  have hdvd := (hann ((X : ℂ[X]) ^ k)).mp he
  have hc := Polynomial.X_pow_dvd_iff.mp hdvd k hk
  rw [Polynomial.X_pow_eq_monomial] at hc
  simpa using hc

-- Q2b: a polynomial annihilating a block has
-- zero coefficients below the nilpotency index.

theorem annihilator_coeff_zero
    (t : K →L[ℂ] K)
    (d k : ℕ)
    (ht : IsBlock t d)
    (p : ℂ[X])
    (hp : aeval t p = 0)
    (hk : k < d) :
    p.coeff k = 0 := by
  obtain ⟨e, _, hann⟩ := ht
  have he : aeval t p e = 0 := by
    rw [hp]
    simp
  exact Polynomial.X_pow_dvd_iff.mp
    ((hann p).mp he) k hk

-- Q2c: necessity of the weighted coefficient bound.

theorem coeffBound_power_lower
    (t : K →L[ℂ] K)
    (d j : ℕ)
    (ht : IsBlock t d)
    (hj : j + 2 < d)
    (L : ℝ)
    (hL : CoeffBound t L) :
    (j : ℝ) + 1 ≤ L * ‖t ^ (j + 2)‖ := by

  have hn : 0 < ‖t ^ (j + 2)‖ :=
    norm_pos_iff.mpr
      (block_power_ne_zero t d (j + 2) ht hj)

  let c : ℂ :=
    ((‖t ^ (j + 2)‖⁻¹ : ℝ) : ℂ)

  have hc : ‖c‖ = ‖t ^ (j + 2)‖⁻¹ := by
    dsimp [c]
    rw [Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]

  have hc0 : c ≠ 0 := by
    intro hz
    have hh := hc
    rw [hz, norm_zero] at hh
    exact (inv_pos.mpr hn).ne' hh.symm

  let A : K →L[ℂ] K := c • t ^ (j + 2)

  have hA : A ∈ I1 t := by
    refine ⟨smul_mem_Alg2 c (pow_mem_Alg2 t j), ?_⟩
    change ‖c • t ^ (j + 2)‖ ≤ 1
    rw [norm_smul, hc, inv_mul_cancel₀ hn.ne']

  obtain ⟨p, hp, hpL⟩ := hL.2 A hA

  have hz :
      aeval t
        ((X : ℂ[X]) ^ 2 * p -
          c • ((X : ℂ[X]) ^ (j + 2))) = 0 := by
    rw [map_sub, map_smul, map_pow, aeval_X, ← hp]
    change A - A = 0
    exact sub_self A

  have hcoeff := annihilator_coeff_zero
    t d (j + 2) ht _ hz hj

  have hmon :
      (c • ((X : ℂ[X]) ^ (j + 2))).coeff (j + 2)
        = c := by
    rw [Polynomial.X_pow_eq_monomial]
    simp

  rw [Polynomial.coeff_sub,
      Polynomial.coeff_X_pow_mul,
      hmon, sub_eq_zero] at hcoeff

  have hjmem : j ∈ p.support :=
    Polynomial.mem_support_iff.mpr
      (by rw [hcoeff]; exact hc0)

  have h1 : ‖p.coeff j‖ ≤ l1 p := by
    unfold l1
    exact Finset.single_le_sum
      (fun i _ => norm_nonneg (p.coeff i)) hjmem

  have h2 : (j : ℝ) * ‖p.coeff j‖ ≤ ell p := by
    unfold ell
    exact Finset.single_le_sum
      (fun i _ => mul_nonneg
        (Nat.cast_nonneg i)
        (norm_nonneg (p.coeff i))) hjmem

  have hw : ((j : ℝ) + 1) * ‖c‖ ≤ L := by
    rw [hcoeff] at h1 h2
    linarith

  rw [hc, ← div_eq_mul_inv] at hw
  exact (div_le_iff₀ hn).mp hw

-- Q2d: statement using the original paper's indexing.

theorem Lconst_power_lower
    (t : K →L[ℂ] K)
    (d k : ℕ)
    (ht : IsBlock t d)
    (hk2 : 2 ≤ k)
    (hkd : k < d) :
    (k : ℝ) - 1 ≤ Lconst t * ‖t ^ k‖ := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 2 :=
    ⟨k - 2, by omega⟩
  have h := coeffBound_power_lower
    t d j ht hkd (Lconst t) (Lconst_spec t)
  push_cast
  linarith

-- Q2e: combine coefficient necessity with
-- the original recursive error budget.

theorem terminal_budget
    (L h τ γ a : ℝ)
    (hh : 0 < h)
    (hτ : 0 ≤ τ)
    (hcoeff : a ≤ L * h)
    (hbudget : 24 * L * τ ≤ γ) :
    24 * a * τ ≤ γ * h := by
  have h1 := mul_le_mul_of_nonneg_right hcoeff hτ
  have h2 := mul_le_mul_of_nonneg_right hbudget hh.le
  nlinarith

#print axioms block_power_ne_zero
#print axioms annihilator_coeff_zero
#print axioms coeffBound_power_lower
#print axioms Lconst_power_lower
#print axioms terminal_budget

end IPSQ2
