import Minimal.Main

open Polynomial
open IspMinimal

noncomputable section

namespace IPSQ1

theorem ell_X_pow (k : ℕ) :
    ell ((X : ℂ[X]) ^ k) = (k : ℝ) := by
  unfold ell
  rw [Polynomial.X_pow_eq_monomial,
      Polynomial.support_monomial k
        (one_ne_zero : (1 : ℂ) ≠ 0)]
  simp

theorem limit_power_bound
    (J : ∀ n, tower.K n →ₗᵢ[ℂ] ℓ2)
    (T : ℓ2 →L[ℂ] ℓ2)
    (hT : tower.IsLimit J T)
    (n : ℕ) :
    ‖T ^ (levelSeq n).q‖ ≤
      2 * ((levelSeq n).q : ℝ) *
        tower.τ (n + 1) := by
  have hnil :
      (tower.T n) ^ (levelSeq n).q = 0 :=
    (levelSeq n).block.pow_eq_zero
  have h := hT.aeval_norm n
    ((X : ℂ[X]) ^ (levelSeq n).q)
  simpa only [map_pow, aeval_X, hnil,
    norm_zero, zero_add, ell_X_pow,
    mul_assoc] using h

theorem schedule_bound (n : ℕ) :
    24 * Lconst (tower.T n) *
      tower.τ (n + 1) ≤
      (1 / 2 : ℝ) ^ (n + 3) := by
  simpa only [tower.μ_zero, mul_one] using
    tower.γ_le n 0 (Nat.zero_le n)

theorem exponent_bound
    (d D : ℝ)
    (hd : 3 ≤ d)
    (hD : 2 * d + 1 ≤ D) :
    13 * (d * D - 1) ≤
      10 * (d - 1) * (2 * D - 1) := by
  have h1 := mul_nonneg
    (show 0 ≤ 7 * d - 20 by linarith)
    (show 0 ≤ D - (2 * d + 1) by linarith)
  have h2 := mul_nonneg
    (show 0 ≤ d - 3 by linarith)
    (show 0 ≤ 14 * d - 1 by linarith)
  nlinarith

#print axioms ell_X_pow
#print axioms limit_power_bound
#print axioms schedule_bound
#print axioms exponent_bound

end IPSQ1
