/-
Derived from Minimal/Lemma2.lean.
Copyright (c) 2026 Anthropic, PBC.
Original source licensed under Apache-2.0.
Modified to retain dimension and terminal-power bounds.
-/

import IPSQ3A
import IPSQ3B

open Polynomial Module
open IspMinimal
open scoped InnerProductSpace

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

namespace IPSQ4A

private theorem step_eps {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (R : E →L[ℂ] E)
    {σ : ℝ} (hσ : 0 < σ) : ∃ ε : ℂ, ε ≠ 0 ∧ ‖ε • R‖ ≤ σ := by
  have hR : 0 < ‖R‖ + 1 := by positivity
  have he : 0 < σ / (‖R‖ + 1) := div_pos hσ hR
  refine ⟨((σ / (‖R‖ + 1) : ℝ) : ℂ), Complex.ofReal_ne_zero.2 he.ne', ?_⟩
  refine (ContinuousLinearMap.opNorm_smul_le _ R).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg he.le, div_mul_eq_mul_div, div_le_iff₀ hR]
  nlinarith [norm_nonneg R]

theorem lemma2_witnessed {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (t : K →L[ℂ] K) (q : ℕ) (ht : IsBlock t q) (hq : 1 ≤ q) (τ : ℝ) (hτ : 0 < τ)
    (hn : ‖t‖ + τ ≤ 1) :
    ∃ d : ℕ, 2 * q ≤ d ∧ 2 ≤ d ∧ ∃ (S : Pw d K →L[ℂ] Pw d K) (μ : ℝ), 0 < μ ∧
      IsBlock S (q * (d + 1)) ∧
      ‖S ^ (q * (d + 1) - 1)‖ ≤
        (‖t ^ (q - 1)‖ * τ) ^ d *
          ‖t ^ (q - 1)‖ ∧
      -- (a)
      ‖S - lift d t‖ ≤ τ ∧ ‖S‖ ≤ 1 ∧
      -- (b) Reach
      (∀ v w : Pw d K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vminus d K v‖ → 1 / 2 ≤ ‖Vplus d K w‖ →
        ∃ A ∈ I1 S, μ ≤ (⟪w, A v⟫_ℂ).re) ∧
      -- (c) Split
      (∀ Ap Am : K →L[ℂ] K, Ap ∈ I1 t → Am ∈ I1 t →
        ∃ G ∈ I1 S, ‖G - sepOp d Ap Am‖ ≤ 24 * Lconst t * τ) := by
  have ht1 : ‖t‖ ≤ 1 := by linarith [norm_nonneg t]
  have hτ1 : τ ≤ 1 := by linarith [norm_nonneg t]
  obtain ⟨d, hd, hd1, u, hu0, hul, hur, hu⟩ := exists_multipliers q τ hτ
  have hη0 : ((τ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
  have hη : ‖((τ : ℝ) : ℂ)‖ ≤ τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  obtain ⟨R, hRterm, hcoupling, hR⟩ :=
    IPSQ3B.exists_S_witnessed
      t q d ht hq hd1 u hu (τ : ℂ) hη0
  obtain ⟨ε, hε0, hε⟩ := step_eps R hτ
  obtain ⟨hblock, hpow⟩ := hR ε hε0
  set S := lift d t + ε • R with hSdef
  have hsub : S - lift d t = ε • R := by rw [hSdef, add_sub_cancel_left]
  have ha : ‖S - lift d t‖ ≤ τ := by rw [hsub]; exact hε
  have hS1 : ‖S‖ ≤ 1 := by
    have := norm_le_norm_add_norm_sub' S (lift d t)
    have := norm_lift_le (d := d) t
    linarith
  -- Additional terminal-power estimate.

  have hηeq : ‖((τ : ℝ) : ℂ)‖ = τ := by
    rw [Complex.norm_real,
        Real.norm_of_nonneg hτ.le]

  have hεbound : ‖ε‖ ≤ ‖t ^ (q - 1)‖ := by
    apply hcoupling ε
    rw [hηeq]
    exact hε

  have hterm :
      S * yOp t u (τ : ℂ) ^ d =
        lift d t * yOp t u (τ : ℂ) ^ d := by
    rw [hSdef]
    exact IPSQ3B.terminal_layer_transfer
      d t u (τ : ℂ) ε R hRterm

  have hqeq : q - 1 + 1 = q := by omega

  have hnil : t ^ (q - 1 + 1) = 0 := by
    rw [hqeq]
    exact ht.pow_eq_zero

  have hpow' :
      S ^ (q - 1 + 1) =
        ε • yOp t u (τ : ℂ) := by
    rw [hqeq]
    exact hpow

  have hb :=
    IPSQ3A.enlarged_terminal_norm_bound
      d (q - 1) t u (τ : ℂ) ε S
      hnil hpow' hterm

  have hindex :
      q - 1 + q * d =
        q * (d + 1) - 1 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega

  rw [hqeq, hindex, hηeq] at hb

  have hbase :
      ‖ε‖ * τ ≤ ‖t ^ (q - 1)‖ * τ :=
    mul_le_mul_of_nonneg_right
      hεbound hτ.le

  have hbasepow :
      (‖ε‖ * τ) ^ d ≤
        (‖t ^ (q - 1)‖ * τ) ^ d :=
    pow_le_pow_left₀
      (mul_nonneg (norm_nonneg ε) hτ.le)
      hbase d

  have hterminal :
      ‖S ^ (q * (d + 1) - 1)‖ ≤
        (‖t ^ (q - 1)‖ * τ) ^ d *
          ‖t ^ (q - 1)‖ :=
    hb.trans
      (mul_le_mul_of_nonneg_right
        hbasepow (norm_nonneg _))

  -- (b): qualitative statement, then compactness
  have hqual : ∀ ξ ζ : Pw d K, Vminus d K ξ ≠ 0 → Vplus d K ζ ≠ 0 →
      ∃ A ∈ Alg2 S, ⟪ζ, A ξ⟫_ℂ ≠ 0 := by
    intro ξ ζ hξ hζ
    refine qual_reach t q ht.pow_eq_zero hq hd u (τ : ℂ) ε S hblock hpow ξ ζ ?_ ?_
    · intro h; exact hξ (by rw [Vminus_apply, h, smul_zero])
    · intro h; exact hζ (by rw [Vplus_apply, h, smul_zero])
  obtain ⟨μ, hμ, hreach⟩ := reach_of_qual S (Vminus d K) (Vplus d K) hqual
  refine ⟨d, hd, by omega, S, μ, hμ,
    hblock, hterminal, ha, hS1, hreach,
    fun Ap Am hAp hAm => ?_⟩
  exact split hd1 t ht1 u hu0 hul τ hτ1 hur (τ : ℂ) hη S ha hS1 hq hε0 hpow (Lconst t)
    (Lconst_spec t) Ap Am hAp hAm

#print axioms lemma2_witnessed

end IPSQ4A
