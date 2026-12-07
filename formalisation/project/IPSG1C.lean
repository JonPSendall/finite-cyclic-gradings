/-
Derived from Minimal/Lemma2.lean.
Copyright (c) 2026 Anthropic, PBC.
Original source licensed under Apache-2.0.
Modified to retain dimension and terminal-power bounds.
-/

import IPSQ3A
import IPSQ3B
import IPSG1A
import IPSG1B1
import IPSG1B2

open Polynomial Module
open IspMinimal
open scoped InnerProductSpace

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

namespace IPSG1C

open IPSG1B1

/-!
Graded extension of the accepted Q4A enlargement.
Preserves Reach, Split, the perturbation budget,
and the terminal-power estimate.
-/

private theorem step_eps {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (R : E →L[ℂ] E)
    {σ : ℝ} (hσ : 0 < σ) : ∃ ε : ℂ, ε ≠ 0 ∧ ‖ε • R‖ ≤ σ := by
  have hR : 0 < ‖R‖ + 1 := by positivity
  have he : 0 < σ / (‖R‖ + 1) := div_pos hσ hR
  refine ⟨((σ / (‖R‖ + 1) : ℝ) : ℂ), Complex.ofReal_ne_zero.2 he.ne', ?_⟩
  refine (ContinuousLinearMap.opNorm_smul_le _ R).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg he.le, div_mul_eq_mul_div, div_le_iff₀ hR]
  nlinarith [norm_nonneg R]

theorem lemma2_graded_witnessed {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (t : K →L[ℂ] K) (q : ℕ) (ht : IsBlock t q) (hq : 1 ≤ q) (τ : ℝ) (hτ : 0 < τ)
    (hn : ‖t‖ + τ ≤ 1)
    (m : ℕ) (hm : 1 < m)
    (hqmod : q % m = 1)
    (ω : ℂ) (hωm : ω ^ m = 1)
    (hωnorm : ‖ω‖ = 1)
    (hωq : ω ^ (q - 1) = 1)
    (Z : K →L[ℂ] K)
    (hZnorm : ∀ v : K, ‖Z v‖ = ‖v‖)
    (hZm : Z ^ m = 1)
    (hgrade : ∀ v : K, Z (t v) = ω • t (Z v))
    (x0 : K) (hx0 : x0 ≠ 0)
    (hcyc : ∀ ξ : K, ∃ f : ℂ[X],
      aeval t f x0 = ξ)
    (he : Z x0 = x0) :
    ∃ d : ℕ, 2 * q ≤ d ∧ 2 ≤ d ∧
      d % m = 0 ∧ ∃ (S : Pw d K →L[ℂ] Pw d K) (μ : ℝ), 0 < μ ∧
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
        ∃ G ∈ I1 S, ‖G - sepOp d Ap Am‖ ≤ 24 * Lconst t * τ) ∧
      -- (d): prescribed dimensional congruence
      (q * (d + 1)) % m = 1 ∧
      ω ^ (q * (d + 1) - 1) = 1 ∧
      -- (e): grading inheritance
      (∀ v : Pw d K,
        ‖slotGrade d ω Z v‖ = ‖v‖) ∧
      slotGrade d ω Z ^ m = 1 ∧
      -- (f): homogeneous cyclic vector
      (sing (0 : Fin (d + 1)) x0 : Pw d K) ≠ 0 ∧
      (∀ ξ : Pw d K, ∃ f : ℂ[X],
        aeval S f (sing 0 x0) = ξ) ∧
      slotGrade d ω Z (sing 0 x0) = sing 0 x0 ∧
      -- (g): symmetry and compatible embedding
      (∀ v : Pw d K,
        slotGrade d ω Z (S v) =
          ω • S (slotGrade d ω Z v)) ∧
      (∀ v : K,
        slotGrade d ω Z (Vmap d K v) =
          Vmap d K (Z v)) := by
  have ht1 : ‖t‖ ≤ 1 := by linarith [norm_nonneg t]
  have hτ1 : τ ≤ 1 := by linarith [norm_nonneg t]
  obtain ⟨d, hd, hd1, hdmod, u, hu0, hul, hur, hu⟩ :=
    exists_multipliers_graded q m (by omega) τ hτ

  have hDmod : (d + 1) % m = 1 := by
    rw [Nat.add_mod, hdmod, zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hm

  have hnextmod : (q * (d + 1)) % m = 1 := by
    rw [Nat.mul_mod, hqmod, hDmod, one_mul]
    exact Nat.mod_eq_of_lt hm

  have hdeq : d = m * (d / m) := by
    calc
      d = d % m + m * (d / m) :=
        (Nat.mod_add_div d m).symm
      _ = m * (d / m) := by rw [hdmod, zero_add]

  have hdphase : ω ^ d = 1 := by
    calc
      ω ^ d = ω ^ (m * (d / m)) :=
        congrArg (fun n : ℕ => ω ^ n) hdeq
      _ = 1 := by rw [pow_mul, hωm, one_pow]

  have hqdphase : ω ^ (q * d) = 1 := by
    rw [Nat.mul_comm q d, pow_mul, hdphase, one_pow]

  have hnewx0 :
      (sing (0 : Fin (d + 1)) x0 : Pw d K) ≠ 0 := by
    intro hz
    have hz' := congrArg (fun v : Pw d K => ‖v‖) hz
    rw [norm_sing, norm_zero] at hz'
    exact hx0 (norm_eq_zero.mp hz')

  have hη0 : ((τ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
  have hη : ‖((τ : ℝ) : ℂ)‖ ≤ τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  obtain ⟨R, hRterm, hRgrade, hcoupling, hR⟩ :=
    IPSG1B2.exists_S_graded
      t q d ht hq hd1 u hu (τ : ℂ) hη0
      Z ω hωq hgrade x0 hx0 hcyc he
  obtain ⟨ε, hε0, hε⟩ := step_eps R hτ
  obtain ⟨hblock, hpow, hcycS, hSgrade⟩ := hR ε hε0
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

  have hnextphase : ω ^ (q * (d + 1) - 1) = 1 := by
    rw [← hindex, pow_add, hωq, hqdphase, one_mul]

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
  refine ⟨d, hd, by omega, hdmod, S, μ, hμ,
    hblock, hterminal, ha, hS1, hreach,
    (fun Ap Am hAp hAm => ?_),
    hnextmod, hnextphase,
    slotGrade_norm d ω Z hωnorm hZnorm,
    slotGrade_order d m ω Z hωm hZm,
    hnewx0, hcycS,
    slotGrade_sing_zero d ω Z x0 he,
    hSgrade,
    slotGrade_Vmap d hd1 ω hdphase Z⟩
  exact split hd1 t ht1 u hu0 hul τ hτ1 hur (τ : ℂ) hη S ha hS1 hq hε0 hpow (Lconst t)
    (Lconst_spec t) Ap Am hAp hAm

#check lemma2_graded_witnessed
#print axioms lemma2_graded_witnessed

end IPSG1C
