/-
Derived from Minimal/Construction.lean.
Copyright (c) 2026 Anthropic, PBC.
Original source licensed under Apache-2.0.
Modified to preserve terminal-power estimates.
-/

import IPSQ4A
import IPSQ1

open Polynomial Module
open IspMinimal
open scoped InnerProductSpace

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

namespace IPSQ4B

structure WitnessLink (n : ℕ) (a b : Level) where
  V : a.K →ₗᵢ[ℂ] b.K
  Vm : b.K →L[ℂ] a.K
  Vp : b.K →L[ℂ] a.K
  τ_half : b.τ ≤ a.τ / 2
  γ_le : 24 * Lconst a.T * b.τ ≤ (1 / 2) ^ (n + 3) * a.μmin
  μmin_eq : b.μmin = min a.μmin b.μ
  inter : ∀ v : a.K, ‖b.T (V v) - V (a.T v)‖ ≤ b.τ * ‖v‖
  aeval_le : ∀ p : ℂ[X], ‖aeval b.T p‖ ≤ ‖aeval a.T p‖ + ell p * b.τ
  Vm_V : ∀ v : a.K, Vm (V v) = v
  Vp_V : ∀ v : a.K, Vp (V v) = v
  pyth : ∀ v : b.K, (‖Vm v‖ ^ 2 + ‖Vp v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2
  reach : ∀ v w : b.K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vm v‖ → 1 / 2 ≤ ‖Vp w‖ →
    ∃ A ∈ I1 b.T, b.μ ≤ (⟪w, A v⟫_ℂ).re
  split : ∀ Ap Am : a.K →L[ℂ] a.K, Ap ∈ I1 a.T → Am ∈ I1 a.T →
    ∃ G ∈ I1 b.T, ∀ v w : b.K,
      ‖⟪w, G v⟫_ℂ - (⟪Vp w, Ap (Vp v)⟫_ℂ + ⟪Vm w, Am (Vm v)⟫_ℂ) / 2‖
        ≤ 24 * Lconst a.T * b.τ * ‖v‖ * ‖w‖
  rank_lt : finrank ℂ a.K < finrank ℂ b.K
  slots : ℕ
  slots_ge : 2 * a.q + 1 ≤ slots
  dim_eq : b.q = a.q * slots
  terminal_le :
    ‖b.T ^ (b.q - 1)‖ ≤
      (‖a.T ^ (a.q - 1)‖ * b.τ) ^
        (slots - 1) * ‖a.T ^ (a.q - 1)‖

/-- Paper, §4: "Given the block (K_n, T_n) … choose … τ_{n+1} … then, by Lemma 3.2, K_{n+1} = K_n^D,
T_{n+1} = S, µ_{n+1} = µ. The hypothesis of Lemma 3.2 holds at each step by induction." -/
theorem exists_next_witnessed (a : Level) (n : ℕ) : Nonempty (Σ b : Level, WitnessLink n a b) := by
  have hL := one_le_Lconst a.T
  have hτ := a.τ_pos
  have hμ := a.μmin_pos
  -- "choose … 0 < τ_{n+1} ≤ τ_n/2 with 24 L_n τ_{n+1} ≤ 2^{−n−3} min(µ_0..µ_n)"
  set τ' : ℝ := min (a.τ / 2) ((1 / 2) ^ (n + 3) * a.μmin / (24 * Lconst a.T)) with hτ'
  have hτ'0 : 0 < τ' := lt_min (by positivity) (by positivity)
  have hτ'1 : τ' ≤ a.τ / 2 := min_le_left _ _
  have hτ'2 : 24 * Lconst a.T * τ' ≤ (1 / 2) ^ (n + 3) * a.μmin := by
    have := min_le_right (a.τ / 2) ((1 / 2) ^ (n + 3) * a.μmin / (24 * Lconst a.T))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hn : ‖a.T‖ + τ' ≤ 1 := by linarith [a.norm_T]
  -- Lemma 3.2
  obtain ⟨d, hd, hd2, S, μ', hμ', hblock,
    hterminal, ha, hS1, hreach, hsplit⟩ :=
    IPSQ4A.lemma2_witnessed
      a.T a.q a.block a.one_le_q τ' hτ'0 hn
  have hd1 : 1 ≤ d := by omega
  have ht1 : ‖a.T‖ ≤ 1 := by linarith
  have hx1 : ‖lift d a.T‖ ≤ 1 := (norm_lift_le _).trans ht1
  let b : Level :=
    { K := Pw d a.K, T := S, q := a.q * (d + 1), one_le_q := by nlinarith [a.one_le_q]
      block := hblock, τ := τ', μ := μ', μmin := min a.μmin μ', τ_pos := hτ'0, μ_pos := hμ'
      μmin_pos := lt_min hμ hμ', μmin_le := min_le_right _ _
      norm_T := by
        have := norm_le_norm_add_norm_sub' S (lift d a.T)
        have := norm_lift_le (d := d) a.T
        linarith [a.norm_T] }
  refine ⟨⟨b, ⟨⟨(Vmap d a.K).toLinearMap, norm_Vmap hd1⟩, Vminus d a.K, Vplus d a.K, hτ'1, hτ'2, rfl,
    ?_, ?_, ?_, ?_, ?_, hreach, ?_, ?_,
    d + 1, by omega, rfl, ?_⟩⟩⟩
  · -- inter: ‖S(Vb) − V(Tb)‖ = ‖(S − T⊗1)(Vb)‖ ≤ τ‖b‖
    intro v
    change ‖S (Vmap d a.K v) - Vmap d a.K (a.T v)‖ ≤ τ' * ‖v‖
    rw [← lift_Vmap, ← sub_apply]
    refine ((S - lift d a.T).le_opNorm _).trans ?_
    rw [norm_Vmap hd1]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  · -- aeval_le: ‖p(S)‖ ≤ ‖p(T ⊗ 1)‖ + ell p ‖S − T ⊗ 1‖
    intro p
    have h1 := norm_le_norm_add_norm_sub' (aeval S p) (aeval (lift d a.T) p)
    have h2 := norm_aeval_sub_le S (lift d a.T) hS1 hx1 p
    have h3 : ‖aeval (lift d a.T) p‖ ≤ ‖aeval a.T p‖ := by
      rw [aeval_lift]; exact norm_lift_le _
    have h4 := mul_le_mul_of_nonneg_left ha (ell_nonneg p)
    change ‖aeval S p‖ ≤ ‖aeval a.T p‖ + ell p * τ'
    linarith
  · exact fun v => Vminus_Vmap hd1 v
  · exact fun v => Vplus_Vmap hd1 v
  · exact fun v => pyth_V hd1 v
  · -- split, in bilinear form
    intro Ap Am hAp hAm
    obtain ⟨G, hG, hGn⟩ := hsplit Ap Am hAp hAm
    refine ⟨G, hG, fun v w => ?_⟩
    change ‖⟪w, G v⟫_ℂ - (⟪Vplus d a.K w, Ap (Vplus d a.K v)⟫_ℂ +
      ⟪Vminus d a.K w, Am (Vminus d a.K v)⟫_ℂ) / 2‖ ≤ 24 * Lconst a.T * τ' * ‖v‖ * ‖w‖
    rw [← inner_sepOp_V hd1, ← inner_sub_right, ← sub_apply]
    refine (norm_inner_le_norm _ _).trans ?_
    have := (G - sepOp d Ap Am).le_opNorm v
    have h2 : ‖G - sepOp d Ap Am‖ * ‖v‖ ≤ 24 * Lconst a.T * τ' * ‖v‖ :=
      mul_le_mul_of_nonneg_right hGn (norm_nonneg _)
    nlinarith [norm_nonneg w, norm_nonneg v]
  · -- rank
    change finrank ℂ a.K < finrank ℂ (Pw d a.K)
    rw [finrank_Pw, a.block.finrank_eq]
    nlinarith [a.one_le_q]
  · -- Preserve the terminal-power estimate.
    change
      ‖S ^ (a.q * (d + 1) - 1)‖ ≤
        (‖a.T ^ (a.q - 1)‖ * τ') ^
          (d + 1 - 1) *
            ‖a.T ^ (a.q - 1)‖
    simpa using hterminal

/-- The levels, by recursion with choice. -/
def wLevelSeq : ℕ → Level
  | 0 => baseLevel
  | n + 1 => (Classical.choice (exists_next_witnessed (wLevelSeq n) n)).1

/-- The links between consecutive levels. -/
def wLinkSeq (n : ℕ) : WitnessLink n (wLevelSeq n) (wLevelSeq (n + 1)) :=
  (Classical.choice (exists_next_witnessed (wLevelSeq n) n)).2

theorem w_μmin_le_μ (k n : ℕ) (h : k ≤ n) : (wLevelSeq n).μmin ≤ (wLevelSeq k).μ := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp h
    exact (wLevelSeq 0).μmin_le
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h1 | rfl
    · have : (wLevelSeq (n + 1)).μmin = min (wLevelSeq n).μmin (wLevelSeq (n + 1)).μ :=
        (wLinkSeq n).μmin_eq
      rw [this]
      exact (min_le_left _ _).trans (ih (Nat.lt_succ_iff.mp h1))
    · exact (wLevelSeq (n + 1)).μmin_le

/-- **The Construction** of the paper, packaged as a `Tower` (see `Minimal/Tower.lean`). -/
def wTower : Tower where
  K := fun n => (wLevelSeq n).K
  T := fun n => (wLevelSeq n).T
  V := fun n => (wLinkSeq n).V
  Vm := fun n => (wLinkSeq n).Vm
  Vp := fun n => (wLinkSeq n).Vp
  τ := fun n => (wLevelSeq n).τ
  μ := fun n => (wLevelSeq n).μ
  τ_pos := fun n => (wLevelSeq n).τ_pos
  μ_pos := fun n => (wLevelSeq n).μ_pos
  τ_zero := rfl
  μ_zero := rfl
  τ_half := fun n => (wLinkSeq n).τ_half
  γ_le := fun n k hk => (wLinkSeq n).γ_le.trans
    (mul_le_mul_of_nonneg_left (w_μmin_le_μ k n hk) (by positivity))
  norm_T := fun n => by
    have := (wLevelSeq n).norm_T
    have := (wLinkSeq n).τ_half
    have := (wLevelSeq (n + 1)).τ_pos
    linarith
  inter := fun n => (wLinkSeq n).inter
  aeval_le := fun n => (wLinkSeq n).aeval_le
  Vm_V := fun n => (wLinkSeq n).Vm_V
  Vp_V := fun n => (wLinkSeq n).Vp_V
  pyth := fun n => (wLinkSeq n).pyth
  reach := fun n => (wLinkSeq n).reach
  split := fun n => (wLinkSeq n).split
  rank_lt := fun n => (wLinkSeq n).rank_lt

theorem exists_witness_tower : Nonempty Tower := ⟨wTower⟩


def terminalNorm (n : ℕ) : ℝ :=
  ‖(wLevelSeq n).T ^ ((wLevelSeq n).q - 1)‖

def wSlots (n : ℕ) : ℕ :=
  (wLinkSeq n).slots

theorem witness_dimension_step (n : ℕ) :
    2 * (wLevelSeq n).q + 1 ≤ wSlots n ∧
    (wLevelSeq (n + 1)).q =
      (wLevelSeq n).q * wSlots n :=
  ⟨(wLinkSeq n).slots_ge,
    (wLinkSeq n).dim_eq⟩

theorem witness_terminal_step (n : ℕ) :
    terminalNorm (n + 1) ≤
      (terminalNorm n * wTower.τ (n + 1)) ^
        (wSlots n - 1) * terminalNorm n :=
  (wLinkSeq n).terminal_le

theorem witness_limit_power_bound
    (J : ∀ n, wTower.K n →ₗᵢ[ℂ] ℓ2)
    (T : ℓ2 →L[ℂ] ℓ2)
    (hT : wTower.IsLimit J T)
    (n : ℕ) :
    ‖T ^ (wLevelSeq n).q‖ ≤
      2 * ((wLevelSeq n).q : ℝ) *
        wTower.τ (n + 1) := by
  have hnil :
      (wTower.T n) ^ (wLevelSeq n).q = 0 :=
    (wLevelSeq n).block.pow_eq_zero
  have h := hT.aeval_norm n
    ((X : ℂ[X]) ^ (wLevelSeq n).q)
  simpa only [map_pow, aeval_X, hnil,
    norm_zero, zero_add, IPSQ1.ell_X_pow,
    mul_assoc] using h

theorem witness_schedule_bound (n : ℕ) :
    24 * Lconst (wTower.T n) *
      wTower.τ (n + 1) ≤
      (1 / 2 : ℝ) ^ (n + 3) := by
  simpa only [wTower.μ_zero, mul_one] using
    wTower.γ_le n 0 (Nat.zero_le n)

#print axioms exists_next_witnessed
#print axioms wTower
#print axioms exists_witness_tower
#print axioms witness_dimension_step
#print axioms witness_terminal_step
#print axioms witness_limit_power_bound
#print axioms witness_schedule_bound

end IPSQ4B
