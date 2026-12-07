/-
Derived from Minimal/Construction.lean.
Copyright (c) 2026 Anthropic, PBC.
Original source licensed under Apache-2.0.
Modified to preserve terminal-power estimates and prescribed finite grading.
IPS G2a: graded level and link data, recursive tower.
-/

import IPSQ4B
import IPSG1C
import IPSQ1

open Polynomial Module
open IspMinimal
open scoped InnerProductSpace

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

namespace IPSG2A

open IPSG1B1

structure GradeSpec where
  m : ℕ
  hm : 1 < m
  ω : ℂ
  phase : ω ^ m = 1
  norm_phase : ‖ω‖ = 1

structure GLevel (c : GradeSpec) where
  level : Level
  qmod : level.q % c.m = 1
  qphase : c.ω ^ (level.q - 1) = 1
  Z : level.K →L[ℂ] level.K
  Znorm : ∀ v : level.K, ‖Z v‖ = ‖v‖
  Zorder : Z ^ c.m = 1
  e : level.K
  ene : e ≠ 0
  cyclic : ∀ ξ : level.K, ∃ f : ℂ[X], aeval level.T f e = ξ
  fixed : Z e = e
  grade : ∀ v : level.K, Z (level.T v) = c.ω • level.T (Z v)

structure GLink (c : GradeSpec) (n : ℕ) (a b : GLevel c) where
  witness : IPSQ4B.WitnessLink n a.level b.level
  grade_inter : ∀ v : a.level.K, b.Z (witness.V v) = witness.V (a.Z v)

def gBase (c : GradeSpec) : GLevel c where
  level := baseLevel
  qmod := by
    change 1 % c.m = 1
    exact Nat.mod_eq_of_lt c.hm
  qphase := by change c.ω ^ (1 - 1) = 1; simp
  Z := 1
  Znorm := by intro v; rfl
  Zorder := by simp
  e := (1 : ℂ)
  ene := by change (1 : ℂ) ≠ 0; exact one_ne_zero
  cyclic := by
    intro ξ
    change ℂ at ξ
    change ∃ f : ℂ[X], aeval (0 : ℂ →L[ℂ] ℂ) f (1 : ℂ) = ξ
    refine ⟨C ξ, ?_⟩
    rw [aeval_C, Algebra.algebraMap_eq_smul_one]
    change ξ * (1 : ℂ) = ξ
    exact mul_one ξ
  fixed := by rfl
  grade := by
    intro v
    change (0 : ℂ) = c.ω • (0 : ℂ)
    exact (smul_zero c.ω).symm

theorem exists_next_graded (c : GradeSpec) (ga : GLevel c) (n : ℕ) :
    Nonempty (Σ gb : GLevel c, GLink c n ga gb) := by
  let a := ga.level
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
  obtain ⟨d, hd, hd2, hdmod, S, μ', hμ', hblock,
    hterminal, ha, hS1, hreach, hsplit,
    hnextmod, hnextphase, hZnorm, hZorder, hene, hcyclic, hfixed,
    hgrade, hcompat⟩ :=
    IPSG1C.lemma2_graded_witnessed
      a.T a.q a.block a.one_le_q τ' hτ'0 hn
      c.m c.hm ga.qmod c.ω c.phase c.norm_phase ga.qphase
      ga.Z ga.Znorm ga.Zorder ga.grade ga.e ga.ene ga.cyclic ga.fixed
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
  let gb : GLevel c :=
    { level := b, qmod := hnextmod, qphase := hnextphase,
      Z := slotGrade d c.ω ga.Z, Znorm := hZnorm, Zorder := hZorder,
      e := sing 0 ga.e, ene := hene, cyclic := hcyclic,
      fixed := hfixed, grade := hgrade }
  let hw : IPSQ4B.WitnessLink n a b := by
    refine ⟨⟨(Vmap d a.K).toLinearMap, norm_Vmap hd1⟩, Vminus d a.K, Vplus d a.K, hτ'1, hτ'2, rfl,
      ?_, ?_, ?_, ?_, ?_, hreach, ?_, ?_,
      d + 1, by omega, rfl, ?_⟩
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

  exact ⟨⟨gb, ⟨hw, hcompat⟩⟩⟩

def gLevelSeq (c : GradeSpec) : ℕ → GLevel c
  | 0 => gBase c
  | n + 1 => (Classical.choice (exists_next_graded c (gLevelSeq c n) n)).1

def gLinkSeq (c : GradeSpec) (n : ℕ) : GLink c n (gLevelSeq c n) (gLevelSeq c (n + 1)) :=
  (Classical.choice (exists_next_graded c (gLevelSeq c n) n)).2

def wLevelSeq (c : GradeSpec) (n : ℕ) : Level := (gLevelSeq c n).level

def wLinkSeq (c : GradeSpec) (n : ℕ) : IPSQ4B.WitnessLink n (wLevelSeq c n) (wLevelSeq c (n + 1)) :=
  (gLinkSeq c n).witness

variable (c : GradeSpec)

theorem w_μmin_le_μ (k n : ℕ) (h : k ≤ n) : (wLevelSeq c n).μmin ≤ (wLevelSeq c k).μ := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp h
    exact (wLevelSeq c 0).μmin_le
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h1 | rfl
    · have : (wLevelSeq c (n + 1)).μmin = min (wLevelSeq c n).μmin (wLevelSeq c (n + 1)).μ :=
        (wLinkSeq c n).μmin_eq
      rw [this]
      exact (min_le_left _ _).trans (ih (Nat.lt_succ_iff.mp h1))
    · exact (wLevelSeq c (n + 1)).μmin_le

/-- **The Construction** of the paper, packaged as a `Tower` (see `Minimal/Tower.lean`). -/
def wTower : Tower where
  K := fun n => (wLevelSeq c n).K
  T := fun n => (wLevelSeq c n).T
  V := fun n => (wLinkSeq c n).V
  Vm := fun n => (wLinkSeq c n).Vm
  Vp := fun n => (wLinkSeq c n).Vp
  τ := fun n => (wLevelSeq c n).τ
  μ := fun n => (wLevelSeq c n).μ
  τ_pos := fun n => (wLevelSeq c n).τ_pos
  μ_pos := fun n => (wLevelSeq c n).μ_pos
  τ_zero := rfl
  μ_zero := rfl
  τ_half := fun n => (wLinkSeq c n).τ_half
  γ_le := fun n k hk => (wLinkSeq c n).γ_le.trans
    (mul_le_mul_of_nonneg_left (w_μmin_le_μ c k n hk) (by positivity))
  norm_T := fun n => by
    have := (wLevelSeq c n).norm_T
    have := (wLinkSeq c n).τ_half
    have := (wLevelSeq c (n + 1)).τ_pos
    linarith
  inter := fun n => (wLinkSeq c n).inter
  aeval_le := fun n => (wLinkSeq c n).aeval_le
  Vm_V := fun n => (wLinkSeq c n).Vm_V
  Vp_V := fun n => (wLinkSeq c n).Vp_V
  pyth := fun n => (wLinkSeq c n).pyth
  reach := fun n => (wLinkSeq c n).reach
  split := fun n => (wLinkSeq c n).split
  rank_lt := fun n => (wLinkSeq c n).rank_lt


def terminalNorm (n : ℕ) : ℝ :=
  ‖(wLevelSeq c n).T ^ ((wLevelSeq c n).q - 1)‖

def wSlots (n : ℕ) : ℕ :=
  (wLinkSeq c n).slots

theorem witness_dimension_step (n : ℕ) :
    2 * (wLevelSeq c n).q + 1 ≤ wSlots c n ∧
    (wLevelSeq c (n + 1)).q =
      (wLevelSeq c n).q * wSlots c n :=
  ⟨(wLinkSeq c n).slots_ge,
    (wLinkSeq c n).dim_eq⟩

theorem witness_terminal_step (n : ℕ) :
    terminalNorm c (n + 1) ≤
      (terminalNorm c n * (wTower c).τ (n + 1)) ^
        (wSlots c n - 1) * terminalNorm c n :=
  (wLinkSeq c n).terminal_le

theorem witness_limit_power_bound
    (J : ∀ n, (wTower c).K n →ₗᵢ[ℂ] ℓ2)
    (T : ℓ2 →L[ℂ] ℓ2)
    (hT : (wTower c).IsLimit J T)
    (n : ℕ) :
    ‖T ^ (wLevelSeq c n).q‖ ≤
      2 * ((wLevelSeq c n).q : ℝ) *
        (wTower c).τ (n + 1) := by
  have hnil :
      ((wTower c).T n) ^ (wLevelSeq c n).q = 0 :=
    (wLevelSeq c n).block.pow_eq_zero
  have h := hT.aeval_norm n
    ((X : ℂ[X]) ^ (wLevelSeq c n).q)
  simpa only [map_pow, aeval_X, hnil,
    norm_zero, zero_add, IPSQ1.ell_X_pow,
    mul_assoc] using h

theorem witness_schedule_bound (n : ℕ) :
    24 * Lconst ((wTower c).T n) *
      (wTower c).τ (n + 1) ≤
      (1 / 2 : ℝ) ^ (n + 3) := by
  simpa only [(wTower c).μ_zero, mul_one] using
    (wTower c).γ_le n 0 (Nat.zero_le n)

theorem graded_link_inter (n : ℕ) (v : (wTower c).K n) :
    (gLevelSeq c (n + 1)).Z ((wTower c).V n v) =
      (wTower c).V n ((gLevelSeq c n).Z v) :=
  (gLinkSeq c n).grade_inter v


end IPSG2A

#check IPSG2A.gBase
#check IPSG2A.exists_next_graded
#check IPSG2A.wTower
#check IPSG2A.witness_terminal_step
#check IPSG2A.graded_link_inter

#print axioms IPSG2A.GradeSpec
#print axioms IPSG2A.GLevel
#print axioms IPSG2A.GLink
#print axioms IPSG2A.gBase
#print axioms IPSG2A.exists_next_graded
#print axioms IPSG2A.gLevelSeq
#print axioms IPSG2A.gLinkSeq
#print axioms IPSG2A.wLevelSeq
#print axioms IPSG2A.wLinkSeq
#print axioms IPSG2A.w_μmin_le_μ
#print axioms IPSG2A.wTower
#print axioms IPSG2A.terminalNorm
#print axioms IPSG2A.wSlots
#print axioms IPSG2A.witness_dimension_step
#print axioms IPSG2A.witness_terminal_step
#print axioms IPSG2A.witness_limit_power_bound
#print axioms IPSG2A.witness_schedule_bound
#print axioms IPSG2A.graded_link_inter
