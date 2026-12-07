/-
IPS G2c: graded quantitative decay and combined existence.
Adapts accepted IPSQ5 and IPSQ6 proofs to IPSG2A and IPSG2B.
Original Anthropic construction: Apache-2.0; LICENSE and NOTICE retained.
-/
import IPSG2B
import IPSQ2
import Mathlib.Analysis.Normed.Algebra.Spectrum

open Polynomial Module Filter
open IspMinimal IPSG2A
open scoped Topology

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

namespace IPSG2C

variable (c : GradeSpec)

def dimN (n : ℕ) : ℕ :=
  ((wLevelSeq c) n).q

theorem dim_positive (n : ℕ) :
    1 ≤ (dimN c) n :=
  ((wLevelSeq c) n).one_le_q

theorem dim_zero : (dimN c) 0 = 1 := rfl

theorem dim_step (n : ℕ) :
    (dimN c) (n + 1) = (dimN c) n * (wSlots c) n :=
  ((witness_dimension_step c) n).2

theorem slots_lower (n : ℕ) :
    2 * (dimN c) n + 1 ≤ (wSlots c) n :=
  ((witness_dimension_step c) n).1

theorem dim_ge_three (n : ℕ) :
    3 ≤ (dimN c) (n + 1) := by
  have hq := (dim_positive c) n
  have hD := (slots_lower c) n
  have hD3 : 3 ≤ (wSlots c) n := by omega
  rw [(dim_step c)]
  have h := Nat.mul_le_mul hq hD3
  simpa using h

theorem terminal_zero :
    (terminalNorm c) 0 = 1 := by
  change ‖(0 : ℂ →L[ℂ] ℂ) ^ (0 : ℕ)‖ = 1
  rw [pow_zero]
  exact ContinuousLinearMap.norm_id

theorem terminal_pos (n : ℕ) :
    0 < (terminalNorm c) n := by
  unfold IPSG2A.terminalNorm
  apply norm_pos_iff.mpr
  exact IPSQ2.block_power_ne_zero
    ((wLevelSeq c) n).T
    ((wLevelSeq c) n).q
    (((wLevelSeq c) n).q - 1)
    ((wLevelSeq c) n).block
    (by have := ((wLevelSeq c) n).one_le_q; omega)

-- Q5.1: derive the usable budget inequality
-- directly from the original Lconst schedule.

theorem budget_controls_terminal
    (n : ℕ)
    (hn : 1 ≤ n) :
    2 * ((dimN c) n : ℝ) *
      (wTower c).τ (n + 1) ≤ (terminalNorm c) n := by

  have hd : 3 ≤ (dimN c) n := by
    obtain ⟨j, rfl⟩ :
        ∃ j : ℕ, n = j + 1 :=
      ⟨n - 1, by omega⟩
    exact (dim_ge_three c) j

  have hc :=
    IPSQ2.Lconst_power_lower
      ((wLevelSeq c) n).T
      ((dimN c) n)
      ((dimN c) n - 1)
      ((wLevelSeq c) n).block
      (by omega)
      (by omega)

  have hcast :
      (((dimN c) n - 1 : ℕ) : ℝ) =
        ((dimN c) n : ℝ) - 1 := by
    rw [Nat.cast_sub ((dim_positive c) n)]
    norm_num

  rw [hcast] at hc

  have hcoeff :
      ((dimN c) n : ℝ) - 2 ≤
        Lconst ((wTower c).T n) *
          (terminalNorm c) n := by
    change
      ((dimN c) n : ℝ) - 2 ≤
        Lconst ((wLevelSeq c) n).T *
          ‖((wLevelSeq c) n).T ^
            ((dimN c) n - 1)‖
    linarith only [hc]

  have hτ := (wTower c).τ_pos (n + 1)
  have hh := (terminal_pos c) n

  have hb :=
    IPSQ2.terminal_budget
      (Lconst ((wTower c).T n))
      ((terminalNorm c) n)
      ((wTower c).τ (n + 1))
      ((1 / 2 : ℝ) ^ (n + 3))
      (((dimN c) n : ℝ) - 2)
      hh hτ.le hcoeff
      ((witness_schedule_bound c) n)

  have hgeom :
      (1 / 2 : ℝ) ^ (n + 3) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)

  have hsmall :=
    mul_le_mul_of_nonneg_right hgeom hh.le

  have hdR : (3 : ℝ) ≤ ((dimN c) n : ℝ) := by
    exact_mod_cast hd

  have hcompare :=
    mul_nonneg
      (show
        0 ≤ 24 * (((dimN c) n : ℝ) - 2)
          - 2 * ((dimN c) n : ℝ) by
            linarith)
      hτ.le

  nlinarith only [hb, hsmall, hcompare]

-- Q5.2: the coupling allowance is
-- bounded by the preceding terminal norm.

theorem tau_le_terminal
    (n : ℕ)
    (hn : 1 ≤ n) :
    (wTower c).τ (n + 1) ≤ (terminalNorm c) n := by

  have hd : (1 : ℝ) ≤ ((dimN c) n : ℝ) := by
    exact_mod_cast (dim_positive c) n

  have hτ := (wTower c).τ_pos (n + 1)

  have hc :=
    mul_nonneg
      (show 0 ≤ 2 * ((dimN c) n : ℝ) - 1 by
        linarith)
      hτ.le

  have hb := (budget_controls_terminal c) n hn

  nlinarith only [hc, hb]

-- Q5.3: combine the witnessed construction
-- with the budget inequality.

theorem terminal_recurrence
    (n : ℕ)
    (hn : 1 ≤ n) :
    (terminalNorm c) (n + 1) ≤
      (terminalNorm c) n ^
        (2 * ((wSlots c) n - 1) + 1) := by

  have hh := (terminal_pos c) n
  have hτ := (wTower c).τ_pos (n + 1)

  have hb :
      (terminalNorm c) n * (wTower c).τ (n + 1)
        ≤ (terminalNorm c) n * (terminalNorm c) n :=
    mul_le_mul_of_nonneg_left
      ((tau_le_terminal c) n hn) hh.le

  have hp :=
    pow_le_pow_left₀
      (mul_nonneg hh.le hτ.le)
      hb ((wSlots c) n - 1)

  calc
    (terminalNorm c) (n + 1) ≤
        ((terminalNorm c) n *
          (wTower c).τ (n + 1)) ^
          ((wSlots c) n - 1) *
            (terminalNorm c) n :=
              (witness_terminal_step c) n
    _ ≤
        ((terminalNorm c) n * (terminalNorm c) n) ^
          ((wSlots c) n - 1) *
            (terminalNorm c) n :=
              mul_le_mul_of_nonneg_right
                hp hh.le
    _ = _ := by
          rw [← pow_two, ← pow_mul, pow_succ]

-- Q5.4: base case.
-- The original schedule gives tau_1 <= 1/192.
-- The weaker bound 1/32 is sufficient here.

theorem first_terminal_bound :
    (terminalNorm c) 1 ≤
      (1 / 2 : ℝ) ^ (3 * (dimN c) 1) := by

  have hb := (witness_schedule_bound c) 0
  have hL := one_le_Lconst ((wTower c).T 0)
  have hτ := (wTower c).τ_pos 1

  have hprod :=
    mul_nonneg
      (sub_nonneg.mpr hL) hτ.le

  have ht :
      (wTower c).τ 1 ≤ (1 / 2 : ℝ) ^ 5 := by
    norm_num at hb ⊢
    nlinarith only [hb, hprod]

  have hD : 3 ≤ (wSlots c) 0 := by
    have h := (slots_lower c) 0
    rw [(dim_zero c)] at h
    omega

  have hd : (dimN c) 1 = (wSlots c) 0 := by
    have h := (dim_step c) 0
    rw [(dim_zero c), one_mul] at h
    exact h

  have hs := (witness_terminal_step c) 0
  rw [(terminal_zero c), one_mul, mul_one] at hs

  have hp :=
    pow_le_pow_left₀ hτ.le ht ((wSlots c) 0 - 1)

  have he :
      3 * (dimN c) 1 ≤ 5 * ((wSlots c) 0 - 1) := by
    rw [hd]
    omega

  calc
    (terminalNorm c) 1 ≤
        (wTower c).τ 1 ^ ((wSlots c) 0 - 1) := hs
    _ ≤ ((1 / 2 : ℝ) ^ 5) ^
        ((wSlots c) 0 - 1) := hp
    _ = (1 / 2 : ℝ) ^
        (5 * ((wSlots c) 0 - 1)) := by
          rw [pow_mul]
    _ ≤ _ :=
          pow_right_anti₀
            (by norm_num) (by norm_num) he

-- Q5.5: elementary exponent arithmetic.
-- This is a weaker but sufficient alternative
-- to the fractional-root exponent argument.

theorem integer_exponent_growth
    (n D q : ℕ)
    (hD : 3 ≤ D) :
    (n + 3) * (q * D) ≤
      ((n + 2) * q) * (2 * (D - 1) + 1) := by

  obtain ⟨s, rfl⟩ : ∃ s : ℕ, D = s + 1 :=
    ⟨D - 1, by omega⟩

  have hs : 1 ≤ s := by omega

  have hp : 1 ≤ (n + 1) * s := by
    have h := Nat.mul_le_mul
      (show 1 ≤ n + 1 by omega) hs
    simpa using h

  have he :
      (n + 3) * (s + 1) ≤
        (n + 2) * (2 * s + 1) := by
    nlinarith only [hp]

  have hh := Nat.mul_le_mul_right q he

  rw [Nat.add_sub_cancel]

  simpa only [
    Nat.mul_assoc,
    Nat.mul_left_comm,
    Nat.mul_comm
  ] using hh

-- Q5.6: uniform terminal-power decay.
-- No real-valued exponents are needed.

theorem terminal_geometric_bound
    (n : ℕ)
    (hn : 1 ≤ n) :
    (terminalNorm c) n ≤
      (1 / 2 : ℝ) ^ ((n + 2) * (dimN c) n) := by

  induction n, hn using Nat.le_induction with
  | base =>
      exact (first_terminal_bound c)
  | succ n hn ih =>
      have hh := (terminal_pos c) n

      have hD : 3 ≤ (wSlots c) n := by
        have h := (slots_lower c) n
        have hq := (dim_positive c) n
        omega

      have hp :=
        pow_le_pow_left₀ hh.le ih
          (2 * ((wSlots c) n - 1) + 1)

      have he :
          (n + 1 + 2) * (dimN c) (n + 1) ≤
            ((n + 2) * (dimN c) n) *
              (2 * ((wSlots c) n - 1) + 1) := by
        rw [(dim_step c)]
        exact integer_exponent_growth
          n ((wSlots c) n) ((dimN c) n) hD

      calc
        (terminalNorm c) (n + 1) ≤
            (terminalNorm c) n ^
              (2 * ((wSlots c) n - 1) + 1) :=
                (terminal_recurrence c) n hn
        _ ≤
            ((1 / 2 : ℝ) ^
              ((n + 2) * (dimN c) n)) ^
              (2 * ((wSlots c) n - 1) + 1) := hp
        _ = (1 / 2 : ℝ) ^
              (((n + 2) * (dimN c) n) *
                (2 * ((wSlots c) n - 1) + 1)) := by
                  exact
                    (pow_mul (1 / 2 : ℝ)
                      ((n + 2) * (dimN c) n)
                      (2 * ((wSlots c) n - 1) + 1)).symm
        _ ≤ _ :=
              pow_right_anti₀
                (by norm_num)
                (by norm_num) he

-- Q5.7: transfer terminal decay to
-- the infinite-dimensional limit.

theorem limit_geometric_bound
    (J : ∀ n, (wTower c).K n →ₗᵢ[ℂ] ℓ2)
    (T : ℓ2 →L[ℂ] ℓ2)
    (hT : (wTower c).IsLimit J T)
    (n : ℕ)
    (hn : 1 ≤ n) :
    ‖T ^ (dimN c) n‖ ≤
      (1 / 2 : ℝ) ^ ((n + 2) * (dimN c) n) := by

  calc
    ‖T ^ (dimN c) n‖ ≤
        2 * ((dimN c) n : ℝ) *
          (wTower c).τ (n + 1) :=
            (witness_limit_power_bound c) J T hT n
    _ ≤ (terminalNorm c) n :=
          (budget_controls_terminal c) n hn
    _ ≤ _ :=
          (terminal_geometric_bound c) n hn

-- Q5.8: every spectral value is bounded
-- by an arbitrarily small geometric term.

theorem spectral_value_bound
    (J : ∀ n, (wTower c).K n →ₗᵢ[ℂ] ℓ2)
    (T : ℓ2 →L[ℂ] ℓ2)
    (hT : (wTower c).IsLimit J T)
    (z : ℂ)
    (hz : z ∈ spectrum ℂ T)
    (n : ℕ)
    (hn : 1 ≤ n) :
    ‖z‖ ≤ (1 / 2 : ℝ) ^ (n + 2) := by

  have hs :=
    spectrum.pow_mem_pow T ((dimN c) n) hz

  have hone :
      ‖(1 : ℓ2 →L[ℂ] ℓ2)‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le

  have hnorm :
      ‖z ^ (dimN c) n‖ ≤ ‖T ^ (dimN c) n‖ := by
    calc
      _ ≤ ‖T ^ (dimN c) n‖ *
          ‖(1 : ℓ2 →L[ℂ] ℓ2)‖ :=
            spectrum.norm_le_norm_mul_of_mem hs
      _ ≤ ‖T ^ (dimN c) n‖ * 1 :=
            mul_le_mul_of_nonneg_left hone
              (ContinuousLinearMap.opNorm_nonneg
                (T ^ (dimN c) n))
      _ = _ := mul_one _

  rw [norm_pow] at hnorm

  have hb := hnorm.trans
    ((limit_geometric_bound c) J T hT n hn)

  rw [pow_mul] at hb

  have hq : (dimN c) n ≠ 0 := by
    have := (dim_positive c) n
    omega

  exact
    (pow_le_pow_iff_left₀
      (norm_nonneg z)
      (by positivity) hq).mp hb

-- Q5.9: the spectrum is contained in {0}.

theorem spectral_value_zero
    (J : ∀ n, (wTower c).K n →ₗᵢ[ℂ] ℓ2)
    (T : ℓ2 →L[ℂ] ℓ2)
    (hT : (wTower c).IsLimit J T)
    (z : ℂ)
    (hz : z ∈ spectrum ℂ T) :
    z = 0 := by

  have hb :
      ∀ n : ℕ, ‖z‖ ≤
        (1 / 2 : ℝ) ^ n := by
    intro n

    have h :=
      (spectral_value_bound c) J T hT z hz
        (n + 1) (by omega)

    exact h.trans
      (pow_right_anti₀
        (by norm_num) (by norm_num)
        (show n ≤ n + 1 + 2 by omega))

  have ht :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)

  have hzle : ‖z‖ ≤ 0 :=
    ge_of_tendsto' ht hb

  exact norm_eq_zero.mp
    (le_antisymm hzle (norm_nonneg z))

-- Q5.10: automatic quasinilpotency.

theorem witness_spectral_radius_zero
    (J : ∀ n, (wTower c).K n →ₗᵢ[ℂ] ℓ2)
    (T : ℓ2 →L[ℂ] ℓ2)
    (hT : (wTower c).IsLimit J T) :
    spectralRadius ℂ T = 0 := by

  rw [spectralRadius_eq_of_unital]

  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    have hz0 :=
      (spectral_value_zero c) J T hT z hz
    simp [hz0]
  · exact bot_le


/-- Quantitative graded counterexample, for any prescribed phase satisfying GradeSpec.
    All conclusions concern the same operator T. -/
theorem exists_quantitative_graded :
    ∃ T U : ℓ2 →L[ℂ] ℓ2,
      ‖T‖ ≤ 1 ∧
      spectralRadius ℂ T = 0 ∧
      (∀ n : ℕ, 1 ≤ n →
        ‖T ^ dimN c n‖ ≤ (1 / 2 : ℝ) ^ ((n + 2) * dimN c n)) ∧
      (∀ n : ℕ, dimN c n % c.m = 1) ∧
      (∀ x : ℓ2, ‖U x‖ = ‖x‖) ∧
      U ^ c.m = 1 ∧
      (∀ x : ℓ2, U (T x) = c.ω • T (U x)) ∧
      (∀ M : Submodule ℂ ℓ2,
        IsClosed (M : Set ℓ2) →
        (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤) := by
  obtain ⟨J, hJ⟩ := exists_embed
    (wTower c).K (wTower c).V (wTower c).rank_lt
  obtain ⟨T, U, hT, hnorm, horder, hsym⟩ := IPSG2B.exists_graded_limit c J hJ
  refine ⟨T, U, hT.norm_le, witness_spectral_radius_zero c J T hT,
    limit_geometric_bound c J T hT, ?_, hnorm, horder, hsym, ?_⟩
  · intro n
    exact (gLevelSeq c n).qmod
  · intro M hM hinv
    exact (wTower c).no_invariant_subspace J hJ T hT M hM hinv

/-- Explicit phase input. In particular this applies to any primitive m-th root of unity
    of norm one. The order-divisibility assertion is not yet a minimal-order assertion. -/
theorem exists_graded_quasinilpotent (m : ℕ) (hm : 1 < m) (ω : ℂ)
    (hω : ω ^ m = 1) (hωnorm : ‖ω‖ = 1) :
    ∃ T U : ℓ2 →L[ℂ] ℓ2,
      ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
      (∀ x : ℓ2, ‖U x‖ = ‖x‖) ∧ U ^ m = 1 ∧
      (∀ x : ℓ2, U (T x) = ω • T (U x)) ∧
      (∀ M : Submodule ℂ ℓ2, IsClosed (M : Set ℓ2) →
        (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤) := by
  let spec : GradeSpec := ⟨m, hm, ω, hω, hωnorm⟩
  obtain ⟨T, U, hn, hr, _, _, hnorm, horder, hsym, hi⟩ :=
    exists_quantitative_graded spec
  exact ⟨T, U, hn, hr, hnorm, horder, hsym, hi⟩

end IPSG2C

#check IPSG2C.exists_quantitative_graded
#check IPSG2C.exists_graded_quasinilpotent
#print axioms IPSG2C.dimN
#print axioms IPSG2C.dim_positive
#print axioms IPSG2C.dim_zero
#print axioms IPSG2C.dim_step
#print axioms IPSG2C.slots_lower
#print axioms IPSG2C.dim_ge_three
#print axioms IPSG2C.terminal_zero
#print axioms IPSG2C.terminal_pos
#print axioms IPSG2C.budget_controls_terminal
#print axioms IPSG2C.tau_le_terminal
#print axioms IPSG2C.terminal_recurrence
#print axioms IPSG2C.first_terminal_bound
#print axioms IPSG2C.integer_exponent_growth
#print axioms IPSG2C.terminal_geometric_bound
#print axioms IPSG2C.limit_geometric_bound
#print axioms IPSG2C.spectral_value_bound
#print axioms IPSG2C.spectral_value_zero
#print axioms IPSG2C.witness_spectral_radius_zero
#print axioms IPSG2C.exists_quantitative_graded
#print axioms IPSG2C.exists_graded_quasinilpotent
