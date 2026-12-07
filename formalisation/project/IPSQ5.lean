import IPSQ4B
import IPSQ2
import Mathlib.Analysis.Normed.Algebra.Spectrum

open Polynomial Module Filter
open IspMinimal IPSQ4B
open scoped Topology

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

namespace IPSQ5

def dimN (n : ℕ) : ℕ :=
  (wLevelSeq n).q

theorem dim_positive (n : ℕ) :
    1 ≤ dimN n :=
  (wLevelSeq n).one_le_q

theorem dim_zero : dimN 0 = 1 := rfl

theorem dim_step (n : ℕ) :
    dimN (n + 1) = dimN n * wSlots n :=
  (witness_dimension_step n).2

theorem slots_lower (n : ℕ) :
    2 * dimN n + 1 ≤ wSlots n :=
  (witness_dimension_step n).1

theorem dim_ge_three (n : ℕ) :
    3 ≤ dimN (n + 1) := by
  have hq := dim_positive n
  have hD := slots_lower n
  have hD3 : 3 ≤ wSlots n := by omega
  rw [dim_step]
  have h := Nat.mul_le_mul hq hD3
  simpa using h

theorem terminal_zero :
    terminalNorm 0 = 1 := by
  change ‖(0 : ℂ →L[ℂ] ℂ) ^ (0 : ℕ)‖ = 1
  rw [pow_zero]
  exact ContinuousLinearMap.norm_id

theorem terminal_pos (n : ℕ) :
    0 < terminalNorm n := by
  unfold terminalNorm
  apply norm_pos_iff.mpr
  exact IPSQ2.block_power_ne_zero
    (wLevelSeq n).T
    (wLevelSeq n).q
    ((wLevelSeq n).q - 1)
    (wLevelSeq n).block
    (by have := (wLevelSeq n).one_le_q; omega)

-- Q5.1: derive the usable budget inequality
-- directly from the original Lconst schedule.

theorem budget_controls_terminal
    (n : ℕ)
    (hn : 1 ≤ n) :
    2 * (dimN n : ℝ) *
      wTower.τ (n + 1) ≤ terminalNorm n := by

  have hd : 3 ≤ dimN n := by
    obtain ⟨j, rfl⟩ :
        ∃ j : ℕ, n = j + 1 :=
      ⟨n - 1, by omega⟩
    exact dim_ge_three j

  have hc :=
    IPSQ2.Lconst_power_lower
      (wLevelSeq n).T
      (dimN n)
      (dimN n - 1)
      (wLevelSeq n).block
      (by omega)
      (by omega)

  have hcast :
      ((dimN n - 1 : ℕ) : ℝ) =
        (dimN n : ℝ) - 1 := by
    rw [Nat.cast_sub (dim_positive n)]
    norm_num

  rw [hcast] at hc

  have hcoeff :
      (dimN n : ℝ) - 2 ≤
        Lconst (wTower.T n) *
          terminalNorm n := by
    change
      (dimN n : ℝ) - 2 ≤
        Lconst (wLevelSeq n).T *
          ‖(wLevelSeq n).T ^
            (dimN n - 1)‖
    linarith only [hc]

  have hτ := wTower.τ_pos (n + 1)
  have hh := terminal_pos n

  have hb :=
    IPSQ2.terminal_budget
      (Lconst (wTower.T n))
      (terminalNorm n)
      (wTower.τ (n + 1))
      ((1 / 2 : ℝ) ^ (n + 3))
      ((dimN n : ℝ) - 2)
      hh hτ.le hcoeff
      (witness_schedule_bound n)

  have hgeom :
      (1 / 2 : ℝ) ^ (n + 3) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)

  have hsmall :=
    mul_le_mul_of_nonneg_right hgeom hh.le

  have hdR : (3 : ℝ) ≤ (dimN n : ℝ) := by
    exact_mod_cast hd

  have hcompare :=
    mul_nonneg
      (show
        0 ≤ 24 * ((dimN n : ℝ) - 2)
          - 2 * (dimN n : ℝ) by
            linarith)
      hτ.le

  nlinarith only [hb, hsmall, hcompare]

-- Q5.2: the coupling allowance is
-- bounded by the preceding terminal norm.

theorem tau_le_terminal
    (n : ℕ)
    (hn : 1 ≤ n) :
    wTower.τ (n + 1) ≤ terminalNorm n := by

  have hd : (1 : ℝ) ≤ (dimN n : ℝ) := by
    exact_mod_cast dim_positive n

  have hτ := wTower.τ_pos (n + 1)

  have hc :=
    mul_nonneg
      (show 0 ≤ 2 * (dimN n : ℝ) - 1 by
        linarith)
      hτ.le

  have hb := budget_controls_terminal n hn

  nlinarith only [hc, hb]

-- Q5.3: combine the witnessed construction
-- with the budget inequality.

theorem terminal_recurrence
    (n : ℕ)
    (hn : 1 ≤ n) :
    terminalNorm (n + 1) ≤
      terminalNorm n ^
        (2 * (wSlots n - 1) + 1) := by

  have hh := terminal_pos n
  have hτ := wTower.τ_pos (n + 1)

  have hb :
      terminalNorm n * wTower.τ (n + 1)
        ≤ terminalNorm n * terminalNorm n :=
    mul_le_mul_of_nonneg_left
      (tau_le_terminal n hn) hh.le

  have hp :=
    pow_le_pow_left₀
      (mul_nonneg hh.le hτ.le)
      hb (wSlots n - 1)

  calc
    terminalNorm (n + 1) ≤
        (terminalNorm n *
          wTower.τ (n + 1)) ^
          (wSlots n - 1) *
            terminalNorm n :=
              witness_terminal_step n
    _ ≤
        (terminalNorm n * terminalNorm n) ^
          (wSlots n - 1) *
            terminalNorm n :=
              mul_le_mul_of_nonneg_right
                hp hh.le
    _ = _ := by
          rw [← pow_two, ← pow_mul, pow_succ]

-- Q5.4: base case.
-- The original schedule gives tau_1 <= 1/192.
-- The weaker bound 1/32 is sufficient here.

theorem first_terminal_bound :
    terminalNorm 1 ≤
      (1 / 2 : ℝ) ^ (3 * dimN 1) := by

  have hb := witness_schedule_bound 0
  have hL := one_le_Lconst (wTower.T 0)
  have hτ := wTower.τ_pos 1

  have hprod :=
    mul_nonneg
      (sub_nonneg.mpr hL) hτ.le

  have ht :
      wTower.τ 1 ≤ (1 / 2 : ℝ) ^ 5 := by
    norm_num at hb ⊢
    nlinarith only [hb, hprod]

  have hD : 3 ≤ wSlots 0 := by
    have h := slots_lower 0
    rw [dim_zero] at h
    omega

  have hd : dimN 1 = wSlots 0 := by
    have h := dim_step 0
    rw [dim_zero, one_mul] at h
    exact h

  have hs := witness_terminal_step 0
  rw [terminal_zero, one_mul, mul_one] at hs

  have hp :=
    pow_le_pow_left₀ hτ.le ht (wSlots 0 - 1)

  have he :
      3 * dimN 1 ≤ 5 * (wSlots 0 - 1) := by
    rw [hd]
    omega

  calc
    terminalNorm 1 ≤
        wTower.τ 1 ^ (wSlots 0 - 1) := hs
    _ ≤ ((1 / 2 : ℝ) ^ 5) ^
        (wSlots 0 - 1) := hp
    _ = (1 / 2 : ℝ) ^
        (5 * (wSlots 0 - 1)) := by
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
    terminalNorm n ≤
      (1 / 2 : ℝ) ^ ((n + 2) * dimN n) := by

  induction n, hn using Nat.le_induction with
  | base =>
      exact first_terminal_bound
  | succ n hn ih =>
      have hh := terminal_pos n

      have hD : 3 ≤ wSlots n := by
        have h := slots_lower n
        have hq := dim_positive n
        omega

      have hp :=
        pow_le_pow_left₀ hh.le ih
          (2 * (wSlots n - 1) + 1)

      have he :
          (n + 1 + 2) * dimN (n + 1) ≤
            ((n + 2) * dimN n) *
              (2 * (wSlots n - 1) + 1) := by
        rw [dim_step]
        exact integer_exponent_growth
          n (wSlots n) (dimN n) hD

      calc
        terminalNorm (n + 1) ≤
            terminalNorm n ^
              (2 * (wSlots n - 1) + 1) :=
                terminal_recurrence n hn
        _ ≤
            ((1 / 2 : ℝ) ^
              ((n + 2) * dimN n)) ^
              (2 * (wSlots n - 1) + 1) := hp
        _ = (1 / 2 : ℝ) ^
              (((n + 2) * dimN n) *
                (2 * (wSlots n - 1) + 1)) := by
                  exact
                    (pow_mul (1 / 2 : ℝ)
                      ((n + 2) * dimN n)
                      (2 * (wSlots n - 1) + 1)).symm
        _ ≤ _ :=
              pow_right_anti₀
                (by norm_num)
                (by norm_num) he

-- Q5.7: transfer terminal decay to
-- the infinite-dimensional limit.

theorem limit_geometric_bound
    (J : ∀ n, wTower.K n →ₗᵢ[ℂ] ℓ2)
    (T : ℓ2 →L[ℂ] ℓ2)
    (hT : wTower.IsLimit J T)
    (n : ℕ)
    (hn : 1 ≤ n) :
    ‖T ^ dimN n‖ ≤
      (1 / 2 : ℝ) ^ ((n + 2) * dimN n) := by

  calc
    ‖T ^ dimN n‖ ≤
        2 * (dimN n : ℝ) *
          wTower.τ (n + 1) :=
            witness_limit_power_bound J T hT n
    _ ≤ terminalNorm n :=
          budget_controls_terminal n hn
    _ ≤ _ :=
          terminal_geometric_bound n hn

-- Q5.8: every spectral value is bounded
-- by an arbitrarily small geometric term.

theorem spectral_value_bound
    (J : ∀ n, wTower.K n →ₗᵢ[ℂ] ℓ2)
    (T : ℓ2 →L[ℂ] ℓ2)
    (hT : wTower.IsLimit J T)
    (z : ℂ)
    (hz : z ∈ spectrum ℂ T)
    (n : ℕ)
    (hn : 1 ≤ n) :
    ‖z‖ ≤ (1 / 2 : ℝ) ^ (n + 2) := by

  have hs :=
    spectrum.pow_mem_pow T (dimN n) hz

  have hone :
      ‖(1 : ℓ2 →L[ℂ] ℓ2)‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le

  have hnorm :
      ‖z ^ dimN n‖ ≤ ‖T ^ dimN n‖ := by
    calc
      _ ≤ ‖T ^ dimN n‖ *
          ‖(1 : ℓ2 →L[ℂ] ℓ2)‖ :=
            spectrum.norm_le_norm_mul_of_mem hs
      _ ≤ ‖T ^ dimN n‖ * 1 :=
            mul_le_mul_of_nonneg_left hone
              (ContinuousLinearMap.opNorm_nonneg
                (T ^ dimN n))
      _ = _ := mul_one _

  rw [norm_pow] at hnorm

  have hb := hnorm.trans
    (limit_geometric_bound J T hT n hn)

  rw [pow_mul] at hb

  have hq : dimN n ≠ 0 := by
    have := dim_positive n
    omega

  exact
    (pow_le_pow_iff_left₀
      (norm_nonneg z)
      (by positivity) hq).mp hb

-- Q5.9: the spectrum is contained in {0}.

theorem spectral_value_zero
    (J : ∀ n, wTower.K n →ₗᵢ[ℂ] ℓ2)
    (T : ℓ2 →L[ℂ] ℓ2)
    (hT : wTower.IsLimit J T)
    (z : ℂ)
    (hz : z ∈ spectrum ℂ T) :
    z = 0 := by

  have hb :
      ∀ n : ℕ, ‖z‖ ≤
        (1 / 2 : ℝ) ^ n := by
    intro n

    have h :=
      spectral_value_bound J T hT z hz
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
    (J : ∀ n, wTower.K n →ₗᵢ[ℂ] ℓ2)
    (T : ℓ2 →L[ℂ] ℓ2)
    (hT : wTower.IsLimit J T) :
    spectralRadius ℂ T = 0 := by

  rw [spectralRadius_eq_of_unital]

  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    have hz0 :=
      spectral_value_zero J T hT z hz
    simp [hz0]
  · exact bot_le

#print axioms dim_positive
#print axioms dim_zero
#print axioms dim_step
#print axioms slots_lower
#print axioms dim_ge_three
#print axioms terminal_zero
#print axioms terminal_pos

#print axioms budget_controls_terminal
#print axioms tau_le_terminal
#print axioms terminal_recurrence
#print axioms first_terminal_bound
#print axioms integer_exponent_growth
#print axioms terminal_geometric_bound
#print axioms limit_geometric_bound
#print axioms spectral_value_bound
#print axioms spectral_value_zero
#print axioms witness_spectral_radius_zero

end IPSQ5
