import Minimal.Main

open Polynomial Module
open IspMinimal

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

namespace IPSQ3A

-- Q3a.1:
-- If S and L agree on the image of Z,
-- and L commutes with Z, their powers
-- also agree on that image.

theorem terminal_transfer
    {A : Type} [Ring A]
    (S L Z : A)
    (hc : Commute L Z)
    (hterm : S * Z = L * Z)
    (a : ℕ) :
    S ^ a * Z = L ^ a * Z := by
  induction a with
  | zero => simp
  | succ a ih =>
    calc
      S ^ (a + 1) * Z =
          S ^ a * (S * Z) := by
            rw [pow_succ, mul_assoc]
      _ = S ^ a * (Z * L) := by
            rw [hterm, hc.eq]
      _ = (S ^ a * Z) * L :=
            (mul_assoc _ _ _).symm
      _ = L ^ (a + 1) * Z := by
            rw [ih, mul_assoc, ← hc.eq,
                ← mul_assoc, ← pow_succ]

-- Q3a.2:
-- Extract the coupling factor from a
-- high power of the enlarged operator.

theorem terminal_factor
    {A : Type} [Ring A] [Algebra ℂ A]
    (S L Y : A)
    (ε : ℂ)
    (q a b : ℕ)
    (hpow : S ^ q = ε • Y)
    (hc : Commute L (Y ^ b))
    (hterm : S * Y ^ b = L * Y ^ b) :
    S ^ (a + q * b) =
      ε ^ b • (L ^ a * Y ^ b) := by
  rw [pow_add, pow_mul, hpow,
      _root_.smul_pow, mul_smul_comm,
      terminal_transfer S L (Y ^ b)
        hc hterm a]

-- Q3a.3:
-- Abstract pure-shift identity.
-- The diagonal contribution is annihilated
-- by A, leaving only shift factors.

theorem pure_shift_power
    {B : Type} [Ring B] [Algebra ℂ B]
    (A Y J : B)
    (η : ℂ)
    (hc : Commute A J)
    (hstep : A * Y = η • (J * A))
    (k : ℕ) :
    A * Y ^ k =
      η ^ k • (A * J ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      A * Y ^ (k + 1) =
          (A * Y) * Y ^ k := by
            rw [pow_succ', mul_assoc]
      _ = η • (J * (A * Y ^ k)) := by
            rw [hstep, smul_mul_assoc,
                mul_assoc]
      _ = η ^ (k + 1) •
          (A * J ^ (k + 1)) := by
            rw [ih, mul_smul_comm,
                smul_smul,
                ← pow_succ' η k,
                ← mul_assoc, ← hc.eq,
                mul_assoc, ← pow_succ' J k]

section Slots

variable {K : Type}
  [NormedAddCommGroup K]
  [InnerProductSpace ℂ K]

-- Q3a.4:
-- Replicated operators commute with the
-- slot shift in Claude's actual space Pw.

theorem lift_shift_commute
    (d : ℕ)
    (t : K →L[ℂ] K) :
    Commute (lift d t) (shift d K) := by
  show lift d t * shift d K =
    shift d K * lift d t
  refine ContinuousLinearMap.ext
    fun ξ => PiLp.ext fun j => ?_
  rw [mul_apply_eq_comp,
      mul_apply_eq_comp, lift_apply]
  induction j using Fin.cases with
  | zero => simp
  | succ j => simp

-- Q3a.5:
-- Every diagonal multiplier contribution
-- is killed by the terminal power of t.

theorem lift_terminal_diag_zero
    (d r : ℕ)
    (t : K →L[ℂ] K)
    (u : Fin (d + 1) → ℂ)
    (hn : t ^ (r + 1) = 0) :
    lift d (t ^ r) * yDiag t u = 0 := by
  refine ContinuousLinearMap.ext
    fun ξ => PiLp.ext fun j => ?_
  rw [mul_apply_eq_comp, lift_apply,
      yDiag_apply, map_smul,
      ← mul_apply_eq_comp,
      ← pow_succ, hn]
  simp

-- Q3a.6:
-- Exact pure-shift identity for the
-- operator y used in Lemma 3.2.

theorem slot_terminal_identity
    (d r k : ℕ)
    (t : K →L[ℂ] K)
    (u : Fin (d + 1) → ℂ)
    (η : ℂ)
    (hn : t ^ (r + 1) = 0) :
    lift d (t ^ r) * yOp t u η ^ k =
      η ^ k •
        (lift d (t ^ r) *
          shift d K ^ k) := by
  have hc :=
    lift_shift_commute d (t ^ r)
  have hs :
      lift d (t ^ r) * yOp t u η =
        η • (shift d K *
          lift d (t ^ r)) := by
    rw [yOp, mul_add,
        lift_terminal_diag_zero d r
          t u hn, zero_add]
    refine ContinuousLinearMap.ext fun ξ => ?_
    change
      (lift d (t ^ r)) (η • (shift d K) ξ) =
        η • ((shift d K) ((lift d (t ^ r)) ξ))
    have hh :
        (lift d (t ^ r)) ((shift d K) ξ) =
          (shift d K) ((lift d (t ^ r)) ξ) :=
      congrArg
        (fun A : Pw d K →L[ℂ] Pw d K => A ξ)
        hc.eq
    rw [map_smul, hh]
  exact pure_shift_power
    (lift d (t ^ r))
    (yOp t u η)
    (shift d K)
    η hc hs k

-- Q3a.7:
-- Norm consequence of the exact identity.

theorem slot_terminal_norm_bound
    (d r k : ℕ)
    (t : K →L[ℂ] K)
    (u : Fin (d + 1) → ℂ)
    (η : ℂ)
    (hn : t ^ (r + 1) = 0) :
    ‖lift d (t ^ r) * yOp t u η ^ k‖
      ≤ ‖η‖ ^ k * ‖t ^ r‖ := by
  have hJ :
      ‖shift d K ^ k‖ ≤ 1 :=
    norm_pow_le_one (shift d K)
      (norm_shift_le (d := d) (K := K)) k

  have hp :
      ‖lift d (t ^ r) *
          shift d K ^ k‖ ≤ ‖t ^ r‖ := by
    calc
      _ ≤ ‖lift d (t ^ r)‖ *
          ‖shift d K ^ k‖ :=
            ContinuousLinearMap.opNorm_comp_le
              (lift d (t ^ r)) (shift d K ^ k)
      _ ≤ ‖t ^ r‖ * 1 :=
            mul_le_mul
              (norm_lift_le (d := d) (t ^ r))
              hJ
              (ContinuousLinearMap.opNorm_nonneg _)
              (norm_nonneg (t ^ r))
      _ = _ := mul_one _

  rw [slot_terminal_identity d r k t u η hn]
  calc
    _ ≤ ‖η ^ k‖ *
        ‖lift d (t ^ r) * shift d K ^ k‖ :=
          ContinuousLinearMap.opNorm_smul_le _ _
    _ = ‖η‖ ^ k *
        ‖lift d (t ^ r) * shift d K ^ k‖ := by
          rw [norm_pow]
    _ ≤ ‖η‖ ^ k * ‖t ^ r‖ :=
          mul_le_mul_of_nonneg_left hp
            (by positivity)

-- Q3a.8:
-- Combined terminal-power estimate.
-- r + 1 is the old block dimension.
-- d + 1 is the number of slots.
-- The exponent is (r+1)*(d+1)-1.

theorem enlarged_terminal_norm_bound
    (d r : ℕ)
    (t : K →L[ℂ] K)
    (u : Fin (d + 1) → ℂ)
    (η ε : ℂ)
    (S : Pw d K →L[ℂ] Pw d K)
    (hn : t ^ (r + 1) = 0)
    (hpow : S ^ (r + 1) =
      ε • yOp t u η)
    (hterm :
      S * yOp t u η ^ d =
        lift d t * yOp t u η ^ d) :
    ‖S ^ (r + (r + 1) * d)‖ ≤
      (‖ε‖ * ‖η‖) ^ d * ‖t ^ r‖ := by

  have hc :
      Commute (lift d t)
        (yOp t u η ^ d) :=
    (yOp_commute t u η).symm.pow_right d

  have h := terminal_factor
    S (lift d t) (yOp t u η)
    ε (r + 1) r d hpow hc hterm

  calc
    ‖S ^ (r + (r + 1) * d)‖ ≤
        ‖ε‖ ^ d *
          ‖lift d (t ^ r) *
            yOp t u η ^ d‖ := by
              rw [h, ← lift_pow, ← norm_pow]
              exact ContinuousLinearMap.opNorm_smul_le _ _
    _ ≤ ‖ε‖ ^ d *
          (‖η‖ ^ d * ‖t ^ r‖) :=
            mul_le_mul_of_nonneg_left
              (slot_terminal_norm_bound
                d r d t u η hn)
              (by positivity)
    _ = _ := by
          rw [mul_pow]
          ring

end Slots

#print axioms terminal_transfer
#print axioms terminal_factor
#print axioms pure_shift_power
#print axioms lift_shift_commute
#print axioms lift_terminal_diag_zero
#print axioms slot_terminal_identity
#print axioms slot_terminal_norm_bound
#print axioms enlarged_terminal_norm_bound

end IPSQ3A
