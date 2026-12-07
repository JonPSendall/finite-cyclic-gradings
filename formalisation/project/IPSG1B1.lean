/-
IPS G1b.1: finite slot grading.

Uses the slot construction and operator definitions
from Anthropic's Minimal/Slots.lean and
Minimal/Lemma2Setup.lean.

Original dependencies:
Copyright (c) 2026 Anthropic, PBC.
Apache-2.0 licence.
-/

import Minimal.Main

open IspMinimal
open scoped InnerProductSpace

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

namespace IPSG1B1

variable {K : Type}
  [NormedAddCommGroup K]
  [InnerProductSpace ℂ K]

/-- The enlarged grading acts in slot j as
    multiplication by ω^j followed by Z. -/

def slotGrade (d : ℕ) (ω : ℂ)
    (Z : K →L[ℂ] K) :
    Pw d K →L[ℂ] Pw d K :=
  coord (fun j => ω ^ (j : ℕ) • Z)

@[simp] theorem slotGrade_apply
    (d : ℕ) (ω : ℂ)
    (Z : K →L[ℂ] K)
    (v : Pw d K) (j : Fin (d + 1)) :
    slotGrade d ω Z v j =
      ω ^ (j : ℕ) • Z (v j) := rfl

-- B01: preservation of the Hilbert-space norm.

theorem slotGrade_norm
    (d : ℕ) (ω : ℂ)
    (Z : K →L[ℂ] K)
    (hω : ‖ω‖ = 1)
    (hZ : ∀ v : K, ‖Z v‖ = ‖v‖)
    (v : Pw d K) :
    ‖slotGrade d ω Z v‖ = ‖v‖ := by
  refine
    (pow_left_inj₀
      (norm_nonneg _)
      (norm_nonneg _)
      two_ne_zero).mp ?_
  rw [norm_sq_Pw, norm_sq_Pw]
  apply Finset.sum_congr rfl
  intro j _
  simp [slotGrade_apply, norm_smul, norm_pow, hω, hZ]

-- Auxiliary: exact powers of the grading operator.

theorem slotGrade_pow_apply
    (d n : ℕ) (ω : ℂ)
    (Z : K →L[ℂ] K)
    (v : Pw d K) (j : Fin (d + 1)) :
    (slotGrade d ω Z ^ n) v j =
      (ω ^ (j : ℕ)) ^ n • (Z ^ n) (v j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change
      slotGrade d ω Z
        ((slotGrade d ω Z ^ n) v) j = _
    rw [slotGrade_apply, ih, map_smul, smul_smul]
    rw [pow_succ', pow_succ']
    rfl

-- B02: the enlarged grading retains finite order.

theorem slotGrade_order
    (d m : ℕ) (ω : ℂ)
    (Z : K →L[ℂ] K)
    (hω : ω ^ m = 1)
    (hZ : Z ^ m = 1) :
    slotGrade d ω Z ^ m = 1 := by
  refine ContinuousLinearMap.ext fun v =>
    PiLp.ext fun j => ?_
  rw [slotGrade_pow_apply, hZ]
  have hphase : (ω ^ (j : ℕ)) ^ m = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hω, one_pow]
  rw [hphase, one_smul] <;> first | rfl | simp

-- B03: lift has grade one.

theorem slotGrade_lift
    (d : ℕ) (ω : ℂ)
    (Z T : K →L[ℂ] K)
    (hT : ∀ v : K, Z (T v) = ω • T (Z v))
    (v : Pw d K) :
    slotGrade d ω Z (lift d T v) =
      ω • lift d T (slotGrade d ω Z v) := by
  refine PiLp.ext fun j => ?_
  change
    slotGrade d ω Z (lift d T v) j =
      ω • lift d T (slotGrade d ω Z v) j
  rw [slotGrade_apply, lift_apply, hT,
      lift_apply, slotGrade_apply, map_smul]
  exact smul_comm _ _ _

-- B04: the forward slot shift has grade one.

theorem slotGrade_shift
    (d : ℕ) (ω : ℂ)
    (Z : K →L[ℂ] K)
    (v : Pw d K) :
    slotGrade d ω Z (shift d K v) =
      ω • shift d K (slotGrade d ω Z v) := by
  refine PiLp.ext fun j => ?_
  change
    slotGrade d ω Z (shift d K v) j =
      ω • shift d K (slotGrade d ω Z v) j
  induction j using Fin.cases with
  | zero =>
    simp [slotGrade_apply]
  | succ j =>
    rw [slotGrade_apply, shift_apply_succ,
        shift_apply_succ, slotGrade_apply]
    simp only [Fin.val_succ, Fin.val_castSucc]
    rw [pow_succ', mul_smul]

-- Auxiliary: the diagonal multiplier operator
-- also has grade one.

theorem slotGrade_yDiag
    (d : ℕ) (ω : ℂ)
    (Z T : K →L[ℂ] K)
    (u : Fin (d + 1) → ℂ)
    (hT : ∀ v : K, Z (T v) = ω • T (Z v))
    (v : Pw d K) :
    slotGrade d ω Z (yDiag T u v) =
      ω • yDiag T u (slotGrade d ω Z v) := by
  refine PiLp.ext fun j => ?_
  change
    slotGrade d ω Z (yDiag T u v) j =
      ω • yDiag T u (slotGrade d ω Z v) j
  rw [slotGrade_apply, yDiag_apply, map_smul,
      hT, yDiag_apply, slotGrade_apply, map_smul]
  simp only [smul_smul]
  congr 1 <;> ring

-- B05: the actual yOp of the construction
-- has grade one.

theorem slotGrade_yOp
    (d : ℕ) (ω : ℂ)
    (Z T : K →L[ℂ] K)
    (u : Fin (d + 1) → ℂ)
    (η : ℂ)
    (hT : ∀ v : K, Z (T v) = ω • T (Z v))
    (v : Pw d K) :
    slotGrade d ω Z (yOp T u η v) =
      ω • yOp T u η (slotGrade d ω Z v) := by
  change
    slotGrade d ω Z
      (yDiag T u v + η • shift d K v) =
    ω • (yDiag T u (slotGrade d ω Z v) +
      η • shift d K (slotGrade d ω Z v))
  rw [map_add, map_smul,
      slotGrade_yDiag d ω Z T u hT,
      slotGrade_shift, smul_add]
  rw [smul_comm η ω]

-- B06: a degree-zero vector remains degree zero
-- when placed in slot zero.

theorem slotGrade_sing_zero
    (d : ℕ) (ω : ℂ)
    (Z : K →L[ℂ] K)
    (e : K) (he : Z e = e) :
    slotGrade d ω Z (sing 0 e) =
      sing 0 e := by
  refine PiLp.ext fun j => ?_
  rw [slotGrade_apply]
  by_cases hj : j = 0
  · subst j
    simp [he]
  · rw [sing_apply_ne hj]
    simp

-- B07: compatibility with the original endpoint
-- embedding, provided the final slot phase is one.

theorem slotGrade_Vmap
    (d : ℕ) (hd : 1 ≤ d)
    (ω : ℂ) (hω : ω ^ d = 1)
    (Z : K →L[ℂ] K)
    (v : K) :
    slotGrade d ω Z (Vmap d K v) =
      Vmap d K (Z v) := by
  refine PiLp.ext fun j => ?_
  rw [slotGrade_apply]
  by_cases h0 : j = 0
  · subst j
    rw [Vmap_apply_zero hd,
        Vmap_apply_zero hd, map_smul]
    simp
  · by_cases hl : j = Fin.last d
    · subst j
      rw [Vmap_apply_last hd,
          Vmap_apply_last hd, map_smul]
      simp [hω]
    · rw [Vmap_apply_ne h0 hl,
          Vmap_apply_ne h0 hl]
      simp

end IPSG1B1

#check IPSG1B1.slotGrade_norm
#check IPSG1B1.slotGrade_order
#check IPSG1B1.slotGrade_lift
#check IPSG1B1.slotGrade_shift
#check IPSG1B1.slotGrade_yOp
#check IPSG1B1.slotGrade_sing_zero
#check IPSG1B1.slotGrade_Vmap

#print axioms IPSG1B1.slotGrade
#print axioms IPSG1B1.slotGrade_apply
#print axioms IPSG1B1.slotGrade_norm
#print axioms IPSG1B1.slotGrade_pow_apply
#print axioms IPSG1B1.slotGrade_order
#print axioms IPSG1B1.slotGrade_lift
#print axioms IPSG1B1.slotGrade_shift
#print axioms IPSG1B1.slotGrade_yDiag
#print axioms IPSG1B1.slotGrade_yOp
#print axioms IPSG1B1.slotGrade_sing_zero
#print axioms IPSG1B1.slotGrade_Vmap
