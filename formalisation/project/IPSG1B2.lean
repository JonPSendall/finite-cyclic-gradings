/-
Derived in part from Minimal/Lemma2Setup.lean.
Copyright (c) 2026 Anthropic, PBC.
Original code licensed under Apache-2.0.
Modified to retain terminal-layer witnesses.
-/

import Minimal.Main
import IPSG1B1

open Polynomial Module
open IspMinimal
open scoped InnerProductSpace

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

namespace IPSG1B2

open IPSG1B1

/-!
Graded extension of the accepted Q3B chain construction.
Retains the homogeneous cyclic vector, the terminal-layer
witness and the coupling inheritance bound.
-/

theorem grade_pow_apply
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z A : E →L[ℂ] E) (ω : ℂ)
    (hA : ∀ v : E, Z (A v) = ω • A (Z v))
    (n : ℕ) (v : E) :
    Z ((A ^ n) v) = ω ^ n • (A ^ n) (Z v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ' A, mul_apply_eq_comp,
      hA, ih, map_smul, smul_smul, pow_succ' ω]


theorem exists_chain_graded {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (L Φ : E →L[ℂ] E) (q D : ℕ) (hq : 1 ≤ q) (_hD : 1 ≤ D) (hc : Commute Φ L)
    (hL : L ^ q = 0) (hΦ : Φ ^ D = 0) (hfin : finrank ℂ E = q * D) (e : E)
    (hspan : Submodule.span ℂ
      (Set.range fun p : Fin q × Fin D => (L ^ (p.1 : ℕ)) ((Φ ^ (p.2 : ℕ)) e)) = ⊤)
    (Z : E →L[ℂ] E) (ω : ℂ)
    (hω : ω ^ (q - 1) = 1)
    (hZL : ∀ v : E, Z (L v) = ω • L (Z v))
    (hZΦ : ∀ v : E, Z (Φ v) = ω • Φ (Z v))
    (he : Z e = e) :
    ∃ R : E →L[ℂ] E,
      R ((L ^ (q - 1)) e) = Φ e ∧
      R * Φ ^ (D - 1) = 0 ∧
      (∀ v : E, Z (R v) = ω • R (Z v)) ∧
      ∀ ε : ℂ, ε ≠ 0 →
        IsBlock (L + ε • R) (q * D) ∧
        (L + ε • R) ^ q = ε • Φ ∧
        (∀ ξ : E, ∃ f : ℂ[X],
          aeval (L + ε • R) f e = ξ) ∧
        (∀ v : E,
          Z ((L + ε • R) v) =
            ω • (L + ε • R) (Z v)) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hcard : Fintype.card (Fin (r + 1) × Fin D) = finrank ℂ E := by
    rw [hfin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (r + 1) × Fin D) ℂ E,
      ∀ p, b p = (L ^ (p.1 : ℕ)) ((Φ ^ (p.2 : ℕ)) e) :=
    ⟨basisOfTopLeSpanOfCardEqFinrank _ hspan.ge hcard, fun p => by
      rw [coe_basisOfTopLeSpanOfCardEqFinrank]⟩
  obtain ⟨R, hR⟩ : ∃ R : E →L[ℂ] E, ∀ p : Fin (r + 1) × Fin D,
      R (b p) = if (p.1 : ℕ) = r then (Φ ^ ((p.2 : ℕ) + 1)) e else 0 :=
    ⟨LinearMap.toContinuousLinearMap (b.constr ℂ fun p : Fin (r + 1) × Fin D =>
      if (p.1 : ℕ) = r then (Φ ^ ((p.2 : ℕ) + 1)) e else 0), fun p => by
      rw [LinearMap.coe_toContinuousLinearMap', Basis.constr_basis]⟩
  -- (1)
  have h1 : ∀ a i : ℕ, a < r + 1 →
      R ((L ^ a) ((Φ ^ i) e)) = if a = r then (Φ ^ (i + 1)) e else 0 := by
    intro a i ha
    by_cases hi : i < D
    · have := hR (⟨a, ha⟩, ⟨i, hi⟩)
      rw [hb] at this
      exact this
    · have hi0 : Φ ^ i = 0 := pow_eq_zero_of_le (by omega) hΦ
      have hi1 : Φ ^ (i + 1) = 0 := pow_eq_zero_of_le (by omega) hΦ
      simp [hi0, hi1]
  have hvec : R ((L ^ r) e) = Φ e := by
    simpa using h1 r 0 (by omega)

  have hterm : R * Φ ^ (D - 1) = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    rintro ⟨⟨a, ha⟩, ⟨i, hi⟩⟩
    rw [hb]
    change R ((Φ ^ (D - 1) * L ^ a)
      ((Φ ^ i) e)) = 0
    rw [((hc.pow_left (D - 1)).pow_right a).eq]
    change R ((L ^ a)
      ((Φ ^ (D - 1) * Φ ^ i) e)) = 0
    rw [← pow_add, h1 a (D - 1 + i) ha]
    have hz : Φ ^ (D - 1 + i + 1) = 0 :=
      pow_eq_zero_of_le (by omega) hΦ
    rw [hz]
    simp

  -- New: every chain vector is homogeneous.
  have hrω : ω ^ r = 1 := by
    simpa using hω

  have hbgrade : ∀ a i : ℕ,
      Z ((L ^ a) ((Φ ^ i) e)) =
        ω ^ (a + i) • (L ^ a) ((Φ ^ i) e) := by
    intro a i
    rw [grade_pow_apply Z L ω hZL,
        grade_pow_apply Z Φ ω hZΦ,
        he, map_smul, smul_smul, ← pow_add]

  -- New: R has grade one, including the chain boundary.
  have hRgrade : ∀ v : E,
      Z (R v) = ω • R (Z v) := by
    have hmap : Z * R = ω • (R * Z) := by
      apply ContinuousLinearMap.coe_injective
      apply b.ext
      rintro ⟨⟨a, ha⟩, ⟨i, hi⟩⟩
      rw [hb]
      change
        Z (R ((L ^ a) ((Φ ^ i) e))) =
          ω • R (Z ((L ^ a) ((Φ ^ i) e)))
      simp only [hbgrade, map_smul, h1 a i ha]
      by_cases har : a = r
      · subst a
        have hif :
            (if r = r then (Φ ^ (i + 1)) e else (0 : E)) =
              (Φ ^ (i + 1)) e := by
          exact if_pos (show r = r from rfl)
        rw [hif]
        rw [grade_pow_apply Z Φ ω hZΦ, he,
            smul_smul, pow_add ω r i,
            hrω, one_mul, pow_succ' ω i]
      · simp [har]
    intro v
    exact congrArg (fun A : E →L[ℂ] E => A v) hmap

  refine ⟨R, ?_, hterm, hRgrade, fun ε hε => ?_⟩
  · simpa using hvec
  · set T : E →L[ℂ] E := L + ε • R with hT
    have hTapp : ∀ v, T v = L v + ε • R v := fun v => rfl
    have hpow : ∀ (A : E →L[ℂ] E) (n : ℕ) (v : E), (A ^ (n + 1)) v = A ((A ^ n) v) := by
      intro A n v
      rw [pow_succ']
      rfl
    -- (2)
    have h2 : ∀ a i : ℕ, a < r + 1 → (T ^ a) ((Φ ^ i) e) = (L ^ a) ((Φ ^ i) e) := by
      intro a i
      induction a with
      | zero => intro _; simp
      | succ a ih =>
        intro ha
        rw [hpow, ih (by omega), hTapp, h1 a i (by omega), ite_eq_right (by omega), smul_zero, add_zero,
          hpow]
    -- (3)
    have h3 : ∀ i : ℕ, (T ^ (r + 1)) ((Φ ^ i) e) = ε • (Φ ^ (i + 1)) e := by
      intro i
      rw [hpow, h2 r i (by omega), hTapp, h1 r i (by omega), ite_eq_left rfl, ← hpow, hL]
      simp
    -- (4)
    have h4 : T ^ (r + 1) = ε • Φ := by
      apply ContinuousLinearMap.coe_injective
      apply b.ext
      rintro ⟨⟨a, ha⟩, ⟨i, hi⟩⟩
      rw [hb]
      change (T ^ (r + 1)) ((L ^ a) ((Φ ^ i) e)) = ε • Φ ((L ^ a) ((Φ ^ i) e))
      have e1 : (T ^ (r + 1)) ((L ^ a) ((Φ ^ i) e)) = (T ^ a) ((T ^ (r + 1)) ((Φ ^ i) e)) := by
        rw [← h2 a i ha]
        change (T ^ (r + 1) * T ^ a) _ = (T ^ a * T ^ (r + 1)) _
        rw [← pow_add, ← pow_add, add_comm]
      have e2 : Φ ((L ^ a) ((Φ ^ i) e)) = (L ^ a) ((Φ ^ (i + 1)) e) := by
        rw [hpow]
        change (Φ * L ^ a) _ = (L ^ a * Φ) _
        rw [(hc.pow_right a).eq]
      rw [e1, e2, h3, map_smul, h2 a (i + 1) ha]
    -- (5)
    have h5 : T ^ ((r + 1) * D) = 0 := by
      rw [pow_mul, h4, _root_.smul_pow, hΦ, smul_zero]
    -- (6)
    let F : ℂ[X] →ₗ[ℂ] E :=
      { toFun := fun f => aeval T f e
        map_add' := fun f g => by simp
        map_smul' := fun c f => by simp }
    have hF : (⊤ : Submodule ℂ E) ≤ LinearMap.range F := by
      rw [← hspan, Submodule.span_le]
      rintro _ ⟨⟨⟨a, ha⟩, ⟨i, hi⟩⟩, rfl⟩
      refine ⟨(ε⁻¹ ^ i) • X ^ (a + (r + 1) * i), ?_⟩
      rw [map_smul]
      change (ε⁻¹ ^ i) • aeval T (X ^ (a + (r + 1) * i) : ℂ[X]) e = (L ^ a) ((Φ ^ i) e)
      rw [map_pow, aeval_X, pow_add, pow_mul, h4, _root_.smul_pow]
      change (ε⁻¹ ^ i) • (T ^ a) ((ε ^ i) • (Φ ^ i) e) = _
      rw [map_smul, smul_smul, ← mul_pow, inv_mul_cancel₀ hε, one_pow, one_smul, h2 a i ha]
    have hcycS : ∀ ξ : E, ∃ f : ℂ[X],
        aeval T f e = ξ := by
      intro ξ
      exact hF (Submodule.mem_top (x := ξ))

    refine ⟨isBlock_of_cyclic (x0 := e) hfin h5 hcycS,
      h4, hcycS, ?_⟩

    intro v
    change Z (L v + ε • R v) =
      ω • (L (Z v) + ε • R (Z v))
    rw [map_add, map_smul, hZL, hRgrade,
        smul_add, smul_comm ε ω]

section Slots

variable {K : Type}
  [NormedAddCommGroup K]
  [InnerProductSpace ℂ K]
  [FiniteDimensional ℂ K]

-- Q3b.2: a replicated operator acts
-- on a single slot without mixing coordinates.

theorem lift_sing
    (d : ℕ)
    (A : K →L[ℂ] K)
    (j : Fin (d + 1))
    (v : K) :
    lift d A (sing j v) = sing j (A v) := by
  refine PiLp.ext fun k => ?_
  rw [lift_apply, sing_apply, sing_apply]
  split_ifs <;> simp

-- Q3b.3: strengthen the actual construction
-- to retain terminal-layer annihilation
-- and the coupling inheritance bound.

theorem exists_S_graded
    (T : K →L[ℂ] K)
    (q d : ℕ)
    (hT : IsBlock T q)
    (hq : 1 ≤ q)
    (hd : 1 ≤ d)
    (u : Fin (d + 1) → ℂ)
    (hu : (X : ℂ[X]) ^ q ∣
      (∏ t, (1 - C (u t) * X)) - 1)
    (η : ℂ)
    (hη : η ≠ 0)
    (Z : K →L[ℂ] K) (ω : ℂ)
    (hω : ω ^ (q - 1) = 1)
    (hgrade : ∀ v : K, Z (T v) = ω • T (Z v))
    (x0 : K) (hx0 : x0 ≠ 0)
    (hcyc : ∀ ξ : K, ∃ f : ℂ[X],
      aeval T f x0 = ξ)
    (he : Z x0 = x0) :
    ∃ R : Pw d K →L[ℂ] Pw d K,
      R * yOp T u η ^ d = 0 ∧
      (∀ v : Pw d K,
        slotGrade d ω Z (R v) =
          ω • R (slotGrade d ω Z v)) ∧
      (∀ ε : ℂ,
        ‖ε • R‖ ≤ ‖η‖ →
        ‖ε‖ ≤ ‖T ^ (q - 1)‖) ∧
      ∀ ε : ℂ, ε ≠ 0 →
        IsBlock (lift d T + ε • R)
          (q * (d + 1)) ∧
        (lift d T + ε • R) ^ q =
          ε • yOp T u η ∧
        (∀ ξ : Pw d K, ∃ f : ℂ[X],
          aeval (lift d T + ε • R) f
            (sing 0 x0) = ξ) ∧
        (∀ v : Pw d K,
          slotGrade d ω Z ((lift d T + ε • R) v) =
            ω • (lift d T + ε • R)
              (slotGrade d ω Z v)) := by

  have hT0 := hT.pow_eq_zero
  have hfin := hT.finrank_eq

  obtain ⟨R, hvec, hterm, hRgrade, hS⟩ :=
    exists_chain_graded
      (lift d T)
      (yOp T u η)
      q (d + 1)
      hq (by omega)
      (yOp_commute T u η)
      (by rw [lift_pow, hT0, lift_zero])
      (yOp_pow_eq_zero T q hT0 u η hu)
      (by rw [finrank_Pw, hfin])
      (sing 0 x0)
      (span_lift_yOp T q x0
        (span_pow_of_cyclic hT0 hcyc)
        u η hη)
      (slotGrade d ω Z) ω hω
      (slotGrade_lift d ω Z T hgrade)
      (slotGrade_yOp d ω Z T u η hgrade)
      (slotGrade_sing_zero d ω Z x0 he)

  have hterm' : R * yOp T u η ^ d = 0 := by
    simpa using hterm

  refine ⟨R, hterm', hRgrade, ?_, hS⟩

  intro ε hε

  let s : Fin d := ⟨0, by omega⟩

  have hs :
      s.succ ≠ (0 : Fin (d + 1)) := by
    exact Fin.succ_ne_zero s

  have hs0 :
      s.castSucc = (0 : Fin (d + 1)) := by
    apply Fin.ext
    rfl

  let v : Pw d K :=
    (lift d T ^ (q - 1)) (sing 0 x0)

  have hcoord :
      ((ε • R) v) s.succ =
        (ε * η) • x0 := by
    change ε •
      (R ((lift d T ^ (q - 1))
        (sing 0 x0))) s.succ =
        (ε * η) • x0
    rw [hvec, yOp_apply,
        sing_apply_ne hs,
        shift_apply_succ, hs0,
        sing_apply_self,
        map_zero, smul_zero,
        zero_add, smul_smul]

  have hv :
      ‖v‖ = ‖(T ^ (q - 1)) x0‖ := by
    dsimp only [v]
    rw [lift_pow, lift_sing, norm_sing]

  have hnorm :
      ‖((ε • R) v) s.succ‖ ≤
        ‖ε • R‖ * ‖v‖ :=
    (norm_apply_le ((ε • R) v) s.succ).trans
      ((ε • R).le_opNorm v)

  rw [hcoord, norm_smul, norm_mul, hv] at hnorm

  have hh :
      ‖ε‖ * ‖η‖ * ‖x0‖ ≤
        ‖η‖ * (‖T ^ (q - 1)‖ * ‖x0‖) := by
    calc
      _ ≤ ‖ε • R‖ *
          ‖(T ^ (q - 1)) x0‖ := hnorm
      _ ≤ ‖η‖ *
          ‖(T ^ (q - 1)) x0‖ :=
            mul_le_mul_of_nonneg_right hε
              (norm_nonneg _)
      _ ≤ _ :=
            mul_le_mul_of_nonneg_left
              ((T ^ (q - 1)).le_opNorm x0)
              (norm_nonneg η)

  have hp : 0 < ‖η‖ * ‖x0‖ :=
    mul_pos (norm_pos_iff.mpr hη)
      (norm_pos_iff.mpr hx0)

  have hfinal :
      ‖ε‖ * (‖η‖ * ‖x0‖) ≤
        ‖T ^ (q - 1)‖ * (‖η‖ * ‖x0‖) := by
    calc
      _ = ‖ε‖ * ‖η‖ * ‖x0‖ := by ring
      _ ≤ ‖η‖ *
          (‖T ^ (q - 1)‖ * ‖x0‖) := hh
      _ = _ := by ring

  by_contra! hbad
  have hstrict := mul_pos (sub_pos.mpr hbad) hp
  nlinarith only [hstrict, hfinal]


end Slots

end IPSG1B2

#check IPSG1B2.grade_pow_apply
#check IPSG1B2.exists_chain_graded
#check IPSG1B2.exists_S_graded

#print axioms IPSG1B2.grade_pow_apply
#print axioms IPSG1B2.exists_chain_graded
#print axioms IPSG1B2.lift_sing
#print axioms IPSG1B2.exists_S_graded
