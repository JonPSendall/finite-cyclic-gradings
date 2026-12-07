/-
IPS G3c.2a: obstruction to simultaneous weights for a separating family.
Original Anthropic construction: Apache-2.0; LICENSE and NOTICE retained.
This module proves the algebraic obstruction, not the compact-group
harmonic-analysis theorem that a strongly continuous action has a weight.
-/
import IPSG3C1
import Mathlib.Analysis.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.InnerProductSpace.LinearMap

open Polynomial Module Filter IspMinimal IPSG2A IPSG3A1 IPSG3A2 IPSG3B1 IPSG3B2A
open scoped InnerProductSpace Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 500000

namespace IPSG3C2A

/-- The unit circle separates every positive integral degree. -/
theorem circle_phase_separates (k : ℕ) (hk : 0 < k) :
    ∃ z : Circle, (z : ℂ) ^ k ≠ 1 := by
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I / (k + 1 : ℕ))
  have hw : IsPrimitiveRoot w (k+1) := Complex.isPrimitiveRoot_exp (k+1) (by omega)
  let z : Circle := ⟨w, by
    change dist w (0 : ℂ) = 1
    rw [dist_zero_right]
    exact hw.norm'_eq_one (by omega)⟩
  refine ⟨z, ?_⟩
  change w ^ k ≠ 1
  exact hw.pow_ne_one_of_pos_of_lt (by omega) (by omega)

/-- An eigenvalue of an isometry at a nonzero vector cannot vanish. -/
theorem eigenvalue_ne_zero (W : ℓ2 →L[ℂ] ℓ2)
    (hn : ∀ v : ℓ2, ‖W v‖ = ‖v‖) (x : ℓ2) (hx : x ≠ 0)
    (a : ℂ) (ha : W x = a • x) : a ≠ 0 := by
  intro h
  have hz : W x = 0 := by rw [ha, h, zero_smul]
  have hnorm := hn x
  rw [hz, norm_zero] at hnorm
  exact hx (norm_eq_zero.mp hnorm.symm)

/-- Every positive iterate is orthogonal to a simultaneous eigenvector
    when the phases separate all positive degrees. -/
theorem joint_weight_tail_orthogonal {ι : Type*}
    (T : ℓ2 →L[ℂ] ℓ2) (W : ι → ℓ2 →L[ℂ] ℓ2) (φ weight : ι → ℂ)
    (hn : ∀ i v, ‖W i v‖ = ‖v‖)
    (hs : ∀ i v, W i (T v) = φ i • T (W i v))
    (hsep : ∀ k : ℕ, 0 < k → ∃ i, φ i ^ k ≠ 1)
    (x : ℓ2) (hx : x ≠ 0) (he : ∀ i, W i x = weight i • x)
    (k : ℕ) (hk : 0 < k) : ⟪x, (T ^ k) x⟫_ℂ = 0 := by
  obtain ⟨i, hi⟩ := hsep k hk
  have hl := eigenvalue_ne_zero (W i) (hn i) x hx (weight i) (he i)
  have hd : weight i ≠ φ i ^ k * weight i := by
    intro h
    apply hi
    apply mul_right_cancel₀ hl
    exact h.symm.trans (one_mul (weight i)).symm
  have hxS : x ∈ sector (W i) (weight i) := he i
  have hyS : (T ^ k) x ∈ sector (W i) (φ i ^ k * weight i) := by
    change W i ((T ^ k) x) = (φ i ^ k * weight i) • (T ^ k) x
    rw [IPSG1B2.grade_pow_apply (W i) T (φ i) (hs i) k x,
      he i, map_smul, smul_smul]
  exact sector_orthogonal (W i) (hn i) _ _ hd x ((T ^ k) x) hxS hyS

/-- The closed hyperplane of vectors orthogonal to x. -/
def orthogonalTo (x : ℓ2) : Submodule ℂ ℓ2 := (innerSL ℂ x).toLinearMap.ker

theorem orthogonalTo_closed (x : ℓ2) : IsClosed (orthogonalTo x : Set ℓ2) := by
  change IsClosed {y : ℓ2 | innerSL ℂ x y = 0}
  exact isClosed_eq (innerSL ℂ x).continuous continuous_const

/-- A nonzero vector orthogonal to its positive orbit forces a nontrivial
    closed invariant subspace when the operator is injective. -/
theorem tail_orbit_obstruction (T : ℓ2 →L[ℂ] ℓ2) (hinj : Function.Injective T)
    (x : ℓ2) (hx : x ≠ 0) (htail : ∀ k : ℕ, 0 < k → ⟪x, (T ^ k) x⟫_ℂ = 0) :
    ∃ M : Submodule ℂ ℓ2, IsClosed (M : Set ℓ2) ∧
      (∀ y ∈ M, T y ∈ M) ∧ M ≠ ⊥ ∧ M ≠ ⊤ := by
  let S := orthogonalTo x
  let M := orbitTest T 1 S
  have hmem : T x ∈ M := by
    change ∀ k : ℕ, (1 : ℓ2 →L[ℂ] ℓ2) ((T ^ k) (T x)) ∈ S
    intro k
    change ⟪x, (T ^ k) (T x)⟫_ℂ = 0
    have h := htail (k+1) (by omega)
    rw [pow_succ T k] at h
    exact h
  have hTx : T x ≠ 0 := by
    intro he
    apply hx
    exact hinj (he.trans (map_zero T).symm)
  have hb : M ≠ ⊥ := by
    intro h
    rw [h] at hmem
    exact hTx (by simpa using hmem)
  have htop : M ≠ ⊤ := by
    intro h
    have hm : x ∈ M := by rw [h]; exact Submodule.mem_top
    change ∀ k : ℕ, (1 : ℓ2 →L[ℂ] ℓ2) ((T ^ k) x) ∈ S at hm
    have h0 := hm 0
    rw [pow_zero] at h0
    change ⟪x, x⟫_ℂ = 0 at h0
    exact hx (by simpa using h0)
  exact ⟨M, orbitTest_closed T 1 S (orthogonalTo_closed x),
    orbitTest_invariant T 1 S, hb, htop⟩

/-- General obstruction, independent of the construction and of group axioms. -/
theorem no_separating_joint_weight {ι : Type*}
    (T : ℓ2 →L[ℂ] ℓ2) (ht : InvTrivial T) (hinj : Function.Injective T)
    (W : ι → ℓ2 →L[ℂ] ℓ2) (φ : ι → ℂ)
    (hn : ∀ i v, ‖W i v‖ = ‖v‖)
    (hs : ∀ i v, W i (T v) = φ i • T (W i v))
    (hsep : ∀ k : ℕ, 0 < k → ∃ i, φ i ^ k ≠ 1) :
    ¬ ∃ (x : ℓ2) (weight : ι → ℂ), x ≠ 0 ∧ ∀ i, W i x = weight i • x := by
  rintro ⟨x, weight, hx, he⟩
  obtain ⟨M, hc, hi, hb, htop⟩ := tail_orbit_obstruction T hinj x hx
    (joint_weight_tail_orthogonal T W φ weight hn hs hsep x hx he)
  exact (ht M hc hi).elim hb htop

/-- Every circle-indexed isometric degree-one family has no common nonzero
    eigenvector if T is injective and has trivial closed invariant lattice.
    No continuity or representation assumptions are used in this lemma. -/
theorem no_circle_common_weight (T : ℓ2 →L[ℂ] ℓ2) (ht : InvTrivial T)
    (hinj : Function.Injective T) (W : Circle → ℓ2 →L[ℂ] ℓ2)
    (hn : ∀ z v, ‖W z v‖ = ‖v‖)
    (hs : ∀ (z : Circle) v, W z (T v) = (z : ℂ) • T (W z v)) :
    ¬ ∃ (x : ℓ2) (weight : Circle → ℂ), x ≠ 0 ∧ ∀ z, W z x = weight z • x := by
  exact no_separating_joint_weight T ht hinj W (fun z => (z : ℂ)) hn hs circle_phase_separates

end IPSG3C2A

#check IPSG3C2A.no_circle_common_weight
#print axioms IPSG3C2A.circle_phase_separates
#print axioms IPSG3C2A.eigenvalue_ne_zero
#print axioms IPSG3C2A.joint_weight_tail_orthogonal
#print axioms IPSG3C2A.orthogonalTo
#print axioms IPSG3C2A.orthogonalTo_closed
#print axioms IPSG3C2A.tail_orbit_obstruction
#print axioms IPSG3C2A.no_separating_joint_weight
#print axioms IPSG3C2A.no_circle_common_weight
