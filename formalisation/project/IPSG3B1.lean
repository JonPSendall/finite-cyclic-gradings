/-
IPS G3b.1: sector transitivity from finite Fourier extraction.
Original Anthropic construction: Apache-2.0; LICENSE and NOTICE retained.
-/
import IPSG3A2

open Polynomial Module Filter IspMinimal IPSG2A IPSG3A1 IPSG3A2
open scoped InnerProductSpace Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

namespace IPSG3B1

def InvTrivial (T : ℓ2 →L[ℂ] ℓ2) : Prop :=
  ∀ M : Submodule ℂ ℓ2, IsClosed (M : Set ℓ2) →
    (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

/-- Unnormalised Fourier extraction as a continuous linear map. -/
def fourierMap (U : ℓ2 →L[ℂ] ℓ2) (z : ℂ) (m : ℕ) : ℓ2 →L[ℂ] ℓ2 :=
  ∑ k ∈ Finset.range m, z ^ k • U ^ k

theorem fourier_apply (U : ℓ2 →L[ℂ] ℓ2) (z : ℂ) (m : ℕ) (x : ℓ2) :
    fourierMap U z m x = raw U z m x := by
  unfold fourierMap raw
  classical
  induction Finset.range m using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    change z ^ k • (U ^ k) x + (∑ a ∈ s, z ^ a • U ^ a) x =
      z ^ k • (U ^ k) x + ∑ a ∈ s, z ^ a • (U ^ a) x
    rw [ih]

theorem fourier_on_eigen (U : ℓ2 →L[ℂ] ℓ2) (z w : ℂ) (m : ℕ)
    (x : ℓ2) (hx : x ∈ sector U w) :
    fourierMap U z m x = (∑ k ∈ Finset.range m, (z * w) ^ k) • x := by
  change U x = w • x at hx
  rw [fourier_apply, raw, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [eigen_power U w x hx k, smul_smul, mul_pow]

variable (c : GradeSpec)

/-- A power below one full period is detected only at residue zero. -/
theorem fourier_on_shift (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (U T : ℓ2 →L[ℂ] ℓ2) (hs : ∀ x, U (T x) = c.ω • T (U x))
    (j r : ℕ) (hr : r < c.m) (x : ℓ2) (hx : x ∈ sector U (c.ω ^ j)) :
    fourierMap U (c.ω ^ j)⁻¹ c.m ((T ^ r) x) =
      if r = 0 then (c.m : ℂ) • x else 0 := by
  have hw : (T ^ r) x ∈ sector U (c.ω ^ r * c.ω ^ j) := by
    change U x = c.ω ^ j • x at hx
    change U ((T ^ r) x) = (c.ω ^ r * c.ω ^ j) • (T ^ r) x
    rw [IPSG1B2.grade_pow_apply U T c.ω hs, hx, map_smul, smul_smul]
  rw [fourier_on_eigen U _ _ _ _ hw]
  have hz : (c.ω ^ j)⁻¹ * (c.ω ^ r * c.ω ^ j) = c.ω ^ r := by
    calc
      _ = c.ω ^ r * ((c.ω ^ j)⁻¹ * c.ω ^ j) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ (phase_ne_zero c)), mul_one]
  rw [hz]
  by_cases he : r = 0
  · subst r
    simp
  · rw [if_neg he, geom_zero (c.ω ^ r) c.m]
    · exact zero_smul _ _
    · rw [← pow_mul, Nat.mul_comm r c.m, pow_mul, c.phase, one_pow]
    · exact hp r (by omega) hr

/-- Closed subspace of vectors whose projected forward orbit stays in M. -/
def orbitTest (T P : ℓ2 →L[ℂ] ℓ2) (M : Submodule ℂ ℓ2) : Submodule ℂ ℓ2 where
  carrier := {x | ∀ k : ℕ, P ((T ^ k) x) ∈ M}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy k
    change ∀ k : ℕ, P ((T ^ k) x) ∈ M at hx
    change ∀ k : ℕ, P ((T ^ k) y) ∈ M at hy
    change P ((T ^ k) (x + y)) ∈ M
    rw [map_add, map_add]
    exact M.add_mem (hx k) (hy k)
  smul_mem' := by
    intro a x hx k
    change ∀ k : ℕ, P ((T ^ k) x) ∈ M at hx
    change P ((T ^ k) (a • x)) ∈ M
    rw [map_smul, map_smul]
    exact M.smul_mem a (hx k)

theorem orbitTest_closed (T P : ℓ2 →L[ℂ] ℓ2) (M : Submodule ℂ ℓ2)
    (hM : IsClosed (M : Set ℓ2)) : IsClosed (orbitTest T P M : Set ℓ2) := by
  have he : (orbitTest T P M : Set ℓ2) =
      ⋂ k : ℕ, (fun x : ℓ2 => P ((T ^ k) x)) ⁻¹' (M : Set ℓ2) := by
    ext x
    change (∀ k : ℕ, P ((T ^ k) x) ∈ M) ↔ _
    simp
  rw [he]
  exact isClosed_iInter fun k => hM.preimage (P.continuous.comp (T ^ k).continuous)

theorem orbitTest_invariant (T P : ℓ2 →L[ℂ] ℓ2) (M : Submodule ℂ ℓ2)
    (x : ℓ2) (hx : x ∈ orbitTest T P M) : T x ∈ orbitTest T P M := by
  change ∀ k : ℕ, P ((T ^ k) x) ∈ M at hx
  change ∀ k : ℕ, P ((T ^ k) (T x)) ∈ M
  intro k
  have h := hx (k+1)
  rw [pow_succ T k] at h
  exact h

/-- The ambient closed submodule formulation of internal sector transitivity. -/
theorem sector_transitive
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (U T : ℓ2 →L[ℂ] ℓ2) (hs : ∀ x, U (T x) = c.ω • T (U x))
    (ht : InvTrivial T) (j : ℕ) (M : Submodule ℂ ℓ2)
    (hle : M ≤ sector U (c.ω ^ j)) (hM : IsClosed (M : Set ℓ2))
    (hi : ∀ x ∈ M, (T ^ c.m) x ∈ M) : M = ⊥ ∨ M = sector U (c.ω ^ j) := by
  classical
  by_cases hbot : M = ⊥
  · exact Or.inl hbot
  right
  let P := fourierMap U (c.ω ^ j)⁻¹ c.m
  let N := orbitTest T P M
  have hMN : M ≤ N := by
    intro x hx
    change ∀ k : ℕ, P ((T ^ k) x) ∈ M
    intro k
    let r := k % c.m
    let l := k / c.m
    have hr : r < c.m := Nat.mod_lt _ (by have := c.hm; omega)
    have hk : k = r + c.m * l := (Nat.mod_add_div k c.m).symm
    have hpow : ∀ a : ℕ, ((T ^ c.m) ^ a) x ∈ M := by
      intro a
      induction a with
      | zero => exact hx
      | succ a ih =>
        rw [pow_succ']
        exact hi _ ih
    let y := ((T ^ c.m) ^ l) x
    have hy : y ∈ M := hpow l
    have he : (T ^ k) x = (T ^ r) y := by
      rw [hk, pow_add, pow_mul] <;> rfl
    rw [he]
    have h := fourier_on_shift c hp U T hs j r hr y (hle hy)
    change P ((T ^ r) y) = (if r = 0 then (c.m : ℂ) • y else 0) at h
    rw [h]
    split_ifs
    · exact M.smul_mem _ hy
    · exact M.zero_mem
  have hNbot : N ≠ ⊥ := by
    intro h
    apply hbot
    apply le_antisymm _ bot_le
    exact hMN.trans h.le
  have hNtop : N = ⊤ :=
    (ht N (orbitTest_closed T P M hM) (orbitTest_invariant T P M)).resolve_left hNbot
  apply le_antisymm hle
  intro x hx
  have hxN : x ∈ N := by rw [hNtop]; exact Submodule.mem_top
  change ∀ k : ℕ, P ((T ^ k) x) ∈ M at hxN
  have hxP := hxN 0
  rw [pow_zero] at hxP
  change P x ∈ M at hxP
  have h := fourier_on_shift c hp U T hs j 0 (by have := c.hm; omega) x hx
  have hPx : P x = (c.m : ℂ) • x := by
    calc
      P x = P ((T ^ (0 : ℕ)) x) := by rw [pow_zero] <;> rfl
      _ = (if (0 : ℕ) = 0 then (c.m : ℂ) • x else 0) := h
      _ = (c.m : ℂ) • x := if_pos rfl
  rw [hPx] at hxP
  have hm : (c.m : ℂ) ≠ 0 := by exact_mod_cast (show c.m ≠ 0 by have := c.hm; omega)
  have hmem := M.smul_mem (c.m : ℂ)⁻¹ hxP
  rwa [smul_smul, inv_mul_cancel₀ hm, one_smul] at hmem

/-- Combined result for the very same graded quasinilpotent contraction. -/
theorem exists_transitive_sectors
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1) :
    ∃ T U : ℓ2 →L[ℂ] ℓ2,
      ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
      (∀ n : ℕ, 1 ≤ n → ‖T ^ IPSG2C.dimN c n‖ ≤
        (1 / 2 : ℝ) ^ ((n + 2) * IPSG2C.dimN c n)) ∧
      (∀ x : ℓ2, ‖U x‖ = ‖x‖) ∧ U ^ c.m = 1 ∧
      (∀ k : ℕ, 0 < k → k < c.m → U ^ k ≠ 1) ∧
      (∀ x : ℓ2, U (T x) = c.ω • T (U x)) ∧
      (∀ j : ℕ, j < c.m → ∃ x : ℓ2, x ≠ 0 ∧ x ∈ sector U (c.ω ^ j)) ∧
      (∀ j : ℕ, j < c.m → ¬ FiniteDimensional ℂ (sector U (c.ω ^ j))) ∧
      (∀ i j : ℕ, i < c.m → j < c.m → i ≠ j →
        ∀ x y : ℓ2, x ∈ sector U (c.ω ^ i) → y ∈ sector U (c.ω ^ j) → ⟪x, y⟫_ℂ = 0) ∧
      (∀ x : ℓ2, ∃ v : ℕ → ℓ2, (∀ j < c.m, v j ∈ sector U (c.ω ^ j)) ∧
        (∑ j ∈ Finset.range c.m, v j) = x) ∧
      (∀ j : ℕ, j < c.m → ∀ x ∈ sector U (c.ω ^ j), (T ^ c.m) x ∈ sector U (c.ω ^ j)) ∧
      InvTrivial T ∧
      (∀ j : ℕ, j < c.m → ∀ M : Submodule ℂ ℓ2, M ≤ sector U (c.ω ^ j) →
        IsClosed (M : Set ℓ2) → (∀ x ∈ M, (T ^ c.m) x ∈ M) →
        M = ⊥ ∨ M = sector U (c.ω ^ j)) := by
  obtain ⟨T, U, hn, hr, hdec, hnorm, horder, hexact, hs, hw, hdim, horth, hsum, hinv, ht⟩ :=
    exists_orthogonal_infinite_sectors c hp
  exact ⟨T, U, hn, hr, hdec, hnorm, horder, hexact, hs, hw, hdim, horth, hsum, hinv, ht,
    fun j _ M hle hM hi => sector_transitive c hp U T hs ht j M hle hM hi⟩

end IPSG3B1

#check IPSG3B1.exists_transitive_sectors
#print axioms IPSG3B1.InvTrivial
#print axioms IPSG3B1.fourierMap
#print axioms IPSG3B1.fourier_apply
#print axioms IPSG3B1.fourier_on_eigen
#print axioms IPSG3B1.fourier_on_shift
#print axioms IPSG3B1.orbitTest
#print axioms IPSG3B1.orbitTest_closed
#print axioms IPSG3B1.orbitTest_invariant
#print axioms IPSG3B1.sector_transitive
#print axioms IPSG3B1.exists_transitive_sectors
