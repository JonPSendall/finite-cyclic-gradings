/-
IPS G3a.1: algebraic sector witnesses and exact grading order.
Uses accepted G2c construction, retaining the compatible embeddings.
Original Anthropic construction: Apache-2.0; LICENSE and NOTICE retained.
-/
import IPSG2C

open Polynomial Module Filter IspMinimal IPSG2A
open scoped InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

namespace IPSG3A1

/-- Closed homogeneous sector for a specified eigenvalue. -/
def sector (U : ℓ2 →L[ℂ] ℓ2) (z : ℂ) : Submodule ℂ ℓ2 where
  carrier := {x | U x = z • x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change U x = z • x at hx
    change U y = z • y at hy
    change U (x + y) = z • (x + y)
    rw [map_add, hx, hy, smul_add]
  smul_mem' := by
    intro a x hx
    change U x = z • x at hx
    change U (a • x) = z • (a • x)
    rw [map_smul, hx, smul_smul, smul_smul, mul_comm a z]

theorem sector_closed (U : ℓ2 →L[ℂ] ℓ2) (z : ℂ) :
    IsClosed (sector U z : Set ℓ2) := by
  change IsClosed {x : ℓ2 | U x = z • x}
  have hz : Continuous (fun x : ℓ2 => z • x) := by
    exact (z • (1 : ℓ2 →L[ℂ] ℓ2)).continuous
  exact isClosed_eq U.continuous hz

theorem sector_step (U T : ℓ2 →L[ℂ] ℓ2) (ω z : ℂ)
    (hs : ∀ x, U (T x) = ω • T (U x))
    (x : ℓ2) (hx : x ∈ sector U z) : T x ∈ sector U (ω * z) := by
  change U x = z • x at hx
  change U (T x) = (ω * z) • T x
  rw [hs, hx, map_smul, smul_smul]

theorem sector_power_invariant (U T : ℓ2 →L[ℂ] ℓ2) (ω z : ℂ) (m : ℕ)
    (hω : ω ^ m = 1) (hs : ∀ x, U (T x) = ω • T (U x))
    (x : ℓ2) (hx : x ∈ sector U z) : (T ^ m) x ∈ sector U z := by
  change U x = z • x at hx
  change U ((T ^ m) x) = z • (T ^ m) x
  rw [IPSG1B2.grade_pow_apply U T ω hs, hω, one_smul, hx, map_smul]

/-- Every power below the block index is nonzero on any cyclic vector. -/
theorem cyclic_power_ne {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A : E →L[ℂ] E) (q : ℕ) (hblock : IsBlock A q)
    (e : E) (hcyc : ∀ v : E, ∃ p : ℂ[X], aeval A p e = v)
    (k : ℕ) (hk : k < q) : (A ^ k) e ≠ 0 := by
  intro he
  apply IPSQ2.block_power_ne_zero A q k hblock hk
  apply ContinuousLinearMap.ext
  intro v
  change (A ^ k) v = 0
  obtain ⟨p, hp⟩ := hcyc v
  have hc : A ^ k * aeval A p = aeval A p * A ^ k := by
    calc
      A ^ k * aeval A p = aeval A ((X : ℂ[X]) ^ k * p) := by
        rw [map_mul, map_pow, aeval_X]
      _ = aeval A (p * (X : ℂ[X]) ^ k) := by rw [mul_comm ((X : ℂ[X]) ^ k) p]
      _ = aeval A p * A ^ k := by rw [map_mul, map_pow, aeval_X]
  have hv := congrArg (fun B : E →L[ℂ] E => B e) hc
  change (A ^ k) (aeval A p e) = aeval A p ((A ^ k) e) at hv
  rw [hp, he, map_zero] at hv
  exact hv

variable (c : GradeSpec)

theorem finite_sector_witness (n j : ℕ) (hj : j < IPSG2C.dimN c n) :
    ∃ v : (wTower c).K n, v ≠ 0 ∧ IPSG2B.Z c n v = c.ω ^ j • v := by
  let a := gLevelSeq c n
  have hj' : j < a.level.q := hj
  have hv := cyclic_power_ne a.level.T a.level.q a.level.block a.e a.cyclic j hj'
  have hg := IPSG1B2.grade_pow_apply a.Z a.level.T c.ω a.grade j a.e
  rw [a.fixed] at hg
  exact ⟨(a.level.T ^ j) a.e, hv, hg⟩

theorem first_level_large : c.m ≤ IPSG2C.dimN c 1 := by
  have hq : 3 ≤ IPSG2C.dimN c 1 := IPSG2C.dim_ge_three c 0
  have hm : IPSG2C.dimN c 1 % c.m = 1 := (gLevelSeq c 1).qmod
  by_contra! h
  rw [Nat.mod_eq_of_lt h] at hm
  omega

theorem sector_witness
    (J : ∀ n, (wTower c).K n →ₗᵢ[ℂ] ℓ2)
    (U : ℓ2 →L[ℂ] ℓ2)
    (hU : ∀ n (v : (wTower c).K n), U (J n v) = J n (IPSG2B.Z c n v))
    (j : ℕ) (hj : j < c.m) :
    ∃ x : ℓ2, x ≠ 0 ∧ x ∈ sector U (c.ω ^ j) := by
  obtain ⟨v, hv, hg⟩ := finite_sector_witness c 1 j (hj.trans_le (first_level_large c))
  refine ⟨J 1 v, ?_, ?_⟩
  · intro hz
    apply hv
    exact (J 1).injective (hz.trans (map_zero (J 1)).symm)
  · change U (J 1 v) = c.ω ^ j • J 1 v
    calc
      U (J 1 v) = J 1 (IPSG2B.Z c 1 v) := hU 1 v
      _ = J 1 (c.ω ^ j • v) := congrArg (fun w => J 1 w) hg
      _ = c.ω ^ j • J 1 v := by rw [map_smul]

theorem eigen_power (U : ℓ2 →L[ℂ] ℓ2) (z : ℂ) (v : ℓ2)
    (hv : U v = z • v) (k : ℕ) : (U ^ k) v = z ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' U]
    change U ((U ^ k) v) = z ^ (k + 1) • v
    rw [ih, map_smul, hv, smul_smul, pow_succ]

/-- Primitivity is expressed by the explicit absence of smaller positive powers equal to one. -/
theorem exact_order_of_eigenvector (U : ℓ2 →L[ℂ] ℓ2) (ω : ℂ) (m : ℕ)
    (hp : ∀ k : ℕ, 0 < k → k < m → ω ^ k ≠ 1)
    (v : ℓ2) (hv : v ≠ 0) (he : U v = ω • v)
    (k : ℕ) (hk : 0 < k) (hkm : k < m) : U ^ k ≠ 1 := by
  intro h
  have hpow := eigen_power U ω v he k
  rw [h] at hpow
  change v = ω ^ k • v at hpow
  have hz : (ω ^ k - 1) • v = 0 := by
    rw [sub_smul, one_smul, ← hpow, sub_self]
  rcases smul_eq_zero.mp hz with hzero | hzero
  · exact hp k hk hkm (sub_eq_zero.mp hzero)
  · exact hv hzero

/-- Combined result retaining a nonzero vector in every labelled sector. -/
theorem exists_graded_sectors
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1) :
    ∃ T U : ℓ2 →L[ℂ] ℓ2,
      ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
      (∀ n : ℕ, 1 ≤ n → ‖T ^ IPSG2C.dimN c n‖ ≤
        (1 / 2 : ℝ) ^ ((n + 2) * IPSG2C.dimN c n)) ∧
      (∀ x : ℓ2, ‖U x‖ = ‖x‖) ∧ U ^ c.m = 1 ∧
      (∀ k : ℕ, 0 < k → k < c.m → U ^ k ≠ 1) ∧
      (∀ x : ℓ2, U (T x) = c.ω • T (U x)) ∧
      (∀ j : ℕ, j < c.m → ∃ x : ℓ2, x ≠ 0 ∧ x ∈ sector U (c.ω ^ j)) ∧
      (∀ M : Submodule ℂ ℓ2, IsClosed (M : Set ℓ2) →
        (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤) := by
  obtain ⟨J, hJ⟩ := exists_embed (wTower c).K (wTower c).V (wTower c).rank_lt
  obtain ⟨T, hn, hi⟩ := (wTower c).exists_limit_op J hJ
  obtain ⟨U, _, hU⟩ := IPSG2B.exists_grade_extension c J hJ
  have hT := (wTower c).isLimit_of_inter J hJ T hn hi
  have hs := IPSG2B.grade_extension_symmetry c J hJ U T hU hi
  have hw := sector_witness c J U hU
  obtain ⟨v, hv, he⟩ := hw 1 c.hm
  change U v = c.ω ^ (1 : ℕ) • v at he
  rw [pow_one] at he
  refine ⟨T, U, hT.norm_le, IPSG2C.witness_spectral_radius_zero c J T hT,
    IPSG2C.limit_geometric_bound c J T hT,
    IPSG2B.grade_extension_norm c J hJ U hU,
    IPSG2B.grade_extension_order c J hJ U hU,
    exact_order_of_eigenvector U c.ω c.m hp v hv he, hs, hw, ?_⟩
  intro M hM hinv
  exact (wTower c).no_invariant_subspace J hJ T hT M hM hinv

end IPSG3A1

#check IPSG3A1.exists_graded_sectors
#print axioms IPSG3A1.sector
#print axioms IPSG3A1.sector_closed
#print axioms IPSG3A1.sector_step
#print axioms IPSG3A1.sector_power_invariant
#print axioms IPSG3A1.cyclic_power_ne
#print axioms IPSG3A1.finite_sector_witness
#print axioms IPSG3A1.first_level_large
#print axioms IPSG3A1.sector_witness
#print axioms IPSG3A1.eigen_power
#print axioms IPSG3A1.exact_order_of_eigenvector
#print axioms IPSG3A1.exists_graded_sectors
