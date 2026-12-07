/-
IPS G3a.2: orthogonal homogeneous decomposition and infinite sector dimension.
Uses the accepted G3a.1 construction and finite cyclic block basis.
Original Anthropic construction: Apache-2.0; LICENSE and NOTICE retained.
-/
import IPSG3A1

open Polynomial Module Filter IspMinimal IPSG2A IPSG3A1
open scoped InnerProductSpace Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

namespace IPSG3A2

variable (c : GradeSpec)

theorem phase_ne_zero : c.ω ≠ 0 := by
  intro h
  have hn := c.norm_phase
  rw [h, norm_zero] at hn
  norm_num at hn

theorem phase_powers_distinct
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (i j : ℕ) (hi : i < c.m) (hj : j < c.m) (hne : i ≠ j) :
    c.ω ^ i ≠ c.ω ^ j := by
  have step : ∀ a b : ℕ, a < b → b < c.m → c.ω ^ a ≠ c.ω ^ b := by
    intro a b hab hb he
    have hidx : b = a + (b - a) := by omega
    have hmul : c.ω ^ a * c.ω ^ (b-a) = c.ω ^ a * 1 := by
      rw [← pow_add, ← hidx, mul_one, he]
    exact hp (b-a) (by omega) (by omega)
      (mul_left_cancel₀ (pow_ne_zero _ (phase_ne_zero c)) hmul)
  rcases lt_or_gt_of_ne hne with h | h
  · exact step i j h hj
  · exact Ne.symm (step j i h hi)

/-- Isometric eigenspaces for distinct eigenvalues are orthogonal. -/
theorem sector_orthogonal (U : ℓ2 →L[ℂ] ℓ2)
    (hn : ∀ x : ℓ2, ‖U x‖ = ‖x‖) (z w : ℂ) (hzw : z ≠ w)
    (x y : ℓ2) (hx : x ∈ sector U z) (hy : y ∈ sector U w) :
    ⟪x, y⟫_ℂ = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  change U x = z • x at hx
  change U y = w • y at hy
  let L : ℓ2 →ₗᵢ[ℂ] ℓ2 := { U.toLinearMap with norm_map' := hn }
  have hxx : ⟪x, x⟫_ℂ ≠ 0 := by
    first | simpa using hx0 | exact? 
  have h1 := L.inner_map_map x x
  change ⟪U x, U x⟫_ℂ = ⟪x, x⟫_ℂ at h1
  rw [hx, inner_smul_left, inner_smul_right, ← mul_assoc] at h1
  have hz : (starRingEnd ℂ) z * z = 1 := by
    apply mul_right_cancel₀ hxx
    simpa only [one_mul] using h1
  have hs : (starRingEnd ℂ) z ≠ 0 := by
    intro h
    rw [h, zero_mul] at hz
    exact zero_ne_one hz
  have h2 := L.inner_map_map x y
  change ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ at h2
  rw [hx, hy, inner_smul_left, inner_smul_right, ← mul_assoc] at h2
  by_contra hh
  have hw : (starRingEnd ℂ) z * w = 1 := by
    apply mul_right_cancel₀ hh
    simpa only [one_mul] using h2
  exact hzw (mul_left_cancel₀ hs (hz.trans hw.symm))

/-- Unnormalised finite Fourier component, using the inverse phase. -/
def raw (U : ℓ2 →L[ℂ] ℓ2) (z : ℂ) (m : ℕ) (x : ℓ2) : ℓ2 :=
  ∑ k ∈ Finset.range m, z ^ k • (U ^ k) x

theorem raw_eigen (U : ℓ2 →L[ℂ] ℓ2) (z w : ℂ) (m : ℕ)
    (hz : z ^ m = 1) (hzw : w * z = 1) (hU : U ^ m = 1) (x : ℓ2) :
    raw U z m x ∈ sector U w := by
  let f : ℕ → ℓ2 := fun k => z ^ k • (U ^ k) x
  have hend : f m = f 0 := by
    simp only [f, hz, hU, pow_zero, one_smul]
  have hshift : (∑ k ∈ Finset.range m, f (k+1)) = ∑ k ∈ Finset.range m, f k := by
    have h1 : (∑ k ∈ Finset.range m, f (k+1)) + f 0 =
        ∑ k ∈ Finset.range (m+1), f k := by
      first
      | exact (Finset.sum_range_succ' f m).symm
      | simpa only [add_comm] using (Finset.sum_range_succ' f m).symm
    have h2 := Finset.sum_range_succ f m
    rw [hend] at h2
    exact add_right_cancel (h1.trans h2)
  have hterm : ∀ k : ℕ, U (f k) = w • f (k+1) := by
    intro k
    change U (z ^ k • (U ^ k) x) = w • (z ^ (k+1) • (U ^ (k+1)) x)
    rw [map_smul, pow_succ' U]
    change z ^ k • U ((U ^ k) x) = w • (z ^ (k+1) • U ((U ^ k) x))
    rw [smul_smul, pow_succ' z, ← mul_assoc, hzw, one_mul]
  change U (∑ k ∈ Finset.range m, f k) = w • (∑ k ∈ Finset.range m, f k)
  rw [map_sum, Finset.smul_sum]
  calc
    (∑ k ∈ Finset.range m, U (f k)) = ∑ k ∈ Finset.range m, w • f (k+1) :=
      Finset.sum_congr rfl fun k _ => hterm k
    _ = _ := by rw [← Finset.smul_sum, hshift, Finset.smul_sum]

theorem geom_identity (a : ℂ) (n : ℕ) :
    (∑ j ∈ Finset.range n, a ^ j) * (a - 1) = a ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

theorem geom_zero (a : ℂ) (m : ℕ) (ha : a ^ m = 1) (hne : a ≠ 1) :
    (∑ j ∈ Finset.range m, a ^ j) = 0 := by
  have h := geom_identity a m
  rw [ha, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)

theorem inv_phase_sum
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (k : ℕ) (hk : k < c.m) :
    (∑ j ∈ Finset.range c.m, ((c.ω⁻¹) ^ j) ^ k) =
      if k = 0 then (c.m : ℂ) else 0 := by
  by_cases h : k = 0
  · subst k
    simp
  · rw [if_neg h]
    have he : ∀ j : ℕ, ((c.ω⁻¹) ^ j) ^ k = ((c.ω⁻¹) ^ k) ^ j := by
      intro j
      rw [← pow_mul, ← pow_mul, Nat.mul_comm j k]
    simp only [he]
    apply geom_zero
    · rw [← pow_mul, Nat.mul_comm k c.m, pow_mul, inv_pow, c.phase, inv_one, one_pow]
    · intro heq
      rw [inv_pow] at heq
      have hh := congrArg (fun z : ℂ => z⁻¹) heq
      simp only [inv_inv, inv_one] at hh
      exact hp k (by omega) hk hh

theorem raw_sum
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (U : ℓ2 →L[ℂ] ℓ2) (x : ℓ2) :
    (∑ j ∈ Finset.range c.m, raw U ((c.ω⁻¹) ^ j) c.m x) = (c.m : ℂ) • x := by
  unfold raw
  rw [Finset.sum_comm]
  calc
    (∑ k ∈ Finset.range c.m, ∑ j ∈ Finset.range c.m,
        ((c.ω⁻¹) ^ j) ^ k • (U ^ k) x) =
      ∑ k ∈ Finset.range c.m, (∑ j ∈ Finset.range c.m, ((c.ω⁻¹) ^ j) ^ k) • (U ^ k) x := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_smul]
    _ = _ := by
      have hz : 0 ∈ Finset.range c.m := Finset.mem_range.mpr (by have := c.hm; omega)
      rw [Finset.sum_eq_single 0]
      · simp [inv_phase_sum c hp 0 (Finset.mem_range.mp hz)]
      · intro k hk hk0
        rw [inv_phase_sum c hp k (Finset.mem_range.mp hk), if_neg hk0, zero_smul]
      · intro h
        exact (h hz).elim

/-- Each vector is a finite sum of vectors in the labelled sectors. -/
theorem sector_decomposition
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (U : ℓ2 →L[ℂ] ℓ2) (hU : U ^ c.m = 1) (x : ℓ2) :
    ∃ v : ℕ → ℓ2, (∀ j < c.m, v j ∈ sector U (c.ω ^ j)) ∧
      (∑ j ∈ Finset.range c.m, v j) = x := by
  let v : ℕ → ℓ2 := fun j => (c.m : ℂ)⁻¹ • raw U ((c.ω⁻¹) ^ j) c.m x
  have hm : (c.m : ℂ) ≠ 0 := by exact_mod_cast (show c.m ≠ 0 by have := c.hm; omega)
  refine ⟨v, ?_, ?_⟩
  · intro j _
    apply Submodule.smul_mem
    apply raw_eigen
    · rw [← pow_mul, Nat.mul_comm j c.m, pow_mul, inv_pow, c.phase, inv_one, one_pow]
    · rw [← mul_pow, mul_inv_cancel₀ (phase_ne_zero c), one_pow]
    · exact hU
  · change (∑ j ∈ Finset.range c.m, (c.m : ℂ)⁻¹ • raw U ((c.ω⁻¹) ^ j) c.m x) = x
    rw [← Finset.smul_sum, raw_sum c hp, smul_smul, inv_mul_cancel₀ hm, one_smul]

/-- A cyclic nilpotent block has its full cyclic family as a basis. -/
theorem block_cyclic_independent {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (A : K →L[ℂ] K) (q : ℕ) (hb : IsBlock A q) (e : K)
    (hc : ∀ v : K, ∃ p : ℂ[X], aeval A p e = v) :
    LinearIndependent ℂ (fun a : Fin q => (A ^ (a : ℕ)) e) := by
  have hs := span_pow_of_cyclic hb.pow_eq_zero hc
  exact linearIndependent_of_top_le_span_of_card_eq_finrank hs.ge (by simp [hb.finrank_eq])

theorem index_le_dim (n : ℕ) : n ≤ IPSG2C.dimN c n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hq := IPSG2C.dim_positive c n
    have hs := IPSG2C.slots_lower c n
    have h2 : 2 ≤ wSlots c n := by omega
    have hm := Nat.mul_le_mul_left (IPSG2C.dimN c n) h2
    rw [IPSG2C.dim_step]
    omega

/-- Arbitrarily large linearly independent homogeneous families, using actual tower embeddings. -/
theorem sector_independent_family
    (J : ∀ n, (wTower c).K n →ₗᵢ[ℂ] ℓ2)
    (U : ℓ2 →L[ℂ] ℓ2)
    (hU : ∀ n (v : (wTower c).K n), U (J n v) = J n (IPSG2B.Z c n v))
    (j N : ℕ) : ∃ v : Fin N → ℓ2, LinearIndependent ℂ v ∧
      ∀ i, v i ∈ sector U (c.ω ^ j) := by
  let n := j + c.m * N + 1
  let a := gLevelSeq c n
  have hdim : n ≤ a.level.q := index_le_dim c n
  let f : Fin N → Fin a.level.q := fun i =>
    ⟨j + c.m * (i : ℕ), by
      have h := Nat.mul_le_mul_left c.m i.isLt.le
      dsimp [n] at hdim
      omega⟩
  have hf : Function.Injective f := by
    intro i k h
    have he : j + c.m * (i : ℕ) = j + c.m * (k : ℕ) := congrArg Fin.val h
    have hmul := Nat.add_left_cancel he
    apply Fin.ext
    have hm : 0 < c.m := by have := c.hm; omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hlt' := Nat.mul_lt_mul_of_pos_left hlt hm
      omega
    · have hlt' := Nat.mul_lt_mul_of_pos_left hlt hm
      omega
  have hli := block_cyclic_independent a.level.T a.level.q a.level.block a.e a.cyclic
  have hsub : LinearIndependent ℂ (fun i : Fin N => (a.level.T ^ (f i : ℕ)) a.e) := by
    exact hli.comp f hf
  let v : Fin N → ℓ2 := fun i => J n ((a.level.T ^ (f i : ℕ)) a.e)
  refine ⟨v, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff] at hsub ⊢
    intro g hg
    apply hsub g
    let L : a.level.K →ₗ[ℂ] ℓ2 := (J n).toLinearMap
    apply (J n).injective
    change L (∑ i, g i • (a.level.T ^ (f i : ℕ)) a.e) = L 0
    change (∑ i, g i • L ((a.level.T ^ (f i : ℕ)) a.e)) = 0 at hg
    rw [map_sum, map_zero]
    simpa only [map_smul] using hg
  · intro i
    let b := (a.level.T ^ (f i : ℕ)) a.e
    have hgrade := IPSG1B2.grade_pow_apply a.Z a.level.T c.ω a.grade (f i : ℕ) a.e
    rw [a.fixed] at hgrade
    have he : c.ω ^ (f i : ℕ) = c.ω ^ j := by
      change c.ω ^ (j + c.m * (i : ℕ)) = c.ω ^ j
      rw [pow_add, pow_mul, c.phase, one_pow, mul_one]
    rw [he] at hgrade
    have hb : IPSG2B.Z c n b = c.ω ^ j • b := hgrade
    change U (J n b) = c.ω ^ j • J n b
    calc
      U (J n b) = J n (IPSG2B.Z c n b) := hU n b
      _ = J n (c.ω ^ j • b) := congrArg (fun w => J n w) hb
      _ = _ := by
        let L : a.level.K →ₗ[ℂ] ℓ2 := (J n).toLinearMap
        exact map_smul L (c.ω ^ j) b

theorem not_finite_of_families (S : Submodule ℂ ℓ2)
    (h : ∀ N : ℕ, ∃ v : Fin N → ℓ2, LinearIndependent ℂ v ∧ ∀ i, v i ∈ S) :
    ¬ FiniteDimensional ℂ S := by
  intro hfin
  letI : FiniteDimensional ℂ S := hfin
  let N := finrank ℂ S + 1
  obtain ⟨v, hv, hm⟩ := h N
  let w : Fin N → S := fun i => ⟨v i, hm i⟩
  have hw : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff] at hv ⊢
    intro g hg
    apply hv g
    have hh := congrArg S.subtype hg
    rw [map_sum, map_zero] at hh
    simpa only [map_smul, w, Submodule.subtype_apply] using hh
  have hcard : Fintype.card (Fin N) ≤ finrank ℂ S := by
    first | exact hw.fintype_card_le_finrank | exact?
  simp [N] at hcard

/-- All conclusions refer to the same pair of operators. -/
theorem exists_orthogonal_infinite_sectors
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
      (∀ M : Submodule ℂ ℓ2, IsClosed (M : Set ℓ2) →
        (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤) := by
  obtain ⟨J, hJ⟩ := exists_embed (wTower c).K (wTower c).V (wTower c).rank_lt
  obtain ⟨T, hn, hi⟩ := (wTower c).exists_limit_op J hJ
  obtain ⟨U, _, hU⟩ := IPSG2B.exists_grade_extension c J hJ
  have hT := (wTower c).isLimit_of_inter J hJ T hn hi
  have hs := IPSG2B.grade_extension_symmetry c J hJ U T hU hi
  have hw := sector_witness c J U hU
  have hnorm := IPSG2B.grade_extension_norm c J hJ U hU
  have horder := IPSG2B.grade_extension_order c J hJ U hU
  obtain ⟨v, hv, he⟩ := hw 1 c.hm
  change U v = c.ω ^ (1 : ℕ) • v at he
  rw [pow_one] at he
  refine ⟨T, U, hT.norm_le, IPSG2C.witness_spectral_radius_zero c J T hT,
    IPSG2C.limit_geometric_bound c J T hT, hnorm, horder,
    exact_order_of_eigenvector U c.ω c.m hp v hv he, hs, hw, ?_, ?_, ?_, ?_, ?_⟩
  · intro j _
    exact not_finite_of_families _ (sector_independent_family c J U hU j)
  · intro i j hi hj hne x y hx hy
    exact sector_orthogonal U hnorm _ _ (phase_powers_distinct c hp i j hi hj hne) x y hx hy
  · exact sector_decomposition c hp U horder
  · intro j _ x hx
    exact sector_power_invariant U T c.ω (c.ω ^ j) c.m c.phase hs x hx
  · intro M hM hinv
    exact (wTower c).no_invariant_subspace J hJ T hT M hM hinv

end IPSG3A2

#check IPSG3A2.exists_orthogonal_infinite_sectors
#print axioms IPSG3A2.phase_ne_zero
#print axioms IPSG3A2.phase_powers_distinct
#print axioms IPSG3A2.sector_orthogonal
#print axioms IPSG3A2.raw
#print axioms IPSG3A2.raw_eigen
#print axioms IPSG3A2.geom_identity
#print axioms IPSG3A2.geom_zero
#print axioms IPSG3A2.inv_phase_sum
#print axioms IPSG3A2.raw_sum
#print axioms IPSG3A2.sector_decomposition
#print axioms IPSG3A2.block_cyclic_independent
#print axioms IPSG3A2.index_le_dim
#print axioms IPSG3A2.sector_independent_family
#print axioms IPSG3A2.not_finite_of_families
#print axioms IPSG3A2.exists_orthogonal_infinite_sectors
