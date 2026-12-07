/-
IPS G3b.2a: injectivity, dense range and quasisimilar power sectors.
Original Anthropic construction: Apache-2.0; LICENSE and NOTICE retained.
-/
import IPSG3B1
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

open Polynomial Module Filter IspMinimal IPSG2A IPSG3A1 IPSG3A2 IPSG3B1
open scoped InnerProductSpace Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 500000

namespace IPSG3B2A

variable (c : GradeSpec)

/-- The nonzero sectors at residues zero and one are distinct. -/
theorem operator_ne_zero (U T : ℓ2 →L[ℂ] ℓ2)
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (ht : InvTrivial T)
    (hw : ∀ j < c.m, ∃ x : ℓ2, x ≠ 0 ∧ x ∈ sector U (c.ω ^ j)) : T ≠ 0 := by
  intro hT
  let S := sector U (c.ω ^ (0 : ℕ))
  obtain ⟨x, hx, hxS⟩ := hw 0 (by have := c.hm; omega)
  obtain ⟨y, hy, hyS⟩ := hw 1 c.hm
  have hSbot : S ≠ ⊥ := by
    intro h
    have hx' : x ∈ S := hxS
    rw [h] at hx'
    exact hx (by simpa using hx')
  have hStop : S ≠ ⊤ := by
    intro h
    have hy' : y ∈ S := by rw [h]; exact Submodule.mem_top
    change U y = c.ω ^ (0 : ℕ) • y at hy'
    change U y = c.ω ^ (1 : ℕ) • y at hyS
    have he : (c.ω ^ (0 : ℕ) - c.ω ^ (1 : ℕ)) • y = 0 := by
      rw [sub_smul, ← hy', ← hyS, sub_self]
    exact (phase_powers_distinct c hp 0 1 (by have := c.hm; omega) c.hm (by decide))
      (sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hy))
  have hinv : ∀ x ∈ S, T x ∈ S := by
    intro v _
    rw [hT]
    exact S.zero_mem
  exact hStop ((ht S (sector_closed U _) hinv).resolve_left hSbot)

/-- Kernel of a nonzero operator with no nontrivial closed invariant subspace is zero. -/
theorem operator_injective (T : ℓ2 →L[ℂ] ℓ2) (ht : InvTrivial T)
    (hne : T ≠ 0) : Function.Injective T := by
  let K := T.toLinearMap.ker
  have hc : IsClosed (K : Set ℓ2) := by
    change IsClosed {x : ℓ2 | T x = 0}
    exact isClosed_eq T.continuous continuous_const
  have hi : ∀ x ∈ K, T x ∈ K := by
    intro x hx
    change T x = 0 at hx
    rw [hx]
    exact K.zero_mem
  have htop : K ≠ ⊤ := by
    intro h
    apply hne
    apply ContinuousLinearMap.ext
    intro x
    have hx : x ∈ K := by rw [h]; exact Submodule.mem_top
    exact hx
  have hb : K = ⊥ := (ht K hc hi).resolve_right htop
  intro x y he
  have hxy : x - y ∈ K := by
    change T (x - y) = 0
    rw [map_sub, he, sub_self]
  rw [hb] at hxy
  have hz : x - y = 0 := by simpa using hxy
  exact sub_eq_zero.mp hz

/-- Closure preserves invariance, using the pinned continuous-linear-map API. -/
theorem closure_invariant (A : ℓ2 →L[ℂ] ℓ2) (S : Submodule ℂ ℓ2)
    (hi : ∀ x ∈ S, A x ∈ S) : ∀ x ∈ S.topologicalClosure, A x ∈ S.topologicalClosure := by
  have hmap : S.map A.toLinearMap ≤ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact hi x hx
  intro x hx
  have hy : A x ∈ S.topologicalClosure.map A.toLinearMap :=
    Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  exact (S.topologicalClosure_map A).trans (Submodule.topologicalClosure_mono hmap) hy

/-- The ambient range is dense. -/
theorem operator_dense_range (T : ℓ2 →L[ℂ] ℓ2) (ht : InvTrivial T)
    (hne : T ≠ 0) : DenseRange T := by
  let R := T.toLinearMap.range
  have hi : ∀ x ∈ R, T x ∈ R := by
    intro x _
    exact ⟨x, rfl⟩
  have hb : R.topologicalClosure ≠ ⊥ := by
    intro h
    apply hne
    apply ContinuousLinearMap.ext
    intro x
    have hx : T x ∈ R := ⟨x, rfl⟩
    have hx' := R.le_topologicalClosure hx
    rw [h] at hx'
    simpa using hx'
  have htop := (ht R.topologicalClosure R.isClosed_topologicalClosure
    (closure_invariant T R hi)).resolve_left hb
  change Dense (Set.range T)
  have hd := (Submodule.dense_iff_topologicalClosure_eq_top (s := R)).mpr htop
  exact hd

/-- Every natural power of an injective operator is injective. -/
theorem power_injective (T : ℓ2 →L[ℂ] ℓ2) (hT : Function.Injective T) (r : ℕ) :
    Function.Injective (T ^ r) := by
  induction r with
  | zero => intro x y h; exact h
  | succ r ih =>
    intro x y h
    rw [pow_succ' T] at h
    exact ih (hT h)

/-- Powers commute at the level of vector action. -/
theorem powers_commute_apply (T : ℓ2 →L[ℂ] ℓ2) (r s : ℕ) (x : ℓ2) :
    (T ^ r) ((T ^ s) x) = (T ^ s) ((T ^ r) x) := by
  change (T ^ r * T ^ s) x = (T ^ s * T ^ r) x
  rw [← pow_add, ← pow_add, Nat.add_comm r s]

/-- Every sector can be reached from every other sector by a forward power. -/
theorem phase_bridge (j k : ℕ) (hj : j < c.m) (hk : k < c.m) :
    ∃ r : ℕ, r < c.m ∧ c.ω ^ r * c.ω ^ j = c.ω ^ k := by
  by_cases h : j ≤ k
  · refine ⟨k-j, by omega, ?_⟩
    rw [← pow_add, Nat.sub_add_cancel h]
  · refine ⟨c.m - j + k, by omega, ?_⟩
    have he : c.m - j + k + j = c.m + k := by omega
    rw [← pow_add, he, pow_add, c.phase, one_mul]

/-- Homogeneous movement under an arbitrary power. -/
theorem power_maps_sector (U T : ℓ2 →L[ℂ] ℓ2)
    (hs : ∀ x, U (T x) = c.ω • T (U x)) (j k r : ℕ)
    (hr : c.ω ^ r * c.ω ^ j = c.ω ^ k) :
    ∀ x ∈ sector U (c.ω ^ j), (T ^ r) x ∈ sector U (c.ω ^ k) := by
  intro x hx
  change U x = c.ω ^ j • x at hx
  change U ((T ^ r) x) = c.ω ^ k • (T ^ r) x
  rw [IPSG1B2.grade_pow_apply U T c.ω hs, hx, map_smul, smul_smul, hr]

/-- An injective power that maps one sector into another has dense range there.
    Density is stated as equality of ambient submodule closures. -/
theorem bridge_dense (U T : ℓ2 →L[ℂ] ℓ2)
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (hs : ∀ x, U (T x) = c.ω • T (U x)) (ht : InvTrivial T)
    (hinj : Function.Injective T) (j k r : ℕ)
    (hw : ∃ x : ℓ2, x ≠ 0 ∧ x ∈ sector U (c.ω ^ j))
    (hr : c.ω ^ r * c.ω ^ j = c.ω ^ k) :
    ((sector U (c.ω ^ j)).map (T ^ r).toLinearMap).topologicalClosure = sector U (c.ω ^ k) := by
  let R := (sector U (c.ω ^ j)).map (T ^ r).toLinearMap
  have hle : R ≤ sector U (c.ω ^ k) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact power_maps_sector c U T hs j k r hr x hx
  have hi : ∀ x ∈ R, (T ^ c.m) x ∈ R := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    refine Submodule.mem_map.mpr ⟨(T ^ c.m) x, sector_power_invariant U T c.ω _ c.m c.phase hs x hx, ?_⟩
    exact powers_commute_apply T r c.m x
  have hb : R.topologicalClosure ≠ ⊥ := by
    intro h
    obtain ⟨x, hx, hxS⟩ := hw
    have hmem : (T ^ r) x ∈ R := Submodule.mem_map.mpr ⟨x, hxS, rfl⟩
    have hz := R.le_topologicalClosure hmem
    rw [h] at hz
    have hz0 : (T ^ r) x = 0 := by simpa using hz
    have he : (T ^ r) x = (T ^ r) 0 := hz0.trans (map_zero (T ^ r)).symm
    exact hx (power_injective T hinj r he)
  exact (sector_transitive c hp U T hs ht k R.topologicalClosure
    (R.topologicalClosure_minimal hle (sector_closed U _))
    R.isClosed_topologicalClosure (closure_invariant (T ^ c.m) R hi)).resolve_left hb

/-- The actual bounded operator on the sector subtype. -/
def restriction (U T : ℓ2 →L[ℂ] ℓ2)
    (hs : ∀ x, U (T x) = c.ω • T (U x)) (j : ℕ) :
    sector U (c.ω ^ j) →L[ℂ] sector U (c.ω ^ j) :=
  ((T ^ c.m).domRestrict (sector U (c.ω ^ j))).codRestrict (sector U (c.ω ^ j))
    (fun x => sector_power_invariant U T c.ω _ c.m c.phase hs x x.property)

/-- The actual bounded map between two sector subtypes. -/
def bridge (U T : ℓ2 →L[ℂ] ℓ2)
    (hs : ∀ x, U (T x) = c.ω • T (U x)) (j k r : ℕ)
    (hr : c.ω ^ r * c.ω ^ j = c.ω ^ k) :
    sector U (c.ω ^ j) →L[ℂ] sector U (c.ω ^ k) :=
  ((T ^ r).domRestrict (sector U (c.ω ^ j))).codRestrict (sector U (c.ω ^ k))
    (fun x => power_maps_sector c U T hs j k r hr x x.property)

theorem bridge_injective (U T : ℓ2 →L[ℂ] ℓ2)
    (hs : ∀ x, U (T x) = c.ω • T (U x)) (hinj : Function.Injective T)
    (j k r : ℕ) (hr : c.ω ^ r * c.ω ^ j = c.ω ^ k) :
    Function.Injective (bridge c U T hs j k r hr) := by
  intro x y h
  apply Subtype.ext
  apply power_injective T hinj r
  exact congrArg (fun z : sector U (c.ω ^ k) => (z : ℓ2)) h

theorem bridge_intertwines (U T : ℓ2 →L[ℂ] ℓ2)
    (hs : ∀ x, U (T x) = c.ω • T (U x))
    (j k r : ℕ) (hr : c.ω ^ r * c.ω ^ j = c.ω ^ k)
    (x : sector U (c.ω ^ j)) :
    bridge c U T hs j k r hr (restriction c U T hs j x) =
      restriction c U T hs k (bridge c U T hs j k r hr x) := by
  apply Subtype.ext
  exact powers_commute_apply T r c.m x

/-- A directed quasiaffinity: density expressed in the common ambient Hilbert space.
    Taking all ordered pairs supplies quasisimilarity, not bounded similarity. -/
theorem pairwise_bridges (U T : ℓ2 →L[ℂ] ℓ2)
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (hs : ∀ x, U (T x) = c.ω • T (U x)) (ht : InvTrivial T)
    (hinj : Function.Injective T)
    (hw : ∀ j < c.m, ∃ x : ℓ2, x ≠ 0 ∧ x ∈ sector U (c.ω ^ j))
    (j k : ℕ) (hj : j < c.m) (hk : k < c.m) :
    ∃ r : ℕ, r < c.m ∧ ∃ hr : c.ω ^ r * c.ω ^ j = c.ω ^ k,
      Function.Injective (bridge c U T hs j k r hr) ∧
      ((sector U (c.ω ^ j)).map (T ^ r).toLinearMap).topologicalClosure = sector U (c.ω ^ k) ∧
      (∀ x, bridge c U T hs j k r hr (restriction c U T hs j x) =
        restriction c U T hs k (bridge c U T hs j k r hr x)) := by
  obtain ⟨r, hrlt, hr⟩ := phase_bridge c j k hj hk
  exact ⟨r, hrlt, hr, bridge_injective c U T hs hinj j k r hr,
    bridge_dense c U T hp hs ht hinj j k r (hw j hj) hr,
    bridge_intertwines c U T hs j k r hr⟩

/-- The restriction's powers agree with the corresponding ambient powers. -/
theorem restriction_pow (U T : ℓ2 →L[ℂ] ℓ2)
    (hs : ∀ x, U (T x) = c.ω • T (U x)) (j n : ℕ)
    (x : sector U (c.ω ^ j)) :
    (((restriction c U T hs j ^ n) x : sector U (c.ω ^ j)) : ℓ2) = ((T ^ c.m) ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change (T ^ c.m) (((restriction c U T hs j ^ n) x : sector U (c.ω ^ j)) : ℓ2) =
      (T ^ c.m) (((T ^ c.m) ^ n) x)
    rw [ih]

theorem restriction_pow_bound (U T : ℓ2 →L[ℂ] ℓ2)
    (hs : ∀ x, U (T x) = c.ω • T (U x)) (j n : ℕ) :
    ‖restriction c U T hs j ^ n‖ ≤ ‖T ^ (c.m * n)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) 
  intro x
  change ‖(((restriction c U T hs j ^ n) x : sector U (c.ω ^ j)) : ℓ2)‖ ≤ _
  rw [restriction_pow, ← pow_mul]
  exact (T ^ (c.m * n)).le_opNorm (x : ℓ2)

/-- Quantitative decay of every power-sector restriction, inherited from the same T. -/
theorem restriction_decay (U T : ℓ2 →L[ℂ] ℓ2)
    (hs : ∀ x, U (T x) = c.ω • T (U x))
    (hdec : ∀ n : ℕ, 1 ≤ n → ‖T ^ IPSG2C.dimN c n‖ ≤
        (1 / 2 : ℝ) ^ ((n + 2) * IPSG2C.dimN c n)) (j n : ℕ) (hn : 1 ≤ n) :
    ‖restriction c U T hs j ^ IPSG2C.dimN c n‖ ≤
      (1 / 2 : ℝ) ^ ((n + 2) * IPSG2C.dimN c n) := by
  let d := IPSG2C.dimN c n
  have hm : 0 < c.m := by have := c.hm; omega
  calc
    ‖restriction c U T hs j ^ d‖ ≤ ‖T ^ (c.m * d)‖ := restriction_pow_bound c U T hs j d
    _ = ‖(T ^ d) ^ c.m‖ := by rw [Nat.mul_comm c.m d, pow_mul]
    _ ≤ ‖T ^ d‖ ^ c.m := norm_pow_le' _ hm
    _ ≤ ((1 / 2 : ℝ) ^ ((n+2)*d)) ^ c.m := pow_le_pow_left₀ (norm_nonneg _) (hdec n hn) _
    _ ≤ (1 / 2 : ℝ) ^ ((n+2)*d) := by
      rw [← pow_mul]
      apply pow_right_anti₀ (by norm_num) (by norm_num)
      have h := Nat.mul_le_mul_left ((n+2)*d) (show 1 ≤ c.m by omega)
      simpa only [mul_one] using h

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- Generic spectral argument, isolated from dependent sector types. -/
theorem spectral_radius_zero_of_decay {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (d : ℕ → ℕ)
    (hd : ∀ n : ℕ, 1 ≤ d n)
    (hdec : ∀ n : ℕ, 1 ≤ n → ‖A ^ d n‖ ≤
      (1 / 2 : ℝ) ^ ((n + 2) * d n)) : spectralRadius ℂ A = 0 := by
  have hz0 : ∀ z ∈ spectrum ℂ A, z = 0 := by
    intro z hz
    have hb : ∀ n : ℕ, ‖z‖ ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      let q := d (n+1)
      have hspec := spectrum.pow_mem_pow A q hz
      have hone : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hnorm : ‖z ^ q‖ ≤ ‖A ^ q‖ := by
        calc
          _ ≤ ‖A ^ q‖ * ‖(1 : E →L[ℂ] E)‖ := spectrum.norm_le_norm_mul_of_mem hspec
          _ ≤ ‖A ^ q‖ * 1 := mul_le_mul_of_nonneg_left hone (norm_nonneg _)
          _ = _ := mul_one _
      rw [norm_pow] at hnorm
      have hdec' : ‖A ^ q‖ ≤ (1 / 2 : ℝ) ^ ((n+1+2)*q) := hdec (n+1) (by omega)
      have hbound := hnorm.trans hdec'
      rw [pow_mul] at hbound
      have hqpos : 1 ≤ q := hd (n+1)
      have hq : q ≠ 0 := by omega
      have hv : ‖z‖ ≤ (1 / 2 : ℝ) ^ (n+1+2) :=
        (pow_le_pow_iff_left₀ (norm_nonneg z) (by positivity) hq).mp hbound
      exact hv.trans (pow_right_anti₀ (by norm_num) (by norm_num) (show n ≤ n+1+2 by omega))
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1/2 by norm_num) (show (1/2 : ℝ) < 1 by norm_num)
    exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto' ht hb) (norm_nonneg z))
  rw [spectralRadius_eq_of_unital]
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    simp [hz0 z hz]
  · exact bot_le

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- Transfer the existing Q5 spectral-value argument to a sector restriction. -/
theorem restriction_spectral_radius_zero (U T : ℓ2 →L[ℂ] ℓ2)
    (hs : ∀ x, U (T x) = c.ω • T (U x))
    (hdec : ∀ n : ℕ, 1 ≤ n → ‖T ^ IPSG2C.dimN c n‖ ≤
        (1 / 2 : ℝ) ^ ((n + 2) * IPSG2C.dimN c n)) (j : ℕ) :
    spectralRadius ℂ (restriction c U T hs j) = 0 := by
  let S := sector U (c.ω ^ j)
  letI : IsClosed (S : Set ℓ2) := sector_closed U _
  let A : S →L[ℂ] S := restriction c U T hs j
  change spectralRadius ℂ A = 0
  have hdec' : ∀ n : ℕ, 1 ≤ n → ‖A ^ IPSG2C.dimN c n‖ ≤
      (1 / 2 : ℝ) ^ ((n + 2) * IPSG2C.dimN c n) :=
    restriction_decay c U T hs hdec j
  exact spectral_radius_zero_of_decay A (IPSG2C.dimN c)
    (IPSG2C.dim_positive c) hdec'

/-- The power restriction itself remains injective. -/
theorem restriction_injective (U T : ℓ2 →L[ℂ] ℓ2)
    (hs : ∀ x, U (T x) = c.ω • T (U x)) (hinj : Function.Injective T) (j : ℕ) :
    Function.Injective (restriction c U T hs j) := by
  intro x y h
  apply Subtype.ext
  apply power_injective T hinj c.m
  exact congrArg (fun z : sector U (c.ω ^ j) => (z : ℓ2)) h

theorem exists_quasiaffine_sectors
    (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1) :
    ∃ T U : ℓ2 →L[ℂ] ℓ2,
      ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
      (∀ n : ℕ, 1 ≤ n → ‖T ^ IPSG2C.dimN c n‖ ≤
        (1 / 2 : ℝ) ^ ((n + 2) * IPSG2C.dimN c n)) ∧
      (∀ x : ℓ2, ‖U x‖ = ‖x‖) ∧ U ^ c.m = 1 ∧
      (∀ k : ℕ, 0 < k → k < c.m → U ^ k ≠ 1) ∧
      ∃ hs : (∀ x : ℓ2, U (T x) = c.ω • T (U x)),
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
        M = ⊥ ∨ M = sector U (c.ω ^ j)) ∧
      Function.Injective T ∧ DenseRange T ∧
      (∀ j < c.m, Function.Injective (restriction c U T hs j) ∧
        spectralRadius ℂ (restriction c U T hs j) = 0) ∧
      (∀ j k : ℕ, j < c.m → k < c.m →
        ∃ r : ℕ, r < c.m ∧ ∃ hr : c.ω ^ r * c.ω ^ j = c.ω ^ k,
          Function.Injective (bridge c U T hs j k r hr) ∧
          ((sector U (c.ω ^ j)).map (T ^ r).toLinearMap).topologicalClosure = sector U (c.ω ^ k) ∧
          (∀ x, bridge c U T hs j k r hr (restriction c U T hs j x) =
            restriction c U T hs k (bridge c U T hs j k r hr x))) := by
  obtain ⟨T, U, hn, hr, hdec, hnorm, horder, hexact, hs, hw, hdim, horth, hsum, hinv, ht, htrans⟩ :=
    exists_transitive_sectors c hp
  have hne := operator_ne_zero c U T hp ht hw
  have hinj := operator_injective T ht hne
  exact ⟨T, U, hn, hr, hdec, hnorm, horder, hexact, hs, hw, hdim, horth, hsum, hinv, ht, htrans,
    hinj, operator_dense_range T ht hne,
    fun j _ => ⟨restriction_injective c U T hs hinj j, restriction_spectral_radius_zero c U T hs hdec j⟩,
    fun j k hj hk => pairwise_bridges c U T hp hs ht hinj hw j k hj hk⟩

end IPSG3B2A

#check IPSG3B2A.exists_quasiaffine_sectors
#print axioms IPSG3B2A.operator_ne_zero
#print axioms IPSG3B2A.operator_injective
#print axioms IPSG3B2A.closure_invariant
#print axioms IPSG3B2A.operator_dense_range
#print axioms IPSG3B2A.power_injective
#print axioms IPSG3B2A.powers_commute_apply
#print axioms IPSG3B2A.phase_bridge
#print axioms IPSG3B2A.power_maps_sector
#print axioms IPSG3B2A.bridge_dense
#print axioms IPSG3B2A.restriction
#print axioms IPSG3B2A.bridge
#print axioms IPSG3B2A.bridge_injective
#print axioms IPSG3B2A.bridge_intertwines
#print axioms IPSG3B2A.pairwise_bridges
#print axioms IPSG3B2A.restriction_pow
#print axioms IPSG3B2A.restriction_pow_bound
#print axioms IPSG3B2A.restriction_decay
#print axioms IPSG3B2A.spectral_radius_zero_of_decay
#print axioms IPSG3B2A.restriction_spectral_radius_zero
#print axioms IPSG3B2A.restriction_injective
#print axioms IPSG3B2A.exists_quasiaffine_sectors
