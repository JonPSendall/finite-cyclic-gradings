/-
IPS G3c.1: divisor grading and common-power reducing decompositions.
Original Anthropic construction: Apache-2.0; LICENSE and NOTICE retained.
-/
import IPSG3B2B

open Polynomial Module Filter IspMinimal IPSG2A IPSG3A1 IPSG3A2 IPSG3B1 IPSG3B2A IPSG3B2B
open scoped InnerProductSpace Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 500000

namespace IPSG3C1

variable (c : GradeSpec)

/-- Coarsen the cyclic grading from m = d*r to d. -/
def coarseSpec (d r : ℕ) (hd : 1 < d) (hm : c.m = d * r) : GradeSpec where
  m := d
  hm := hd
  ω := c.ω ^ r
  phase := by rw [← pow_mul, Nat.mul_comm r d, ← hm, c.phase]
  norm_phase := by rw [norm_pow, c.norm_phase, one_pow]

theorem factor_pos (d r : ℕ) (hm : c.m = d * r) : 0 < r := by
  by_contra h
  have hr : r = 0 := by omega
  have hc := c.hm
  rw [hr, mul_zero] at hm
  omega

theorem coarse_primitive (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (d r : ℕ) (hd : 1 < d) (hm : c.m = d * r) :
    ∀ k : ℕ, 0 < k → k < (coarseSpec c d r hd hm).m →
      (coarseSpec c d r hd hm).ω ^ k ≠ 1 := by
  intro k hk hkd
  change k < d at hkd
  change (c.ω ^ r) ^ k ≠ 1
  rw [← pow_mul]
  have hr := factor_pos c d r hm
  have hlt := Nat.mul_lt_mul_of_pos_left hkd hr
  rw [Nat.mul_comm r d, ← hm] at hlt
  exact hp (r*k) (Nat.mul_pos hr hk) hlt

theorem power_norm (U : ℓ2 →L[ℂ] ℓ2) (hn : ∀ x : ℓ2, ‖U x‖ = ‖x‖)
    (r : ℕ) (x : ℓ2) : ‖(U ^ r) x‖ = ‖x‖ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ' U]
    change ‖U ((U ^ r) x)‖ = ‖x‖
    exact (hn _).trans ih

theorem power_grade (U T : ℓ2 →L[ℂ] ℓ2) (ω : ℂ)
    (hs : ∀ x : ℓ2, U (T x) = ω • T (U x)) (r : ℕ) (x : ℓ2) :
    (U ^ r) (T x) = ω ^ r • T ((U ^ r) x) := by
  induction r with
  | zero => rw [pow_zero, pow_zero, one_smul] <;> rfl
  | succ r ih =>
    rw [pow_succ' U]
    change U ((U ^ r) (T x)) = ω ^ (r+1) • T (U ((U ^ r) x))
    rw [ih, map_smul, hs, smul_smul, pow_succ]

theorem coarse_order (U : ℓ2 →L[ℂ] ℓ2) (hU : U ^ c.m = 1)
    (hex : ∀ k : ℕ, 0 < k → k < c.m → U ^ k ≠ 1)
    (d r : ℕ) (hm : c.m = d*r) :
    (U ^ r) ^ d = 1 ∧ ∀ k : ℕ, 0 < k → k < d → (U ^ r) ^ k ≠ 1 := by
  constructor
  · rw [← pow_mul, Nat.mul_comm r d, ← hm, hU]
  · intro k hk hkd
    rw [← pow_mul]
    have hr := factor_pos c d r hm
    have hlt := Nat.mul_lt_mul_of_pos_left hkd hr
    rw [Nat.mul_comm r d, ← hm] at hlt
    exact hex (r*k) (Nat.mul_pos hr hk) hlt

/-- Every fine sector belongs to the coarse sector with the same residue. -/
theorem fine_le_coarse (U : ℓ2 →L[ℂ] ℓ2) (d r : ℕ) (hd : 1 < d)
    (hm : c.m = d*r) (j : ℕ) :
    sector U (c.ω ^ j) ≤ sector (U ^ r) ((coarseSpec c d r hd hm).ω ^ (j % d)) := by
  intro x hx
  change U x = c.ω ^ j • x at hx
  change (U ^ r) x = ((c.ω ^ r) ^ (j % d)) • x
  have hphase : (c.ω ^ r) ^ d = 1 := (coarseSpec c d r hd hm).phase
  have hj : j = j % d + d * (j / d) := (Nat.mod_add_div j d).symm
  have he : (c.ω ^ r) ^ j = (c.ω ^ r) ^ (j % d) := by
    calc
      (c.ω ^ r) ^ j = (c.ω ^ r) ^ (j % d + d * (j / d)) := congrArg (fun k : ℕ => (c.ω ^ r) ^ k) hj
      _ = _ := by rw [pow_add, pow_mul, hphase, one_pow, mul_one]
  calc
    (U ^ r) x = (c.ω ^ j) ^ r • x := eigen_power U _ x hx r
    _ = (c.ω ^ r) ^ j • x := by rw [← pow_mul, Nat.mul_comm j r, pow_mul]
    _ = _ := by rw [he]

/-- The properties of the coarser grading, stated independently of the tower. -/
structure DivisorData (b : GradeSpec) (T V : ℓ2 →L[ℂ] ℓ2) : Prop where
  primitive : ∀ k : ℕ, 0 < k → k < b.m → b.ω ^ k ≠ 1
  norm_preserving : ∀ x : ℓ2, ‖V x‖ = ‖x‖
  order : V ^ b.m = 1
  exact_order : ∀ k : ℕ, 0 < k → k < b.m → V ^ k ≠ 1
  symmetry : ∀ x : ℓ2, V (T x) = b.ω • T (V x)
  nonzero : ∀ j < b.m, ∃ x : ℓ2, x ≠ 0 ∧ x ∈ sector V (b.ω ^ j)
  closed : ∀ j : ℕ, IsClosed (sector V (b.ω ^ j) : Set ℓ2)
  orthogonal : ∀ i j : ℕ, i < b.m → j < b.m → i ≠ j →
    ∀ x y : ℓ2, x ∈ sector V (b.ω ^ i) → y ∈ sector V (b.ω ^ j) → ⟪x,y⟫_ℂ = 0
  decomposition : ∀ x : ℓ2, ∃ v : ℕ → ℓ2, (∀ j < b.m, v j ∈ sector V (b.ω ^ j)) ∧
    (∑ j ∈ Finset.range b.m, v j) = x
  invariant_multiple : ∀ k : ℕ, b.m ∣ k → ∀ j : ℕ, ∀ x ∈ sector V (b.ω ^ j),
    (T ^ k) x ∈ sector V (b.ω ^ j)
  transitive : ∀ j : ℕ, ∀ M : Submodule ℂ ℓ2, M ≤ sector V (b.ω ^ j) →
    IsClosed (M : Set ℓ2) → (∀ x ∈ M, (T ^ b.m) x ∈ M) →
    M = ⊥ ∨ M = sector V (b.ω ^ j)

theorem divisor_data (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (T U : ℓ2 →L[ℂ] ℓ2) (hn : ∀ x : ℓ2, ‖U x‖ = ‖x‖)
    (hU : U ^ c.m = 1) (hex : ∀ k : ℕ, 0 < k → k < c.m → U ^ k ≠ 1)
    (hs : ∀ x : ℓ2, U (T x) = c.ω • T (U x)) (ht : InvTrivial T)
    (hw : ∀ j < c.m, ∃ x : ℓ2, x ≠ 0 ∧ x ∈ sector U (c.ω ^ j))
    (d r : ℕ) (hd : 1 < d) (hm : c.m = d*r) :
    DivisorData (coarseSpec c d r hd hm) T (U ^ r) := by
  let b := coarseSpec c d r hd hm
  let V := U ^ r
  have hb : ∀ k : ℕ, 0 < k → k < b.m → b.ω ^ k ≠ 1 := coarse_primitive c hp d r hd hm
  have hvn : ∀ x : ℓ2, ‖V x‖ = ‖x‖ := power_norm U hn r
  have hvo : V ^ b.m = 1 := (coarse_order c U hU hex d r hm).1
  have hvex : ∀ k : ℕ, 0 < k → k < b.m → V ^ k ≠ 1 := (coarse_order c U hU hex d r hm).2
  have hvs : ∀ x : ℓ2, V (T x) = b.ω • T (V x) := power_grade U T c.ω hs r
  change DivisorData b T V
  refine ⟨hb, hvn, hvo, hvex, hvs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    change j < d at hj
    have hr := factor_pos c d r hm
    have hdm : d ≤ c.m := by
      rw [hm]
      have h := Nat.mul_le_mul_left d (show 1 ≤ r by omega)
      simpa only [mul_one] using h
    obtain ⟨x, hx, hxS⟩ := hw j (lt_of_lt_of_le hj hdm)
    have hxV := fine_le_coarse c U d r hd hm j hxS
    rw [Nat.mod_eq_of_lt hj] at hxV
    exact ⟨x, hx, hxV⟩
  · intro j
    exact sector_closed V (b.ω ^ j)
  · intro i j hi hj hij x y hx hy
    exact sector_orthogonal V hvn _ _ (phase_powers_distinct b hb i j hi hj hij) x y hx hy
  · exact sector_decomposition b hb V hvo
  · intro k hk j x hx
    obtain ⟨s, he⟩ := hk
    have hz : b.ω ^ k = 1 := by rw [he, pow_mul, b.phase, one_pow]
    exact sector_power_invariant V T b.ω (b.ω ^ j) k hz hvs x hx
  · intro j M hle hc hi
    exact sector_transitive b hb V T hvs ht j M hle hc hi

/-- Any common divisor d>1 of k and m supplies a reducing decomposition for T^k. -/
theorem gcd_data (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (T U : ℓ2 →L[ℂ] ℓ2) (hn : ∀ x : ℓ2, ‖U x‖ = ‖x‖)
    (hU : U ^ c.m = 1) (hex : ∀ k : ℕ, 0 < k → k < c.m → U ^ k ≠ 1)
    (hs : ∀ x : ℓ2, U (T x) = c.ω • T (U x)) (ht : InvTrivial T)
    (hw : ∀ j < c.m, ∃ x : ℓ2, x ≠ 0 ∧ x ∈ sector U (c.ω ^ j))
    (k : ℕ) (hd : 1 < Nat.gcd k c.m) :
    ∃ r : ℕ, ∃ hm : c.m = Nat.gcd k c.m * r,
      DivisorData (coarseSpec c (Nat.gcd k c.m) r hd hm) T (U ^ r) ∧
      ∀ j : ℕ, ∀ x ∈ sector (U ^ r) ((c.ω ^ r) ^ j),
        (T ^ k) x ∈ sector (U ^ r) ((c.ω ^ r) ^ j) := by
  obtain ⟨r, hm⟩ := Nat.gcd_dvd_right k c.m
  have hdata := divisor_data c hp T U hn hU hex hs ht hw (Nat.gcd k c.m) r hd hm
  refine ⟨r, hm, hdata, ?_⟩
  exact hdata.invariant_multiple k (Nat.gcd_dvd_left k c.m)

/-- Retain all previous graph properties for the same operator, and add every divisor. -/
theorem exists_divisor_hierarchy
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
            restriction c U T hs k (bridge c U T hs j k r hr x))) ∧
      (∀ j k : ℕ, j < c.m → k < c.m → j ≠ k →
        ∃ r : ℕ, 0 < r ∧ r < c.m ∧ c.ω ^ r * c.ω ^ j = c.ω ^ k ∧
          Function.Injective (graph (sector U (c.ω ^ j)) (T ^ r)) ∧
          ∀ a : ℂ,
            IsClosed (graph (sector U (c.ω ^ j)) (T ^ r) a : Set ℓ2) ∧
            graph (sector U (c.ω ^ j)) (T ^ r) a ≠ ⊥ ∧
            graph (sector U (c.ω ^ j)) (T ^ r) a ≠ ⊤ ∧
            (∀ y ∈ graph (sector U (c.ω ^ j)) (T ^ r) a,
              (T ^ c.m) y ∈ graph (sector U (c.ω ^ j)) (T ^ r) a) ∧
            (∀ y ∈ graph (sector U (c.ω ^ j)) (T ^ r) a,
              ∃ x ∈ sector U (c.ω ^ j), ∃ z ∈ sector U (c.ω ^ k), y = x + z)) ∧
      (∀ d r : ℕ, ∀ hd : 1 < d, ∀ hm : c.m = d*r,
        DivisorData (coarseSpec c d r hd hm) T (U ^ r)) := by
  obtain ⟨T, U, hn, hr, hdec, hnorm, horder, hexact, hs, hw, hdim, horth, hsum, hinv, ht, htrans,
    hinj, hdense, hrestr, hbridge, hgraphs⟩ := exists_invariant_graphs c hp
  exact ⟨T, U, hn, hr, hdec, hnorm, horder, hexact, hs, hw, hdim, horth, hsum, hinv, ht, htrans,
    hinj, hdense, hrestr, hbridge, hgraphs,
    fun d r hd hm => divisor_data c hp T U hnorm horder hexact hs ht hw d r hd hm⟩

end IPSG3C1

#check IPSG3C1.exists_divisor_hierarchy
#print axioms IPSG3C1.coarseSpec
#print axioms IPSG3C1.factor_pos
#print axioms IPSG3C1.coarse_primitive
#print axioms IPSG3C1.power_norm
#print axioms IPSG3C1.power_grade
#print axioms IPSG3C1.coarse_order
#print axioms IPSG3C1.fine_le_coarse
#print axioms IPSG3C1.DivisorData
#print axioms IPSG3C1.divisor_data
#print axioms IPSG3C1.gcd_data
#print axioms IPSG3C1.exists_divisor_hierarchy
