/-
IPS G3b.2b: distinct closed invariant graph subspaces.
Original Anthropic construction: Apache-2.0; LICENSE and NOTICE retained.
-/
import IPSG3B2A

open Polynomial Module Filter IspMinimal IPSG2A IPSG3A1 IPSG3A2 IPSG3B1 IPSG3B2A
open scoped InnerProductSpace Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 500000

namespace IPSG3B2B

/-- The ambient graph map of a bounded operator. -/
def graphMap (B : ℓ2 →L[ℂ] ℓ2) (a : ℂ) : ℓ2 →L[ℂ] ℓ2 := 1 + a • B

theorem graphMap_apply (B : ℓ2 →L[ℂ] ℓ2) (a : ℂ) (x : ℓ2) :
    graphMap B a x = x + a • B x := by rfl

/-- Graph in the ambient space, with domain restricted to S. -/
def graph (S : Submodule ℂ ℓ2) (B : ℓ2 →L[ℂ] ℓ2) (a : ℂ) : Submodule ℂ ℓ2 :=
  S.map (graphMap B a).toLinearMap

theorem graph_mem (S : Submodule ℂ ℓ2) (B : ℓ2 →L[ℂ] ℓ2) (a : ℂ) (y : ℓ2) :
    y ∈ graph S B a ↔ ∃ x ∈ S, graphMap B a x = y := by
  exact Submodule.mem_map

/-- P recovers the first coordinate of every graph vector. -/
theorem graph_recover (S : Submodule ℂ ℓ2) (P B : ℓ2 →L[ℂ] ℓ2)
    (hfix : ∀ x ∈ S, P x = x) (hkill : ∀ x ∈ S, P (B x) = 0)
    (a : ℂ) (x : ℓ2) (hx : x ∈ S) : P (graphMap B a x) = x := by
  rw [graphMap_apply, map_add, map_smul, hfix x hx, hkill x hx, smul_zero, add_zero]

/-- The graph is the intersection of two closed conditions. -/
theorem graph_closed (S : Submodule ℂ ℓ2) (P B : ℓ2 →L[ℂ] ℓ2)
    (hS : IsClosed (S : Set ℓ2)) (hfix : ∀ x ∈ S, P x = x)
    (hkill : ∀ x ∈ S, P (B x) = 0) (a : ℂ) : IsClosed (graph S B a : Set ℓ2) := by
  have he : (graph S B a : Set ℓ2) =
      (P ⁻¹' (S : Set ℓ2)) ∩ {y : ℓ2 | graphMap B a (P y) = y} := by
    ext y
    change y ∈ graph S B a ↔ P y ∈ S ∧ graphMap B a (P y) = y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := (graph_mem S B a y).mp hy
      rw [graph_recover S P B hfix hkill a x hx]
      exact ⟨hx, rfl⟩
    · rintro ⟨hy, he⟩
      exact (graph_mem S B a y).mpr ⟨P y, hy, he⟩
  rw [he]
  exact (hS.preimage P.continuous).inter
    (isClosed_eq ((graphMap B a).continuous.comp P.continuous) continuous_id)

/-- A commuting operator preserving S also preserves the graph. -/
theorem graph_invariant (S : Submodule ℂ ℓ2) (A B : ℓ2 →L[ℂ] ℓ2)
    (hS : ∀ x ∈ S, A x ∈ S) (hcomm : ∀ x, A (B x) = B (A x))
    (a : ℂ) (y : ℓ2) (hy : y ∈ graph S B a) : A y ∈ graph S B a := by
  obtain ⟨x, hx, rfl⟩ := (graph_mem S B a y).mp hy
  apply (graph_mem S B a _).mpr
  refine ⟨A x, hS x hx, ?_⟩
  rw [graphMap_apply, graphMap_apply, map_add, map_smul, hcomm]

/-- Recovering a nonzero domain vector excludes the zero subspace. -/
theorem graph_ne_bot (S : Submodule ℂ ℓ2) (P B : ℓ2 →L[ℂ] ℓ2)
    (hfix : ∀ x ∈ S, P x = x) (hkill : ∀ x ∈ S, P (B x) = 0)
    (hw : ∃ x ∈ S, x ≠ 0) (a : ℂ) : graph S B a ≠ ⊥ := by
  obtain ⟨x, hx, hn⟩ := hw
  intro h
  have hy : graphMap B a x ∈ graph S B a := (graph_mem S B a _).mpr ⟨x, hx, rfl⟩
  rw [h] at hy
  have hz : graphMap B a x = 0 := by simpa using hy
  have he := graph_recover S P B hfix hkill a x hx
  rw [hz, map_zero] at he
  exact hn he.symm

/-- A nonzero Bx with P(Bx)=0 cannot belong to any graph. -/
theorem graph_ne_top (S : Submodule ℂ ℓ2) (P B : ℓ2 →L[ℂ] ℓ2)
    (hfix : ∀ x ∈ S, P x = x) (hkill : ∀ x ∈ S, P (B x) = 0)
    (hw : ∃ x ∈ S, B x ≠ 0) (a : ℂ) : graph S B a ≠ ⊤ := by
  obtain ⟨x, hx, hn⟩ := hw
  intro h
  have hy : B x ∈ graph S B a := by rw [h]; exact Submodule.mem_top
  obtain ⟨v, hv, he⟩ := (graph_mem S B a _).mp hy
  have hr := graph_recover S P B hfix hkill a v hv
  rw [he, hkill x hx] at hr
  rw [← hr, map_zero] at he
  exact hn he.symm

/-- The parameter-to-submodule map is injective. -/
theorem graph_parameter_injective (S : Submodule ℂ ℓ2) (P B : ℓ2 →L[ℂ] ℓ2)
    (hfix : ∀ x ∈ S, P x = x) (hkill : ∀ x ∈ S, P (B x) = 0)
    (hw : ∃ x ∈ S, B x ≠ 0) : Function.Injective (graph S B) := by
  obtain ⟨x, hx, hn⟩ := hw
  intro a b hab
  have hy : graphMap B a x ∈ graph S B a := (graph_mem S B a _).mpr ⟨x, hx, rfl⟩
  rw [hab] at hy
  obtain ⟨v, hv, he⟩ := (graph_mem S B b _).mp hy
  have hvx : v = x := by
    calc
      v = P (graphMap B b v) := (graph_recover S P B hfix hkill b v hv).symm
      _ = P (graphMap B a x) := congrArg (fun y : ℓ2 => P y) he
      _ = x := graph_recover S P B hfix hkill a x hx
  rw [hvx, graphMap_apply, graphMap_apply] at he
  have hscalar : b • B x = a • B x := add_left_cancel he
  have hz : (b - a) • B x = 0 := by rw [sub_smul, hscalar, sub_self]
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hn)).symm

variable (c : GradeSpec)

/-- Normalised Fourier projection onto the source sector. -/
def sourceProj (U : ℓ2 →L[ℂ] ℓ2) (j : ℕ) : ℓ2 →L[ℂ] ℓ2 :=
  (c.m : ℂ)⁻¹ • fourierMap U (c.ω ^ j)⁻¹ c.m

theorem sourceProj_fix (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (U T : ℓ2 →L[ℂ] ℓ2) (hs : ∀ x, U (T x) = c.ω • T (U x))
    (j : ℕ) (x : ℓ2) (hx : x ∈ sector U (c.ω ^ j)) : sourceProj c U j x = x := by
  have h := fourier_on_shift c hp U T hs j 0 (by have := c.hm; omega) x hx
  have hPx : fourierMap U (c.ω ^ j)⁻¹ c.m x = (c.m : ℂ) • x := by
    calc
      _ = fourierMap U (c.ω ^ j)⁻¹ c.m ((T ^ (0 : ℕ)) x) := by rw [pow_zero] <;> rfl
      _ = (if (0 : ℕ) = 0 then (c.m : ℂ) • x else 0) := h
      _ = _ := if_pos rfl
  have hm : (c.m : ℂ) ≠ 0 := by exact_mod_cast (show c.m ≠ 0 by have := c.hm; omega)
  change (c.m : ℂ)⁻¹ • fourierMap U (c.ω ^ j)⁻¹ c.m x = x
  rw [hPx, smul_smul, inv_mul_cancel₀ hm, one_smul]

theorem sourceProj_kill (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (U T : ℓ2 →L[ℂ] ℓ2) (hs : ∀ x, U (T x) = c.ω • T (U x))
    (j r : ℕ) (hr0 : r ≠ 0) (hr : r < c.m) (x : ℓ2)
    (hx : x ∈ sector U (c.ω ^ j)) : sourceProj c U j ((T ^ r) x) = 0 := by
  have h := fourier_on_shift c hp U T hs j r hr x hx
  rw [if_neg hr0] at h
  change (c.m : ℂ)⁻¹ • fourierMap U (c.ω ^ j)⁻¹ c.m ((T ^ r) x) = 0
  rw [h, smul_zero]

/-- Graph lies in the sum of its source and target sectors, expressed by a decomposition. -/
theorem graph_two_sectors (U T : ℓ2 →L[ℂ] ℓ2) (hs : ∀ x, U (T x) = c.ω • T (U x))
    (j k r : ℕ) (hr : c.ω ^ r * c.ω ^ j = c.ω ^ k) (a : ℂ) (y : ℓ2)
    (hy : y ∈ graph (sector U (c.ω ^ j)) (T ^ r) a) :
    ∃ x ∈ sector U (c.ω ^ j), ∃ z ∈ sector U (c.ω ^ k), y = x + z := by
  obtain ⟨x, hx, he⟩ := (graph_mem (sector U (c.ω ^ j)) (T ^ r) a y).mp hy
  refine ⟨x, hx, a • (T ^ r) x, (sector U (c.ω ^ k)).smul_mem a
    (power_maps_sector c U T hs j k r hr x hx), ?_⟩
  rw [← he, graphMap_apply]

/-- All distinct sector pairs admit complex-indexed proper closed invariant graphs. -/
theorem sector_graphs (hp : ∀ k : ℕ, 0 < k → k < c.m → c.ω ^ k ≠ 1)
    (U T : ℓ2 →L[ℂ] ℓ2) (hs : ∀ x, U (T x) = c.ω • T (U x))
    (hinj : Function.Injective T)
    (hw : ∀ j < c.m, ∃ x : ℓ2, x ≠ 0 ∧ x ∈ sector U (c.ω ^ j))
    (j k : ℕ) (hj : j < c.m) (hk : k < c.m) (hjk : j ≠ k) :
    ∃ r : ℕ, 0 < r ∧ r < c.m ∧ c.ω ^ r * c.ω ^ j = c.ω ^ k ∧
      Function.Injective (graph (sector U (c.ω ^ j)) (T ^ r)) ∧
      ∀ a : ℂ,
        IsClosed (graph (sector U (c.ω ^ j)) (T ^ r) a : Set ℓ2) ∧
        graph (sector U (c.ω ^ j)) (T ^ r) a ≠ ⊥ ∧
        graph (sector U (c.ω ^ j)) (T ^ r) a ≠ ⊤ ∧
        (∀ y ∈ graph (sector U (c.ω ^ j)) (T ^ r) a,
          (T ^ c.m) y ∈ graph (sector U (c.ω ^ j)) (T ^ r) a) ∧
        (∀ y ∈ graph (sector U (c.ω ^ j)) (T ^ r) a,
          ∃ x ∈ sector U (c.ω ^ j), ∃ z ∈ sector U (c.ω ^ k), y = x + z) := by
  obtain ⟨r, hrlt, hr⟩ := phase_bridge c j k hj hk
  have hr0 : r ≠ 0 := by
    intro h
    subst r
    rw [pow_zero, one_mul] at hr
    exact (phase_powers_distinct c hp j k hj hk hjk) hr
  let S := sector U (c.ω ^ j)
  let P := sourceProj c U j
  let B := T ^ r
  have hfix : ∀ x ∈ S, P x = x := sourceProj_fix c hp U T hs j
  have hkill : ∀ x ∈ S, P (B x) = 0 := sourceProj_kill c hp U T hs j r hr0 hrlt
  obtain ⟨x, hx, hxS⟩ := hw j hj
  have hwS : ∃ x ∈ S, x ≠ 0 := ⟨x, hxS, hx⟩
  have hwB : ∃ x ∈ S, B x ≠ 0 := by
    refine ⟨x, hxS, ?_⟩
    intro h
    have he : B x = B 0 := h.trans (map_zero B).symm
    exact hx (power_injective T hinj r he)
  refine ⟨r, Nat.pos_of_ne_zero hr0, hrlt, hr,
    graph_parameter_injective S P B hfix hkill hwB, ?_⟩
  intro a
  exact ⟨graph_closed S P B (sector_closed U _) hfix hkill a,
    graph_ne_bot S P B hfix hkill hwS a,
    graph_ne_top S P B hfix hkill hwB a,
    fun y hy => graph_invariant S (T ^ c.m) B
      (sector_power_invariant U T c.ω (c.ω ^ j) c.m c.phase hs)
      (powers_commute_apply T c.m r) a y hy,
    graph_two_sectors c U T hs j k r hr a⟩

/-- Combined result retaining all G3b.2a obligations for the same T and U. -/
theorem exists_invariant_graphs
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
              ∃ x ∈ sector U (c.ω ^ j), ∃ z ∈ sector U (c.ω ^ k), y = x + z)) := by
  obtain ⟨T, U, hn, hr, hdec, hnorm, horder, hexact, hs, hw, hdim, horth, hsum, hinv, ht, htrans,
    hinj, hdense, hrestr, hbridge⟩ := exists_quasiaffine_sectors c hp
  exact ⟨T, U, hn, hr, hdec, hnorm, horder, hexact, hs, hw, hdim, horth, hsum, hinv, ht, htrans,
    hinj, hdense, hrestr, hbridge, fun j k hj hk hjk => sector_graphs c hp U T hs hinj hw j k hj hk hjk⟩

end IPSG3B2B

#check IPSG3B2B.exists_invariant_graphs
#print axioms IPSG3B2B.graphMap
#print axioms IPSG3B2B.graphMap_apply
#print axioms IPSG3B2B.graph
#print axioms IPSG3B2B.graph_mem
#print axioms IPSG3B2B.graph_recover
#print axioms IPSG3B2B.graph_closed
#print axioms IPSG3B2B.graph_invariant
#print axioms IPSG3B2B.graph_ne_bot
#print axioms IPSG3B2B.graph_ne_top
#print axioms IPSG3B2B.graph_parameter_injective
#print axioms IPSG3B2B.sourceProj
#print axioms IPSG3B2B.sourceProj_fix
#print axioms IPSG3B2B.sourceProj_kill
#print axioms IPSG3B2B.graph_two_sectors
#print axioms IPSG3B2B.sector_graphs
#print axioms IPSG3B2B.exists_invariant_graphs
