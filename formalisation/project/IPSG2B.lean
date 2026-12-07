/-
IPS G2b: extension of compatible finite grading operators.
The compression and Cauchy argument adapts Minimal/Limit.lean,
Copyright (c) 2026 Anthropic, PBC, Apache-2.0.
-/
import IPSG2A

open Polynomial Module Filter Topology IspMinimal IPSG2A
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

namespace IPSG2B

variable (c : GradeSpec)

abbrev Z (n : ℕ) : (IPSG2A.wTower c).K n →L[ℂ] (IPSG2A.wTower c).K n :=
  (gLevelSeq c n).Z

variable (J : ∀ n, (IPSG2A.wTower c).K n →ₗᵢ[ℂ] ℓ2)
variable (hJ : IsEmbed (IPSG2A.wTower c).V J)

theorem grade_up (n k : ℕ) (v : (IPSG2A.wTower c).K n) :
    Z c (n+k) ((IPSG2A.wTower c).up n k v) =
      (IPSG2A.wTower c).up n k (Z c n v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Tower.up_succ, Tower.up_succ]
    have hstep :
        Z c (n + (k + 1)) ((IPSG2A.wTower c).V (n+k) ((IPSG2A.wTower c).up n k v)) =
          (IPSG2A.wTower c).V (n+k) (Z c (n+k) ((IPSG2A.wTower c).up n k v)) :=
      graded_link_inter c (n+k) ((IPSG2A.wTower c).up n k v)
    exact hstep.trans (congrArg (fun w => (IPSG2A.wTower c).V (n+k) w) ih)

include hJ in
theorem closed_all (s : Set ℓ2) (hs : IsClosed s)
    (h : ∀ n (v : (IPSG2A.wTower c).K n), J n v ∈ s) (x : ℓ2) : x ∈ s := by
  have hx : x ∈ closure s := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hJ.dense x (ε/2) (by linarith)
    obtain ⟨v, hv⟩ := hN N le_rfl
    refine ⟨J N v, h N v, ?_⟩
    rw [dist_eq_norm]
    linarith
  rwa [hs.closure_eq] at hx

def compression (n : ℕ) : ℓ2 →L[ℂ] ℓ2 :=
  (J n).toContinuousLinearMap ∘L Z c n ∘L adj (J n)

theorem compression_bound (n : ℕ) (x : ℓ2) :
    ‖compression c J n x‖ ≤ ‖x‖ := by
  simp only [compression, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]
  have hz : ‖Z c n (adj (J n) x)‖ = ‖adj (J n) x‖ :=
    (gLevelSeq c n).Znorm (adj (J n) x)
  exact hz.le.trans (norm_adj_le (J n) x)

include hJ in
theorem compression_exact (n : ℕ) (v : (IPSG2A.wTower c).K n)
    (m : ℕ) (hm : n ≤ m) :
    compression c J m (J n v) = J n (Z c n v) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [compression, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  calc
    J (n+k) (Z c (n+k) (adj (J (n+k)) (J n v))) =
        J (n+k) (Z c (n+k) ((IPSG2A.wTower c).up n k v)) :=
      congrArg (fun w => J (n+k) (Z c (n+k) w))
        ((IPSG2A.wTower c).adj_J_up J hJ n k v)
    _ = J (n+k) ((IPSG2A.wTower c).up n k (Z c n v)) :=
      congrArg (fun w => J (n+k) w) (grade_up c n k v)
    _ = J n (Z c n v) := (IPSG2A.wTower c).J_up J hJ n k (Z c n v)

include hJ in
theorem exists_grade_extension :
    ∃ U : ℓ2 →L[ℂ] ℓ2, ‖U‖ ≤ 1 ∧
      ∀ n (v : (IPSG2A.wTower c).K n), U (J n v) = J n (Z c n v) := by
  let A := compression c J
  have hA : ∀ n x, ‖A n x‖ ≤ ‖x‖ := compression_bound c J
  have hC : ∀ x, CauchySeq (fun n => A n x) := by
    intro x
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨n, hn⟩ := hJ.dense x (ε / 3) (by linarith)
    obtain ⟨v, hv⟩ := hn n le_rfl
    refine ⟨n, fun m hm => ?_⟩
    have he : A m (J n v) = A n (J n v) :=
      (compression_exact c J hJ n v m hm).trans
        (compression_exact c J hJ n v n le_rfl).symm
    have hid : A m x - A n x = A m (x - J n v) - A n (x - J n v) := by
      rw [map_sub, map_sub, he]; abel
    rw [dist_eq_norm, hid]
    have hb := norm_sub_le (A m (x-J n v)) (A n (x-J n v))
    have h1 := hA m (x-J n v)
    have h2 := hA n (x-J n v)
    linarith
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hC x)
  let L : ℓ2 →ₗ[ℂ] ℓ2 :=
    { toFun := f
      map_add' := fun x y => by
        refine tendsto_nhds_unique (hf (x+y)) ?_
        simpa only [map_add] using (hf x).add (hf y)
      map_smul' := fun a x => by
        refine tendsto_nhds_unique (hf (a • x)) ?_
        simpa only [map_smul, RingHom.id_apply] using (hf x).const_smul a }
  have hL : ∀ x, ‖L x‖ ≤ 1 * ‖x‖ := by
    intro x
    rw [one_mul]
    exact le_of_tendsto' (hf x).norm (fun n => hA n x)
  refine ⟨L.mkContinuous 1 hL, L.mkContinuous_norm_le zero_le_one hL, ?_⟩
  intro n v
  change f (J n v) = J n (Z c n v)
  have hlim : Tendsto (fun m => A m (J n v)) atTop (𝓝 (J n (Z c n v))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (compression_exact c J hJ n v m hm).symm
  exact tendsto_nhds_unique (hf (J n v)) hlim

include hJ in
theorem grade_extension_norm (U : ℓ2 →L[ℂ] ℓ2)
    (hU : ∀ n (v : (IPSG2A.wTower c).K n), U (J n v) = J n (Z c n v))
    (x : ℓ2) : ‖U x‖ = ‖x‖ := by
  apply closed_all c J hJ {x | ‖U x‖ = ‖x‖}
    (isClosed_eq U.continuous.norm continuous_norm) _ x
  intro n v
  change ‖U (J n v)‖ = ‖J n v‖
  have hz : ‖Z c n v‖ = ‖v‖ := (gLevelSeq c n).Znorm v
  simpa only [hU, LinearIsometry.norm_map] using hz

theorem grade_extension_pow (U : ℓ2 →L[ℂ] ℓ2)
    (hU : ∀ n (v : (IPSG2A.wTower c).K n), U (J n v) = J n (Z c n v))
    (n k : ℕ) (v : (IPSG2A.wTower c).K n) :
    (U ^ k) (J n v) = J n ((Z c n ^ k) v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ' U, pow_succ' (Z c n)]
    change U ((U ^ k) (J n v)) = J n (Z c n ((Z c n ^ k) v))
    rw [ih, hU]

include hJ in
theorem grade_extension_order (U : ℓ2 →L[ℂ] ℓ2)
    (hU : ∀ n (v : (IPSG2A.wTower c).K n), U (J n v) = J n (Z c n v)) :
    U ^ c.m = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  change (U ^ c.m) x = x
  apply closed_all c J hJ {x | (U ^ c.m) x = x}
    (isClosed_eq (U ^ c.m).continuous continuous_id) _ x
  intro n v
  change (U ^ c.m) (J n v) = J n v
  rw [grade_extension_pow c J U hU]
  have hz : Z c n ^ c.m = 1 := (gLevelSeq c n).Zorder
  rw [hz] <;> rfl

-- Same estimates as the private tau_tendsto lemma of Minimal/Limit.lean.
theorem tau_tendsto : Tendsto (fun n => (IPSG2A.wTower c).τ (n+1)) atTop (𝓝 0) := by
  have hle : ∀ n, (IPSG2A.wTower c).τ (n+1) ≤ (1/2)^ (n+1) :=
    fun n => (IPSG2A.wTower c).τ_le_pow (n+1)
  have hlim : Tendsto (fun n : ℕ => (1/2 : ℝ)^(n+1)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
    exact this
  exact squeeze_zero (fun n => ((IPSG2A.wTower c).τ_pos _).le) hle hlim

include hJ in
theorem grade_extension_symmetry (U T : ℓ2 →L[ℂ] ℓ2)
    (hU : ∀ n (v : (IPSG2A.wTower c).K n), U (J n v) = J n (Z c n v))
    (hi : ∀ n (v : (IPSG2A.wTower c).K n),
      ‖T (J n v) - J n ((IPSG2A.wTower c).T n v)‖ ≤
        2 * (IPSG2A.wTower c).τ (n+1) * ‖v‖) :
    ∀ x : ℓ2, U (T x) = c.ω • T (U x) := by
  intro x
  have hnorm := grade_extension_norm c J hJ U hU
  have hright : Continuous (fun x : ℓ2 => c.ω • T (U x)) := by
    first
    | exact (c.ω • (T ∘L U)).continuous
    | exact (continuous_const : Continuous (fun _ : ℓ2 => c.ω)).smul
        (T.continuous.comp U.continuous)
    | fun_prop
  apply closed_all c J hJ {x | U (T x) = c.ω • T (U x)}
    (isClosed_eq (U.continuous.comp T.continuous) hright) _ x
  intro n v
  change U (T (J n v)) = c.ω • T (U (J n v))
  have hb : ∀ k : ℕ,
      ‖U (T (J n v)) - c.ω • T (U (J n v))‖ ≤
      4 * (IPSG2A.wTower c).τ (n+k+1) * ‖v‖ := by
    intro k
    let m := n+k
    let w := (IPSG2A.wTower c).up n k v
    have hw : J m w = J n v := (IPSG2A.wTower c).J_up J hJ n k v
    have hwn : ‖w‖ = ‖v‖ := (IPSG2A.wTower c).norm_up n k v
    rw [← hw, hU]
    have h1 := hi m w
    have h2 := hi m (Z c m w)
    have hz : ‖Z c m w‖ = ‖w‖ := (gLevelSeq c m).Znorm w
    rw [hz] at h2
    have hg : U (J m ((IPSG2A.wTower c).T m w)) =
        c.ω • J m ((IPSG2A.wTower c).T m (Z c m w)) := by
      have hgrade : Z c m ((IPSG2A.wTower c).T m w) =
          c.ω • (IPSG2A.wTower c).T m (Z c m w) :=
        (gLevelSeq c m).grade w
      calc
        U (J m ((IPSG2A.wTower c).T m w)) =
            J m (Z c m ((IPSG2A.wTower c).T m w)) := hU m _
        _ = J m (c.ω • (IPSG2A.wTower c).T m (Z c m w)) :=
          congrArg (fun z => J m z) hgrade
        _ = c.ω • J m ((IPSG2A.wTower c).T m (Z c m w)) := by rw [map_smul]
    have hid : U (T (J m w)) - c.ω • T (J m (Z c m w)) =
        U (T (J m w) - J m ((IPSG2A.wTower c).T m w)) -
        c.ω • (T (J m (Z c m w)) - J m ((IPSG2A.wTower c).T m (Z c m w))) := by
      rw [map_sub, hg, smul_sub]; abel
    rw [hid]
    have htri := norm_sub_le
      (U (T (J m w) - J m ((IPSG2A.wTower c).T m w)))
      (c.ω • (T (J m (Z c m w)) - J m ((IPSG2A.wTower c).T m (Z c m w))))
    rw [hnorm, norm_smul, c.norm_phase, one_mul] at htri
    change _ ≤ 4 * (IPSG2A.wTower c).τ (m+1) * ‖v‖
    rw [hwn] at h1 h2
    linarith
  have hshift : Tendsto (fun k : ℕ => n+k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun j => ⟨j, fun k hk => by omega⟩
  have ht : Tendsto (fun k : ℕ => 4 * (IPSG2A.wTower c).τ (n+k+1) * ‖v‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (((tau_tendsto c).comp hshift).const_mul 4).mul_const ‖v‖
  have hzero := ge_of_tendsto' ht hb
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))

theorem exists_graded_limit (J : ∀ n, (IPSG2A.wTower c).K n →ₗᵢ[ℂ] ℓ2)
    (hJ : IsEmbed (IPSG2A.wTower c).V J) :
    ∃ T U : ℓ2 →L[ℂ] ℓ2, (IPSG2A.wTower c).IsLimit J T ∧
      (∀ x, ‖U x‖ = ‖x‖) ∧ U ^ c.m = 1 ∧
      (∀ x, U (T x) = c.ω • T (U x)) := by
  obtain ⟨T, hT, hi⟩ := (IPSG2A.wTower c).exists_limit_op J hJ
  obtain ⟨U, _, hU⟩ := exists_grade_extension c J hJ
  exact ⟨T, U, (IPSG2A.wTower c).isLimit_of_inter J hJ T hT hi,
    grade_extension_norm c J hJ U hU, grade_extension_order c J hJ U hU,
    grade_extension_symmetry c J hJ U T hU hi⟩

end IPSG2B

#check IPSG2B.exists_graded_limit
#print axioms IPSG2B.Z
#print axioms IPSG2B.grade_up
#print axioms IPSG2B.closed_all
#print axioms IPSG2B.compression
#print axioms IPSG2B.compression_bound
#print axioms IPSG2B.compression_exact
#print axioms IPSG2B.exists_grade_extension
#print axioms IPSG2B.grade_extension_norm
#print axioms IPSG2B.grade_extension_pow
#print axioms IPSG2B.grade_extension_order
#print axioms IPSG2B.tau_tendsto
#print axioms IPSG2B.grade_extension_symmetry
#print axioms IPSG2B.exists_graded_limit
