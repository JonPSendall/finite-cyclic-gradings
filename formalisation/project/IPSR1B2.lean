/- IPS R1b.2: concrete unital Banach algebra and its intrinsic radical.
   Reuses IPSR1B1; no additional hypothesis on the construction. -/
import IPSR1B1
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.Jacobson.Radical

open IspMinimal IPSR1A IPSR1B1 IPSG3B1
open Filter Topology
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 800000
namespace IPSR1B2

abbrev B (T : Op) := ↥(Algebra.elemental ℂ T)

-- Equip the commutative subobject with the inherited norm, not a new norm.
local instance bNormedCommRing (T : Op) : NormedCommRing (B T) := by
  let cr : CommRing (B T) := { (inferInstance : Ring (B T)) with
    mul_comm := by
      intro a b
      first | exact mul_comm' a b | exact mul_comm a b | exact? }
  exact { (inferInstance : NormedRing (B T)), cr with }

-- The ambient Hilbert space is nontrivial; reuse the accepted witness.
local instance ambientNontrivial : Nontrivial ℓ2 := by
  obtain ⟨x, hx⟩ := IPSG3C2B.ambient_nonzero
  exact ⟨⟨x, 0, hx⟩⟩

local instance bNormOne (T : Op) : NormOneClass (B T) where
  norm_one := by
    change ‖(1 : Op)‖ = 1
    exact ContinuousLinearMap.norm_id

local instance bNontrivial (T : Op) : Nontrivial (B T) := by
  refine ⟨⟨0, 1, ?_⟩⟩
  intro h
  have hn := congrArg (fun x : B T => ‖x‖) h
  rw [norm_zero, norm_one] at hn
  exact zero_ne_one hn

-- Avoid the competing scalar-action elaboration on continuous linear maps.
private theorem zero_smul_one_op : (0 : ℂ) • (1 : Op) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change (0 : ℂ) • v = 0
  exact zero_smul ℂ v

abbrev J (T : Op) : Ideal (B T) := (⊥ : Ideal (B T)).jacobson

/-- The intrinsic radical of a commutative unital Banach algebra is closed. -/
theorem jacobson_closed {C : Type*} [NormedCommRing C] [NormedAlgebra ℂ C]
    [CompleteSpace C] : IsClosed ((⊥ : Ideal C).jacobson : Set C) := by
  rw [Ideal.jacobson_bot, Ring.jacobson_eq_sInf_isMaximal]
  have he : (↑(sInf {I : Ideal C | I.IsMaximal}) : Set C) =
      ⋂ I : {I : Ideal C // I.IsMaximal}, (I.val : Set C) := by
    ext x
    change x ∈ sInf {I : Ideal C | I.IsMaximal} ↔ _
    rw [Ideal.mem_sInf, Set.mem_iInter]
    constructor
    · intro h I
      exact h I.property
    · intro h I hI
      exact h ⟨I, hI⟩
  rw [he]
  exact isClosed_iInter fun I => by
    letI : I.val.IsMaximal := I.property
    exact Ideal.IsMaximal.isClosed

/-- Image of the intrinsic radical in the ambient operator algebra. -/
def radicalImage (T : Op) : NonUnitalSubalgebra ℂ Op where
  carrier := (fun b : B T => (b : Op)) '' (J T : Set (B T))
  zero_mem' := ⟨0, (J T).zero_mem, rfl⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, (J T).add_mem ha hb, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, (J T).mul_mem_left a hb, rfl⟩
  smul_mem' := by
    rintro c _ ⟨a, ha, rfl⟩
    refine ⟨c • a, ?_, rfl⟩
    rw [Algebra.smul_def]
    exact (J T).mul_mem_left _ ha

theorem radicalImage_closed (T : Op) : IsClosed (radicalImage T : Set Op) := by
  change IsClosed ((fun b : B T => (b : Op)) '' (J T : Set (B T)))
  exact (Algebra.elemental.isClosedEmbedding_coe ℂ T).isClosedMap _ jacobson_closed

theorem generator_mem_radicalImage (T : Op) (hr : spectralRadius ℂ T = 0) :
    T ∈ radicalImage T := by
  let t : B T := ⟨T, Algebra.elemental.self_mem ℂ T⟩
  have he : spectralRadius ℂ t = spectralRadius ℂ T := by
    apply radius_eq_of_pow_norm_eq t T
    intro n
    change ‖((t ^ n : B T) : Op)‖ = ‖T ^ n‖
    simp [t]
  exact ⟨t, radius_zero_mem_jacobson t (he.trans hr), rfl⟩

theorem generated_le_radicalImage (T : Op) (hr : spectralRadius ℂ T = 0) :
    generated T ≤ radicalImage T :=
  generated_minimal T (radicalImage T) (radicalImage_closed T) (generator_mem_radicalImage T hr)

theorem one_not_mem_radicalImage (T : Op) : (1 : Op) ∉ radicalImage T := by
  rintro ⟨b, hb, he⟩
  have hb1 : b = 1 := Subtype.ext he
  subst b
  have hu := Ideal.mem_jacobson_bot.mp hb (-1 : B T)
  have hz : IsUnit (0 : B T) := by simpa using hu
  exact not_isUnit_zero hz

theorem one_not_mem_generated (T : Op) (hr : spectralRadius ℂ T = 0) :
    (1 : Op) ∉ generated T := fun h => one_not_mem_radicalImage T (generated_le_radicalImage T hr h)

theorem generated_no_idempotent (T a : Op) (hr : spectralRadius ℂ T = 0)
    (ht : InvTrivial T) (ha : a ∈ generated T) (hid : a * a = a) : a = 0 := by
  rcases commutant_idempotent T a ht (generated_commutes_generator T a ha) hid with h | h
  · exact h
  · exact False.elim (one_not_mem_generated T hr (h ▸ ha))

-- Scalar extension in the ambient operator norm. No abstract normed unitisation required.
def scalarPlus (T : Op) : Subalgebra ℂ Op where
  carrier := {x | ∃ a ∈ generated T, ∃ c : ℂ, a + c • (1 : Op) = x}
  zero_mem' := ⟨0, (generated T).zero_mem, 0, by rw [zero_smul_one_op, add_zero]⟩
  one_mem' := ⟨0, (generated T).zero_mem, 1, by simp⟩
  algebraMap_mem' c := ⟨0, (generated T).zero_mem, c, by simp [Algebra.algebraMap_eq_smul_one]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, c, rfl⟩ ⟨b, hb, d, rfl⟩
    refine ⟨a+b, (generated T).add_mem ha hb, c+d, ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    change (a v + b v) + (c+d) • v = (a v + c • v) + (b v + d • v)
    rw [add_smul]
    abel
  mul_mem' := by
    rintro _ _ ⟨a, ha, c, rfl⟩ ⟨b, hb, d, rfl⟩
    refine ⟨a*b + d • a + c • b,
      (generated T).add_mem ((generated T).add_mem ((generated T).mul_mem ha hb)
        ((generated T).smul_mem d ha)) ((generated T).smul_mem c hb), c*d, ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    change a (b v) + d • a v + c • b v + (c*d) • v =
      a (b v + d • v) + c • (b v + d • v)
    rw [map_add, map_smul, smul_add, smul_smul]
    abel

theorem scalarPlus_closed (T : Op) : IsClosed (scalarPlus T : Set Op) := by
  let A := (generated T).toSubmodule
  let L := Submodule.span ℂ ({(1 : Op)} : Set Op)
  have he : (scalarPlus T : Set Op) = ((A ⊔ L : Submodule ℂ Op) : Set Op) := by
    ext x
    change (∃ a ∈ generated T, ∃ c : ℂ, a + c • (1 : Op) = x) ↔ x ∈ A ⊔ L
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨a, ha, c, rfl⟩
      exact ⟨a, ha, c • (1 : Op), L.smul_mem c (Submodule.subset_span (by simp)), rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      change b ∈ Submodule.span ℂ ({(1 : Op)} : Set Op) at hb
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hb
      refine ⟨a, ha, c, ?_⟩
      first | rw [hc] | rw [← hc]
  rw [he]
  have hA : IsClosed (A : Set Op) := generated_closed T
  letI : FiniteDimensional ℂ L := by dsimp [L]; infer_instance
  first | exact Submodule.isClosed_sup_finiteDimensional A L hA | exact?

theorem unital_decomposition (T : Op) (b : B T) :
    ∃ a ∈ generated T, ∃ c : ℂ, a + c • (1 : Op) = (b : Op) := by
  have hm : T ∈ scalarPlus T := ⟨T, generated_mem T, 0, by rw [zero_smul_one_op, add_zero]⟩
  exact Algebra.elemental.le_of_mem (scalarPlus_closed T) hm b.property

/-- Equality, not just containment in a radical of a larger algebra. -/
theorem radicalImage_eq_generated (T : Op) (hr : spectralRadius ℂ T = 0) :
    radicalImage T = generated T := by
  apply le_antisymm _ (generated_le_radicalImage T hr)
  intro x hx
  obtain ⟨b, hb, rfl⟩ := hx
  obtain ⟨a, ha, c, hc⟩ := unital_decomposition T b
  obtain ⟨a', ha', hea⟩ := generated_le_radicalImage T hr ha
  have hdiff : b - a' = c • (1 : B T) := by
    apply Subtype.ext
    change (b : Op) - (a' : Op) = c • (1 : Op)
    change (a' : Op) = a at hea
    rw [hea, ← hc]
    abel
  have hsmul : c • (1 : B T) ∈ J T := by
    rw [← hdiff]
    exact (J T).sub_mem hb ha'
  have hz : c = 0 := by
    by_contra hne
    have h : c⁻¹ • (c • (1 : B T)) ∈ J T := by
      rw [Algebra.smul_def c⁻¹]
      exact (J T).mul_mem_left _ hsmul
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h
    exact one_not_mem_radicalImage T ⟨1, h, rfl⟩
  rw [hz, zero_smul_one_op, add_zero] at hc
  change (b : Op) ∈ generated T
  rw [← hc]
  exact ha

end IPSR1B2
#print axioms IPSR1B2.jacobson_closed
#print axioms IPSR1B2.radicalImage
#print axioms IPSR1B2.radicalImage_closed
#print axioms IPSR1B2.generator_mem_radicalImage
#print axioms IPSR1B2.generated_le_radicalImage
#print axioms IPSR1B2.one_not_mem_radicalImage
#print axioms IPSR1B2.one_not_mem_generated
#print axioms IPSR1B2.generated_no_idempotent
#print axioms IPSR1B2.scalarPlus
#print axioms IPSR1B2.scalarPlus_closed
#print axioms IPSR1B2.unital_decomposition
#print axioms IPSR1B2.radicalImage_eq_generated
#check IPSR1B2.radicalImage_eq_generated
