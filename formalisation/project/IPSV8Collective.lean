/-
IPS V8.3a: collective isometric representation of the
fixed algebra on its orthogonal invariant sectors.
Derived from the authenticated V7 mathematical baseline.
Original Anthropic construction: Apache-2.0.
-/

import IPSR2C2

open IspMinimal IPSG2A IPSG3A1 IPSG3B1
open IPSR1A IPSR2A IPSR2C1
open scoped InnerProductSpace BigOperators

noncomputable section

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000

namespace IPSV8Collective

/-- Finite Pythagorean identity for an orthogonal family. -/
theorem orthogonal_sum_norm_sq
    (v : ℕ → ℓ2) (n : ℕ)
    (ho : ∀ i j : ℕ, i < n → j < n → i ≠ j →
      ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i ∈ Finset.range n, v i‖ ^ 2 =
      ∑ i ∈ Finset.range n, ‖v i‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := ih (fun i j hi hj hij =>
      ho i j
        (Nat.lt_trans hi (Nat.lt_succ_self n))
        (Nat.lt_trans hj (Nat.lt_succ_self n))
        hij)
    have hz :
        ⟪(∑ i ∈ Finset.range n, v i), v n⟫_ℂ = 0 := by
      rw [sum_inner]
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact ho i n
        (Nat.lt_trans hi' (Nat.lt_succ_self n))
        (Nat.lt_succ_self n)
        (Nat.ne_of_lt hi')
    simp only [Finset.sum_range_succ]
    simp only [pow_two] at hs ⊢
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      _ _ hz, hs]

/-- The actual bounded restriction of a fixed-algebra element. -/
def sectorRestriction
    (c : GradeSpec) (T U V a : Op)
    (h : Combined c T U V)
    (ha : a ∈ fixed T U) (j : ℕ) :
    sector U (c.ω ^ j) →L[ℂ] sector U (c.ω ^ j) :=
  (a.domRestrict (sector U (c.ω ^ j))).codRestrict
    (sector U (c.ω ^ j))
    (fun x => h.fixed_preserves a ha j x x.property)

/-- Every individual sector representation is contractive. -/
theorem sectorRestriction_contract
    (c : GradeSpec) (T U V a : Op)
    (h : Combined c T U V)
    (ha : a ∈ fixed T U) (j : ℕ) :
    ‖sectorRestriction c T U V a h ha j‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (norm_nonneg a)
  intro x
  change ‖a (x : ℓ2)‖ ≤ ‖a‖ * ‖(x : ℓ2)‖
  exact a.le_opNorm _

/--
The collective restriction norm is exactly the ambient norm,
expressed as equality of their nonnegative upper bounds.
-/
theorem collective_norm_bound_iff
    (c : GradeSpec) (T U V a : Op)
    (h : Combined c T U V)
    (ha : a ∈ fixed T U)
    (C : ℝ) (hC : 0 ≤ C) :
    ‖a‖ ≤ C ↔
      ∀ j < c.m,
        ‖sectorRestriction c T U V a h ha j‖ ≤ C := by
  constructor
  · intro hab j _
    exact (sectorRestriction_contract
      c T U V a h ha j).trans hab
  · intro hr
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro x
    obtain ⟨v, hv, hsum⟩ :=
      h.sector_decomposition x

    have hin :
        ‖x‖ ^ 2 =
          ∑ j ∈ Finset.range c.m, ‖v j‖ ^ 2 := by
      calc
        ‖x‖ ^ 2 =
            ‖∑ j ∈ Finset.range c.m, v j‖ ^ 2 := by
          rw [hsum]
        _ = _ :=
          orthogonal_sum_norm_sq v c.m
            (fun i j hi hj hij =>
              h.sector_orthogonal i j hi hj hij
                _ _ (hv i hi) (hv j hj))

    have hout :
        ‖a x‖ ^ 2 =
          ∑ j ∈ Finset.range c.m, ‖a (v j)‖ ^ 2 := by
      have he :
          a x = ∑ j ∈ Finset.range c.m, a (v j) := by
        rw [← hsum, map_sum]
      calc
        ‖a x‖ ^ 2 =
            ‖∑ j ∈ Finset.range c.m, a (v j)‖ ^ 2 := by
          rw [he]
        _ = _ :=
          orthogonal_sum_norm_sq
            (fun j => a (v j)) c.m
            (fun i j hi hj hij =>
              h.sector_orthogonal i j hi hj hij
                _ _
                (h.fixed_preserves a ha i _ (hv i hi))
                (h.fixed_preserves a ha j _ (hv j hj)))

    have hlocal : ∀ j < c.m,
        ‖a (v j)‖ ≤ C * ‖v j‖ := by
      intro j hj
      let y : sector U (c.ω ^ j) := ⟨v j, hv j hj⟩
      have hb :=
        (sectorRestriction c T U V a h ha j).le_opNorm y
      change ‖a (v j)‖ ≤
        ‖sectorRestriction c T U V a h ha j‖ * ‖v j‖ at hb
      exact hb.trans
        (mul_le_mul_of_nonneg_right (hr j hj) (norm_nonneg _))

    have hsquared :
        ‖a x‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := by
      calc
        ‖a x‖ ^ 2 =
            ∑ j ∈ Finset.range c.m, ‖a (v j)‖ ^ 2 := hout
        _ ≤ ∑ j ∈ Finset.range c.m,
            C ^ 2 * ‖v j‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro j hj
          have hb := hlocal j (Finset.mem_range.mp hj)
          calc
            ‖a (v j)‖ ^ 2 ≤ (C * ‖v j‖) ^ 2 := by
              exact pow_le_pow_left₀ (norm_nonneg _) hb 2
            _ = _ := by ring
        _ = C ^ 2 * ‖x‖ ^ 2 := by
          rw [← Finset.mul_sum, ← hin]

    have hprod : 0 ≤ C * ‖x‖ :=
      mul_nonneg hC (norm_nonneg _)

    have hs : ‖a x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
      rw [mul_pow]
      exact hsquared

    nlinarith [norm_nonneg (a x)]

end IPSV8Collective

#print axioms IPSV8Collective.orthogonal_sum_norm_sq
#print axioms IPSV8Collective.sectorRestriction
#print axioms IPSV8Collective.sectorRestriction_contract
#print axioms IPSV8Collective.collective_norm_bound_iff

#check IPSV8Collective.collective_norm_bound_iff
