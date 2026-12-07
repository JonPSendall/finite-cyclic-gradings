# Theorem-to-declaration crosswalk

Source-level mapping based on authenticated exact sources and recorded coverage. This is not a new elaborated-type audit; fresh `#check` output can be generated with build.sh. Field names are projections of the 39-field Combined structure. All named results are traceable to the included module sources; see the full 336-target coverage inventory and axiom records.

## 2.1(i): prescribed m, primitive root

Anchors: `IPSR2C2.exists_combined_every_order; IPSR2C2.exists_primitive_spec`

Existential same witnesses c,T,U,V; c.m=m, primitive phase; GradeSpec supplies root properties.

## 2.1(i): nonzero contraction, spectral radius and rate

Anchors: `IPSR2C1.Combined.norm_bound, radius_zero, power_bound, generator_nonzero; IPSG2C.exists_quantitative_graded; IPSG2C.dim_step`

Formal bound expressed as (1/2)^((n+2)*dimN c n); dimension growth follows from tower recurrence and slot lower bound; spectral radius coercion as in Lean.

## 2.1(i): unitary and exact order, covariance

Anchors: `IPSR2C1.Combined.isometric, order, exact_order, inverse_right, inverse_left, symmetry, inv_trivial`

Complex linear bounded Op, isometric and two-sided inverse yields unitary; InvTrivial is closed ambient submodule invariance.

## 2.1(ii): sectors, orthogonal sum, infinite dimension

Anchors: `IPSR2C1.Combined.sector_nonzero, sector_infinite, sector_orthogonal, sector_decomposition; IPSG3A2.exists_orthogonal_infinite_sectors`

Submodule eigenspaces; pairwise orthogonality and spanning; direct sum is readable form.

## 2.1(ii): power invariance and sector transitivity

Anchors: `IPSG3B1.sector_transitive; IPSR2C1.Combined.symmetry`

Separate general sector result with primitive phase and same witnesses; invariance/reducing in prose from covariance and orthogonal sum.

## 2.1(iii): algebra structure and transitiveness

Anchors: `IPSR2C1.Combined.algebra_closed, algebra_complete, algebra_nonzero, algebra_commutative, algebra_transitive; IPSR1A.generated_baseline; IPSR2B2B.generated_eq_powerClosure`

generated is the nonunital closed subalgebra; closed positive-power span equality; completeness and commutativity.

## 2.1(iii): quasiaffinity and zero divisors

Anchors: `IPSR2C1.Combined.quasiaffinity, no_zero_divisors; IPSR1A.generated_quasiaffinity; IPSR1A.generated_no_zero_divisors`

Injectivity and dense range; zero divisors excluded.

## 2.1(iii): radical, idempotent, identity

Anchors: `IPSR2C1.Combined.radical_eq, no_one, no_idempotent; IPSR1B2.radicalImage_eq_generated; IPSR1B2.generated_no_idempotent`

Embedded radical of unital generated algebra. Intrinsic radicality via unitisation and absence of any internal identity are paper deductions, not merely exclusion of ambient I.

## 2.1(iv): fixed algebra

Anchors: `IPSR2C1.Combined.fixed_closed, fixed_nonzero, generator_not_fixed, fixed_exact, fixed_preserves; IPSR2B2B.fixed_eq_generated_power`

Properness, nonzero, closed, equal to generated T^m; algebra membership preserved.

## 2.1(iv): sector maps

Anchors: `IPSR2C1.Combined.fixed_faithful, fixed_transitive; IPSR2A.fixed_sector_faithful; IPSR2A.fixed_sector_transitive`

Ambient equality on sector implies equality of operators. Restriction as bounded contractive homomorphism follows conventionally; internal transitivity on subtypes corresponds to ambient submodule inclusion.

## 2.1(v): homogeneous components, product, closed spans

Anchors: `IPSR2C1.Combined.grade_closed, grade_nonzero, grade_mul, grade_exact, grade_decomposition, fourier_continuous; IPSR2B2B.homogeneous_eq_gradeSpanClosure; IPSR2B2A.homogeneous_decomposition`

Finite algebraic direct sum of closed spaces, not orthogonal Hilbert decomposition; Fourier projections as specified.

## 2.1(v): norm bounds and sharpness

Anchors: `IPSR2C2.exists_combined_every_order; IPSR2C2.projection_norm_one; IPSR2C2.projection_sharp_generated; IPSR2C2.decomposition_norm_bounds`

Bundled theorem supplies contractivity, per-grade nonzero fixed witnesses, sum bound; separate exact ambient norm-one and sharp witness results. Restricted norm-one follows from contractivity plus nonzero fixed witness.

## 4.2 order two

Anchors: `IPSV8Square.exists_square_reducing_pair`

Reducing and infinite codimension deduced from two orthogonal spanning infinite sectors and invariance.

## 4.3 bridges, continuum

Anchors: `IPSG3B2A.pairwise_bridges; IPSG3B2B.sector_graphs; IPSV8Algebra.continuum_invariant_family`

Injection ℂ into closed proper nonzero invariant subspaces; continuum upper bound via separability on paper.

## 4.4 divisors

Anchors: `IPSG3C1.divisor_data; IPSG3C1.gcd_data; IPSG3C1.fine_le_coarse`

No classification of all possible orders.

## 4.6 rigidity

Anchors: `Paper-level Proposition 4.4`

No new counted declaration; uses transitivity and spectral projections of commuting unitary and inverse.

## 5.4 non-ideality

Anchors: `IPSV8Algebra.fixed_not_ideal_witness`

Product witness; both-sided non-ideality from commutativity.

## 5.5 collective norm

Anchors: `IPSV8Collective.collective_norm_bound_iff; IPSV8Collective.sectorRestriction; IPSV8Collective.sectorRestriction_contract; IPSV8Collective.orthogonal_sum_norm_sq`

Bilateral upper bound equivalence for nonnegative C; finite maximum identity is readable deduction.

## 5.6 divisor intersections

Anchors: `Paper-level deduction from IPSR2B2B.homogeneous_eq_gradeSpanClosure`

Unique finite homogeneous decomposition gives intersection identity.

## 6.1 circle

Anchors: `IPSG3C2B.no_strong_circle_grading_of_nonzero`

Degree one formal result; other nonzero integer degrees and degree zero are paper-level remarks.

## 4.2, 4.5, 5.3, 9–10

Anchors: `Paper-level deductions`

Hyperinvariance, module interpretation, single-vector separation, philosophy are not additional formal declarations.
