# B · On the Borger–de Smit incarnation of Kronecker's Jugendtraum

[All chapters](README.md) · [Priorities](PRIORITIES.md)

Page numbers refer to the complete manuscript. Earlier references lead to Lean citations. A dash leaves the relation to the earlier papers open.

[Chapter imports and proof files](MODULES.md#modules-r-b)

## Bounded ray class groups and the failure of (Q2) and (Q3)

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-b-2-1-1"></a>B.2.1.1 | 603 | Proposition · Boundedness along a tower supported at one prime · [Lean](#lean-r-b-2-1-1) | — |
| <a id="r-b-2-2-1"></a>B.2.2.1 | 604 | Lemma · Finiteness of the set of periodic points in the tower · [Lean](#lean-r-b-2-2-1) | — |
| <a id="r-b-2-2-2"></a>B.2.2.2 | 604 | Theorem · Question (Q2) fails in positive unit rank · [Lean](#lean-r-b-2-2-2) | — |
| <a id="r-b-2-2-3"></a>B.2.2.3 | 605 | Theorem · Question (Q3) fails in positive unit rank · [Lean](#lean-r-b-2-2-3) | — |
| <a id="r-b-2-2-4"></a>B.2.2.4 | 605 | Remark | — |
## The failure of (Q7) in positive unit rank

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-b-3-1-1"></a>B.3.1.1 | 606 | Lemma · Functions depending only on the index · [Lean](#lean-r-b-3-1-1) | — |
| <a id="r-b-3-2-1"></a>B.3.2.1 | 606 | Theorem · Question (Q7) fails in positive unit rank · [Lean](#lean-r-b-3-2-1) | — |
| <a id="r-b-3-3-1"></a>B.3.3.1 | 608 | Proposition · The conormal module when the ray class groups are trivial · [Lean](#lean-r-b-3-3-1) | — |
| <a id="r-b-3-3-2"></a>B.3.3.2 | 609 | Example · A tower above $7$ in $\mathbb{Q}(\sqrt2)$ · [Lean](#lean-r-b-3-3-2) | — |
| <a id="r-b-3-3-3"></a>B.3.3.3 | 609 | Example · A tower above $11$ in $\mathbb{Q}(\sqrt5)$ · [Lean](#lean-r-b-3-3-3) | — |
| <a id="r-b-3-3-4"></a>B.3.3.4 | 609 | Remark · Transition maps and Question (Q6) | — |
| <a id="r-b-3-3-5"></a>B.3.3.5 | 609 | Corollary · Simultaneous realization fails · [Lean](#lean-r-b-3-3-5) | — |
## What cohomology detects

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-b-4-1-1"></a>B.4.1.1 | 610 | Proposition · The Galois action on étale cohomology · [Lean](#lean-r-b-4-1-1) | — |
| <a id="r-b-4-2-1"></a>B.4.2.1 | 611 | Theorem · Diagonal Hodge numbers and cycle classes over the narrow Hilbert class field · [Lean](#lean-r-b-4-2-1) | — |
| <a id="r-b-4-2-2"></a>B.4.2.2 | 612 | Example · [Lean](#lean-r-b-4-2-2) | — |
| <a id="r-b-4-2-3"></a>B.4.2.3 | 612 | Example · [Lean](#lean-r-b-4-2-3) | — |
## Positivity, simple connectedness and toricity

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-b-5-1-1"></a>B.5.1.1 | 613 | Proposition · Fano type and simple connectedness · [Lean](#lean-r-b-5-1-1) | — |
| <a id="r-b-5-2-1"></a>B.5.2.1 | 614 | Theorem · Conditional toricity of the geometric generic fibre · [Lean](#lean-r-b-5-2-1) | — |
| <a id="r-b-5-2-2"></a>B.5.2.2 | 614 | Example · [Lean](#lean-r-b-5-2-2) | — |
| <a id="r-b-5-2-3"></a>B.5.2.3 | 614 | Example · [Lean](#lean-r-b-5-2-3) | — |
## The field bound for a torus action

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-b-6-1-1"></a>B.6.1.1 | 616 | Lemma · Quadratic extensions outside $L^{\mathrm{cyc}}$ · [Lean](#lean-r-b-6-1-1) | — |
| <a id="r-b-6-2-1"></a>B.6.2.1 | 616 | Theorem · The field requirements of (Q1) and (Q4) fail for a common invariant torus · [Lean](#lean-r-b-6-2-1) | — |
| <a id="r-b-6-3-1"></a>B.6.3.1 | 617 | Proposition · A rigid boundary gives a common invariant torus · [Lean](#lean-r-b-6-3-1) | — |
| <a id="r-b-6-3-2"></a>B.6.3.2 | 618 | Example · [Lean](#lean-r-b-6-3-2) | — |

## Direct Lean citations

The declaration index groups theorems by the paper, kind and number in their citation. Earlier lists keep the original citations of [relocated declarations](../Concordance/relocated.tsv). The index includes supporting lemmas and can miss a proof cited under a different name. “No gap found” means the local dependency scan found no admission in that declaration or its dependencies. A separate kernel and axiom check is needed for an audit. A cited declaration can address only one clause of a result.

<a id="lean-r-b-2-1-1"></a>
### [B.2.1.1](B.md#r-b-2-1-1)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.boundedTower_mono`](../../Masullo/AppendixB/BoundedTowers.lean#L615) | No gap found |
| [`AppendixB.boundedTower_eventually_constant`](../../Masullo/AppendixB/BoundedTowers.lean#L625) | No gap found |
| [`AppendixB.boundedTower_common_exponent`](../../Masullo/AppendixB/BoundedTowers.lean#L647) | No gap found |
| [`AppendixB.boundedTower_exists_split_prime_over_H`](../../Masullo/AppendixB/BoundedTowers.lean#L683) | No gap found |

<a id="lean-r-b-2-2-1"></a>
### [B.2.2.1](B.md#r-b-2-2-1)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.commonFixedIdealSheaf_le_periodicIdealSheaf`](../../Masullo/AppendixB/BoundedTowers.lean#L1498) | No gap found |
| [`AppendixB.periodicGeomPoints_tower_subset_finite`](../../Masullo/AppendixB/BoundedTowers.lean#L1515) | No gap found |
| [`AppendixB.commonFixedLocus_witness`](../../Masullo/AppendixB/BoundedTowers.lean#L2994) | No gap found |

<a id="lean-r-b-2-2-2"></a>
### [B.2.2.2](B.md#r-b-2-2-2)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.genericRayClassAlgebra_tower_points_eq_sum`](../../Masullo/AppendixB/BoundedTowers.lean#L1538) | No gap found |
| [`AppendixB.genericRayClassAlgebra_tower_points_ge`](../../Masullo/AppendixB/BoundedTowers.lean#L1561) | No gap found |
| [`AppendixB.not_realize_genericRayClassAlgebra_tower`](../../Masullo/AppendixB/BoundedTowers.lean#L1575) | No gap found |
| [`AppendixB.questionQ2_false`](../../Masullo/AppendixB/BoundedTowers.lean#L1601) | No gap found |

<a id="lean-r-b-2-2-3"></a>
### [B.2.2.3](B.md#r-b-2-2-3)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.not_realize_maximalOrder_tower`](../../Masullo/AppendixB/BoundedTowers.lean#L1616) | No gap found |
| [`AppendixB.not_realize_maximalOrder_tower_asAlgebra`](../../Masullo/AppendixB/BoundedTowers.lean#L1643) | No gap found |
| [`AppendixB.questionQ3_false`](../../Masullo/AppendixB/BoundedTowers.lean#L1666) | No gap found |

<a id="lean-r-b-3-1-1"></a>
### [B.3.1.1](B.md#r-b-3-1-1)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.drIndex_galois_invariant`](../../Masullo/AppendixB/TupleRings.lean#L458) | No gap found |
| [`AppendixB.mem_localTupleSubalgebra_iff`](../../Masullo/AppendixB/TupleRings.lean#L788) | No gap found |
| [`AppendixB.localTupleShift_dwork_congruence`](../../Masullo/AppendixB/TupleRings.lean#L871) | No gap found |
| [`AppendixB.completedRayClassAlgebra_contains_localTuple`](../../Masullo/AppendixB/TupleRings.lean#L1233) | No gap found |
| [`AppendixB.completedRayClassAlgebra_contains_localTuple_paper`](../../Masullo/AppendixB/TupleRings.lean#L1316) | No gap found |
| [`AppendixB.localTuple_single_mem_completedAugmentationIdeal`](../../Masullo/AppendixB/TupleRings.lean#L1344) | No gap found |
| [`AppendixB.localTuple_single_mem_completedAugmentationIdeal_paper`](../../Masullo/AppendixB/TupleRings.lean#L1377) | No gap found |
| [`AppendixB.localTuple_one_sub_last_mem_completedAugmentationIdeal`](../../Masullo/AppendixB/TupleRings.lean#L1394) | No gap found |
| [`AppendixB.localTuple_one_sub_last_mem_completedAugmentationIdeal_paper`](../../Masullo/AppendixB/TupleRings.lean#L1433) | No gap found |
| [`AppendixB.localTupleRing_rational_seven_witness`](../../Masullo/AppendixB/TupleRings.lean#L1456) | No gap found |

<a id="lean-r-b-3-2-1"></a>
### [B.3.2.1](B.md#r-b-3-2-1)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.valuationRecursion_linear_lower`](../../Masullo/AppendixB/ConormalObstruction.lean#L1209) | No gap found |
| [`AppendixB.completedAugmentationIdeal_pow_annihil`](../../Masullo/AppendixB/ConormalObstruction.lean#L1252) | No gap found |
| [`AppendixB.completedConormal_length_lower`](../../Masullo/AppendixB/ConormalObstruction.lean#L1947) | No gap found |
| [`AppendixB.conormalDim_eq_of_liesOver`](../../Masullo/AppendixB/ConormalObstruction.lean#L1997) | No gap found |
| [`AppendixB.sum_conormalDim_eq_mod_p`](../../Masullo/AppendixB/ConormalObstruction.lean#L2047) | No gap found |
| [`AppendixB.conormalDim_tower_linear_lower`](../../Masullo/AppendixB/ConormalObstruction.lean#L2171) | No gap found |
| [`AppendixB.integralRayClass_retract_of_coprime`](../../Masullo/AppendixB/ConormalObstruction.lean#L2225) | No gap found |
| [`AppendixB.conormalDim_mul_coprime_ge`](../../Masullo/AppendixB/ConormalObstruction.lean#L2261) | No gap found |
| [`AppendixB.conormalDim_mul_coprime_ge_paper`](../../Masullo/AppendixB/ConormalObstruction.lean#L2288) | No gap found |
| [`AppendixB.conormalDim_unbounded_multiples`](../../Masullo/AppendixB/ConormalObstruction.lean#L2324) | No gap found |
| [`AppendixB.questionQ7_false_at`](../../Masullo/AppendixB/ConormalObstruction.lean#L2359) | No gap found |
| [`AppendixB.questionQ7_false`](../../Masullo/AppendixB/ConormalObstruction.lean#L2379) | No gap found |

<a id="lean-r-b-3-3-1"></a>
### [B.3.3.1](B.md#r-b-3-3-1)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.rayClassGroup_tower_subsingleton_of_dense`](../../Masullo/AppendixB/ConormalObstruction.lean#L2551) | No gap found |
| [`AppendixB.mem_localTupleAugmentationIdeal_iff`](../../Masullo/AppendixB/ConormalObstruction.lean#L2604) | No gap found |
| [`AppendixB.mem_localTupleAugmentationIdeal_sq_iff`](../../Masullo/AppendixB/ConormalObstruction.lean#L2656) | No gap found |
| [`AppendixB.completedRayClassAlgebra_iso_localTupleRing`](../../Masullo/AppendixB/ConormalObstruction.lean#L3070) | No gap found |
| [`AppendixB.completedConormal_iso_directSum_of_trivial_rayClass`](../../Masullo/AppendixB/ConormalObstruction.lean#L3240) | No gap found |
| [`AppendixB.conormalDim_eq_of_trivial_rayClass`](../../Masullo/AppendixB/ConormalObstruction.lean#L3362) | No gap found |

<a id="lean-r-b-3-3-2"></a>
### [B.3.3.2](B.md#r-b-3-3-2)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.example_realQuadraticTwo_seven`](../../Masullo/AppendixB/ConormalObstruction.lean#L4066) | No gap found |
| [`AppendixB.conormal_joint_seven`](../../Masullo/AppendixB/ConormalObstruction.lean#L4684) | No gap found |

<a id="lean-r-b-3-3-3"></a>
### [B.3.3.3](B.md#r-b-3-3-3)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.example_realQuadraticFive_eleven`](../../Masullo/AppendixB/ConormalObstruction.lean#L4130) | No gap found |

<a id="lean-r-b-3-3-5"></a>
### [B.3.3.5](B.md#r-b-3-3-5)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.simultaneous_realization_fails`](../../Masullo/AppendixB/ConormalObstruction.lean#L4794) | No gap found |

<a id="lean-r-b-4-1-1"></a>
### [B.4.1.1](B.md#r-b-4-1-1)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.chebotarev_geomFrob_dense`](../../Masullo/AppendixB/CohomologyDetection.lean#L57) | No gap found |
| [`AppendixB.etaleCoh_psiPullback_eq_geomFrob`](../../Masullo/AppendixB/CohomologyDetection.lean#L841) | No gap found |
| [`AppendixB.etaleCoh_galoisAction_abelian`](../../Masullo/AppendixB/CohomologyDetection.lean#L870) | No gap found |
| [`AppendixB.etaleCoh_psiPullback_pure`](../../Masullo/AppendixB/CohomologyDetection.lean#L897) | No gap found |
| [`AppendixB.frobenius_example`](../../Masullo/AppendixB/CohomologyDetection.lean#L2343) | Depends on a gap |
| [`AppendixB.exists_isGeomFrobGaloisMap`](../../Masullo/AppendixB/CohomologyInterfaces.lean#L379) | No gap found |
| [`AppendixB.geomSpecialFiberEndo_comp_inv_isPowerFrobenius`](../../Masullo/AppendixB/CohomologyInterfaces.lean#L392) | No gap found |
| [`AppendixB.CohomologyRealization.specialPullback_geomFrob_eq_specialFrob`](../../Masullo/AppendixB/CohomologyInterfaces.lean#L1153) | No gap found |

<a id="lean-r-b-4-2-1"></a>
### [B.4.2.1](B.md#r-b-4-2-1)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.globalCFT_unramified_abelian_factorsThrough_narrowClassGroup`](../../Masullo/AppendixB/CohomologyDetection.lean#L363) | No gap found |
| [`AppendixB.tatePowerQuotient_apply`](../../Masullo/AppendixB/CohomologyDetection.lean#L1142) | No gap found |
| [`AppendixB.HasNormInfinityType.exists_rayClassField_le_ker`](../../Masullo/AppendixB/CohomologyDetection.lean#L1148) | No gap found |
| [`AppendixB.HasNormInfinityType.tatePowerQuotient_finiteOrder`](../../Masullo/AppendixB/CohomologyDetection.lean#L1218) | No gap found |
| [`AppendixB.PadicHodgeTheory.abelian_deRham_noCM_constituents`](../../Masullo/AppendixB/CohomologyDetection.lean#L1234) | No gap found |
| [`AppendixB.diagonalHodgeNumbers_of_noCMSubfield`](../../Masullo/AppendixB/CohomologyDetection.lean#L1272) | No gap found |
| [`AppendixB.hodge_vanishing_of_jointInputs`](../../Masullo/AppendixB/CohomologyDetection.lean#L1337) | No gap found |
| [`AppendixB.hodge_vanishing_of_noCMSubfield`](../../Masullo/AppendixB/CohomologyDetection.lean#L1360) | Open here |
| [`AppendixB.oddEtaleCoh_subsingleton_of_noCMSubfield`](../../Masullo/AppendixB/CohomologyDetection.lean#L1401) | No gap found |
| [`AppendixB.evenTwistedEtaleCoh_factorsThrough_narrowClassGroup`](../../Masullo/AppendixB/CohomologyDetection.lean#L1420) | No gap found |
| [`AppendixB.bettiCoh_spanned_by_cycles_over_narrowHilbert`](../../Masullo/AppendixB/CohomologyDetection.lean#L1470) | No gap found |
| [`AppendixB.untwisted_action_scalar_on_narrowHilbert`](../../Masullo/AppendixB/CohomologyDetection.lean#L1522) | No gap found |
| [`AppendixB.jointGeometricInputs_rat_witness`](../../Masullo/AppendixB/CohomologyDetection.lean#L2048) | Open here |
| [`AppendixB.abelian_example`](../../Masullo/AppendixB/CohomologyDetection.lean#L2291) | No gap found |
| [`AppendixB.cyclotomic_ramification_example`](../../Masullo/AppendixB/CohomologyDetection.lean#L2396) | No gap found |
| [`AppendixB.hasNormInfinityType_cyclotomic`](../../Masullo/AppendixB/CohomologyInterfaces.lean#L664) | No gap found |
| [`AppendixB.factorsThroughNarrowClassGroup_iff_fixingSubgroup_le_ker`](../../Masullo/AppendixB/CohomologyInterfaces.lean#L836) | No gap found |

<a id="lean-r-b-4-2-2"></a>
### [B.4.2.2](B.md#r-b-4-2-2)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.realQuadraticTwo_numberField`](../../Masullo/AppendixB/CohomologyDetection.lean#L1586) | No gap found |
| [`AppendixB.realQuadraticTwo_degree`](../../Masullo/AppendixB/CohomologyDetection.lean#L1594) | No gap found |
| [`AppendixB.realQuadraticTwo_classGroup_and_narrowClassGroup_trivial`](../../Masullo/AppendixB/CohomologyDetection.lean#L1736) | No gap found |
| [`AppendixB.realQuadraticTwo_etaleCoh_directSum_tateTwist`](../../Masullo/AppendixB/CohomologyDetection.lean#L1795) | No gap found |
| [`AppendixB.realQuadraticTwo_surface_bettiH2_spanned_by_divisors`](../../Masullo/AppendixB/CohomologyDetection.lean#L1826) | No gap found |
| [`AppendixB.surface_example`](../../Masullo/AppendixB/CohomologyDetection.lean#L2256) | Open here |
| [`AppendixB.CohomologyRealization.cycleMapBetti_transfer`](../../Masullo/AppendixB/CohomologyInterfaces.lean#L1118) | No gap found |

<a id="lean-r-b-4-2-3"></a>
### [B.4.2.3](B.md#r-b-4-2-3)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.cmEllipticCurve_discr_and_j`](../../Masullo/AppendixB/CohomologyCMExample.lean#L31) | No gap found |
| [`AppendixB.cmThreeTorsionField_numberField`](../../Masullo/AppendixB/CohomologyCMExample.lean#L111) | No gap found |
| [`AppendixB.cmThreeTorsionField_containsCMSubfield`](../../Masullo/AppendixB/CohomologyCMExample.lean#L151) | No gap found |
| [`AppendixB.cmSurfaceIntersectionMatrix_det`](../../Masullo/AppendixB/CohomologyCMExample.lean#L198) | No gap found |
| [`AppendixB.periodicField_le_maxAbelian`](../../Masullo/AppendixB/CohomologyDetection.lean#L820) | No gap found |
| [`AppendixB.cmEllipticSquare_fullLambda_nonDiagonal_example`](../../Masullo/AppendixB/CohomologyDetection.lean#L1877) | Open here |
| [`AppendixB.periodicField_le_product_of_invariantSection`](../../Masullo/AppendixB/CohomologyDetection.lean#L1953) | No gap found |
| [`AppendixB.product_realizes_questionQ4_of_invariantSection`](../../Masullo/AppendixB/CohomologyDetection.lean#L2006) | No gap found |
| [`AppendixB.product_example`](../../Masullo/AppendixB/CohomologyDetection.lean#L2621) | No gap found |
| [`AppendixB.exists_fullLambdaProductStructure`](../../Masullo/AppendixB/CohomologyInterfaces.lean#L452) | No gap found |

<a id="lean-r-b-5-1-1"></a>
### [B.5.1.1](B.md#r-b-5-1-1)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.IsFanoType.isRationallyConnected`](../../Masullo/AppendixB/Toricity.lean#L415) | Open here |
| [`AppendixB.IsFanoType.isEtaleSimplyConnected`](../../Masullo/AppendixB/Toricity.lean#L429) | Open here |
| [`AppendixB.projectiveLine_positivity`](../../Masullo/AppendixB/Toricity.lean#L600) | Open here |
| [`AppendixB.isFanoType_of_euler_ne_zero`](../../Masullo/AppendixB/Toricity.lean#L2446) | Open here |
| [`AppendixB.isRationallyConnected_of_euler_ne_zero`](../../Masullo/AppendixB/Toricity.lean#L2452) | Depends on a gap |
| [`AppendixB.isEtaleSimplyConnected_of_euler_ne_zero`](../../Masullo/AppendixB/Toricity.lean#L2461) | Depends on a gap |
| [`AppendixB.euler_eq_one_of_hasDiagonalHodge`](../../Masullo/AppendixB/Toricity.lean#L2470) | No gap found |
| [`AppendixB.positivity_of_hasDiagonalHodge`](../../Masullo/AppendixB/Toricity.lean#L2490) | Depends on a gap |
| [`AppendixB.genericJoint`](../../Masullo/AppendixB/Toricity.lean#L5969) | Depends on a gap |

<a id="lean-r-b-5-2-1"></a>
### [B.5.2.1](B.md#r-b-5-2-1)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.IsToric.structureSheafEuler_eq_one`](../../Masullo/AppendixB/Toricity.lean#L494) | Open here |
| [`AppendixB.awzInDimension_two`](../../Masullo/AppendixB/Toricity.lean#L580) | Open here |
| [`AppendixB.projectiveLine_positivity`](../../Masullo/AppendixB/Toricity.lean#L600) | Open here |
| [`AppendixB.existsUnique_isCupProduct`](../../Masullo/AppendixB/Toricity.lean#L1002) | No gap found |
| [`AppendixB.ToricStructure.isCohomologyGeneratedBy`](../../Masullo/AppendixB/Toricity.lean#L1067) | Open here |
| [`AppendixB.isToric_of_isEtaleSimplyConnected`](../../Masullo/AppendixB/Toricity.lean#L2515) | Open here |
| [`AppendixB.euler_ne_zero_of_isToric`](../../Masullo/AppendixB/Toricity.lean#L2524) | Depends on a gap |
| [`AppendixB.isToric_iff_euler_ne_zero`](../../Masullo/AppendixB/Toricity.lean#L2538) | Depends on a gap |
| [`AppendixB.euler_ne_zero_iff_isEtaleSimplyConnected`](../../Masullo/AppendixB/Toricity.lean#L2549) | Depends on a gap |
| [`AppendixB.toricity_of_dim_le_two`](../../Masullo/AppendixB/Toricity.lean#L2559) | Depends on a gap |
| [`AppendixB.isToric_of_noCMSubfield`](../../Masullo/AppendixB/Toricity.lean#L2572) | Depends on a gap |
| [`AppendixB.betti_generated_of_noCMSubfield`](../../Masullo/AppendixB/Toricity.lean#L2593) | Depends on a gap |
| [`AppendixB.concreteJoint`](../../Masullo/AppendixB/Toricity.lean#L5526) | Depends on a gap |
| [`AppendixB.genericJoint`](../../Masullo/AppendixB/Toricity.lean#L5969) | Depends on a gap |

<a id="lean-r-b-5-2-2"></a>
### [B.5.2.2](B.md#r-b-5-2-2)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.powerRingHom_single`](../../Masullo/AppendixB/Toricity.lean#L2667) | No gap found |
| [`AppendixB.nonempty_hirzebruchModel`](../../Masullo/AppendixB/Toricity.lean#L3141) | No gap found |
| [`AppendixB.HirzebruchModel.existsUnique_iso`](../../Masullo/AppendixB/Toricity.lean#L3631) | No gap found |
| [`AppendixB.HirzebruchModel.smooth_projective`](../../Masullo/AppendixB/Toricity.lean#L4200) | No gap found |
| [`AppendixB.HirzebruchModel.isToric`](../../Masullo/AppendixB/Toricity.lean#L4207) | Open here |
| [`AppendixB.HirzebruchModel.exists_fullLambda`](../../Masullo/AppendixB/Toricity.lean#L4213) | No gap found |
| [`AppendixB.HirzebruchModel.cohomologyRing`](../../Masullo/AppendixB/Toricity.lean#L4289) | Open here |
| [`AppendixB.HirzebruchModel.anticanonical_degree`](../../Masullo/AppendixB/Toricity.lean#L4319) | Open here |
| [`AppendixB.HirzebruchModel.not_isFanoVariety`](../../Masullo/AppendixB/Toricity.lean#L5290) | No gap found |
| [`AppendixB.exists_hasDiagonalHodge_not_isFanoVariety`](../../Masullo/AppendixB/Toricity.lean#L5424) | Depends on a gap |
| [`AppendixB.genericJoint`](../../Masullo/AppendixB/Toricity.lean#L5969) | Depends on a gap |

<a id="lean-r-b-5-2-3"></a>
### [B.5.2.3](B.md#r-b-5-2-3)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.exists_isInGeneralPosition`](../../Masullo/AppendixB/Toricity.lean#L6306) | No gap found |
| [`AppendixB.frameJoint`](../../Masullo/AppendixB/Toricity.lean#L6312) | No gap found |
| [`AppendixB.blowUpFourPoints_smooth_projective`](../../Masullo/AppendixB/Toricity.lean#L6330) | Open here |
| [`AppendixB.blowUpFourPoints_isEtaleSimplyConnected`](../../Masullo/AppendixB/Toricity.lean#L6337) | Open here |
| [`AppendixB.blowUpFourPoints_simplyConnected`](../../Masullo/AppendixB/Toricity.lean#L6343) | Open here |
| [`AppendixB.blowUpFourPoints_isCohomologyGeneratedBy`](../../Masullo/AppendixB/Toricity.lean#L6350) | Open here |
| [`AppendixB.blowUpFourPoints_not_isToric`](../../Masullo/AppendixB/Toricity.lean#L6362) | Open here |
| [`AppendixB.blowUpFourPoints_not_geomGenericFiber`](../../Masullo/AppendixB/Toricity.lean#L6367) | Depends on a gap |

<a id="lean-r-b-6-1-1"></a>
### [B.6.1.1](B.md#r-b-6-1-1)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.TorusFieldBound.splitsAtRealPlaces_def`](../../Masullo/AppendixB/TorusFieldBound.lean#L69) | No gap found |
| [`AppendixB.TorusFieldBound.splitsAtRealPlaces_bot`](../../Masullo/AppendixB/TorusFieldBound.lean#L74) | No gap found |
| [`AppendixB.TorusFieldBound.exists_infinitely_many_quadratic_outside_cyclotomic`](../../Masullo/AppendixB/TorusFieldBound.lean#L658) | No gap found |
| [`AppendixB.TorusFieldBound.exists_numberField_one_lt_finrank`](../../Masullo/AppendixB/TorusFieldBound.lean#L685) | No gap found |
| [`AppendixB.TorusFieldBound.quadratic_joint_witness`](../../Masullo/AppendixB/TorusFieldBound.lean#L3150) | No gap found |

<a id="lean-r-b-6-2-1"></a>
### [B.6.2.1](B.md#r-b-6-2-1)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.TorusFieldBound.TorusEmbedding.stable_def`](../../Masullo/AppendixB/TorusFieldBound.lean#L803) | No gap found |
| [`AppendixB.TorusFieldBound.hasCommonInvariantTorus_def`](../../Masullo/AppendixB/TorusFieldBound.lean#L911) | No gap found |
| [`AppendixB.TorusFieldBound.questionQ1_iff_exists_levelwise`](../../Masullo/AppendixB/TorusFieldBound.lean#L1022) | No gap found |
| [`AppendixB.TorusFieldBound.levelwise_witness`](../../Masullo/AppendixB/TorusFieldBound.lean#L1028) | No gap found |
| [`AppendixB.TorusFieldBound.torus_periodicField_le_cyclotomic`](../../Masullo/AppendixB/TorusFieldBound.lean#L2050) | Open here |
| [`AppendixB.TorusFieldBound.torus_missing_quadratic_extensions`](../../Masullo/AppendixB/TorusFieldBound.lean#L2060) | Depends on a gap |
| [`AppendixB.TorusFieldBound.torus_fails_levelwiseFieldRequirementQ1`](../../Masullo/AppendixB/TorusFieldBound.lean#L2074) | Depends on a gap |
| [`AppendixB.TorusFieldBound.torus_not_realizes_maxAbelian`](../../Masullo/AppendixB/TorusFieldBound.lean#L2094) | Depends on a gap |
| [`AppendixB.TorusFieldBound.hasCommonInvariantTorus_witness`](../../Masullo/AppendixB/TorusFieldBound.lean#L2109) | No gap found |
| [`AppendixB.TorusFieldBound.projectiveLine_joint_witness`](../../Masullo/AppendixB/TorusFieldBound.lean#L2133) | No gap found |

<a id="lean-r-b-6-3-1"></a>
### [B.6.3.1](B.md#r-b-6-3-1)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.TorusFieldBound.powerTranslateHom_single`](../../Masullo/AppendixB/TorusFieldBound.lean#L747) | No gap found |
| [`AppendixB.TorusFieldBound.hasCommonInvariantTorus_of_splitToric`](../../Masullo/AppendixB/TorusFieldBound.lean#L920) | No gap found |
| [`AppendixB.TorusFieldBound.linearlyEquivalent_def`](../../Masullo/AppendixB/TorusFieldBound.lean#L949) | No gap found |
| [`AppendixB.TorusFieldBound.isRigidDivisor_def`](../../Masullo/AppendixB/TorusFieldBound.lean#L964) | No gap found |
| [`AppendixB.TorusFieldBound.isWeilDivisor_primeDivisor`](../../Masullo/AppendixB/TorusFieldBound.lean#L977) | No gap found |
| [`AppendixB.TorusFieldBound.TorusEmbedding.isBoundaryPrimeDivisor_def`](../../Masullo/AppendixB/TorusFieldBound.lean#L998) | No gap found |
| [`AppendixB.TorusFieldBound.powerTranslateSpec_def`](../../Masullo/AppendixB/TorusFieldBound.lean#L2162) | No gap found |
| [`AppendixB.TorusFieldBound.rigid_boundary_psi_eq_powerTranslate`](../../Masullo/AppendixB/TorusFieldBound.lean#L2169) | Open here |
| [`AppendixB.TorusFieldBound.rigid_boundary_torus_stable`](../../Masullo/AppendixB/TorusFieldBound.lean#L2545) | Depends on a gap |
| [`AppendixB.TorusFieldBound.rigid_boundary_periodicField_le_cyclotomic_of_norm_two`](../../Masullo/AppendixB/TorusFieldBound.lean#L2569) | Open here |
| [`AppendixB.TorusFieldBound.rigid_boundary_periodicField_le_cyclotomic`](../../Masullo/AppendixB/TorusFieldBound.lean#L2586) | Depends on a gap |

<a id="lean-r-b-6-3-2"></a>
### [B.6.3.2](B.md#r-b-6-3-2)

| Lean declaration | Dependency scan |
|---|---|
| [`AppendixB.TorusFieldBound.isRigidDivisor_of_selfIntersection`](../../Masullo/AppendixB/TorusFieldBound.lean#L2864) | No gap found |
| [`AppendixB.TorusFieldBound.hexagon_periodicField_bound`](../../Masullo/AppendixB/TorusFieldBound.lean#L2921) | Depends on a gap |
| [`AppendixB.TorusFieldBound.hexagon_joint_witness`](../../Masullo/AppendixB/TorusFieldBound.lean#L2985) | Open here |
| [`AppendixB.TorusFieldBound.hexagon_all_lifts`](../../Masullo/AppendixB/TorusFieldBound.lean#L3120) | Depends on a gap |
