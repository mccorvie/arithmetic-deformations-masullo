# II.2 · The global Prismatic site

[All chapters](README.md) · [Priorities](PRIORITIES.md)

Page numbers refer to the complete manuscript. Earlier references lead to Lean citations. A dash leaves the relation to the earlier papers open.

[Chapter imports and proof files](MODULES.md#modules-r-ii-2)

## The global prismatic site

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-ii-2-1-1-1"></a>II.2.1.1.1 | 158 | Definition · The global prismatic site | — |
| — | 158 | Terminology · The marked point and the two ideals | — |
| <a id="r-ii-2-1-2-1"></a>II.2.1.2.1 | 159 | Lemma · Sections over all the presentations · [Lean](#lean-r-ii-2-1-2-1) | — |
| <a id="r-ii-2-1-2-2"></a>II.2.1.2.2 | 159 | Proposition · Comparison of the étale and Zariski topologies on the charts · [Lean](#lean-r-ii-2-1-2-2) | — |
## Crystals and connections

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-ii-2-2-1-1"></a>II.2.2.1.1 | 160 | Proposition · Crystals and stratifications on the successive quotients · [Lean](#lean-r-ii-2-2-1-1) | [ADIV 4.1.2](ADIV.md#r-adiv-4-1-2) |
| <a id="r-ii-2-2-2-1"></a>II.2.2.2.1 | 161 | Definition · A connection on the successive quotients | — |
| <a id="r-ii-2-2-2-2"></a>II.2.2.2.2 | 161 | Theorem · Crystals and integrable connections · [Lean](#lean-r-ii-2-2-2-2) | [ADIV 4.1.2](ADIV.md#r-adiv-4-1-2) |
| <a id="r-ii-2-2-3-1"></a>II.2.2.3.1 | 163 | Lemma · Finite projective modules on the inverse limit · [Lean](#lean-r-ii-2-2-3-1) | — |
| <a id="r-ii-2-2-3-2"></a>II.2.2.3.2 | 163 | Remark · The $h$-factorial condition in coordinates | — |
## Globalisation and the crystalline comparison

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-ii-2-3-1-1"></a>II.2.3.1.1 | 165 | Example · Two cohomologies of the point · [Lean](#lean-r-ii-2-3-1-1) | — |
| <a id="r-ii-2-3-1-2"></a>II.2.3.1.2 | 165 | Proposition · The intersection of the divisors of orders two and six · [Lean](#lean-r-ii-2-3-1-2) | — |
| <a id="r-ii-2-3-2-1"></a>II.2.3.2.1 | 166 | Theorem · The crystalline comparison · [Lean](#lean-r-ii-2-3-2-1) | — |
| <a id="r-ii-2-3-3-1"></a>II.2.3.3.1 | 168 | Example · A constant sheaf on the base · [Lean](#lean-r-ii-2-3-3-1) | — |
| <a id="r-ii-2-3-3-2"></a>II.2.3.3.2 | 168 | Corollary · Failure of quasi-coherence on the base · [Lean](#lean-r-ii-2-3-3-2) | — |

## Direct Lean citations

The declaration index groups theorems by the paper, kind and number in their citation. Earlier lists keep the original citations of [relocated declarations](../Concordance/relocated.tsv). The index includes supporting lemmas and can miss a proof cited under a different name. “No gap found” means the local dependency scan found no admission in that declaration or its dependencies. A separate kernel and axiom check is needed for an audit. A cited declaration can address only one clause of a result.

<a id="lean-r-ii-2-1-2-1"></a>
### [II.2.1.2.1](II.2.md#r-ii-2-1-2-1)

| Lean declaration | Dependency scan |
|---|---|
| [`Foundations.ChartSite.ch357_instFibreTransferLimits`](../../Masullo/Foundations/ChartSite/Cohomology.lean#L628) | No gap found |
| [`Foundations.ChartSite.ch357_instFibreTransferColimits`](../../Masullo/Foundations/ChartSite/Cohomology.lean#L635) | No gap found |
| [`Foundations.ChartSite.sections_over_charts`](../../Masullo/Foundations/ChartSite/Cohomology.lean#L968) | No gap found |
| [`Foundations.ChartSite.instAtIndexContinuous`](../../Masullo/Foundations/ChartSite/FibreAcyclicity.lean#L96) | No gap found |
| [`Foundations.ChartSite.atIndex_exact_and_injective`](../../Masullo/Foundations/ChartSite/FibreAcyclicity.lean#L184) | No gap found |
| [`Foundations.ChartSite.instFibreTransferLimits`](../../Masullo/Foundations/ChartSite/FibreAcyclicity.lean#L303) | No gap found |
| [`Foundations.ChartSite.instFibreTransferColimits`](../../Masullo/Foundations/ChartSite/FibreAcyclicity.lean#L310) | No gap found |
| [`Foundations.ChartSite.fibreTransfer_injective_rightAcyclic`](../../Masullo/Foundations/ChartSite/FibreAcyclicity.lean#L321) | No gap found |
| [`Foundations.ChartSite.fibreQC_rightAcyclic`](../../Masullo/Foundations/ChartSite/FibreAcyclicity.lean#L346) | No gap found |
| [`Foundations.ChartSite.chartSite_fibreTransfer_rightAcyclic`](../../Masullo/Foundations/ChartSite/FibreAcyclicity.lean#L377) | No gap found |
| [`Foundations.ChartSite.fibreTransfer_structureSheaf`](../../Masullo/Foundations/ChartSite/FibreAcyclicity.lean#L585) | No gap found |
| [`Foundations.ChartSite.structureSheaf_rightAcyclic`](../../Masullo/Foundations/ChartSite/FibreAcyclicity.lean#L613) | No gap found |
| [`Foundations.ChartSite.nc346_transfer`](../../Masullo/Foundations/ChartSite/FibreAcyclicity.lean#L630) | No gap found |
| [`Foundations.ChartSite.presentationRestriction_of_iso`](../../Masullo/Foundations/ChartSite/NaturalComparison.lean#L606) | No gap found |
| [`Foundations.ChartSite.comparison_natural`](../../Masullo/Foundations/ChartSite/NaturalComparison.lean#L3175) | No gap found |
| [`Foundations.ChartSite.siteCohomology_iso_derivedLimit`](../../Masullo/Foundations/ChartSite/NaturalComparison.lean#L3222) | No gap found |
| [`Complete.CrystallineSite.PairedSite.nonempty_naturalComparison`](../../Masullo/PartI/Chapter3/CompletedCrystals/PairedSiteNaturalityExact_Charts.lean#L1610) | No gap found |
| [`Complete.CrystallineSite.TaylorSite.nonempty_naturalComparison`](../../Masullo/PartI/Chapter3/QDeRham/TaylorComparisonSite.lean#L2076) | No gap found |
| [`PartII.Chapter2.ChangeOfEnvelope.cechComparison_unit`](../../Masullo/PartII/Chapter2/ChangeOfEnvelopeSite.lean#L172) | No gap found |
| [`PartII.Chapter2.sections_over_charts`](../../Masullo/PartII/Chapter2/UncompletedSite/Cohomology.lean#L213) | No gap found |
| [`PartII.Chapter2.etale_restriction_exists`](../../Masullo/PartII/Chapter2/UncompletedSite/NaturalComparison.lean#L373) | No gap found |
| [`PartII.Chapter2.levelFunctor_surjectivePrecision`](../../Masullo/PartII/Chapter2/UncompletedSite/NaturalComparison.lean#L399) | No gap found |
| [`PartII.Chapter2.comparison_natural`](../../Masullo/PartII/Chapter2/UncompletedSite/NaturalComparison.lean#L411) | No gap found |
| [`PartII.Chapter2.siteCohomology_iso_derivedLimit`](../../Masullo/PartII/Chapter2/UncompletedSite/NaturalComparison.lean#L439) | No gap found |
| [`ADIV.CompletedSiteAlgebras.EtaleNorm.siteComparison_restrict`](../../Masullo/PartII/Chapter3/Comparisons/CompletedSiteAlgebrasEtaleNorm_Restriction.lean#L354) | No gap found |
| [`ADIV.CompletedSiteAlgebras.EtaleNorm.levelsComparison_restrict`](../../Masullo/PartII/Chapter3/Comparisons/CompletedSiteAlgebrasEtaleNorm_Restriction.lean#L420) | No gap found |
| [`ADIV.CompletedSiteAlgebras.LevelsNaturality.cechStrings_reindex`](../../Masullo/PartII/Chapter3/Comparisons/CompletedSiteAlgebrasLevelsNaturality_Diagrams.lean#L189) | No gap found |
| [`ADIV.CompletedSiteAlgebras.LevelsNaturality.diagramComparison_reindex`](../../Masullo/PartII/Chapter3/Comparisons/CompletedSiteAlgebrasLevelsNaturality_Diagrams.lean#L211) | No gap found |
| [`ADIV.CompletedSiteAlgebras.LevelsNaturality.diagramComparison_levels`](../../Masullo/PartII/Chapter3/Comparisons/CompletedSiteAlgebrasLevelsNaturality_Diagrams.lean#L240) | No gap found |
| [`ADIV.CompletedEtaleComparison.universalWitness_restrict`](../../Masullo/PartII/Chapter3/Comparisons/CompletedSiteDirectFamily_Etale.lean#L63) | No gap found |
| [`ADIV.CompletedEtaleComparison.diagramStrings_point`](../../Masullo/PartII/Chapter3/Comparisons/CompletedSiteSmoothNaturality_Precision.lean#L109) | No gap found |
| [`ADIV.CompletedEtaleComparison.testLevels_surjective`](../../Masullo/PartII/Chapter3/Comparisons/CompletedSiteSmoothNaturality_Precision.lean#L181) | No gap found |
| [`ADIV.CompletedEtaleComparison.testPrecision_reindex`](../../Masullo/PartII/Chapter3/Comparisons/CompletedSiteSmoothNaturality_Precision.lean#L242) | No gap found |
| [`ADIV.CompletedEtaleComparison.exists_presentationRestriction`](../../Masullo/PartII/Chapter3/Comparisons/CompletedSiteSmoothNaturality_Universal.lean#L128) | No gap found |
| [`ADIV.CompletedEtaleComparison.universalComparison_unit`](../../Masullo/PartII/Chapter3/Comparisons/CompletedSiteSmoothNaturality_Universal.lean#L168) | No gap found |
| [`ADIV.CompletedEtaleComparison.universalComparison_reindex`](../../Masullo/PartII/Chapter3/Comparisons/CompletedSiteSmoothNaturality_Universal.lean#L183) | No gap found |
| [`ADIV.CompletedEtaleComparison.siteComparisonSpec_iff`](../../Masullo/PartII/Chapter3/Comparisons/CompletedSiteSmoothNaturality_Witness.lean#L140) | No gap found |
| [`ADIV.PrimewiseComparisonUncompleted.levelModules_surjective`](../../Masullo/PartII/Chapter3/PrimewiseComparisonStructure_ChartStrings.lean#L108) | No gap found |
| [`ADIV.PrimewiseComparisonUncompleted.siteStrings_vertex`](../../Masullo/PartII/Chapter3/PrimewiseComparisonStructure_ChartStrings.lean#L149) | No gap found |
| [`ADIV.PrimewiseComparisonUncompleted.site_strings`](../../Masullo/PartII/Chapter3/PrimewiseComparisonStructure_ChartStrings.lean#L211) | No gap found |
| [`ADIV.StringCobar.precisionStrings_point`](../../Masullo/PartII/Chapter3/PrimewiseComparisonStructure_ChartStringsPassage.lean#L208) | No gap found |
| [`ADIV.StringCobar.precisionLimit_unit_isIso`](../../Masullo/PartII/Chapter3/PrimewiseComparisonStructure_ChartStringsPrecision.lean#L355) | No gap found |
| [`ADIV.PrimewiseComparisonUncompleted.wholeValues_unit_isIso`](../../Masullo/PartII/Chapter3/PrimewiseComparisonStructure_Precision.lean#L414) | No gap found |
| [`ADIV.PrimewiseComparisonUncompleted.precisionArrow_isIso`](../../Masullo/PartII/Chapter3/PrimewiseComparisonStructure_Precision.lean#L498) | No gap found |
| [`ADIV.PrimewiseComparisonUncompleted.precisionComparison_unit`](../../Masullo/PartII/Chapter3/PrimewiseComparisonStructure_Precision.lean#L549) | No gap found |
| [`ADIV.PrimewiseComparisonUncompleted.precisionComparison_reindex`](../../Masullo/PartII/Chapter3/PrimewiseComparisonStructure_PrecisionRestriction.lean#L278) | No gap found |
| [`ADIV.PrimewiseComparisonUncompleted.precisionProjection_sections`](../../Masullo/PartII/Chapter3/PrimewiseComparisonStructure_PrecisionVertices.lean#L221) | No gap found |
| [`ADIV.PrimewiseComparisonUncompleted.precisionProjection_reindex`](../../Masullo/PartII/Chapter3/PrimewiseComparisonStructure_PrecisionVertices.lean#L244) | No gap found |

<a id="lean-r-ii-2-1-2-2"></a>
### [II.2.1.2.2](II.2.md#r-ii-2-1-2-2)

| Lean declaration | Dependency scan |
|---|---|
| [`Foundations.ChartSite.restrictSections_isIso`](../../Masullo/Foundations/ChartSite/Comparison.lean#L179) | No gap found |
| [`Foundations.ChartSite.exists_zariskiModel`](../../Masullo/Foundations/ChartSite/Comparison.lean#L801) | No gap found |
| [`Foundations.ChartSite.zariski_hypercohomology_iso`](../../Masullo/Foundations/ChartSite/Comparison.lean#L827) | No gap found |
| [`Foundations.ChartSite.ZariskiChart.instIsContinuousToEtale`](../../Masullo/Foundations/ChartSite/Zariski.lean#L207) | No gap found |
| [`PartII.Chapter2.restrictSections_isIso`](../../Masullo/PartII/Chapter2/UncompletedSite/Comparison.lean#L117) | No gap found |
| [`PartII.Chapter2.exists_zariskiModel`](../../Masullo/PartII/Chapter2/UncompletedSite/Comparison.lean#L123) | No gap found |
| [`PartII.Chapter2.zariski_hypercohomology_iso`](../../Masullo/PartII/Chapter2/UncompletedSite/Comparison.lean#L134) | No gap found |
| [`PartII.Chapter2.ZariskiChart.instIsContinuousToEtale`](../../Masullo/PartII/Chapter2/UncompletedSite/Zariski.lean#L152) | No gap found |

<a id="lean-r-ii-2-2-1-1"></a>
### [II.2.2.1.1](II.2.md#r-ii-2-2-1-1)

| Lean declaration | Dependency scan |
|---|---|
| [`PartII.Chapter2.ChangeOfEnvelope.instIsMonoidalIsCrystal`](../../Masullo/PartII/Chapter2/ChangeOfEnvelopeSite_Crystals.lean#L241) | No gap found |
| [`PartII.Chapter2.fac_crystal_connection`](../../Masullo/PartII/Chapter2/UncompletedCrystals/EtaleDeRham.lean#L1258) | No gap found |
| [`PartII.Chapter2.fac_crystal_reduction`](../../Masullo/PartII/Chapter2/UncompletedCrystals/EtaleDeRham.lean#L1282) | No gap found |
| [`PartII.Chapter2.fac_crystal_reduction_unit`](../../Masullo/PartII/Chapter2/UncompletedCrystals/EtaleDeRham.lean#L1401) | No gap found |
| [`PartII.Chapter2.AffineEvaluation.flat_of_tests`](../../Masullo/PartII/Chapter2/UncompletedCrystals/EtaleDeRham_Affine.lean#L955) | No gap found |
| [`PartII.Chapter2.facCohomology_unit`](../../Masullo/PartII/Chapter2/UncompletedCrystals/EtaleDeRham_Models.lean#L46) | No gap found |
| [`PartII.Chapter2.instIsMonoidalIsFacCrystal`](../../Masullo/PartII/Chapter2/UncompletedCrystals/SiteCrystals.lean#L83) | No gap found |
| [`PartII.Chapter2.facStratification_equivalence`](../../Masullo/PartII/Chapter2/UncompletedCrystals/SiteCrystals.lean#L1069) | No gap found |
| [`PartII.Chapter2.facStratification_monoidal`](../../Masullo/PartII/Chapter2/UncompletedCrystals/SiteCrystals.lean#L1081) | No gap found |
| [`PartII.Chapter2.instIsMonoidalIsStratified`](../../Masullo/PartII/Chapter2/UncompletedCrystals/StratifyMonoidal.lean#L121) | No gap found |

<a id="lean-r-ii-2-2-2-2"></a>
### [II.2.2.2.2](II.2.md#r-ii-2-2-2-2)

| Lean declaration | Dependency scan |
|---|---|
| [`PartII.Chapter2.cocycle_apply`](../../Masullo/PartII/Chapter2/UncompletedCrystals/ConnectionTransport.lean#L29) | No gap found |
| [`PartII.Chapter2.Transport.incl_operator`](../../Masullo/PartII/Chapter2/UncompletedCrystals/ConnectionTransport.lean#L176) | No gap found |
| [`PartII.Chapter2.Transport.toConnection_transportMap`](../../Masullo/PartII/Chapter2/UncompletedCrystals/ConnectionTransport.lean#L251) | No gap found |
| [`PartII.Chapter2.DiagonalConnection.toTransport_operator`](../../Masullo/PartII/Chapter2/UncompletedCrystals/ConnectionTransport.lean#L260) | No gap found |
| [`PartII.Chapter2.DiagonalConnection.incl_nabla_tensor`](../../Masullo/PartII/Chapter2/UncompletedCrystals/ConnectionTransport.lean#L312) | No gap found |
| [`PartII.Chapter2.edgePull_tensor`](../../Masullo/PartII/Chapter2/UncompletedCrystals/EdgeAlgebra.lean#L227) | No gap found |
| [`PartII.Chapter2.Transport.isIso_of_positionSwaps`](../../Masullo/PartII/Chapter2/UncompletedCrystals/Invertible.lean#L106) | No gap found |
| [`PartII.Chapter2.levelRings_transport_isIso`](../../Masullo/PartII/Chapter2/UncompletedCrystals/SiteCrystals.lean#L1144) | No gap found |
| [`PartII.Chapter2.facConnection_equivalence`](../../Masullo/PartII/Chapter2/UncompletedCrystals/SiteCrystals.lean#L1169) | No gap found |
| [`PartII.Chapter2.facConnection_monoidal`](../../Masullo/PartII/Chapter2/UncompletedCrystals/SiteCrystals.lean#L1182) | No gap found |
| [`PartII.Chapter2.facConnection_incl_nabla`](../../Masullo/PartII/Chapter2/UncompletedCrystals/SiteCrystals.lean#L1191) | No gap found |
| [`PartII.Chapter2.Cosimplicial.edge_tensor`](../../Masullo/PartII/Chapter2/UncompletedCrystals/Stratify.lean#L290) | No gap found |
| [`PartII.Chapter2.instIsMonoidalIsConnectionSystem`](../../Masullo/PartII/Chapter2/UncompletedCrystals/StratifyMonoidal.lean#L129) | No gap found |
| [`PartII.Chapter2.stratifiedToConnection_isEquivalence`](../../Masullo/PartII/Chapter2/UncompletedCrystals/StratifyMonoidal.lean#L179) | No gap found |

<a id="lean-r-ii-2-2-3-1"></a>
### [II.2.2.3.1](II.2.md#r-ii-2-2-3-1)

| Lean declaration | Dependency scan |
|---|---|
| [`PartII.Chapter2.finiteProjective_equivalence`](../../Masullo/PartII/Chapter2/UncompletedSite/Tower.lean#L639) | No gap found |
| [`PartII.Chapter2.limitModule_finiteProjective`](../../Masullo/PartII/Chapter2/UncompletedSite/Tower.lean#L664) | No gap found |
| [`PartII.Chapter2.boundedGenerators_of_nil`](../../Masullo/PartII/Chapter2/UncompletedSite/Tower.lean#L704) | No gap found |

<a id="lean-r-ii-2-3-1-1"></a>
### [II.2.3.1.1](II.2.md#r-ii-2-3-1-1)

| Lean declaration | Dependency scan |
|---|---|
| [`PartII.Chapter2.exists_overlapData`](../../Masullo/PartII/Chapter2/Globalisation.lean#L756) | No gap found |
| [`PartII.Chapter2.overlap_functors`](../../Masullo/PartII/Chapter2/Globalisation.lean#L1082) | No gap found |
| [`PartII.Chapter2.overlapWitness`](../../Masullo/PartII/Chapter2/Globalisation.lean#L1124) | No gap found |

<a id="lean-r-ii-2-3-1-2"></a>
### [II.2.3.1.2](II.2.md#r-ii-2-3-1-2)

| Lean declaration | Dependency scan |
|---|---|
| [`PartII.Chapter2.exists_cyclotomicData`](../../Masullo/PartII/Chapter2/Globalisation.lean#L1149) | No gap found |
| [`PartII.Chapter2.six_point_fac`](../../Masullo/PartII/Chapter2/Globalisation.lean#L1157) | No gap found |
| [`PartII.Chapter2.six_point_etale`](../../Masullo/PartII/Chapter2/Globalisation.lean#L1254) | No gap found |
| [`PartII.Chapter2.cyclotomicWitness`](../../Masullo/PartII/Chapter2/Globalisation.lean#L1299) | No gap found |
| [`PartII.Chapter2.Six.chart_class`](../../Masullo/PartII/Chapter2/Globalisation/SixChart.lean#L232) | No gap found |
| [`PartII.Chapter2.Six.detect_six`](../../Masullo/PartII/Chapter2/Globalisation/SixFraction.lean#L310) | No gap found |
| [`PartII.Chapter2.Six.congruence`](../../Masullo/PartII/Chapter2/Globalisation/SixFraction.lean#L375) | No gap found |
| [`PartII.Chapter2.Six.six_div`](../../Masullo/PartII/Chapter2/Globalisation/SixFraction.lean#L411) | No gap found |
| [`PartII.Chapter2.Six.section_class`](../../Masullo/PartII/Chapter2/Globalisation/SixSection.lean#L115) | No gap found |

<a id="lean-r-ii-2-3-2-1"></a>
### [II.2.3.2.1](II.2.md#r-ii-2-3-2-1)

| Lean declaration | Dependency scan |
|---|---|
| [`PartII.Chapter2.fac_classical_chart_iso`](../../Masullo/PartII/Chapter2/Globalisation.lean#L1515) | No gap found |
| [`PartII.Chapter2.fac_classical_chart_identification`](../../Masullo/PartII/Chapter2/Globalisation.lean#L1698) | Depends on a gap |
| [`PartII.Chapter2.fac_site_classical_equiv`](../../Masullo/PartII/Chapter2/Globalisation.lean#L1837) | No gap found |
| [`PartII.Chapter2.fac_site_classical_identification`](../../Masullo/PartII/Chapter2/Globalisation.lean#L1846) | No gap found |
| [`PartII.Chapter2.exists_crystalline_normalized`](../../Masullo/PartII/Chapter2/Globalisation.lean#L1859) | No gap found |
| [`PartII.Chapter2.comparisonWitness`](../../Masullo/PartII/Chapter2/Globalisation.lean#L1911) | Depends on a gap |
| [`PartII.Chapter2.AffineCup.affineToSite_isIso`](../../Masullo/PartII/Chapter2/Globalisation/AffineCrystallineCupProduct.lean#L77) | No gap found |
| [`PartII.Chapter2.AffineCup.preservesCup_affineToSite`](../../Masullo/PartII/Chapter2/Globalisation/AffineCrystallineCupProduct.lean#L91) | No gap found |
| [`PartII.Chapter2.AffineCup.affine_comparison_preservesCup`](../../Masullo/PartII/Chapter2/Globalisation/AffineCrystallineCupProduct.lean#L105) | No gap found |
| [`PartII.Chapter2.AffineCup.preservesCup_presentationToCrystalline`](../../Masullo/PartII/Chapter2/Globalisation/AffineCrystallineCupProduct_Arrows.lean#L191) | No gap found |
| [`PartII.Chapter2.AffineCup.preservesCup_presentationToForms`](../../Masullo/PartII/Chapter2/Globalisation/AffineCrystallineCupProduct_Arrows.lean#L198) | No gap found |
| [`PartII.Chapter2.AffineCup.presentationToForms_zero`](../../Masullo/PartII/Chapter2/Globalisation/AffineCrystallineCupProduct_Arrows.lean#L204) | No gap found |
| [`PartII.Chapter2.AffineCup.exists_named`](../../Masullo/PartII/Chapter2/Globalisation/AffineCrystallineCupProduct_Arrows.lean#L244) | No gap found |
| [`PartII.Chapter2.AffineCup.preservesCup_named`](../../Masullo/PartII/Chapter2/Globalisation/AffineCrystallineCupProduct_Arrows.lean#L278) | No gap found |
| [`PartII.Chapter2.AffineCup.preservesCup_named_forms`](../../Masullo/PartII/Chapter2/Globalisation/AffineCrystallineCupProduct_Arrows.lean#L290) | No gap found |
| [`PartII.Chapter2.AffineCup.preservesCup_resolutionIso`](../../Masullo/PartII/Chapter2/Globalisation/AffineCrystallineCupProduct_Intrinsic.lean#L106) | No gap found |
| [`PartII.Chapter2.AffineCup.preservesCup_cochainsToSite`](../../Masullo/PartII/Chapter2/Globalisation/AffineCrystallineCupProduct_Intrinsic.lean#L132) | No gap found |
| [`PartII.Chapter2.AffineCrystallineFunctoriality.action_formula`](../../Masullo/PartII/Chapter2/Globalisation/AffineCrystallineFunctoriality.lean#L95) | No gap found |
| [`PartII.Chapter2.AffineCrystallineFunctoriality.affine_specialization`](../../Masullo/PartII/Chapter2/Globalisation/AffineCrystallineFunctoriality.lean#L115) | No gap found |
| [`PartII.Chapter2.AffineCrystallineFunctoriality.polynomial_square`](../../Masullo/PartII/Chapter2/Globalisation/AffineCrystallineFunctorialityPolynomial.lean#L449) | No gap found |
| [`PartII.Chapter2.crystallineModules_forget`](../../Masullo/PartII/Chapter2/Globalisation/Classical.lean#L290) | Open here |
| [`PartII.Chapter2.crystallineDiagram_iso`](../../Masullo/PartII/Chapter2/Globalisation/CrystallineDiagram.lean#L175) | Open here |
| [`PartII.Chapter2.Basis.finiteCartesian_acyclic`](../../Masullo/PartII/Chapter2/Globalisation/EtaleAcyclicity.lean#L428) | No gap found |
| [`PartII.Chapter2.Basis.forms_acyclic`](../../Masullo/PartII/Chapter2/Globalisation/EtaleForms.lean#L125) | No gap found |
| [`PartII.Chapter2.Basis.presentationForms`](../../Masullo/PartII/Chapter2/Globalisation/Filtered.lean#L269) | No gap found |
| [`PartII.Chapter2.formsDiagram_iso`](../../Masullo/PartII/Chapter2/Globalisation/Forms.lean#L152) | No gap found |
| [`PartII.Chapter2.presentationReduction_isIso`](../../Masullo/PartII/Chapter2/Globalisation/Functoriality.lean#L283) | No gap found |
| [`PartII.Chapter2.exists_diagonalEvaluation`](../../Masullo/PartII/Chapter2/Globalisation/Functoriality.lean#L384) | No gap found |
| [`PartII.Chapter2.presentationReductionMod_isIso`](../../Masullo/PartII/Chapter2/Globalisation/Functoriality.lean#L665) | No gap found |
| [`PartII.Chapter2.fac_classical_natural`](../../Masullo/PartII/Chapter2/Globalisation/Functoriality.lean#L1283) | No gap found |
| [`PartII.Chapter2.Basis.alternatingComparison`](../../Masullo/PartII/Chapter2/Globalisation/Poincare.lean#L1166) | No gap found |
| [`PartII.Chapter2.affineComplex_restriction`](../../Masullo/PartII/Chapter2/Globalisation/Restriction.lean#L307) | No gap found |
| [`PartII.Chapter2.Basis.structure_crystal`](../../Masullo/PartII/Chapter2/Globalisation/UnitComparison.lean#L159) | No gap found |
| [`PartII.Chapter2.Basis.closedCohomology`](../../Masullo/PartII/Chapter2/Globalisation/UnitCris.lean#L157) | No gap found |
| [`PartII.Chapter2.Basis.regularForms`](../../Masullo/PartII/Chapter2/Globalisation/UnitForms.lean#L285) | No gap found |

<a id="lean-r-ii-2-3-3-1"></a>
### [II.2.3.3.1](II.2.md#r-ii-2-3-3-1)

| Lean declaration | Dependency scan |
|---|---|
| [`PartII.Chapter2.exists_primitiveRoot_fifteen`](../../Masullo/PartII/Chapter2/Globalisation.lean#L1285) | No gap found |
| [`PartII.Chapter2.residueModule_isPerfect`](../../Masullo/PartII/Chapter2/Globalisation.lean#L1948) | No gap found |
| [`PartII.Chapter2.etale_zariski_affine`](../../Masullo/PartII/Chapter2/Globalisation.lean#L1961) | Open here |
| [`PartII.Chapter2.etale_zariski_constantSheaf`](../../Masullo/PartII/Chapter2/Globalisation.lean#L3089) | Depends on a gap |
| [`PartII.Chapter2.etale_zariski_example`](../../Masullo/PartII/Chapter2/Globalisation.lean#L3142) | Open here |

<a id="lean-r-ii-2-3-3-2"></a>
### [II.2.3.3.2](II.2.md#r-ii-2-3-3-2)

| Lean declaration | Dependency scan |
|---|---|
| [`PartII.Chapter2.isUnit_two_away`](../../Masullo/PartII/Chapter2/Globalisation.lean#L1942) | No gap found |
| [`PartII.Chapter2.failure_of_quasiCoherence`](../../Masullo/PartII/Chapter2/Globalisation.lean#L3170) | No gap found |
| [`PartII.Chapter2.failure_of_quasiCoherence_zariski`](../../Masullo/PartII/Chapter2/Globalisation.lean#L3221) | No gap found |
