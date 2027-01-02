# I.2 · The q-crystalline theory

[All chapters](README.md) · [Priorities](PRIORITIES.md)

Page numbers refer to the complete manuscript. Earlier references lead to Lean citations. A dash leaves the relation to the earlier papers open.

[Chapter imports and proof files](MODULES.md#modules-r-i-2)

## The q-crystalline site

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-i-2-1-1-1"></a>I.2.1.1.1 | 54 | Definition · The $q$-crystalline site | — |
| <a id="r-i-2-1-1-2"></a>I.2.1.1.2 | 55 | Example · Two opens inducing the same open on the diagonal · [Lean](#lean-r-i-2-1-1-2) | — |
| <a id="r-i-2-1-2-1"></a>I.2.1.2.1 | 55 | Theorem · Cohomology of the $q$-crystalline site · [Lean](#lean-r-i-2-1-2-1) | — |
## Crystals and connections

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-i-2-2-1-1"></a>I.2.2.1.1 | 57 | Proposition · Crystals and compatible stratifications · [Lean](#lean-r-i-2-2-1-1) | — |
| <a id="r-i-2-2-2-1"></a>I.2.2.2.1 | 57 | Lemma · A basis on the divided diagonal · [Lean](#lean-r-i-2-2-2-1) | — |
| <a id="r-i-2-2-2-2"></a>I.2.2.2.2 | 59 | Lemma · Series on the completed diagonal · [Lean](#lean-r-i-2-2-2-2) | — |
| <a id="r-i-2-2-3-1"></a>I.2.2.3.1 | 60 | Definition · $h$-factorial quasi-nilpotence | — |
| <a id="r-i-2-2-3-2"></a>I.2.2.3.2 | 60 | Proposition · A criterion for $h$-factorial quasi-nilpotence · [Lean](#lean-r-i-2-2-3-2) | — |
| <a id="r-i-2-2-3-3"></a>I.2.2.3.3 | 61 | Theorem · Crystals and connections · [Lean](#lean-r-i-2-2-3-3) | — |
| <a id="r-i-2-2-3-4"></a>I.2.2.3.4 | 63 | Example · A connection trivial at $q=1$ | — |
## Globalisation and the two topologies

| Number | Page | Item | Earlier result |
|---|---:|---|---|
| <a id="r-i-2-3-2-1"></a>I.2.3.2.1 | 64 | Theorem · Zariski descent on connected affine opens · [Lean](#lean-r-i-2-3-2-1) | — |
| <a id="r-i-2-3-3-1"></a>I.2.3.3.1 | 65 | Theorem · The two topologies at $q=1$ and at roots of prime-power order · [Lean](#lean-r-i-2-3-3-1) | — |
| <a id="r-i-2-3-3-2"></a>I.2.3.3.2 | 66 | Proposition · Cohomology of the projective line in arbitrarily high degrees · [Lean](#lean-r-i-2-3-3-2) | — |
| <a id="r-i-2-3-4-1"></a>I.2.3.4.1 | 67 | Proposition · Failure of the comparison between Zariski and étale hypercohomology · [Lean](#lean-r-i-2-3-4-1) | — |
| <a id="r-i-2-3-4-2"></a>I.2.3.4.2 | 67 | Corollary · Failure of quasi-coherence after finite reduction · [Lean](#lean-r-i-2-3-4-2) | — |
| <a id="r-i-2-3-5-1"></a>I.2.3.5.1 | 68 | Theorem · Change of envelope over the Habiro ring · [Lean](#lean-r-i-2-3-5-1) | — |

## Direct Lean citations

The declaration index groups theorems by the paper, kind and number in their citation. Earlier lists keep the original citations of [relocated declarations](../Concordance/relocated.tsv). The index includes supporting lemmas and can miss a proof cited under a different name. “No gap found” means the local dependency scan found no admission in that declaration or its dependencies. A separate kernel and axiom check is needed for an audit. A cited declaration can address only one clause of a result.

<a id="lean-r-i-2-1-1-2"></a>
### [I.2.1.1.2](I.2.md#r-i-2-1-1-2)

| Lean declaration | Dependency scan |
|---|---|
| [`Complete.Crystals.Index.exists_point`](../../Masullo/PartI/Chapter2/CrystallineSite/Example.lean#L88) | No gap found |
| [`Complete.Crystals.Index.degMap_variable`](../../Masullo/PartI/Chapter2/CrystallineSite/Example.lean#L123) | No gap found |
| [`Complete.Crystals.Index.comap_basicOpen_variable`](../../Masullo/PartI/Chapter2/CrystallineSite/Example.lean#L142) | No gap found |
| [`Complete.Crystals.Index.basicOpen_variable_ne`](../../Masullo/PartI/Chapter2/CrystallineSite/Example.lean#L152) | No gap found |
| [`Complete.CrystallineSite.two_opens`](../../Masullo/PartI/Chapter2/CrystallineSite/Example.lean#L215) | No gap found |

<a id="lean-r-i-2-1-2-1"></a>
### [I.2.1.2.1](I.2.md#r-i-2-1-2-1)

| Lean declaration | Dependency scan |
|---|---|
| [`Complete.CrystallineSite.cohomology_iso_charts`](../../Masullo/PartI/Chapter2/CrystallineSite/Cohomology.lean#L57) | No gap found |
| [`Complete.CrystallineSite.cohomology_iso_labels`](../../Masullo/PartI/Chapter2/CrystallineSite/Cohomology.lean#L92) | No gap found |
| [`Complete.CrystallineSite.instInitialForgetGenerators`](../../Masullo/PartI/Chapter2/CrystallineSite/Cohomology.lean#L134) | No gap found |
| [`Complete.CrystallineSite.labels_iso_affineRule`](../../Masullo/PartI/Chapter2/CrystallineSite/Cohomology.lean#L992) | No gap found |
| [`Complete.CrystallineSite.cohomology_iso_affineRule`](../../Masullo/PartI/Chapter2/CrystallineSite/Cohomology.lean#L1037) | No gap found |
| [`Complete.CrystallineSite.labelProjection_isIso`](../../Masullo/PartI/Chapter2/CrystallineSite/Cohomology.lean#L1103) | No gap found |
| [`Complete.CrystallineSite.cohomology_affine`](../../Masullo/PartI/Chapter2/CrystallineSite/Cohomology.lean#L1118) | No gap found |
| [`Complete.CrystallineSite.specZ_joint`](../../Masullo/PartI/Chapter2/CrystallineSite/Comparison.lean#L42) | No gap found |
| [`Complete.CrystallineSite.comparison_natural_mul`](../../Masullo/PartI/Chapter2/CrystallineSite/Comparison.lean#L60) | No gap found |
| [`Complete.CrystallineSite.exists_chartProjection`](../../Masullo/PartI/Chapter2/CrystallineSite/ComparisonExact.lean#L210) | No gap found |
| [`Complete.CrystallineSite.comparison_natural_pullback`](../../Masullo/PartI/Chapter2/CrystallineSite/ComparisonExact.lean#L266) | No gap found |
| [`Complete.CrystallineSite.comparison_natural_affine`](../../Masullo/PartI/Chapter2/CrystallineSite/ComparisonExact.lean#L355) | No gap found |
| [`Complete.CrystallineSite.chartPair_line_witness`](../../Masullo/PartI/Chapter2/CrystallineSite/ComparisonExact.lean#L423) | No gap found |
| [`Complete.CrystallineSite.Comparison.projection_pair`](../../Masullo/PartI/Chapter2/CrystallineSite/Comparison_Models.lean#L112) | No gap found |
| [`Complete.CrystallineSite.Comparison.bar_descent_of_local_cones`](../../Masullo/PartI/Chapter2/CrystallineSite/Comparison_Models.lean#L964) | No gap found |
| [`Complete.CrystallineSite.Comparison.bar_descent_of_injective_sheaves`](../../Masullo/PartI/Chapter2/CrystallineSite/Comparison_Models.lean#L1005) | No gap found |
| [`Complete.CrystallineSite.Comparison.nonaffine_descent`](../../Masullo/PartI/Chapter2/CrystallineSite/Comparison_Models.lean#L1042) | No gap found |
| [`Complete.CrystallineSite.Comparison.model_map`](../../Masullo/PartI/Chapter2/CrystallineSite/Comparison_Models.lean#L1115) | No gap found |
| [`Complete.CrystallineSite.Comparison.sections_iso`](../../Masullo/PartI/Chapter2/CrystallineSite/Comparison_Models.lean#L1144) | No gap found |
| [`Complete.CrystallineSite.Comparison.affine_descent`](../../Masullo/PartI/Chapter2/CrystallineSite/Comparison_Models.lean#L1180) | No gap found |
| [`Complete.CrystallineSite.Comparison.Presentation.comparison`](../../Masullo/PartI/Chapter2/CrystallineSite/Comparison_Models_Bar.lean#L402) | No gap found |
| [`Complete.CrystallineSite.Comparison.Presentation.injective`](../../Masullo/PartI/Chapter2/CrystallineSite/Comparison_Models_Points.lean#L178) | No gap found |
| [`Complete.CrystallineSite.Comparison.finite_limit`](../../Masullo/PartI/Chapter2/CrystallineSite/Comparison_Stages.lean#L750) | No gap found |
| [`Complete.Crystals.chartAlgebras_surjectivePrecision`](../../Masullo/PartI/Chapter2/CrystallineSite/Diagram.lean#L142) | No gap found |
| [`Foundations.ChartSite.module_isZariskiModel`](../../Masullo/PartI/Chapter2/CrystallineSite/QuasiCoherent.lean#L132) | No gap found |
| [`Complete.CrystallineSite.cohomology_iso_zariski`](../../Masullo/PartI/Chapter2/CrystallineSite/Zariski.lean#L86) | No gap found |
| [`Complete.CrystallineSite.allAffineSectionsIso_π`](../../Masullo/PartI/Chapter2/Crystals/RawChartProjection.lean#L227) | No gap found |
| [`Complete.CrystallineSite.labelToRule_quasiIso`](../../Masullo/PartI/Chapter2/Crystals/RawChartProjection.lean#L947) | No gap found |
| [`Complete.CrystallineSite.rawChartProjection_label`](../../Masullo/PartI/Chapter2/Crystals/RawChartProjection.lean#L1009) | No gap found |
| [`Complete.CrystallineSite.rawChartProjection_unit`](../../Masullo/PartI/Chapter2/Crystals/RawChartProjection.lean#L1018) | No gap found |
| [`Complete.CrystallineSite.isChartProjection_rawChartProjection`](../../Masullo/PartI/Chapter2/Crystals/RawChartProjection.lean#L1036) | No gap found |
| [`Complete.CrystallineSite.rawPB_chartProjection_pair`](../../Masullo/PartI/Chapter2/Crystals/RawChartProjection.lean#L1103) | No gap found |
| [`Complete.CrystallineSite.rawPB_chartAffine`](../../Masullo/PartI/Chapter2/Crystals/RawChartProjection.lean#L1156) | No gap found |
| [`Complete.CrystallineSite.affineIso_nerveUnit`](../../Masullo/PartI/Chapter2/Crystals/RawChartProjection.lean#L1185) | No gap found |
| [`Complete.CrystallineSite.rawSectionsPullback_comp`](../../Masullo/PartI/Chapter2/Crystals/RawChartProjection.lean#L1222) | No gap found |
| [`Complete.CrystallineSite.rawSectionsPullback_pair`](../../Masullo/PartI/Chapter2/Crystals/RawChartProjection.lean#L1246) | No gap found |
| [`Complete.CrystallineSite.rawPB_sections`](../../Masullo/PartI/Chapter2/Crystals/RawChartProjection.lean#L1604) | No gap found |
| [`Complete.CrystallineSite.rawPB_sections_pair`](../../Masullo/PartI/Chapter2/Crystals/RawChartProjection.lean#L1615) | No gap found |
| [`Complete.CrystallineSite.rawIso_sections`](../../Masullo/PartI/Chapter2/Crystals/RawChartProjection.lean#L1661) | No gap found |
| [`Complete.CrystallineSite.rawIso_spec`](../../Masullo/PartI/Chapter2/Crystals/RawChartProjection.lean#L1672) | No gap found |
| [`Complete.CrystallineSite.RawSitePullback.rawPB_id`](../../Masullo/PartI/Chapter2/Crystals/RawSitePullback.lean#L1598) | No gap found |
| [`Complete.CrystallineSite.RawSitePullback.rawPB_comp`](../../Masullo/PartI/Chapter2/Crystals/RawSitePullback.lean#L1604) | No gap found |
| [`Complete.CrystallineSite.RawSitePullback.raw_square`](../../Masullo/PartI/Chapter2/Crystals/RawSitePullback.lean#L1618) | No gap found |
| [`Complete.CrystallineSite.RawSitePullback.rawPB_joint`](../../Masullo/PartI/Chapter2/Crystals/RawSitePullback.lean#L1781) | No gap found |
| [`Complete.CrystallineSite.RawSitePullback.rawPB_affine`](../../Masullo/PartI/Chapter2/Crystals/RawSitePullback.lean#L1867) | No gap found |
| [`Complete.CrystallineSite.RawSitePullback.rawPB_chartPair`](../../Masullo/PartI/Chapter2/Crystals/RawSitePullback.lean#L1923) | No gap found |
| [`Complete.CrystallineSite.RawSitePullback.rawPB_pair`](../../Masullo/PartI/Chapter2/Crystals/RawSitePullback.lean#L1938) | No gap found |
| [`Complete.CrystallineSite.RawSiteRestriction.tests_iso`](../../Masullo/PartI/Chapter2/Crystals/RawSiteRestriction.lean#L1053) | No gap found |
| [`Complete.CrystallineSite.SiteMultiplication.site_limit`](../../Masullo/PartI/Chapter2/Crystals/SiteMultiplication.lean#L1023) | No gap found |
| [`Complete.CrystallineSite.SiteMultiplication.comparison_sections`](../../Masullo/PartI/Chapter2/Crystals/SiteMultiplication.lean#L1174) | No gap found |
| [`Complete.CrystallineSite.SiteMultiplication.chartRealize_resolution`](../../Masullo/PartI/Chapter2/Crystals/SiteMultiplication.lean#L1193) | No gap found |
| [`Complete.CrystallineSite.SiteMultiplication.comparison_bar`](../../Masullo/PartI/Chapter2/Crystals/SiteMultiplication.lean#L1240) | No gap found |
| [`Complete.CrystallineSite.SiteMultiplication.chartRealize_resolution_split`](../../Masullo/PartI/Chapter2/Crystals/SiteMultiplication.lean#L1288) | No gap found |
| [`Complete.CrystallineSite.SiteMultiplication.comparison_cup`](../../Masullo/PartI/Chapter2/Crystals/SiteMultiplication.lean#L1369) | No gap found |
| [`Complete.CrystallineSite.SiteMultiplication.comparison_unit`](../../Masullo/PartI/Chapter2/Crystals/SiteMultiplication.lean#L1375) | No gap found |
| [`Complete.CrystallineSite.SiteMultiplication.comparison_natural`](../../Masullo/PartI/Chapter2/Crystals/SiteMultiplication.lean#L1576) | No gap found |
| [`Complete.CrystallineSite.SiteMultiplication.bar_resolution`](../../Masullo/PartI/Chapter2/Crystals/SiteMultiplication.lean#L1594) | No gap found |
| [`Complete.CrystallineSite.SiteMultiplication.restrictBar_quasiIso`](../../Masullo/PartI/Chapter2/Crystals/SiteMultiplication.lean#L1654) | No gap found |
| [`Complete.CrystallineSite.SiteMultiplication.chartRealize_coherent`](../../Masullo/PartI/Chapter2/Crystals/SiteMultiplication.lean#L1684) | No gap found |
| [`Complete.Globalisation.ThreeValues.site_iso_crystalline`](../../Masullo/PartI/Chapter2/Globalisation/ThreeValues.lean#L905) | Open here |
| [`Complete.Globalisation.site_sections_H`](../../Masullo/PartI/Chapter2/Globalisation/ThreeValues.lean#L1075) | No gap found |
| [`Complete.Globalisation.exists_labelComparison`](../../Masullo/PartI/Chapter2/Globalisation/ThreeValues_LabelComparison.lean#L687) | No gap found |
| [`Complete.Globalisation.chartModel_site_sections`](../../Masullo/PartI/Chapter2/Globalisation/ThreeValues_SiteModels.lean#L366) | No gap found |
| [`ADII.Site.ChartLabels.filtered`](../../Masullo/PartI/Chapter2/LabelledSite/ChartLabels.lean#L78) | No gap found |
| [`ADII.Site.ChartLabels.limit_iff`](../../Masullo/PartI/Chapter2/LabelledSite/ChartLabels.lean#L97) | No gap found |
| [`ADII.Site.ChartLabels.etale_initial`](../../Masullo/PartI/Chapter2/LabelledSite/ChartLabels.lean#L116) | No gap found |
| [`ADII.Site.ChartLabels.etale_limit_iff`](../../Masullo/PartI/Chapter2/LabelledSite/ChartLabels.lean#L124) | No gap found |
| [`Complete.CrystallineSite.PairedSite.HabiroModel.sectionsToLabels_isIso`](../../Masullo/PartI/Chapter3/CompletedCrystals/PairedSiteNaturalityExact_Charts.lean#L1683) | No gap found |
| [`Complete.EInfinity.CAlgEndpoint.siteCup`](../../Masullo/PartI/Chapter3/EtaleFrames/BEAlgebraToDerivedCAlg_Global.lean#L42) | No gap found |
| [`Complete.EInfinity.CAlgEndpoint.chartAffine`](../../Masullo/PartI/Chapter3/EtaleFrames/BEAlgebraToDerivedCAlg_Global.lean#L62) | No gap found |
| [`Complete.EInfinity.Holim.RowLimit.realized_limit`](../../Masullo/PartI/Chapter3/EtaleFrames/CosimplicialNormalizationLimit_RowsLimit.lean#L56) | No gap found |
| [`Complete.EInfinity.DerivedComparison.transformation_equivalence`](../../Masullo/PartI/Chapter3/EtaleFrames/DerivedMonoidalBridge.lean#L321) | No gap found |
| [`Complete.EInfinity.DerivedComparison.realize_pull`](../../Masullo/PartI/Chapter3/EtaleFrames/DerivedMonoidalBridge.lean#L539) | No gap found |
| [`Complete.EInfinity.singleton_alternating_cup`](../../Masullo/PartI/Chapter3/EtaleFrames/GlobalBEComparisonClosure_Cup.lean#L277) | No gap found |
| [`Complete.EInfinity.siteBE_product`](../../Masullo/PartI/Chapter3/EtaleFrames/GlobalBEComparisonClosure_Cup.lean#L318) | No gap found |
| [`Complete.EInfinity.siteProduct_iff`](../../Masullo/PartI/Chapter3/EtaleFrames/GlobalBEComparisonClosure_Products.lean#L115) | No gap found |
| [`Complete.EInfinity.projectResolution`](../../Masullo/PartI/Chapter3/EtaleFrames/GlobalBEComparisonClosure_Projection.lean#L197) | No gap found |
| [`Complete.EInfinity.strict_chart_projection`](../../Masullo/PartI/Chapter3/EtaleFrames/GlobalBEComparisonClosure_Projection.lean#L230) | No gap found |
| [`Complete.EInfinity.chartNerve_projection`](../../Masullo/PartI/Chapter3/EtaleFrames/GlobalBEComparisonClosure_Projection.lean#L245) | No gap found |
| [`Complete.EInfinity.chartRealize_projections`](../../Masullo/PartI/Chapter3/EtaleFrames/GlobalBEComparisonClosure_Projection.lean#L268) | No gap found |
| [`Complete.EInfinity.chartAffineBEIso_raw`](../../Masullo/PartI/Chapter3/EtaleFrames/GlobalBEComparisonClosure_Projection.lean#L368) | No gap found |
| [`Complete.EInfinity.chartAffineBE_cospan`](../../Masullo/PartI/Chapter3/EtaleFrames/GlobalBEComparisonClosure_Projection.lean#L387) | No gap found |
| [`Complete.EInfinity.chartAffineBE_of_split`](../../Masullo/PartI/Chapter3/EtaleFrames/GlobalBEComparisonClosure_Projection.lean#L411) | No gap found |
| [`Complete.EInfinity.HabiroFamily.affine_comparison`](../../Masullo/PartI/Chapter3/EtaleFrames/HabiroDerivedAlgebraSite_Affine.lean#L84) | No gap found |
| [`Complete.EInfinity.HabiroFamily.chart_limit`](../../Masullo/PartI/Chapter3/EtaleFrames/HabiroDerivedAlgebraSite_ChartLimit.lean#L84) | No gap found |
| [`Complete.EInfinity.HabiroFamily.evaluated_chart_cone`](../../Masullo/PartI/Chapter3/EtaleFrames/HabiroDerivedAlgebraSite_EvaluatedCone.lean#L59) | No gap found |
| [`Complete.EInfinity.HabiroFamily.geometric_comparison`](../../Masullo/PartI/Chapter3/EtaleFrames/HabiroDerivedAlgebraSite_Geometric.lean#L88) | No gap found |
| [`Complete.EInfinity.HabiroFamily.specified_chart_limit`](../../Masullo/PartI/Chapter3/EtaleFrames/HabiroDerivedAlgebraSite_Specified.lean#L69) | No gap found |
| [`Complete.EInfinity.HabiroFamily.completed_site_limit`](../../Masullo/PartI/Chapter3/EtaleFrames/HabiroDerivedAlgebraSite_Specified.lean#L88) | No gap found |
| [`Complete.EInfinity.BEPeriods.siteBE_unit`](../../Masullo/PartI/Chapter3/EtaleFrames/MultiplicativeBEDecalagePeriods.lean#L69) | No gap found |
| [`Complete.EInfinity.BEPeriods.chartAffineBE`](../../Masullo/PartI/Chapter3/EtaleFrames/MultiplicativeBEDecalagePeriods.lean#L91) | No gap found |
| [`Complete.EInfinity.BEPeriods.affineClass_product`](../../Masullo/PartI/Chapter3/EtaleFrames/MultiplicativeBEDecalagePeriods.lean#L130) | No gap found |
| [`Complete.EInfinity.globalBE_cohomology`](../../Masullo/PartI/Chapter3/EtaleFrames/RealizationBEAlgebra.lean#L53) | No gap found |
| [`Complete.EInfinity.geometricBE_comparison`](../../Masullo/PartI/Chapter3/EtaleFrames/RealizationBEAlgebra.lean#L62) | No gap found |
| [`Complete.EInfinity.globalBE_site`](../../Masullo/PartI/Chapter3/EtaleFrames/RealizationBEAlgebra_Geometry.lean#L119) | No gap found |
| [`Complete.EInfinity.geometricBEMap_sections`](../../Masullo/PartI/Chapter3/EtaleFrames/RealizationBEAlgebra_Geometry.lean#L178) | No gap found |
| [`ADII.Hab.PrimePower.SiteProduct.evaluate_respects`](../../Masullo/PartI/Chapter3/HodgeTate/PrimePowerRoots/HodgeTateSiteProduct.lean#L453) | No gap found |
| [`ADII.Hab.PrimePower.SiteProduct.affine_respects`](../../Masullo/PartI/Chapter3/HodgeTate/PrimePowerRoots/HodgeTateSiteProduct.lean#L491) | No gap found |
| [`ADII.Hab.PrimePower.SiteProduct.comparison_base`](../../Masullo/PartI/Chapter3/HodgeTate/PrimePowerRoots/HodgeTateSiteProduct.lean#L498) | No gap found |
| [`ADII.Hab.PrimePower.SiteProduct.affine_natural`](../../Masullo/PartI/Chapter3/HodgeTate/PrimePowerRoots/HodgeTateSiteProduct.lean#L649) | No gap found |
| [`Complete.CrystallineSite.CrisPullback.restriction_zero_isIso`](../../Masullo/PartI/Chapter3/QDeRham/CompletedCrisPullback.lean#L911) | No gap found |
| [`Complete.CrystallineSite.exists_crisPullback_comparison`](../../Masullo/PartI/Chapter3/QDeRham/CompletedCrisPullback.lean#L1721) | No gap found |
| [`Complete.CrystallineSite.crisPullbackUncompleted_id`](../../Masullo/PartI/Chapter3/QDeRham/CompletedCrisPullback.lean#L1746) | No gap found |
| [`Complete.CrystallineSite.crisPullbackUncompleted_comp`](../../Masullo/PartI/Chapter3/QDeRham/CompletedCrisPullback.lean#L1756) | No gap found |
| [`Complete.CrystallineSite.crisPullback_chart`](../../Masullo/PartI/Chapter3/QDeRham/CompletedCrisPullback.lean#L1850) | No gap found |
| [`Complete.CrystallineSite.TaylorGlobal.sitePullback_eq_crisPullbackUncompleted`](../../Masullo/PartI/Chapter3/QDeRham/TaylorComparisonGlobal.lean#L328) | No gap found |
| [`Complete.CrystallineSite.TaylorSite.sourceRestriction_isIso`](../../Masullo/PartI/Chapter3/QDeRham/TaylorComparisonSite.lean#L1134) | No gap found |

<a id="lean-r-i-2-2-1-1"></a>
### [I.2.2.1.1](I.2.md#r-i-2-2-1-1)

| Lean declaration | Dependency scan |
|---|---|
| [`Complete.Crystals.crystals_stratifications`](../../Masullo/PartI/Chapter2/Crystals.lean#L111) | No gap found |
| [`Complete.Crystals.crystals_derived_sections`](../../Masullo/PartI/Chapter2/Crystals.lean#L419) | No gap found |
| [`Complete.Crystals.crystals_site_comparison`](../../Masullo/PartI/Chapter2/Crystals.lean#L1165) | No gap found |
| [`Complete.Crystals.site_witness`](../../Masullo/PartI/Chapter2/Crystals.lean#L2643) | No gap found |
| [`Complete.Crystals.stratification_comparison`](../../Masullo/PartI/Chapter2/Crystals/StratificationComparison.lean#L1173) | No gap found |

<a id="lean-r-i-2-2-2-1"></a>
### [I.2.2.2.1](I.2.md#r-i-2-2-2-1)

| Lean declaration | Dependency scan |
|---|---|
| [`ADII.ToricPresentation.localizedNewton_basis`](../../Masullo/PartI/Chapter1/DoubleComplex/LocalizedColumn.lean#L1419) | No gap found |
| [`Complete.Crystals.newton_basis`](../../Masullo/PartI/Chapter2/Crystals/Newton.lean#L1810) | No gap found |
| [`Complete.Crystals.newton_filtration`](../../Masullo/PartI/Chapter2/Crystals/Newton.lean#L1824) | No gap found |
| [`Complete.Crystals.exists_initMap`](../../Masullo/PartI/Chapter2/Crystals/Newton.lean#L1845) | No gap found |
| [`Complete.Crystals.newton_basis_last`](../../Masullo/PartI/Chapter2/Crystals/Newton.lean#L1863) | No gap found |
| [`Complete.Crystals.newton_filtration_last`](../../Masullo/PartI/Chapter2/Crystals/Newton.lean#L1872) | No gap found |

<a id="lean-r-i-2-2-2-2"></a>
### [I.2.2.2.2](I.2.md#r-i-2-2-2-2)

| Lean declaration | Dependency scan |
|---|---|
| [`Complete.Crystals.line_witness`](../../Masullo/PartI/Chapter2/Crystals.lean#L2080) | No gap found |
| [`Complete.Crystals.joint_witness`](../../Masullo/PartI/Chapter2/Crystals.lean#L2585) | No gap found |
| [`Complete.Crystals.seriesAt_term_zero`](../../Masullo/PartI/Chapter2/Crystals/DiagonalEvaluation.lean#L526) | No gap found |
| [`Complete.Crystals.last_diff_compat`](../../Masullo/PartI/Chapter2/Crystals/DiagonalEvaluation.lean#L917) | No gap found |
| [`Complete.Crystals.tm_division_continuous_Mlim`](../../Masullo/PartI/Chapter2/Crystals/Series.lean#L279) | No gap found |
| [`Complete.Crystals.tm_injective_Mlim`](../../Masullo/PartI/Chapter2/Crystals/Series.lean#L300) | No gap found |
| [`Complete.Crystals.tm_division_continuous_pow`](../../Masullo/PartI/Chapter2/Crystals/Series.lean#L339) | No gap found |
| [`Complete.Crystals.tm_injective_pow`](../../Masullo/PartI/Chapter2/Crystals/Series.lean#L359) | No gap found |
| [`Complete.Crystals.seriesCondition_zero`](../../Masullo/PartI/Chapter2/Crystals/Series.lean#L367) | No gap found |
| [`Complete.Crystals.seriesAt_zero`](../../Masullo/PartI/Chapter2/Crystals/Series.lean#L374) | No gap found |
| [`Complete.Crystals.seriesAt_finite`](../../Masullo/PartI/Chapter2/Crystals/Series.lean#L465) | No gap found |
| [`Complete.Crystals.seriesAt_compat`](../../Masullo/PartI/Chapter2/Crystals/Series.lean#L555) | No gap found |
| [`Complete.Crystals.lastOps_exists`](../../Masullo/PartI/Chapter2/Crystals/Series.lean#L1034) | No gap found |
| [`Complete.Crystals.last_sum`](../../Masullo/PartI/Chapter2/Crystals/Series.lean#L1136) | No gap found |
| [`Complete.Crystals.last_series`](../../Masullo/PartI/Chapter2/Crystals/Series.lean#L1472) | No gap found |
| [`Complete.Crystals.last_extract`](../../Masullo/PartI/Chapter2/Crystals/Series.lean#L1804) | No gap found |
| [`Complete.Crystals.last_continuous`](../../Masullo/PartI/Chapter2/Crystals/Series.lean#L1866) | No gap found |
| [`Complete.Crystals.last_ext`](../../Masullo/PartI/Chapter2/Crystals/Series.lean#L1880) | No gap found |
| [`Complete.Crystals.series_coefficient_continuous`](../../Masullo/PartI/Chapter2/Crystals/Series.lean#L1983) | No gap found |
| [`Complete.Crystals.series_unique_expansion`](../../Masullo/PartI/Chapter2/Crystals/Series.lean#L2023) | No gap found |
| [`Complete.Crystals.localSeriesAt_term_zero`](../../Masullo/PartI/Chapter2/Crystals/Systems_TaylorProjection.lean#L246) | No gap found |
| [`Complete.Globalisation.seriesAtF_finite`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerConnectionChange.lean#L472) | No gap found |

<a id="lean-r-i-2-2-3-2"></a>
### [I.2.2.3.2](I.2.md#r-i-2-2-3-2)

| Lean declaration | Dependency scan |
|---|---|
| [`Complete.Crystals.factorialQN_iff`](../../Masullo/PartI/Chapter2/Crystals.lean#L1476) | No gap found |
| [`Complete.Crystals.reducedQN_iff`](../../Masullo/PartI/Chapter2/Crystals.lean#L1603) | No gap found |
| [`Complete.Crystals.factorialQN_special_fibre`](../../Masullo/PartI/Chapter2/Crystals.lean#L1682) | No gap found |
| [`Complete.Globalisation.factorialQN_iffF`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerConnectionChange.lean#L334) | No gap found |

<a id="lean-r-i-2-2-3-3"></a>
### [I.2.2.3.3](I.2.md#r-i-2-2-3-3)

| Lean declaration | Dependency scan |
|---|---|
| [`Complete.Crystals.crystals_connections`](../../Masullo/PartI/Chapter2/Crystals.lean#L1758) | No gap found |
| [`Complete.Crystals.crystals_systems`](../../Masullo/PartI/Chapter2/Crystals.lean#L1803) | No gap found |
| [`Complete.Crystals.taylor_derivatives`](../../Masullo/PartI/Chapter2/Crystals.lean#L2449) | No gap found |
| [`Complete.Crystals.tensor_witness`](../../Masullo/PartI/Chapter2/Crystals.lean#L2670) | No gap found |
| [`Complete.Crystals.stratified_map_commutes`](../../Masullo/PartI/Chapter2/Crystals/ConnectionComparison.lean#L180) | No gap found |
| [`Complete.Crystals.stratification_edge_evaluation`](../../Masullo/PartI/Chapter2/Crystals/ConnectionComparison.lean#L835) | No gap found |
| [`Complete.Crystals.stratification_edge_derivative`](../../Masullo/PartI/Chapter2/Crystals/ConnectionComparison.lean#L842) | No gap found |
| [`Complete.Crystals.stratificationOperator_leibniz`](../../Masullo/PartI/Chapter2/Crystals/ConnectionComparison.lean#L862) | No gap found |
| [`Complete.Crystals.substituted_series_first_jet`](../../Masullo/PartI/Chapter2/Crystals/ConnectionComparison.lean#L1051) | No gap found |
| [`Complete.Crystals.connectionOfStratification_collision`](../../Masullo/PartI/Chapter2/Crystals/ConnectionComparison.lean#L1102) | No gap found |
| [`Complete.Crystals.taylorValue_smul`](../../Masullo/PartI/Chapter2/Crystals/ConnectionComparison.lean#L1303) | No gap found |
| [`Complete.Crystals.taylorValue_descends`](../../Masullo/PartI/Chapter2/Crystals/ConnectionComparison.lean#L1404) | No gap found |
| [`Complete.Crystals.taylor_edge_cocycle_hom`](../../Masullo/PartI/Chapter2/Crystals/ConnectionComparison.lean#L1457) | No gap found |
| [`Complete.Crystals.taylor_edge_cocycle_iso`](../../Masullo/PartI/Chapter2/Crystals/ConnectionComparison.lean#L1476) | No gap found |
| [`Complete.Crystals.taylor_chart_section`](../../Masullo/PartI/Chapter2/Crystals/ConnectionComparison.lean#L1784) | No gap found |
| [`Complete.Crystals.taylor_stratification_natural`](../../Masullo/PartI/Chapter2/Crystals/ConnectionComparison.lean#L1801) | No gap found |
| [`Complete.Crystals.connection_equivalences`](../../Masullo/PartI/Chapter2/Crystals/ConnectionComparison.lean#L1844) | No gap found |
| [`Complete.Crystals.powChartTrans_diff`](../../Masullo/PartI/Chapter2/Crystals/ConnectionComparison_Chart.lean#L624) | No gap found |
| [`Complete.Crystals.edge_family_cocycle`](../../Masullo/PartI/Chapter2/Crystals/ConnectionComparison_Cocycle.lean#L969) | No gap found |
| [`Complete.Crystals.fractional_partial_collision`](../../Masullo/PartI/Chapter2/Crystals/ConnectionComparison_Collisions.lean#L301) | No gap found |
| [`Complete.Crystals.normalized_edge_eval`](../../Masullo/PartI/Chapter2/Crystals/DiagonalEvaluation.lean#L324) | No gap found |
| [`Complete.Crystals.normalized_of_edge_eval`](../../Masullo/PartI/Chapter2/Crystals/DiagonalEvaluation.lean#L331) | No gap found |
| [`Complete.Crystals.normalized_edgeHom_of_eval`](../../Masullo/PartI/Chapter2/Crystals/DiagonalEvaluation.lean#L340) | No gap found |
| [`Complete.Crystals.last_diff_position_smul`](../../Masullo/PartI/Chapter2/Crystals/DiagonalEvaluation.lean#L848) | No gap found |
| [`Complete.Crystals.last_eval_position_smul`](../../Masullo/PartI/Chapter2/Crystals/DiagonalEvaluation.lean#L885) | No gap found |
| [`Complete.Crystals.last_diff_commute`](../../Masullo/PartI/Chapter2/Crystals/DiagonalEvaluation.lean#L977) | No gap found |
| [`Complete.Crystals.differentiated_edge_cocycle`](../../Masullo/PartI/Chapter2/Crystals/DiagonalEvaluation.lean#L1437) | No gap found |
| [`Complete.Crystals.edge_iso_of_cocycle`](../../Masullo/PartI/Chapter2/Crystals/EdgeCoherence.lean#L495) | No gap found |
| [`Complete.Crystals.exists_tensorConnection`](../../Masullo/PartI/Chapter2/Crystals/Systems.lean#L818) | No gap found |
| [`Complete.Crystals.exists_unitConnection`](../../Masullo/PartI/Chapter2/Crystals/Systems.lean#L893) | No gap found |
| [`Complete.Crystals.unitScalar_eval`](../../Masullo/PartI/Chapter2/Crystals/Systems.lean#L1045) | No gap found |
| [`Complete.Crystals.unitScalar_diff`](../../Masullo/PartI/Chapter2/Crystals/Systems.lean#L1057) | No gap found |
| [`Complete.Crystals.tensorConn_quasiNilpotent`](../../Masullo/PartI/Chapter2/Crystals/Systems.lean#L1087) | No gap found |
| [`Complete.Crystals.unitConn_quasiNilpotent`](../../Masullo/PartI/Chapter2/Crystals/Systems.lean#L1096) | No gap found |
| [`Complete.Crystals.tensorConn_collision`](../../Masullo/PartI/Chapter2/Crystals/Systems.lean#L1426) | No gap found |
| [`Complete.Crystals.unitConn_collision`](../../Masullo/PartI/Chapter2/Crystals/Systems.lean#L1492) | No gap found |
| [`Complete.Crystals.ConnPair.tensor_taylor`](../../Masullo/PartI/Chapter2/Crystals/Systems.lean#L1749) | No gap found |
| [`Complete.Crystals.ConnPair.unit_taylor`](../../Masullo/PartI/Chapter2/Crystals/Systems.lean#L1781) | No gap found |
| [`Complete.Crystals.LocalEdge.coefficients`](../../Masullo/PartI/Chapter2/Crystals/Systems_Taylor.lean#L299) | No gap found |
| [`Complete.Crystals.LocalEdge.quasiNilpotent`](../../Masullo/PartI/Chapter2/Crystals/Systems_Taylor.lean#L317) | No gap found |
| [`Complete.Crystals.series_eval_divided`](../../Masullo/PartI/Chapter2/Crystals/Systems_Taylor.lean#L519) | No gap found |
| [`Complete.Crystals.last_eval_edgeProduct`](../../Masullo/PartI/Chapter2/Crystals/Systems_Taylor.lean#L1022) | No gap found |
| [`Complete.Crystals.localLast_diff_position_smul`](../../Masullo/PartI/Chapter2/Crystals/Systems_Taylor.lean#L1458) | No gap found |
| [`Complete.Crystals.taylorValue_smul`](../../Masullo/PartI/Chapter2/Crystals/Systems_TaylorFinite.lean#L136) | No gap found |
| [`Complete.Crystals.taylorValue_descends`](../../Masullo/PartI/Chapter2/Crystals/Systems_TaylorFinite.lean#L237) | No gap found |
| [`Complete.Crystals.localTaylor_finiteMap`](../../Masullo/PartI/Chapter2/Crystals/Systems_TaylorFinite.lean#L276) | No gap found |
| [`Complete.Crystals.LocalEdge.exists_of_connection`](../../Masullo/PartI/Chapter2/Crystals/Systems_TaylorFinite.lean#L298) | No gap found |
| [`Complete.Crystals.TowerAt.scalarKernel_dense`](../../Masullo/PartI/Chapter2/Crystals/Systems_Towers.lean#L161) | No gap found |
| [`Complete.Globalisation.taylor_derivativesF`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerConnectionChange.lean#L655) | No gap found |

<a id="lean-r-i-2-3-2-1"></a>
### [I.2.3.2.1](I.2.md#r-i-2-3-2-1)

| Lean declaration | Dependency scan |
|---|---|
| [`Complete.CrystallineSite.Comparison.affine_rule_nonemptyZariski`](../../Masullo/PartI/Chapter2/CrystallineSite/Comparison_Models.lean#L944) | No gap found |
| [`Complete.CrystallineSite.Comparison.OpenDescent.of_local`](../../Masullo/PartI/Chapter2/CrystallineSite/Comparison_Models_Affine.lean#L984) | No gap found |
| [`Complete.Globalisation.connected_witness`](../../Masullo/PartI/Chapter2/Globalisation/Failure.lean#L584) | No gap found |
| [`Complete.Globalisation.connected_isOpenBasis`](../../Masullo/PartI/Chapter2/Globalisation/Hypersheaves.lean#L330) | No gap found |
| [`Complete.Globalisation.exists_connected_comparison`](../../Masullo/PartI/Chapter2/Globalisation/Topologies.lean#L1033) | No gap found |
| [`Complete.Globalisation.connected_affine_descent`](../../Masullo/PartI/Chapter2/Globalisation/Topologies.lean#L1047) | No gap found |
| [`Complete.Globalisation.zariski_sections_connected`](../../Masullo/PartI/Chapter2/Globalisation/Topologies.lean#L1063) | No gap found |
| [`Complete.Globalisation.zariski_sections_iso`](../../Masullo/PartI/Chapter2/Globalisation/Topologies.lean#L1089) | No gap found |
| [`Complete.Globalisation.ConnectedDescent.of_reductions`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Connected.lean#L627) | No gap found |
| [`Complete.Globalisation.Mixed.restriction`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Mixed.lean#L746) | No gap found |

<a id="lean-r-i-2-3-3-1"></a>
### [I.2.3.3.1](I.2.md#r-i-2-3-3-1)

| Lean declaration | Dependency scan |
|---|---|
| [`Complete.Globalisation.affine_unit_reduction_h`](../../Masullo/PartI/Chapter2/Globalisation/Topologies.lean#L621) | No gap found |
| [`Complete.Globalisation.affine_reduction_descent`](../../Masullo/PartI/Chapter2/Globalisation/Topologies.lean#L629) | No gap found |
| [`Complete.Globalisation.affine_unit_reduction`](../../Masullo/PartI/Chapter2/Globalisation/Topologies.lean#L662) | No gap found |
| [`Complete.Globalisation.zariskiToEtale_reduction`](../../Masullo/PartI/Chapter2/Globalisation/Topologies.lean#L939) | No gap found |
| [`Complete.Globalisation.zariskiToEtale_reduction_h`](../../Masullo/PartI/Chapter2/Globalisation/Topologies.lean#L946) | No gap found |
| [`Complete.Globalisation.siteToZariski_reduction`](../../Masullo/PartI/Chapter2/Globalisation/Topologies.lean#L1191) | No gap found |
| [`Complete.Globalisation.siteToZariski_reduction_h`](../../Masullo/PartI/Chapter2/Globalisation/Topologies.lean#L1198) | No gap found |
| [`Complete.Globalisation.AffineDescent.atOne`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Affine.lean#L567) | No gap found |
| [`Complete.Globalisation.AffineDescent.atRoot`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Affine.lean#L1102) | No gap found |
| [`Complete.Globalisation.Fractions.normal_diagram`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Fractions.lean#L352) | No gap found |
| [`Complete.Globalisation.Power.power_equiv`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Power.lean#L444) | No gap found |
| [`Complete.Globalisation.normalDenominators`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Roots.lean#L56) | No gap found |
| [`Complete.Globalisation.normalLocalization`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Roots.lean#L180) | No gap found |
| [`Complete.Globalisation.normalCoefficientIso`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Roots.lean#L379) | No gap found |
| [`Complete.Globalisation.AffineDescent.normal_etale_base_change`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Stages.lean#L354) | No gap found |
| [`Complete.Globalisation.AffineDescent.stageMap_quasiIso`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Stages.lean#L418) | No gap found |
| [`Complete.Globalisation.AffineDescent.primePower_tensor_away`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Stages.lean#L484) | No gap found |
| [`ADII.Hab.PowerDescent.NormalCone.IntegralNerve.barChartMap_quasiIso`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Stages_Comparison.lean#L177) | No gap found |
| [`ADII.Hab.PowerDescent.NormalCone.IntegralNerve.barChartMap_natural`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Stages_Comparison.lean#L408) | No gap found |
| [`ADII.Hab.IntrinsicBar.relative_baseChange`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Stages_Scalars.lean#L124) | No gap found |
| [`ADII.Hab.TangentNerve.integral_restriction_quasiIso`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Stages_Tangent.lean#L176) | No gap found |
| [`Complete.Globalisation.Normal.normal_charts`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Transfer.lean#L224) | No gap found |
| [`Complete.CrystallineSite.PairedSite.siteToEtale_reduction_at`](../../Masullo/PartI/Chapter3/CompletedCrystals/PairedSiteNaturalityExact_Comparison.lean#L550) | No gap found |
| [`Complete.CrystallineSite.PairedSite.JointDescent.modelData_reduction`](../../Masullo/PartI/Chapter3/CompletedCrystals/PairedSiteNaturalityExact_Joint.lean#L438) | No gap found |

<a id="lean-r-i-2-3-3-2"></a>
### [I.2.3.3.2](I.2.md#r-i-2-3-3-2)

| Lean declaration | Dependency scan |
|---|---|
| [`Complete.Globalisation.line_cohomology_injection`](../../Masullo/PartI/Chapter2/Globalisation/Topologies.lean#L1424) | No gap found |
| [`Complete.Globalisation.line_cohomology_rank`](../../Masullo/PartI/Chapter2/Globalisation/Topologies.lean#L1448) | No gap found |
| [`Complete.Globalisation.bounded_witness`](../../Masullo/PartI/Chapter2/Globalisation/Topologies.lean#L1483) | No gap found |
| [`Complete.Globalisation.line_site_unbounded`](../../Masullo/PartI/Chapter2/Globalisation/Topologies.lean#L1522) | No gap found |
| [`Complete.Globalisation.line_etale_unbounded`](../../Masullo/PartI/Chapter2/Globalisation/Topologies.lean#L1542) | No gap found |
| [`Complete.Globalisation.LineDescent.coordinates`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Charts.lean#L98) | No gap found |
| [`Complete.Globalisation.LineDescent.finite_comparison`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Fibre.lean#L126) | No gap found |
| [`Complete.Globalisation.LineDescent.finite_line_coordinates`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Line.lean#L958) | No gap found |
| [`Complete.Globalisation.LineDescent.polynomial_tangent_charts`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Line.lean#L1044) | No gap found |
| [`Complete.Globalisation.LineDescent.injection`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Line.lean#L1159) | No gap found |
| [`Complete.Globalisation.point_of_three`](../../Masullo/PartI/Chapter2/Globalisation/Topologies_Roots.lean#L391) | No gap found |

<a id="lean-r-i-2-3-4-1"></a>
### [I.2.3.4.1](I.2.md#r-i-2-3-4-1)

| Lean declaration | Dependency scan |
|---|---|
| [`Complete.Globalisation.fibre_unit`](../../Masullo/PartI/Chapter2/Globalisation/Failure.lean#L53) | No gap found |
| [`Complete.Globalisation.fibreRule_constant`](../../Masullo/PartI/Chapter2/Globalisation/Failure.lean#L74) | No gap found |
| [`Complete.Globalisation.perfect_fibre_sections`](../../Masullo/PartI/Chapter2/Globalisation/Failure.lean#L269) | No gap found |
| [`Complete.Globalisation.exists_point_sixteen`](../../Masullo/PartI/Chapter2/Globalisation/Failure.lean#L298) | No gap found |
| [`Complete.Globalisation.halfLine_zariski_first`](../../Masullo/PartI/Chapter2/Globalisation/Failure.lean#L322) | No gap found |
| [`Complete.Globalisation.halfLine_etale_first`](../../Masullo/PartI/Chapter2/Globalisation/Failure.lean#L371) | No gap found |
| [`Complete.Globalisation.halfLine_not_isIso`](../../Masullo/PartI/Chapter2/Globalisation/Failure.lean#L447) | No gap found |
| [`Complete.Globalisation.connected_witness`](../../Masullo/PartI/Chapter2/Globalisation/Failure.lean#L584) | No gap found |
| [`Complete.Globalisation.ConstantModel.constant_model_homology`](../../Masullo/PartI/Chapter2/Globalisation/Failure_ConstantModel.lean#L246) | No gap found |
| [`Complete.Globalisation.KummerTwo.constant_first_nonzero`](../../Masullo/PartI/Chapter2/Globalisation/Failure_KummerTwo.lean#L461) | No gap found |
| [`ADII.Hab.MixedFibre.augmentation_fibre`](../../Masullo/PartI/Chapter2/Globalisation/Failure_MixedFibre.lean#L1059) | No gap found |
| [`Complete.Globalisation.PerfectPoint.point_perfect`](../../Masullo/PartI/Chapter2/Globalisation/Failure_PerfectPoint.lean#L232) | No gap found |
| [`Complete.Globalisation.PerfectTensor.tensor_model`](../../Masullo/PartI/Chapter2/Globalisation/Failure_PerfectTensor.lean#L510) | No gap found |
| [`Complete.Globalisation.PerfectTensor.perfect_sections`](../../Masullo/PartI/Chapter2/Globalisation/Failure_PerfectTensor.lean#L733) | No gap found |

<a id="lean-r-i-2-3-4-2"></a>
### [I.2.3.4.2](I.2.md#r-i-2-3-4-2)

| Lean declaration | Dependency scan |
|---|---|
| [`Complete.Globalisation.module_witness`](../../Masullo/PartI/Chapter2/Globalisation/Failure.lean#L539) | No gap found |
| [`Complete.Globalisation.halfLine_not_modules`](../../Masullo/PartI/Chapter2/Globalisation/Failure.lean#L748) | No gap found |
| [`Complete.Globalisation.halfLine_reduction_not_modules`](../../Masullo/PartI/Chapter2/Globalisation/Failure.lean#L845) | No gap found |
| [`Complete.Globalisation.halfLine_not_quasicoherent`](../../Masullo/PartI/Chapter2/Globalisation/Failure.lean#L864) | No gap found |
| [`Complete.Globalisation.halfLine_reduction_not_quasicoherent`](../../Masullo/PartI/Chapter2/Globalisation/Failure.lean#L870) | No gap found |

<a id="lean-r-i-2-3-5-1"></a>
### [I.2.3.5.1](I.2.md#r-i-2-3-5-1)

| Lean declaration | Dependency scan |
|---|---|
| [`Complete.Globalisation.existsUnique_partialF`](../../Masullo/PartI/Chapter1/Jackson/AllOrdersDerivative.lean#L89) | No gap found |
| [`Complete.Globalisation.toF_fractionPartial`](../../Masullo/PartI/Chapter1/Jackson/AllOrdersDerivative.lean#L107) | No gap found |
| [`Complete.Globalisation.newton_fraction`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeCompletions.lean#L71) | No gap found |
| [`Complete.Globalisation.exists_root_fraction`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeCompletions.lean#L113) | No gap found |
| [`Complete.Globalisation.isIso_envelopeComparison`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeCompletions.lean#L234) | No gap found |
| [`Complete.Globalisation.envelope_witness`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeCompletions.lean#L244) | Open here |
| [`Complete.Globalisation.envelopeComparison_natural`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeCompletions.lean#L287) | No gap found |
| [`Complete.Globalisation.change_common`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeCompletions.lean#L314) | Open here |
| [`Complete.Globalisation.change_complex`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeCompletions.lean#L326) | Open here |
| [`Complete.Globalisation.ringChange_bijective`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeCompletionsExact.lean#L338) | No gap found |
| [`Complete.Globalisation.ringChange_ringMap`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeCompletionsExact.lean#L379) | No gap found |
| [`Complete.Globalisation.change_ringed_site`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeCompletionsExact.lean#L628) | No gap found |
| [`Complete.Globalisation.cechChange_stageMap`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeCompletionsExact.lean#L696) | No gap found |
| [`Complete.Globalisation.isIso_commonChange`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeCompletionsExact.lean#L753) | No gap found |
| [`Complete.Globalisation.change_cohomology`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeCompletionsExact.lean#L832) | No gap found |
| [`Complete.Globalisation.change_cohomology_natural`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeCompletionsExact.lean#L854) | No gap found |
| [`Complete.Globalisation.change_hypersheaf`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeCompletionsExact.lean#L982) | No gap found |
| [`Complete.Globalisation.change_models`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeCompletionsExact.lean#L990) | No gap found |
| [`Complete.Globalisation.crisQF_specZ_object`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeCompletionsExact.lean#L1038) | No gap found |
| [`Complete.Globalisation.envelopeCohomology_nonzero`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeCompletionsExact.lean#L1088) | No gap found |
| [`Complete.Globalisation.change_finite_locally_free_crystals`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeCompletionsWaveExact.lean#L113) | No gap found |
| [`Complete.Globalisation.toF_bijective`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeFiltrations.lean#L67) | No gap found |
| [`Complete.Globalisation.rhoF_toF`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeFiltrations.lean#L247) | No gap found |
| [`Complete.Globalisation.adamsTaylor_toF`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeFiltrations.lean#L260) | No gap found |
| [`Complete.Globalisation.mem_orderF_toF`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeFiltrations.lean#L273) | No gap found |
| [`Complete.Globalisation.GF_comap`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeFiltrations.lean#L280) | No gap found |
| [`Complete.Globalisation.HF_comap`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeFiltrations.lean#L299) | No gap found |
| [`Complete.Globalisation.quotG_bijective`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeFiltrations.lean#L330) | No gap found |
| [`Complete.Globalisation.quotH_bijective`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeFiltrations.lean#L336) | No gap found |
| [`Complete.Globalisation.quotG_factor`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeFiltrations.lean#L356) | No gap found |
| [`Complete.Globalisation.quotH_factor`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeFiltrations.lean#L364) | No gap found |
| [`Complete.Globalisation.toF_natural`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeMaps.lean#L50) | No gap found |
| [`Complete.Globalisation.change_quotients`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeMaps.lean#L156) | No gap found |
| [`Complete.Globalisation.change_H`](../../Masullo/PartI/Chapter2/Globalisation/EnvelopeMaps.lean#L185) | No gap found |
| [`Complete.Globalisation.Native.changeSystem_equivalence`](../../Masullo/PartI/Chapter2/Globalisation/NativeFConnections.lean#L793) | No gap found |
| [`Complete.Globalisation.nativeChangeSquare_monoidal`](../../Masullo/PartI/Chapter2/Globalisation/NativeFConnections.lean#L1510) | No gap found |
| [`Complete.Globalisation.PrimePower.algebraChange_realizes`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerAlgebraChange.lean#L91) | No gap found |
| [`Complete.Globalisation.PrimePower.exists_root_fraction`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerComparisons.lean#L47) | No gap found |
| [`Complete.Globalisation.PrimePower.change_pd`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerComparisons.lean#L168) | No gap found |
| [`Complete.Globalisation.PrimePower.change_completion`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerComparisons.lean#L219) | No gap found |
| [`Complete.Globalisation.PrimePower.change_scalar`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerComparisons.lean#L233) | No gap found |
| [`Complete.Globalisation.PrimePower.change_hyper`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerComparisons.lean#L245) | No gap found |
| [`Complete.Globalisation.PrimePower.change_connecting`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerComparisons.lean#L299) | No gap found |
| [`Complete.Globalisation.PrimePower.change_bockstein`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerComparisons.lean#L309) | No gap found |
| [`Complete.Globalisation.PrimePower.change_decalage`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerComparisons.lean#L476) | No gap found |
| [`Complete.Globalisation.PrimePower.change_ht`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerComparisons.lean#L619) | No gap found |
| [`Complete.Globalisation.coeffPartialF_of`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerConnectionChange.lean#L112) | No gap found |
| [`Complete.Globalisation.coeffPartialF_residue`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerConnectionChange.lean#L130) | No gap found |
| [`Complete.Globalisation.factorialQN_change`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerConnectionChange.lean#L309) | No gap found |
| [`Complete.Globalisation.divided_change`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerConnectionChange.lean#L355) | No gap found |
| [`Complete.Globalisation.seriesAtF_change`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerConnectionChange.lean#L465) | No gap found |
| [`Complete.Globalisation.derivedTotalChange_respects`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerNamedComparisons.lean#L66) | No gap found |
| [`Complete.Globalisation.cohomologyChange_respects`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerNamedComparisons.lean#L93) | No gap found |
| [`Complete.Globalisation.site_change_respects`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerNamedComparisons.lean#L101) | No gap found |
| [`Complete.Globalisation.stage_change_respects`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerNamedComparisons.lean#L161) | No gap found |
| [`Complete.Globalisation.enlargedF_eq`](../../Masullo/PartI/Chapter2/Globalisation/PrimePowerNamedComparisons_Precision.lean#L78) | No gap found |
