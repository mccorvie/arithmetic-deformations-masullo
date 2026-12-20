module

public import Masullo.PartI.Chapter2.CrystallineSite.Squares
public import Masullo.PartI.Chapter2.CrystallineSite.QuasiCoherent

/-!
# The Zariski topology on the charts of the `q`-crystalline site

Complete Theorem I.2.1.2.1, p. 55, last assertion: "For any module quasi-coherent on each `T_i`, its
cohomology is unchanged if we use the Zariski topology on the `T_i`, keeping the same index category."
Instances of `Masullo.Foundations.ChartSite.Comparison` at the diagram `B^a_{U,V,r}`.
-/

public section
noncomputable section
namespace Masullo.Complete.CrystallineSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Hab Masullo.Foundations Masullo.Complete.Crystals

attribute [local instance] HasDerivedCategory.standard

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

variable (X : SmSch)

/-- Paper: Complete Theorem I.2.1.2.1, p. 55. The site obtained from `Cris_q(X)` by "the Zariski
topology on the `T_i`, keeping the same index category": the objects `(i, W)` with `W` an affine open
of `T_i`. -/
@[expose] def ZariskiCrisQ : Type 1 := ChartSite.ZariskiChart (diagram X)

instance instCategoryZariskiCrisQ : Category.{0} (ZariskiCrisQ X) :=
  inferInstanceAs (Category (ChartSite.ZariskiChart (diagram X)))

instance instEssentiallySmallZariskiCrisQ : EssentiallySmall.{0} (ZariskiCrisQ X) :=
  inferInstanceAs (EssentiallySmall.{0} (ChartSite.ZariskiChart (diagram X)))

/-- `ZariskiCrisQ X` is the Zariski version of the site of charts over `diagram X`. -/
theorem ZariskiCrisQ_def : ZariskiCrisQ X = ChartSite.ZariskiChart (diagram X) := by rfl

/-- Paper: Complete Theorem I.2.1.2.1, p. 55. The Zariski topology on the `T_i`: the coverings of
`(i, W)` are the families of affine opens of `W` with index map the identity of `i` which cover `W`. -/
@[expose] def zariskiTopology : GrothendieckTopology (ZariskiCrisQ X) :=
  ChartSite.ZariskiChart.topology (diagram X)

/-- The inclusion of the Zariski version in `Cris_q(X)`. It is bijective on indices. -/
@[expose] def zariskiInclusion : ZariskiCrisQ X ⥤ CrisQ X :=
  ChartSite.ZariskiChart.toEtale (diagram X)

variable {X}

/-- The objects of the Zariski version are those with `W → T_i` an open immersion. -/
theorem zariskiInclusion_open (W : ZariskiCrisQ X) :
    IsOpenImmersion ((zariskiInclusion X).obj W).toT := W.property

/-- Paper: Complete Theorem I.2.1.2.1, p. 55. A module over `O_{q,X}` is "quasi-coherent on each `T_i`" if
for every étale `W' → W` over a fixed `T_i` the map `Γ(W', O) ⊗_{Γ(W, O)} M(W) → M(W')` is an
isomorphism. -/
@[expose] def IsQuasiCoherent (M : SheafOfModules.{0} (ringSheaf X)) : Prop :=
  ChartSite.QuasiCoherentOnCharts (D := diagram X) M

/-- Characterizing lemma for `IsQuasiCoherent`. -/
theorem isQuasiCoherent_iff (M : SheafOfModules.{0} (ringSheaf X)) :
    IsQuasiCoherent M ↔ ∀ (W : CrisQ X)
      (W' : (ChartSite.chartScheme (diagram X) W.index).AffineEtale) (v : W' ⟶ W.W),
      IsIso (ChartSite.chartPullback (ChartSite.EtaleChart.sections (diagram X)) M.val
        (ChartSite.EtaleChart.vertical W v).op) := by rfl

/-- Non-vacuity: the structure sheaf `O_{q,X}` is quasi-coherent on each `T_i`. -/
theorem isQuasiCoherent_unit : IsQuasiCoherent (SheafOfModules.unit (ringSheaf X)) :=
  ChartSite.unit_quasiCoherent

/-- Paper: Complete Theorem I.2.1.2.1, p. 55. The sheaf of `ℋ`-modules underlying a module over
`O_{q,X}`, as a complex in degree zero. -/
@[expose] def moduleComplex (M : SheafOfModules.{0} (ringSheaf X)) :
    CochainComplex.Plus (Sheaf (topology X) (ModuleCat.{0} Habiro)) :=
  ChartSite.underlyingComplex (D := diagram X) (ChartSite.inDegreeZero M)

/-- Paper: Complete Theorem I.2.1.2.1, p. 55. Restriction of a complex of sheaves on `Cris_q(X)` to the
Zariski version of the site. -/
@[expose] def zariskiRestriction :
    CochainComplex.Plus (Sheaf (topology X) (ModuleCat.{0} Habiro)) ⥤
      CochainComplex.Plus (Sheaf (zariskiTopology X) (ModuleCat.{0} Habiro)) :=
  (ChartSite.toZariski (diagram X)).mapCochainComplexPlus

/-- Paper: Complete Theorem I.2.1.2.1, p. 55, last assertion. "For any module quasi-coherent on each
`T_i`, its cohomology is unchanged if we use the Zariski topology on the `T_i`, keeping the same index
category." For `M` a module over `O_{q,X}` quasi-coherent on each `T_i` there is an isomorphism `e`
between the derived global sections of the restriction of `M` to the Zariski version of the site and
those of `M` on `Cris_q(X)`, in the derived category of `ℋ`-modules. It is compatible with the
identification `t` of ordinary global sections whose inverse is restriction. -/
theorem cohomology_iso_zariski (M : SheafOfModules.{0} (ringSheaf X)) (hM : IsQuasiCoherent M) :
    ∃ (t : (ChartSite.globalSections Habiro (zariskiTopology X)).mapCochainComplexPlus.obj
          (zariskiRestriction.obj (moduleComplex M)) ⟶
        (ChartSite.globalSections Habiro (topology X)).mapCochainComplexPlus.obj (moduleComplex M))
      (e : (ChartSite.derivedGlobalSections Habiro (zariskiTopology X)).obj
            (DerivedCategory.Plus.Q.obj (zariskiRestriction.obj (moduleComplex M))) ≅
          (ChartSite.derivedGlobalSections Habiro (topology X)).obj
            (DerivedCategory.Plus.Q.obj (moduleComplex M))),
      (∀ n : ℤ, t.hom.f n ≫ ChartSite.restrictSections (D := diagram X) ((moduleComplex M).obj.X n) =
        𝟙 _) ∧
      (ChartSite.globalSections Habiro (zariskiTopology X)).rightDerivedFunctorPlusUnit.app _ ≫
          e.hom =
        DerivedCategory.Plus.Q.map t ≫
          (ChartSite.globalSections Habiro (topology X)).rightDerivedFunctorPlusUnit.app _ := by
  have h := ChartSite.module_isZariskiModel (D := diagram X) M hM
  obtain ⟨t, e, h1, h2⟩ := ChartSite.zariski_hypercohomology_iso (D := diagram X)
    (ChartSite.inDegreeZero M) h.1 (𝟙 _) h.2
  exact ⟨t, e, fun n => (h1 n).trans (CategoryTheory.Functor.map_id _ _), h2⟩

end Masullo.Complete.CrystallineSite
