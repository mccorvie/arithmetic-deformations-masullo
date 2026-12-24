module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Graded
public import Masullo.PartI.Chapter1.TaylorModel.Presentations.HabiroListAlgebra
import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Geometry_Imports

/-! # Strict algebra comparisons on the finite lists, the site and its charts -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Opposite AlgebraicGeometry HomologicalComplex MonoidalCategory
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Higher Masullo.ADII.Scholze
open Masullo.ADII.Site.ChartLabels Masullo.Foundations
open Masullo.Complete.CrystallineSite CrystallineSite.Comparison
open Masullo.Complete.Globalisation Masullo.Complete.Crystals PairedSite RawSitePullback
open PrimePower PrimePower.SiteProduct PrimePower.CosimplicialCup TaylorNatural
open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "RH" => CommRingCat.of Habiro
local notation "CA" => ChainAlgebra RH
local notation "Wq" => RelativeAlgebra.weakEquivalences Habiro
local notation "Ev" => ChainAlgebra.evaluation RH
local notation "RA" => RelativeAlgebra.functor Habiro
local notation "BEF" => realizationBEFunctor RH
local notation "ιD" => DerivedCategory.Plus.ι
local notation "Nerve" => SimplexCategory ⥤ (CommAlgCat Habiro : Type 1)

/-- Paper: Complete I.1.6.4.3, p. 46. The affine functor including all substitutions. -/
@[expose] def affineBEFunctor : SmoothZ ⥤ BEAlgebra RH :=
  habiroAlgebraFunctor ⋙ BEF

/-- The comparison with the global algebra at a smooth affine. -/
@[expose] def affineBEMap : affineBEFunctor ⟶ smoothSpec.rightOp ⋙ globalBEFunctor :=
  Functor.whiskerRight affineMap BEF

theorem affineBEMap_weak (B : SmoothZ) : BEQuasiIso RH (affineBEMap.app B) :=
  (realizationBEFunctor_weak_iff (affineMap.app B)).mpr (affineMap_weak B)

theorem globalBE_affine (B : SmoothZ) :
    BEZigzag (globalBEFunctor.obj (op (smoothSpec.obj (op B)))) (affineBEFunctor.obj B) :=
  .symm _ _ (.rel _ _ ⟨affineBEMap.app B, affineBEMap_weak B⟩)

section Lists
variable (B : SmoothZ) {n : ℕ} (V : Fin n → B.obj)

/-- Paper: Complete I.1.6.3.1, p. 43. Realize the map from a generating list
to the common affine nerve by sending the positions to their values. -/
@[expose] def listBEMap (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    realizationBEAlgebra ((RA).obj (cech habiroData (listPresentation B V hV))) ⟶
      affineBEFunctor.obj B :=
  (BEF).map (listAlgMap B V hV)

theorem listBEMap_weak (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    BEQuasiIso RH (listBEMap B V hV) :=
  (realizationBEFunctor_weak_iff (listAlgMap B V hV)).mpr (listAlg_weak B V hV)

/-- The two strict algebra comparisons on an affine chart with a chosen presentation. -/
theorem globalBE_list (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    BEZigzag (globalBEFunctor.obj (op (smoothSpec.obj (op B))))
      (realizationBEAlgebra ((RA).obj (cech habiroData (listPresentation B V hV)))) :=
  .trans _ _ _ (globalBE_affine B) (.symm _ _ (.rel _ _ ⟨listBEMap B V hV, listBEMap_weak B V hV⟩))

end Lists

section Limits
open IAlgebra QOmegaAlgebra

private theorem same_limit {C J : Type*} [Category* C] [Category* J]
    {W : MorphismProperty C} {F : J ⥤ C} {B D : C}
    (hB : IsHomotopyLimit W F B) (hD : IsHomotopyLimit W F D) :
    Nonempty (W.Q.obj B ≅ W.Q.obj D) := by
  obtain ⟨b,hb⟩ := hB
  obtain ⟨d,hd⟩ := hD
  obtain ⟨u,hu⟩ := (hd B).2 b
  obtain ⟨v,hv⟩ := (hb D).2 d
  dsimp only at hu hv
  refine ⟨⟨u,v,(hb B).1 ?_,(hd D).1 ?_⟩⟩
  · dsimp only
    rw [Functor.map_comp, Category.assoc, hv, hu, (derivedConst W J).map_id, Category.id_comp]
  · dsimp only
    rw [Functor.map_comp, Category.assoc, hu, hv, (derivedConst W J).map_id, Category.id_comp]

private theorem strict_span {B D : CA} (e : (Wq).Q.obj B ≅ (Wq).Q.obj D) :
    ∃ (T : CA) (u : T ⟶ B) (v : T ⟶ D), (Wq) u ∧ (Wq) v := by
  let J := Descent.smoothSchemes.FullSubcategory
  let j : J := specZ
  let i := eqToIso (Localization.Construction.fac _ (const_inverts Wq J))
  let a := (i.app B).symm ≪≫ (derivedConst Wq J).mapIso e ≪≫ i.app D
  obtain ⟨T,u,v,hu,hv⟩ := Spans.of_iso (J := J) (A := (Functor.const J).obj B)
    (B := (Functor.const J).obj D) Spans.squares a
  exact ⟨T.obj j,u.app j,v.app j,hu j,hv j⟩

/-- Rectification for two Habiro algebras computing the same homotopy limit.
The path-object construction supplies strict maps before applying realization. -/
theorem realizationBE_same_limit {J : Type*} [Category* J] {F : J ⥤ CA} {B D : CA}
    (hB : IsHomotopyLimit Wq F B) (hD : IsHomotopyLimit Wq F D) :
    BEZigzag (realizationBEAlgebra B) (realizationBEAlgebra D) := by
  obtain ⟨e⟩ := same_limit hB hD
  obtain ⟨T,u,v,hu,hv⟩ := strict_span e
  exact .trans _ _ _ (.symm _ _ (realizationBEZigzag u hu)) (realizationBEZigzag v hv)

end Limits

open SiteMultiplication
variable (Y : SmSch)

/-- The site model before passing from a presentation to the common nerve. -/
@[expose] def siteBEAlgebra := realizationBEAlgebra (siteAlg Y)

/-- The bar of the common affine nerves, indexed by labelled étale charts. -/
@[expose] def chartBEAlgebra := realizationBEAlgebra ((RA).obj (chartNerve Y))

/-- Paper: Complete I.2.1.2.1, pp. 55–56. The two models represent the
same limit over charts, presentations, simplex degrees and precision.
This gives a strict zigzag without prescribing its underlying derived arrow. -/
theorem globalBE_site : BEZigzag (globalBEFunctor.obj (op Y)) (siteBEAlgebra Y) := by
  have ha : IAlgebra.diagramEquivalences Wq Y.obj.AffineEtaleᵒᵖ
      (Functor.whiskerLeft (Descent.chartRings Y) affineMap) := fun _ ↦ affineMap_weak _
  have h := (transportCone Wq (Comparison.restrict globalAlgebra Y) (chart_limit Y) _ ha).1
  exact realizationBE_same_limit (finite_limit Y _ h) (site_limit Y)

/-- Residue and substitution on the actual diagonal bar. -/
@[expose] def geometricBar : siteNerve Y ⟶ chartNerve Y :=
  SiteMultiplication.barMap (substitutionMap (etaleRings Y))

/-- The resulting strict map intertwines operations of arbitrary arity and degree. -/
@[expose] def geometricBEMap : siteBEAlgebra Y ⟶ chartBEAlgebra Y :=
  (BEF).map ((RA).map (geometricBar Y))

/-- The degree-zero Moore inclusion used for the graded product, in the derived category. -/
def singletonDerived (B : CA) :
    Q.obj ((Ev).obj B) ≅ Q.obj (realizationBEAlgebra B).X :=
  @asIso _ _ _ _ _ ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (RealizationBE.singleton_quasiIso B))

theorem singletonDerived_hom (B : CA) :
    (singletonDerived B).hom = Q.map (RealizationBE.singleton B) := by rfl

theorem singletonDerived_natural {B D : CA} (f : B ⟶ D) :
    (singletonDerived B).hom ≫ Q.map ((BEF).map f).map =
      Q.map ((Ev).map f) ≫ (singletonDerived D).hom := by
  erw [singletonDerived_hom, singletonDerived_hom, ← Q.map_comp, ← Q.map_comp]
  exact congrArg Q.map (RealizationBE.singleton_natural _ f)

/-- Identification of a realized algebra with the alternating complex of its nerve. -/
def nerveDerived (B : Nerve) :
    Q.obj (realizationBEAlgebra ((RA).obj B)).X ≅ Q.obj (CosimplicialCup.A B) :=
  (singletonDerived _).symm ≪≫ @asIso _ _ _ _ _
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      (RelativeAlgebra.quasiIso_toAlternating_app Habiro B))

theorem nerveDerived_natural {B D : Nerve} (f : B ⟶ D) :
    Q.map ((BEF).map ((RA).map f)).map ≫ (nerveDerived D).hom =
      (nerveDerived B).hom ≫ Q.map (Amap f) := by
  apply (cancel_epi (singletonDerived ((RA).obj B)).hom).mp
  dsimp only [nerveDerived, Iso.trans_hom, Iso.symm_hom, asIso_hom]
  erw [← Category.assoc (singletonDerived ((RA).obj B)).hom, singletonDerived_natural, Category.assoc,
    Iso.hom_inv_id_assoc,
    Category.assoc (singletonDerived ((RA).obj B)).inv, Iso.hom_inv_id_assoc, ← Q.map_comp, ← Q.map_comp]
  exact congrArg Q.map ((RelativeAlgebra.toAlternating Habiro).naturality f)

/-- The site realization computes the indicated crystalline cohomology object. -/
def siteBEDerived : Q.obj (siteBEAlgebra Y).X ≅ (ιD).obj (cohomology Y) :=
  nerveDerived (siteNerve Y) ≪≫ siteCochains Y

variable (M : HyperModel ⊥ (chartRule Y))

/-- The chart realization computes the sections of every chart hypermodel. -/
def chartBEDerived : Q.obj (chartBEAlgebra Y).X ≅ M.sections :=
  nerveDerived (chartNerve Y) ≪≫ chartRealize Y M

/-- Paper: Complete I.2.1.2.1, pp. 55–56. The strict map on bar algebras
induces the geometric comparison with the chart sections. -/
theorem geometricBEMap_sections :
    Q.map (geometricBEMap Y).map ≫ (chartBEDerived Y M).hom =
      (siteBEDerived Y).hom ≫ (SiteMultiplication.e Y M).hom := by
  change Q.map ((BEF).map ((RA).map (geometricBar Y))).map ≫
      (nerveDerived (chartNerve Y)).hom ≫ (chartRealize Y M).hom =
    ((nerveDerived (siteNerve Y)).hom ≫ (siteCochains Y).hom) ≫ (SiteMultiplication.e Y M).hom
  erw [← Category.assoc, nerveDerived_natural, Category.assoc,
    Category.assoc (nerveDerived (siteNerve Y)).hom (siteCochains Y).hom, comparison_bar]
  rfl

theorem geometricBEMap_weak : BEQuasiIso RH (geometricBEMap Y) := by
  let M := PrimePower.SiteProduct.model Y
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ (geometricBEMap Y).map).mp
  apply (isIso_comp_right_iff _ (chartBEDerived Y M).hom).mp
  rw [geometricBEMap_sections]
  infer_instance

theorem globalBE_charts : BEZigzag (globalBEFunctor.obj (op Y)) (chartBEAlgebra Y) :=
  .trans _ _ _ (globalBE_site Y) (.rel _ _ ⟨geometricBEMap Y, geometricBEMap_weak Y⟩)

/-- The chosen strict comparison recovers the raw geometric bar change. -/
theorem geometricBEMap_raw :
    (siteBEDerived Y).inv ≫ Q.map (geometricBEMap Y).map ≫ (chartBEDerived Y M).hom =
      (rawIso Y).hom ≫ rawBarChange.hom.app (op Y) ≫ (allAffineSectionsIso Y M).hom := by
  rw [geometricBEMap_sections, Iso.inv_hom_id_assoc, rawIso_sections]

/-- Both derived cups and units here are the independent ones from the site
and chart nerves. The equality of arrows uses the residue map on strings. -/
theorem geometricBEMap_respects :
    Respects ((siteBEDerived Y).inv ≫ Q.map (geometricBEMap Y).map ≫ (chartBEDerived Y M).hom)
      (μsite Y) (ηsite Y) (μcharts Y M) (ηcharts Y M) := by
  rw [geometricBEMap_raw, rawIso_sections]
  exact ⟨comparison_cup Y M, comparison_unit Y M⟩

end Masullo.Complete.EInfinity
