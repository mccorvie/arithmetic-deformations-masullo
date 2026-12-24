module

public import Masullo.PartI.Chapter3.EtaleFrames.GlobalBEComparisonClosure_Cup
public import Masullo.PartI.Chapter3.EtaleFrames.GlobalBEComparisonClosure_Projection
public import Masullo.PartI.Chapter3.EtaleFrames.GlobalBEComparisonClosure_Scalars
public import Masullo.PartI.Chapter3.EtaleFrames.GlobalBEComparisonClosure_Taylor
import Masullo.PartI.Chapter3.EtaleFrames.GlobalBEComparisonClosure_Imports

/-!
# Barratt–Eccles comparisons for affine charts, lists and frames

Complete I.1.6.3.1 c3 and I.1.6.4.3 c1–c2 use the list and the common
nerve. For I.2.1.2.1 c4 the comparison on a spectrum retains the map
from the geometric bar and the specified projection. For I.3.2.1.4 c5
the global algebra of the completed base acts on hypercover models.
The compatibility of completion with the paired site is in the derived
category. The Taylor quotient cone and its comparison with the unit
are in the companion module on I.3.5.1.1.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Limits Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Higher Masullo.ADII.Scholze
open Masullo.ADII.Site.ChartLabels Masullo.Foundations
open Masullo.Complete.CrystallineSite CrystallineSite.Comparison
open Masullo.Complete.Globalisation Masullo.Complete.Crystals PairedSite RawSitePullback
open PrimePower PrimePower.SiteProduct PrimePower.CosimplicialCup TaylorNatural SiteMultiplication
open IAlgebra QOmegaAlgebra TaylorGlobal
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "Sm" => smoothRings.FullSubcategory
local notation "Sch" => Descent.smoothSchemes.FullSubcategory
local notation "Sp" => TaylorNatural.smoothSpec.rightOp
local notation "X(" B ")" => TaylorNatural.smoothSpec.obj (op B)
local notation "RH" => CommRingCat.of Habiro
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "RS" => CommRingCat.of Sh
local notation "CA" => ChainAlgebra RH
local notation "RA" => RelativeAlgebra.functor Habiro
local notation "WH" => RelativeAlgebra.weakEquivalences Habiro
local notation "BEF" => realizationBEFunctor RH
local notation "ιD" => DerivedCategory.Plus.ι

section Affine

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

/-- Paper: Complete I.1.6.4.3, p. 46. A different representative of the
affine limit gives a span of natural strict weak maps of realized algebras.
This retains all substitutions, including maps between different rings. -/
theorem affineBE_limit {D : Sm ⥤ CA}
    (hd : IsHomotopyLimit (diagramEquivalences (WH) Sm)
      (Hab.commonFunctor habiroData ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj
        (RelativeAlgebra.discrete Habiro).embed).flip D) :
    ∃ (L : Sm ⥤ BEAlgebra RH) (u : L ⟶ D ⋙ BEF) (v : L ⟶ affineBEFunctor),
      diagramEquivalences (BEQuasiIso RH) _ u ∧ diagramEquivalences (BEQuasiIso RH) _ v := by
  obtain ⟨e⟩ := same_limit hd habiroAlgebraFunctor_limit
  obtain ⟨W, u, v, hu, hv⟩ := Spans.of_iso Spans.squares e
  exact ⟨W ⋙ BEF, Functor.whiskerRight u (BEF), Functor.whiskerRight v (BEF),
    fun B => (realizationBEFunctor_weak_iff _).mpr (hu B),
    fun B => (realizationBEFunctor_weak_iff _).mpr (hv B)⟩

/-- Paper: Complete I.1.6.3.1, p. 43, and I.2.1.2.1, pp. 55–56.
The list and the site diagram map into the same strict algebra by
weak maps. The site map factors through the geometric change of bar.
We retain the values of the list map and of the whole-chart projection. -/
theorem listBE_site (B : Sm) {n : ℕ} (V : Fin n → B.obj)
    (hv : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    let L := (RA).obj (cech habiroData (listPresentation B V hv))
    BEQuasiIso RH (listBEMap B V hv) ∧
    (singletonDerived L).hom ≫ Q.map (listBEMap B V hv).map ≫
      (singletonDerived (habiroAlgebraFunctor.obj B)).inv ≫
        (habiroAlgebraCohomologyIso isIso_habiroCohomologyUnit).hom.app B =
      (listRealization B V hv).hom ≫ listToHabiro B V hv ∧
    ∃ (D : BEAlgebra RH) (u : chartBEAlgebra X(B) ⟶ D) (v : affineBEFunctor.obj B ⟶ D),
      BEQuasiIso RH (geometricBEMap X(B)) ∧ BEQuasiIso RH u ∧ BEQuasiIso RH v ∧
      (siteBarIso X(B)).inv ≫ Q.map (geometricBEMap X(B)).map ≫ Q.map u.map =
        (rawChartAffineIso B).hom ≫ (affineBarIso B).inv ≫ Q.map v.map ∧
      ∀ C : CA, IsHomotopyLimit (WH)
        (diagram X(B) ⋙ (RelativeAlgebra.discrete Habiro).embed) C →
        BEZigzag (realizationBEAlgebra C) (realizationBEAlgebra L) := by
  intro L
  obtain ⟨D, u, v, hu, hv', e⟩ := chartAffineBE_cospan B
  have hg := (geometricBE_comparison X(B) (model X(B))).1
  refine ⟨listBEMap_weak B V hv, listBEMap_underlying B V hv, D, u, v, hg, hu, hv', ?_, ?_⟩
  · rw [e, ← chartAffineBEIso_raw, Category.assoc, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc]
  · intro C hC
    exact .trans _ _ _ (realizationBE_same_limit hC (site_limit X(B)))
      (.trans _ _ _ (.rel _ _ ⟨geometricBEMap X(B), hg⟩)
        (.trans _ _ _ (.rel _ _ ⟨u, hu⟩)
          (.trans _ _ _ (.symm _ _ (.rel _ _ ⟨v, hv'⟩))
            (.symm _ _ (.rel _ _ ⟨listBEMap B V hv, listBEMap_weak B V hv⟩)))))

/-- Paper: Complete I.3.2.1.4, p. 85. The actual affine chart cone in
the localization of diagrams of Barratt–Eccles algebras over either ring. -/
theorem affineBE_chartCone {R : CommRingCat.{0}} (F : Schᵒᵖ ⥤ BEAlgebra R) (B : Sm) :
    IsHomotopyLimitCone (BEQuasiIso R) (schemeChartCone F X(B)) := by
  refine affineChartCone _ (fun A => ?_) F B
  change QuasiIso ((BEAlgebra.forget R).map (𝟙 A))
  rw [(BEAlgebra.forget R).map_id]
  infer_instance

end Affine

section Completed
variable {P : DiscreteModel} {T : Totalization P}

private theorem affineAgreement (G : Descent.GlobalModel T) :
    ∃ (W : Sm ⥤ IAlgebra) (l : (Sp) ⋙ G.value ⟶ W) (r : algebraFunctor T ⟶ W),
      diagramEquivalences weakEquivalences _ l ∧ diagramEquivalences weakEquivalences _ r := by
  obtain ⟨spec, α, W, l, r, hl, hr⟩ := G.affineAgreement
  let j : spec ≅ TaylorNatural.smoothSpec :=
    (Descent.smoothSchemes.fullyFaithfulι.whiskeringRight Smᵒᵖ).preimageIso α
  let k : (Sp) ≅ spec.rightOp := (Functor.leftOpRightOpEquiv Sm Sch).functor.mapIso j.op
  refine ⟨W, (Functor.isoWhiskerRight k G.value).hom ≫ l, r, ?_, hr⟩
  intro A
  change QuasiIso (underlying.map (((Functor.isoWhiskerRight k G.value).hom ≫ l).app A))
  rw [NatTrans.comp_app, Functor.map_comp, quasiIso_iff_comp_left]
  exact hl A

/-- Paper: Complete I.3.2.1.4, pp. 84–85. Use one completed global model for
all covers and all affines. Both natural cospans are realized over Ŝ and
their restrictions to ℋ are weak as well. -/
theorem completedBE_models (T : Totalization P) :
    ∃ (G : Descent.GlobalModel T)
      (C : Descent.Coveredᵒᵖ ⥤ IAlgebra) (u : Descent.baseScheme.op ⋙ G.value ⟶ C)
      (v : Descent.coverDiagram ⋙ T.total ⟶ C)
      (D : Sm ⥤ IAlgebra) (l : (Sp) ⋙ G.value ⟶ D) (r : algebraFunctor T ⟶ D),
      (∀ X, BEQuasiIso RS (completedBEFunctor.map (u.app X)) ∧
        BEQuasiIso RS (completedBEFunctor.map (v.app X)) ∧
        BEQuasiIso RH (restrictedBEFunctor.map (u.app X)) ∧
        BEQuasiIso RH (restrictedBEFunctor.map (v.app X))) ∧
      (∀ B, BEQuasiIso RS (completedBEFunctor.map (l.app B)) ∧
        BEQuasiIso RS (completedBEFunctor.map (r.app B)) ∧
        BEQuasiIso RH (restrictedBEFunctor.map (l.app B)) ∧
        BEQuasiIso RH (restrictedBEFunctor.map (r.app B))) ∧
      ∀ Y : Sch, Nonempty (Q.obj (completedBEFunctor.obj (G.value.obj (op Y))).X ≅
        Descent.etaleSections Y cochains) := by
  obtain ⟨G⟩ := Descent.globalization T
  obtain ⟨C, u, v, hu, hv⟩ := G.on_covers
  obtain ⟨D, l, r, hl, hr⟩ := affineAgreement G
  refine ⟨G, C, u, v, D, l, r, fun X =>
      ⟨completedBE_weak _ (hu X), completedBE_weak _ (hv X),
        restrictedBE_weak _ (hu X), restrictedBE_weak _ (hv X)⟩, fun B =>
      ⟨completedBE_weak _ (hl B), completedBE_weak _ (hr B),
        restrictedBE_weak _ (hl B), restrictedBE_weak _ (hr B)⟩, fun Y => ?_⟩
  let A := presentation.functor.obj (G.value.obj (op Y))
  have h := singletonToRealization_quasiIso A
  exact ⟨(asIso (Q.map (singletonToRealization A))).symm ≪≫ (G.sections_iso Y).some⟩

/-- Paper: Complete I.3.2.4.1, p. 88. The lift of a
framed algebra and its finite diagonal compare to the two global models
on the same special fibre, before and after restriction of coefficients. -/
theorem framedBE_global (G : Descent.GlobalModel T) (R : smoothLifts.FullSubcategory) {d k : ℕ}
    (F : FramedPresentation d k R.obj) :
    let B := specialFiber.obj R
    let A := T.total.obj (finiteCech F.presentation)
    let Y := G.value.obj (op X(B))
    BEZigzag (globalBEFunctor.obj (op X(B)))
      (realizationBEAlgebra ((RA).obj (cech habiroData F.presentation))) ∧
    BEZigzag (completedBEFunctor.obj Y) (completedBEFunctor.obj A) ∧
    BEZigzag (restrictedBEFunctor.obj Y) (restrictedBEFunctor.obj A) := by
  intro B A Y
  obtain ⟨D, l, r, hl, hr⟩ := affineAgreement G
  let a := T.total.map (liftMap F.presentation B (RingEquiv.refl _))
  obtain ⟨hs, hh⟩ := framedBE_comparison T R F
  exact ⟨globalBE_frame R F,
    .trans _ _ _ (.rel _ _ ⟨_, completedBE_weak _ (hl B)⟩)
      (.trans _ _ _ (.symm _ _ (.rel _ _ ⟨_, completedBE_weak _ (hr B)⟩))
        (.symm _ _ (.rel _ _ ⟨completedBEFunctor.map a, hs⟩))),
    .trans _ _ _ (.rel _ _ ⟨_, restrictedBE_weak _ (hl B)⟩)
      (.trans _ _ _ (.symm _ _ (.rel _ _ ⟨_, restrictedBE_weak _ (hr B)⟩))
        (.symm _ _ (.rel _ _ ⟨restrictedBEFunctor.map a, hh⟩)))⟩

end Completed

/-- Paper: Complete I.3.2.1.4, pp. 84–85. The triangle for the underlying
site realization. Both routes terminate in the specified étale sections. -/
theorem siteBE_completion (N : PairedSite.NaturalComparison) (M : PairedSite.HabiroModel)
    (Y : Sch) :
    IsIso (siteToOmega N M Y) ∧ IsIso (etaleCompletion M Y) ∧
    (siteBarIso Y).hom ≫ (ιD).map (completionMap Y) ≫ siteToOmega N M Y =
      (siteBarIso Y).hom ≫ siteToEtale N M Y ≫ taylorCompletionUnit.app (M.sections Y) ≫
        etaleCompletion M Y := by
  refine ⟨siteToOmega_isIso N M Y, etaleCompletion_isIso M Y, ?_⟩
  erw [siteToOmega, ← Category.assoc ((ιD).map _), completionMap_completedComparison,
    Category.assoc (siteToEtale _ _ _)]

end Masullo.Complete.EInfinity
