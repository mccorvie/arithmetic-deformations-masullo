module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Eta
public import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison_Sections

/-!
# Evaluation of pointwise décalage on complexes

Paper: Complete I.3.5.3.1, p. 102. Use the precise resolution morphism of the coefficient functor at an index.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open CategoryTheory CategoryTheory.Limits DerivedCategory Stacks.DerivedFunctor Opposite
open ProperPullback Masullo.ADI.Scholze GlobalComparison
attribute [local instance] HasDerivedCategory.standard

variable {S : Type 1} [SmallCategory S] {A : Type 1} [CommRing A] (x : A)
local notation "ev" t:max => Functor.obj (evaluation _ (ModuleCat A : Type 2)) t
local notation "ρ" X:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) X
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F

@[expose] def diagramEtaAt (s : S) :
    derivedEtaDiagram S x ⋙ ((evaluation S (ModuleCat.{1} A)).obj s).mapDerivedCategory ≅
      ((evaluation S (ModuleCat.{1} A)).obj s).mapDerivedCategory ⋙ moduleLEta x := by
  let i := Localization.fac _ (etaDiagram_inverts S x) Q
  let V := (evaluation S (ModuleCat.{1} A)).obj s
  let F := derivedEtaDiagram S x ⋙ V.mapDerivedCategory
  let G := V.mapDerivedCategory ⋙ moduleLEta x
  let j : etaDiagram S x ⋙ V.mapHomologicalComplex (.up ℤ) ≅
      V.mapHomologicalComplex (.up ℤ) ⋙ leta x := Iso.refl _
  refine Localization.liftNatIso Q
    (HomologicalComplex.quasiIso (S ⥤ ModuleCat.{1} A) (.up ℤ)) (Q ⋙ F) (Q ⋙ G) F G ?_
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight i V.mapDerivedCategory ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ V.mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight j Q ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (moduleLEtaResolve x) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight V.mapDerivedCategoryFactors.symm _ ≪≫
    Functor.associator _ _ _

@[expose] def applyEtaAt (s : S) :
    etaDiagram S x ⋙ H (ev s) ≅ H (ev s) ⋙ leta x := Iso.refl _

theorem represents_diagramEtaAt (s : S) :
    Represents (compFac (Localization.fac _ (etaDiagram_inverts S x) Q) (φ (ev s)))
      (compFac (φ (ev s)) (moduleLEtaResolve x).symm)
      (diagramEtaAt x s).hom (applyEtaAt x s).hom := by
  intro K
  rw [compFac_hom_app, compFac_hom_app, diagramEtaAt]
  dsimp only
  rw [Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  let F := ev s
  let e := applyEtaAt x s
  let α := Localization.fac _ (etaDiagram_inverts S x) Q
  let β := (moduleLEtaResolve x).symm
  change (𝟙 _ ≫ (𝟙 _ ≫ F.mapDerivedCategory.map (α.hom.app K) ≫ 𝟙 _ ≫
    F.mapDerivedCategoryFactors.hom.app ((etaDiagram S x).obj K) ≫ 𝟙 _ ≫ Q.map (e.hom.app K) ≫ 𝟙 _ ≫
    β.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫ 𝟙 _ ≫
    (moduleLEta x).map (F.mapDerivedCategoryFactors.inv.app K) ≫ 𝟙 _) ≫ 𝟙 _) ≫ _ = _
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  rw [← Functor.map_comp_assoc (moduleLEta x), Iso.inv_hom_id_app]
  have hi (y : (moduleLEta x).obj (Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj K)) ⟶
      Q.obj ((leta x).obj ((F.mapHomologicalComplex (.up ℤ)).obj K))) :
      (moduleLEta x).map (𝟙 _) ≫ y = y :=
    (congrArg (fun z => z ≫ y) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)
  refine congrArg (fun z => _ ≫ z) (congrArg (fun z => _ ≫ z) ?_)
  exact (congrArg (fun z => Q.map (e.hom.app K) ≫ β.inv.app _ ≫ z) (hi _)).trans
    ((congrArg (fun z => _ ≫ z) (β.inv_hom_id_app _)).trans (Category.comp_id _))

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
