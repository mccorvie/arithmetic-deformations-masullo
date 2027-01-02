module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_ChangeEta_Factors

/-!
# Presheaf décalage at one open

Paper: Complete I.3.5.3.1, p. 102. The original map on derived presheaves is induced by strict evaluation on the resolved complexes.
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

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
local notation "ηP" S:max => presheafFac A (leta x) (eta_inverts x) S
local notation "ηx" => Iso.symm (moduleLEtaResolve x)

@[expose] def applyEtaEvaluation (t : Cᵒᵖ) :
    applyPresheaf A (leta x) C ⋙ H (ev t) ≅ H (ev t) ⋙ leta x := Iso.refl _

private def presheafIso (F : CochainComplex (ModuleCat.{1} A) ℤ ⥤ CochainComplex (ModuleCat.{1} A) ℤ)
    (t : Cᵒᵖ) : applyPresheaf A F C ⋙ H (ev t) ≅ H (ev t) ⋙ F := Iso.refl _

private def diagramIso (F : CochainComplex (ModuleCat.{1} A) ℤ ⥤ CochainComplex (ModuleCat.{1} A) ℤ)
    (s : S) : applyDiagram A F S ⋙ H (ev s) ≅ H (ev s) ⋙ F := Iso.refl _

private theorem presheafIso_eq
    (F : CochainComplex (ModuleCat.{1} A) ℤ ⥤ CochainComplex (ModuleCat.{1} A) ℤ) (t : Cᵒᵖ) :
    let i := ρ (AsSmall.down : AsSmall.{1} Cᵒᵖ ⥤ Cᵒᵖ)
    let r := ρ (AsSmall.up : Cᵒᵖ ⥤ AsSmall.{1} Cᵒᵖ)
    let V := ev t
    let s : AsSmall.{1} Cᵒᵖ := AsSmall.up.obj t
    let W := ev s
    (presheafIso F t).hom =
      Functor.whiskerLeft (H (i) ⋙ applyDiagram A F (AsSmall.{1} Cᵒᵖ))
        (Functor.mapHomologicalComplexCompIso (Iso.refl (r ⋙ V)) (.up ℤ)).hom ≫
      Functor.whiskerLeft (H (i)) (diagramIso F s).hom ≫
      Functor.whiskerRight (Functor.mapHomologicalComplexCompIso
        (Iso.refl (i ⋙ W)) (.up ℤ)).hom F := by
  intro i r V s W
  apply NatTrans.ext
  funext L
  change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ F.map (𝟙 ((H V).obj L))
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]

theorem applyEtaEvaluation_eq (t : Cᵒᵖ) :
    let i := ρ (AsSmall.down : AsSmall.{1} Cᵒᵖ ⥤ Cᵒᵖ)
    let r := ρ (AsSmall.up : Cᵒᵖ ⥤ AsSmall.{1} Cᵒᵖ)
    let V := ev t
    let s : AsSmall.{1} Cᵒᵖ := AsSmall.up.obj t
    let W := ev s
    (applyEtaEvaluation x t).hom =
      Functor.whiskerLeft (H (i) ⋙ etaDiagram (AsSmall.{1} Cᵒᵖ) x)
        (Functor.mapHomologicalComplexCompIso (Iso.refl (r ⋙ V)) (.up ℤ)).hom ≫
      Functor.whiskerLeft (H (i)) (applyEtaAt x s).hom ≫
      Functor.whiskerRight (Functor.mapHomologicalComplexCompIso
        (Iso.refl (i ⋙ W)) (.up ℤ)).hom (leta x) := by
  exact presheafIso_eq (leta x) t

theorem eta_derived_evaluation_eq (t : Cᵒᵖ) :
    let i := ρ (AsSmall.down : AsSmall.{1} Cᵒᵖ ⥤ Cᵒᵖ)
    let r := ρ (AsSmall.up : Cᵒᵖ ⥤ AsSmall.{1} Cᵒᵖ)
    let V := ev t
    let s : AsSmall.{1} Cᵒᵖ := AsSmall.up.obj t
    let W := ev s
    (presheafEtaEvaluation x t).hom =
      Functor.whiskerLeft (D (i) ⋙ derivedEtaDiagram (AsSmall.{1} Cᵒᵖ) x)
        (Functor.mapDerivedCategoryCompIso r V).hom ≫
      Functor.whiskerLeft (D (i)) (diagramEtaAt x s).hom ≫
      Functor.whiskerRight (Functor.mapDerivedCategoryCompIso i W).hom (moduleLEta x) := by
  rw [presheafEtaEvaluation_eq]
  rfl

theorem represents_etaEvaluation (t : Cᵒᵖ) :
    Represents (compFac (ηP C) (φ (ev t))) (compFac (φ (ev t)) ηx)
      (presheafEtaEvaluation x t).hom (applyEtaEvaluation x t).hom := by
  let i := ρ (AsSmall.down : AsSmall.{1} Cᵒᵖ ⥤ Cᵒᵖ)
  let r := ρ (AsSmall.up : Cᵒᵖ ⥤ AsSmall.{1} Cᵒᵖ)
  let V := ev t
  let s : AsSmall.{1} Cᵒᵖ := AsSmall.up.obj t
  let W := ev s
  let d := Localization.fac _ (etaDiagram_inverts (AsSmall.{1} Cᵒᵖ) x) Q
  have ha := (represents_comp r V).whiskerLeft (compFac (φ i) d)
  have hb := (represents_diagramEtaAt x s).whiskerLeft (φ i)
  have hc := (represents_comp i W).whiskerRight ηx
  rw [compFac_group] at hc
  rw [compFac_group, compFac_group] at ha
  have hd := ha.comp (hb.comp hc)
  rw [← compFac_group d (φ r) (φ V), ← compFac_group (φ i) _ (φ V)] at hd
  rw [eta_derived_evaluation_eq, applyEtaEvaluation_eq]
  exact hd

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
