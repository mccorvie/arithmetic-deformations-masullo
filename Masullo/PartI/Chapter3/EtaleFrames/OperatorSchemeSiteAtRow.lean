module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeExchange

/-!
# Evaluation of décalage on a diagram of opens

Paper: Complete I.3.5.3.1, pp. 102–103. Keep the entire diagram when comparing refinements of a family of formal opens.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta

variable {A : Type 1} [CommRing A] (x : A) {I J : Type} [SmallCategory I] [SmallCategory J]
local notation "V" => (ModuleCat A : Type 2)
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "ev" t:max => Functor.obj (CategoryTheory.evaluation _ (ModuleCat A : Type 2)) t
local notation "ρ" u:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) u

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]

open GlobalComparison
local notation "cmp" F:max G:max => Functor.mapDerivedCategoryCompIso F G
variable (u : I ⥤ Cᵒᵖ) (i : I)

private theorem row_represents :
    Represents (compFac (factor x I) (φ (ev i)))
      (compFac (φ (ev i)) (moduleLEtaResolve x).symm)
      (atRow x i).hom (𝟙 _) := by
  intro K
  let b := compFac (φ (ev i)) (moduleLEtaResolve x).symm
  have h := switch_app (compFac (factor x I) (φ (ev i))) b K
  erw [NatTrans.id_app, Q.map_id]
  exact h.trans (Category.comp_id _).symm

private theorem site_eval :
    Functor.whiskerLeft (D (ρ u)) (atRow x i).hom ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (cmp (ρ u) (ev i)).hom (moduleLEta x) =
    (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (onSite x u).inv (D (ev i)) ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (presheafEta C A x)
        (cmp (ρ u) (ev i)).hom ≫ (presheafEtaEvaluation x (u.obj i)).hom := by
  have hr : Represents (compFac (φ (ρ u)) (φ (ev i))) (φ ((ρ u) ⋙ (ev i)))
      (cmp (ρ u) (ev i)).hom (𝟙 _) := by
    refine (represents_comp (ρ u) (ev i)).congr ?_
    apply NatTrans.ext
    funext L
    apply HomologicalComplex.hom_ext
    intro n
    rfl
  have hv := row_represents x i
  have hw := represents_etaEvaluation x (u.obj i)
  have hu := (onSite_represents x u).symm
  have left := (hv.whiskerLeft (φ (ρ u))).comp ((represents_associator _ _ _).symm.comp
    (hr.whiskerRight (moduleLEtaResolve x).symm))
  have right := (represents_associator _ _ _).symm.comp ((hu.whiskerRight (φ (ev i))).comp
    ((represents_associator _ _ _).comp ((hr.whiskerLeft (siteFactor x C)).comp hw)))
  refine left.ext (right.congr ?_)
  apply NatTrans.ext
  funext K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Functor.associator_hom_app, NatTrans.id_app,
    Category.id_comp]
  erw [(leta x).map_id]
  apply HomologicalComplex.hom_ext
  intro n
  rfl

theorem site_eval_app (Z : DerivedCategory (Cᵒᵖ ⥤ V)) :
    (D (ev i)).map ((onSite x u).inv.app Z) ≫
      (cmp (ρ u) (ev i)).hom.app ((presheafEta C A x).obj Z) =
    (atRow x i).hom.app ((D (ρ u)).obj Z) ≫
      (moduleLEta x).map ((cmp (ρ u) (ev i)).hom.app Z) ≫
      (presheafEtaEvaluation x (u.obj i)).inv.app Z := by
  have h := NatTrans.congr_app (site_eval x u i) Z
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp] at h

  erw [← cancel_mono ((presheafEtaEvaluation x (u.obj i)).hom.app Z), Category.assoc,
    Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id, h]

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
