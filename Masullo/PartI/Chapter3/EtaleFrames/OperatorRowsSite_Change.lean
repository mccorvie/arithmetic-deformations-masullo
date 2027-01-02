module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsSite_Selection

/-!
# Change of the indexing diagram on the same site

Paper: Complete I.3.5.3.1, pp. 102–103. Paper: Complete I.3.5.3.1, pp. 102–103. Keep the entire diagram when comparing refinements of a family of formal opens.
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
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "ev" t:max => Functor.obj (CategoryTheory.evaluation _ (ModuleCat A : Type 2)) t
local notation "ρ" u:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) u

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]


variable (u : J ⥤ Cᵒᵖ) (v : I ⥤ J) (w : I ⥤ Cᵒᵖ) (e : v ⋙ u ⟶ w)

variable (A) in
/-- Restriction includes both a change of index and a map of the corresponding opens. -/
@[expose] def moveIndex : D (ρ u) ⋙ D (ρ v) ⟶ D (ρ w) :=
  forward _ _ _ ((Functor.whiskeringLeft _ _ V).map e)

variable (A) in
/-- Strict interchange for a small diagram. -/
@[expose] def interchange (L : CochainComplex V ℤ ⥤ CochainComplex V ℤ) :
    applyAll J L ⋙ H (ρ v) ≅ H (ρ v) ⋙ applyAll I L :=
  Iso.refl _

theorem reindex_represents :
    Represents (compFac (factor x J) (φ (ρ v))) (compFac (φ (ρ v)) (factor x I))
      (reindex x v).hom (interchange A v (leta x)).hom := by
  intro K
  let b := compFac (φ (ρ v)) (factor x I)
  have h := switch_app (compFac (factor x J) (φ (ρ v))) b K
  change _ = _ ≫ Q.map (𝟙 _)
  rw [CategoryTheory.Functor.map_id]
  exact h.trans (Category.comp_id _).symm

include e in
theorem onSite_change :
    Functor.whiskerLeft (D (ρ u)) (reindex x v).hom ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (moveIndex A u v w e) (derived x I) =
    (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (onSite x u).inv (D (ρ v)) ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (presheafEta C A x) (moveIndex A u v w e) ≫ (onSite x w).hom := by
  have hr := forward_represents (ρ u) (ρ v) (ρ w) ((Functor.whiskeringLeft _ _ V).map e)
  have hv := reindex_represents x v
  have hw := onSite_represents x w
  have hu := (onSite_represents x u).symm
  have left := (hv.whiskerLeft (φ (ρ u))).comp ((represents_associator _ _ _).symm.comp
    (hr.whiskerRight (factor x I)))
  have right := (represents_associator _ _ _).symm.comp ((hu.whiskerRight (φ (ρ v))).comp
    ((represents_associator _ _ _).comp ((hr.whiskerLeft (siteFactor x C)).comp hw)))
  refine left.ext (right.congr ?_)
  apply NatTrans.ext
  funext K
  apply HomologicalComplex.Hom.ext
  funext n
  apply NatTrans.ext
  funext i
  rfl

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
