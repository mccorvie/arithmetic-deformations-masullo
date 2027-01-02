module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsEta_Switch

/-!
# Décalage on any small system of formal opens

Paper: Complete I.3.5.3.1, pp. 102–103. Keep the derived presheaf maps while restricting to a whole diagram of intersections. The coefficient module universe is unchanged.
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


section Localization

variable {X Y : Type 2} [Category.{1} X] [Category.{1} Y] [Abelian X] [Abelian Y]
  {F G : DerivedCategory X ⥤ DerivedCategory Y} {P T : CochainComplex X ℤ ⥤ CochainComplex Y ℤ}
  (a : Q ⋙ F ≅ P ⋙ Q) (b : Q ⋙ G ≅ T ⋙ Q) (e : P ≅ T)

/-- Exchange two presentations after a change of the strict model. -/
@[expose] def exchange : F ≅ G :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso X (.up ℤ)) (Q ⋙ F) (Q ⋙ G)
    F G (a ≪≫ Functor.isoWhiskerRight e Q ≪≫ b.symm)

theorem exchange_represents :
    Represents a b (exchange a b e).hom e.hom := by
  intro K
  rw [exchange, Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  change (𝟙 _ ≫ (a.hom.app K ≫ Q.map (e.hom.app K) ≫ b.inv.app K) ≫ 𝟙 _) ≫ _ = _
  simp only [Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id_app]
  exact congrArg (a.hom.app K ≫ ·) (Category.comp_id _)

end Localization

theorem presheafInverts : Inverts A (leta x) := fun S _ => etaDiagram_inverts S x

/-- Compute the presheaf construction on a complex. -/
@[expose] def siteFactor (C : Type 1) [Category.{0} C] :
    Q ⋙ presheafEta C A x ≅ applyPresheaf A (leta x) C ⋙ Q :=
  presheafFac A (leta x) (presheafInverts x) C

variable (A) in
/-- Pointwise application commutes with restriction to a small diagram. -/
@[expose] def pick (L : CochainComplex V ℤ ⥤ CochainComplex V ℤ) (u : I ⥤ Cᵒᵖ) :
    applyPresheaf A L C ⋙ H (ρ u) ≅ H (ρ u) ⋙ applyAll I L :=
  Iso.refl _

/-- Reindex a presheaf of complexes by a small diagram of opens before or after décalage. -/
@[expose] def onSite (u : I ⥤ Cᵒᵖ) :
    presheafEta C A x ⋙ D (ρ u) ≅ D (ρ u) ⋙ derived x I :=
  exchange (compFac (siteFactor x C) (φ (ρ u))) (compFac (φ (ρ u)) (factor x I)) (pick A (leta x) u)

theorem onSite_represents (u : I ⥤ Cᵒᵖ) :
    Represents (compFac (siteFactor x C) (φ (ρ u))) (compFac (φ (ρ u)) (factor x I))
      (onSite x u).hom (pick A (leta x) u).hom :=
  exchange_represents _ _ _

open ProperPullback

section DerivedTransfer

variable {X Y Z : Type 2} [Category.{1} X] [Category.{1} Y] [Category.{1} Z]
  [Abelian X] [Abelian Y] [Abelian Z] (F : X ⥤ Y) (G : Y ⥤ Z) (T : X ⥤ Z)
  [F.Additive] [G.Additive] [T.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits T] [PreservesFiniteColimits T]

/-- Restriction along a map from a composite to a single index functor. -/
@[expose] def forward (a : F ⋙ G ⟶ T) : D F ⋙ D G ⟶ D T :=
  (Functor.mapDerivedCategoryCompIso F G).hom ≫ derivedNatTrans _ _ a

theorem forward_represents (a : F ⋙ G ⟶ T) :
    Represents (compFac (φ F) (φ G)) (φ T) (forward F G T a)
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom ≫
        NatTrans.mapHomologicalComplex a (.up ℤ)) := by
  apply Represents.comp (represents_comp F G)
  intro K
  rw [derivedNatTrans_app_Q]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  exact congrArg _ (Category.comp_id _)

end DerivedTransfer

open ProperPullback

variable (u : C ⥤ B) (v : I ⥤ Cᵒᵖ) (w : I ⥤ Bᵒᵖ) (e : v ⋙ u.op ⟶ w)

variable (A) in
/-- Restriction includes the change of the labelled formal open. -/
@[expose] def moveOpen : D (ρ u.op) ⋙ D (ρ v) ⟶ D (ρ w) :=
  forward _ _ _ ((Functor.whiskeringLeft _ _ V).map e)

private theorem site_reindex :
    Represents (compFac (φ (ρ u.op)) (siteFactor x C))
      (compFac (siteFactor x B) (φ (ρ u.op))) (presheafEtaReindex A x u).hom
      (applyPresheafReindex A u (leta x)).hom := by
  have h : presheafEtaReindex A x u =
      derivedPresheafReindex A u (leta x) (presheafInverts x) :=
    (presheafEtaReindex_eq A x u).trans
      (congrArg (derivedPresheafPaste A u (leta x) (presheafInverts x)) (derivedEtaReindex_eq A x _))
  rw [h]
  exact represents_derivedPresheafReindex A u (leta x) (presheafInverts x)

include e in
theorem onSite_move :
    Functor.whiskerLeft (D (ρ u.op)) (onSite x v).hom ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (moveOpen A u v w e) (derived x I) =
    (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (presheafEtaReindex A x u).hom (D (ρ v)) ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (presheafEta B A x) (moveOpen A u v w e) ≫ (onSite x w).hom := by
  have hr := forward_represents (ρ u.op) (ρ v) (ρ w) ((Functor.whiskeringLeft _ _ V).map e)
  have hv := onSite_represents x v
  have hw := onSite_represents x w
  have hu := site_reindex x u
  have left := (hv.whiskerLeft (φ (ρ u.op))).comp ((represents_associator _ _ _).symm.comp
    (hr.whiskerRight (factor x I)))
  have right := (represents_associator _ _ _).symm.comp ((hu.whiskerRight (φ (ρ v))).comp
    ((represents_associator _ _ _).comp ((hr.whiskerLeft (siteFactor x B)).comp hw)))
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
