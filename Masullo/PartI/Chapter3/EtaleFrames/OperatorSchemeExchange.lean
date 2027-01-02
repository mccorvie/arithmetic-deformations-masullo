module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalComparison

/-!
# Changing indices twice on a diagram of derived sections

Paper: Complete I.3.5.3.2, p. 104. The composition comparison of exact
functors is kept in the formulas for restricting scalars and selecting opens.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta

open CategoryTheory Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard

local notation "D" F:max => Functor.mapDerivedCategory F
local notation "cmp" F:max G:max => Functor.mapDerivedCategoryCompIso F G

section

variable {X Y Z T : Type 2} [Category.{1} X] [Category.{1} Y] [Category.{1} Z]
  [Category.{1} T] [Abelian X] [Abelian Y] [Abelian Z] [Abelian T]
  (F : X ⥤ Y) (G : Y ⥤ Z) (H : Z ⥤ T) [F.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits G] [PreservesFiniteLimits H]
  [PreservesFiniteColimits F] [PreservesFiniteColimits G] [PreservesFiniteColimits H]

theorem forwardIdentity :
    forward F G (F ⋙ G) (𝟙 _) = (cmp F G).hom := by
  have h : NatTrans.mapDerivedCategory (𝟙 (F ⋙ G)) = 𝟙 (D (F ⋙ G)) := by
    apply Localization.natTrans_ext Q (HomologicalComplex.quasiIso X (.up ℤ))
    intro K
    have e : (NatTrans.mapHomologicalComplex (𝟙 (F ⋙ G)) (.up ℤ)).app K = 𝟙 _ :=
      HomologicalComplex.hom_ext _ _ fun _ => rfl
    erw [NatTrans.mapDerivedCategory_app_Q_obj, e, Q.map_id, Category.id_comp,
      Iso.hom_inv_id_app, NatTrans.id_app]
    rfl
  rw [forward_eq, h, Category.comp_id]

theorem compAssoc (M : DerivedCategory X) :
    (D H).map ((cmp F G).hom.app M) ≫ (cmp (F ⋙ G) H).hom.app M =
      (cmp G H).hom.app ((D F).obj M) ≫ (cmp F (G ⋙ H)).hom.app M := by
  have h := forward_paste F G (F ⋙ G) H (G ⋙ H) (F ⋙ G ⋙ H)
    (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) (by
      intro i
      erw [NatTrans.id_app, H.map_id]
      rfl) M
  erw [forwardIdentity, forwardIdentity, forwardIdentity, forwardIdentity] at h
  exact h

end

variable {I J H : Type} [SmallCategory I] [SmallCategory J] [SmallCategory H]
  {A : Type 1} [CommRing A] {R : Type} [CommRing R] (ψ : R ≃+* A)
  (k : J ⥤ I) (l : H ⥤ J)

local notation "P" t:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) t
local notation "W" t:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R : Type 2)) t
local notation "E" i:max => Equivalence.functor (coverScalars (I := i) A ψ)

theorem exchangeComposition (X : DerivedCategory (I ⥤ ModuleCat.{1} A)) :
    (D (W l)).map ((scalarExchange ψ k).hom.app X) ≫
      (scalarExchange ψ l).hom.app ((D (P k)).obj X) ≫
      (D (E H)).map ((cmp (P k) (P l)).hom.app X) =
    (cmp (W k) (W l)).hom.app ((D (E I)).obj X) ≫
      (scalarExchange ψ (l ⋙ k)).hom.app X := by
  change (D (W l)).map ((cmp (E I) (W k)).hom.app X ≫ (cmp (P k) (E J)).inv.app X) ≫
      ((cmp (E J) (W l)).hom.app _ ≫ (cmp (P l) (E H)).inv.app _) ≫ _ =
    _ ≫ (cmp (E I) (W k ⋙ W l)).hom.app _ ≫ (cmp (P k ⋙ P l) (E H)).inv.app _
  erw [Functor.map_comp, Category.assoc, Category.assoc ((cmp (E J) (W l)).hom.app _)]
  apply (cancel_mono ((cmp (P k ⋙ P l) (E H)).hom.app X)).mp
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    compAssoc (P k), Iso.inv_hom_id_app_assoc,
    ← compAssoc (P k) (E J) (W l), ← (D (W l)).map_comp_assoc ((cmp (P k) (E J)).inv.app X),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    compAssoc (E I), Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rfl

/-- Change the coefficient ring in a morphism over a change of indices. -/
@[expose] def lowerArrow {X : DerivedCategory (I ⥤ ModuleCat.{1} A)}
    {Y : DerivedCategory (J ⥤ ModuleCat.{1} A)} (f : (D (P k)).obj X ⟶ Y) :
    (D (W k)).obj ((D (E I)).obj X) ⟶ (D (E J)).obj Y :=
  (scalarExchange ψ k).hom.app X ≫ (D (E J)).map f

theorem lowerArrow_comp {X : DerivedCategory (I ⥤ ModuleCat.{1} A)}
    {Y : DerivedCategory (J ⥤ ModuleCat.{1} A)} {Z : DerivedCategory (H ⥤ ModuleCat.{1} A)}
    (f : (D (P k)).obj X ⟶ Y) (g : (D (P l)).obj Y ⟶ Z) :
    (cmp (W k) (W l)).inv.app ((D (E I)).obj X) ≫
      (D (W l)).map (lowerArrow ψ k f) ≫ lowerArrow ψ l g =
    lowerArrow ψ (l ⋙ k) ((cmp (P k) (P l)).inv.app X ≫ (D (P l)).map f ≫ g) := by
  have hn := (scalarExchange ψ l).hom.naturality f
  dsimp only [Functor.comp_map] at hn
  unfold lowerArrow
  erw [Functor.map_comp, Category.assoc, reassoc_of% hn, (D (E H)).map_comp ((cmp (P k) (P l)).inv.app X),
    (D (E H)).map_comp ((D (P l)).map f), ← cancel_epi ((cmp (W k) (W l)).hom.app ((D (E I)).obj X)),
    Iso.hom_inv_id_app_assoc, ← Category.assoc ((cmp (W k) (W l)).hom.app _),
    ← exchangeComposition, Category.assoc ((D (W l)).map ((scalarExchange ψ k).hom.app X)), Category.assoc ((scalarExchange ψ l).hom.app _),
    ← (D (E H)).map_comp_assoc ((cmp (P k) (P l)).hom.app X),
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

section

variable {C : Type 1} [Category.{0} C] (x : I ⥤ Cᵒᵖ) (y : J ⥤ Cᵒᵖ) (z : H ⥤ Cᵒᵖ)
  (s : k ⋙ x ⟶ y) (t : l ⋙ y ⟶ z) (u : (l ⋙ k) ⋙ x ⟶ z)

variable (A) in
theorem moveIndex_comp
    (h : ∀ i, s.app (l.obj i) ≫ t.app i = u.app i)
    (X : DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} A)) :
    (Functor.mapDerivedCategoryCompIso
      ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj k)
      ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj l)).inv.app
      ((((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj x).mapDerivedCategory).obj X) ≫
    ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj l).mapDerivedCategory.map
      ((moveIndex A x k y s).app X) ≫ (moveIndex A y l z t).app X =
    (moveIndex A x (l ⋙ k) z u).app X := by
  have e := forward_paste (P x) (P k) (P y) (P l) (P k ⋙ P l) (P z)
    ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).map s) (𝟙 _)
    ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).map u)
    ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).map t) (by
      intro F
      rw [NatTrans.id_app, Category.id_comp]
      apply NatTrans.ext
      funext i
      exact (F.map_comp (s.app (l.obj i)) (t.app i)).symm.trans (congrArg F.map (h i))) X
  rw [forwardIdentity] at e
  unfold moveIndex
  erw [e, Iso.inv_hom_id_app_assoc]
  rfl

end

theorem lower_reindex {C : Type 1} [Category.{0} C] (x : I ⥤ Cᵒᵖ)
    (Z : DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} A)) :
    lowerArrow ψ k ((moveIndex A x k (k ⋙ x) (𝟙 _)).app Z) =
      (coverReindexIso A x k ψ).hom.app Z := by
  have h : moveIndex A x k (k ⋙ x) (𝟙 _) = (cmp (P x) (P k)).hom := by
    unfold moveIndex
    erw [(Functor.whiskeringLeft _ _ _).map_id, forwardIdentity]
  rw [h]
  change ((cmp (E I) (W k)).hom.app _ ≫ (cmp (P k) (E J)).inv.app _) ≫ _ =
    (D (W k)).map ((cmp (P x) (E I)).hom.app Z) ≫
      (cmp (P x ⋙ E I) (W k)).hom.app Z ≫ (cmp (P x ⋙ P k) (E J)).inv.app Z
  apply (cancel_mono ((cmp (P x ⋙ P k) (E J)).hom.app Z)).mp
  erw [Category.assoc, compAssoc (P x) (P k), Category.assoc,
    Iso.inv_hom_id_app_assoc, Category.assoc ((D (W k)).map _), Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id, compAssoc (P x) (E I)]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta
