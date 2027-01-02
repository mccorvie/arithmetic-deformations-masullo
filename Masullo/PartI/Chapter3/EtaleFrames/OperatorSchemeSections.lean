module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeExchange

/-!
# The two composites for a change of formal covers

Paper: Complete I.3.5.3.2, pp. 103–104. Derived sections on a subdiagram
can be formed before or after pulling back the coefficients.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta

open CategoryTheory Limits DerivedCategory Opposite Stacks.DerivedFunctor
open PullbackClosure PullbackFinal ProperPullback FormalLeg FormalLeg.PushComposition
attribute [local instance] HasDerivedCategory.standard pushModuleGrothendieck
attribute [local instance 10000] directSheafify

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
  {I J H : Type} [SmallCategory I] [SmallCategory J] [SmallCategory H]
  {A : Type 1} [CommRing A] {R : Type} [CommRing R] (ψ : R ≃+* A)
  (U : GrothendieckTopology C) (V : GrothendieckTopology B)
  (φ : C ⥤ B) [φ.IsContinuous U V] [RepresentablyFlat φ]
  (k : J ⥤ I) (l : H ⥤ J) (x : I ⥤ Cᵒᵖ)

local notation "D" F:max => Functor.mapDerivedCategory F
local notation "P" t:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) t
local notation "W" t:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R : Type 2)) t
local notation "E" i:max => Equivalence.functor (coverScalars (I := i) A ψ)
local notation "cmp" a:max b:max => Functor.mapDerivedCategoryCompIso (W a) (W b)
local notation "M" => (ModuleCat A : Type 2)

section

variable (y : J ⥤ Cᵒᵖ) (s : k ⋙ x ⟶ y) (X : DerivedCategory (Sheaf U (ModuleCat.{1} A)))

/-- Restrict sections to a system of opens over the original cover. -/
@[expose] def onSubopens :
    (D (W k)).obj ((coverDerivedSections U A x ψ).obj X) ⟶
      (D (E J)).obj ((sectionsOn A U y).obj X) :=
  (D (W k)).map ((coverSectionsIso U A x ψ).hom.app X) ≫
    lowerArrow ψ k (refineRows A U k x y s X)

theorem onSubopens_id :
    onSubopens ψ U k x (k ⋙ x) (𝟙 _) X = (coverSectionsReindexIso U A x k ψ).hom.app X := by
  unfold onSubopens refineRows
  erw [lower_reindex]
  rfl

private theorem composeOnSubopens {Y : DerivedCategory (J ⥤ M)} {Z : DerivedCategory (H ⥤ M)}
    (f : (D (P k)).obj ((sectionsOn A U x).obj X) ⟶ Y) (g : (D (P l)).obj Y ⟶ Z) :
    (cmp k l).inv.app ((coverDerivedSections U A x ψ).obj X) ≫
      (D (W l)).map ((D (W k)).map ((coverSectionsIso U A x ψ).hom.app X) ≫
        lowerArrow ψ k f) ≫ lowerArrow ψ l g =
    (D (W (l ⋙ k))).map ((coverSectionsIso U A x ψ).hom.app X) ≫
      lowerArrow ψ (l ⋙ k) ((Functor.mapDerivedCategoryCompIso (P k) (P l)).inv.app
        ((sectionsOn A U x).obj X) ≫ (D (P l)).map f ≫ g) := by
  have h := (cmp k l).inv.naturality ((coverSectionsIso U A x ψ).hom.app X)
  dsimp only [Functor.comp_map] at h
  erw [Functor.map_comp, Category.assoc, ← lowerArrow_comp, reassoc_of% h]

theorem onSubopens_comp (z : H ⥤ Cᵒᵖ) (t : l ⋙ y ⟶ z) (u : (l ⋙ k) ⋙ x ⟶ z)
    (h : ∀ i, s.app (l.obj i) ≫ t.app i = u.app i) :
    (cmp k l).inv.app ((coverDerivedSections U A x ψ).obj X) ≫
      (D (W l)).map (onSubopens ψ U k x y s X) ≫ lowerArrow ψ l (refineRows A U l y z t X) =
    onSubopens ψ U (l ⋙ k) x z u X := by
  unfold onSubopens refineRows
  erw [composeOnSubopens, moveIndex_comp A k l x y z s t u h]

end

variable (y : J ⥤ Bᵒᵖ) (s : k ⋙ x ⋙ φ.op ⟶ y)
  {X : DerivedCategory (Sheaf U (ModuleCat.{1} A))} {Y : DerivedCategory (Sheaf V (ModuleCat.{1} A))}
  (f : X ⟶ (derivedPush U V A φ).obj Y)

/-- Pull back along a site map over a change of the indexing diagram. -/
@[expose] def onAcross :
    (D (W k)).obj ((D (E I)).obj ((sectionsOn A U x).obj X)) ⟶
      (D (E J)).obj ((sectionsOn A V y).obj Y) :=
  lowerArrow ψ k (refineRows A U k x (k ⋙ x) (𝟙 _) X ≫
    sectionsAcross U V φ (k ⋙ x) y s f)

theorem onAcross_eq :
    onAcross ψ U V φ k x y s f =
      lowerArrow ψ k (refineRows A U k x (k ⋙ x) (𝟙 _) X) ≫
      (D (E J)).map (sectionsAcross U V φ (k ⋙ x) y s f) := by
  unfold onAcross lowerArrow
  rw [Functor.map_comp, Category.assoc]

theorem namedAcross (z : H ⥤ Bᵒᵖ) (t : l ⋙ y ⟶ z) (w : H ⥤ Cᵒᵖ)
    (u : (l ⋙ k) ⋙ x ⟶ w) (v : w ⋙ φ.op ⟶ z)
    (h : ∀ i, s.app (l.obj i) ≫ t.app i = φ.op.map (u.app i) ≫ v.app i) :
    (cmp k l).inv.app ((coverDerivedSections U A x ψ).obj X) ≫
      (D (W l)).map ((D (W k)).map ((coverDerivedSections U A x ψ).map f) ≫
        (coverPushMap U V A φ x y k s ψ).app Y) ≫ onSubopens ψ V l y z t Y =
    onSubopens ψ U (l ⋙ k) x w u X ≫ (D (E H)).map (sectionsAcross U V φ w z v f) := by
  have hm := sectionsAcross_refine φ l (k ⋙ x) y w z s v u t f h
  have hx := moveIndex_comp A k l x (k ⋙ x) w (𝟙 _) u u
    (fun _ => Category.id_comp _) ((totalRightDerived (sheafToPresheaf U M)).obj X)
  have e :
      (D (W k)).map ((coverDerivedSections U A x ψ).map f) ≫
          (coverPushMap U V A φ x y k s ψ).app Y ≫ (coverSectionsIso V A y ψ).hom.app Y =
        (D (W k)).map ((coverSectionsIso U A x ψ).hom.app X) ≫ onAcross ψ U V φ k x y s f := by
    erw [← Category.assoc, coverPushMap_sectionsAcross, Category.assoc ((coverSectionsReindexIso U A x k ψ).hom.app X),
      Category.assoc ((D (E J)).map (sectionsAcross U V φ (k ⋙ x) y s f)),
      Iso.inv_hom_id_app, Category.comp_id, ← onSubopens_id, onAcross_eq, onSubopens,
      Category.assoc ((D (W k)).map ((coverSectionsIso U A x ψ).hom.app X))]
    rfl
  unfold onSubopens
  erw [← Functor.map_comp_assoc, Category.assoc ((D (W k)).map _), e, onAcross,
    composeOnSubopens, (D (P l)).map_comp, Category.assoc, hm,
    ← Category.assoc _ _ (sectionsAcross U V φ w z v f),
    ← Category.assoc _ _ (sectionsAcross U V φ w z v f)]
  unfold refineRows
  erw [hx, lowerArrow, lowerArrow, (D (E H)).map_comp _ (sectionsAcross U V φ w z v f),
    Category.assoc ((D (W (l ⋙ k))).map _), Category.assoc ((scalarExchange ψ (l ⋙ k)).hom.app _)]

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta
