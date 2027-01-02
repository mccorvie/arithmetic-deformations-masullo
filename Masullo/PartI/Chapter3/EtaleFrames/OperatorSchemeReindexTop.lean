module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeProjectionTop
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeSections

/-!
# Reindexing of a terminal open

Paper: Complete I.3.5.3.2, pp. 103–104. Compare evaluation of a restriction with restriction
at the corresponding index. The calculation includes the change of coefficient universe.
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
local notation "cmp" F:max G:max => Functor.mapDerivedCategoryCompIso F G
local notation "M" => (ModuleCat A : Type 2)

open GlobalComparison DirectComparison Masullo.ADI.Scholze
local notation "N" => (ModuleCat R : Type 2)
local notation "L₀" => (ModuleCat.restrictScalars ψ.toRingHom : M ⥤ N)
local notation "e" i:max => Functor.obj (CategoryTheory.evaluation _ M) i
local notation "f" i:max => Functor.obj (CategoryTheory.evaluation _ N) i
local notation "B₀" => coverDerivedSections U A x ψ

theorem lowerAt (i : J) {Y : DerivedCategory (I ⥤ (ModuleCat A : Type 2))}
    {Z : DerivedCategory (J ⥤ (ModuleCat A : Type 2))}
    (a : (D (P k)).obj Y ⟶ Z) {B₁ : DerivedCategory (ModuleCat.{1} A)}
    (b : (D (e i)).obj Z ⟶ B₁) (d : (D (e (k.obj i))).obj Y ⟶ B₁)
    (h : (D (e i)).map a ≫ b = (cmp (P k) (e i)).hom.app Y ≫ d) :
    (D (f i)).map (lowerArrow ψ k a) ≫ (scalarAt ψ i).hom.app Z ≫ (D L₀).map b =
      (cmp (W k) (f i)).hom.app ((D (E I)).obj Y) ≫
        (scalarAt ψ (k.obj i)).hom.app Y ≫ (D L₀).map d := by
  have hn := (scalarAt ψ i).hom.naturality a
  erw [lowerArrow, (D (f i)).map_comp, Category.assoc, ← Category.assoc ((D (f i)).map ((D (E J)).map a)),
    hn, Category.assoc ((scalarAt ψ i).hom.app _), ← (D L₀).map_comp, h, (D L₀).map_comp ((cmp (P k) (e i)).hom.app Y), ← Category.assoc
      ((scalarAt ψ i).hom.app _), ← Category.assoc, scalarAt_composition, Category.assoc]

theorem refineAt (i : J) (hs : IsTerminal (x.obj (k.obj i)).unop)
    (X : DerivedCategory (Sheaf U (ModuleCat.{1} A))) :
    (D (e i)).map (refineRows A U k x (k ⋙ x) (𝟙 _) X) ≫
      (atTop U A (k ⋙ x) i hs).hom.app X =
      (cmp (P k) (e i)).hom.app ((sectionsOn A U x).obj X) ≫
        (atTop U A x (k.obj i) hs).hom.app X := by
  have w : (Functor.whiskeringLeft J Cᵒᵖ M).map (𝟙 (k ⋙ x)) = 𝟙 ((P x) ⋙ P k) := by
    apply NatTrans.ext
    funext V₁
    apply NatTrans.ext
    funext j
    exact V₁.map_id _
  erw [refineRows, moveIndex, w, forwardIdentity, atTop_hom, atTop_hom,
    ← Category.assoc, compAssoc (P x) (P k) (e i), Category.assoc]
  rfl

theorem subopenAt (i : J) (hs : IsTerminal (x.obj (k.obj i)).unop)
    (X : DerivedCategory (Sheaf U (ModuleCat.{1} A))) :
    (D (f i)).map (onSubopens ψ U k x (k ⋙ x) (𝟙 _) X) ≫
        (scalarAt ψ i).hom.app ((sectionsOn A U (k ⋙ x)).obj X) ≫
          (D L₀).map ((atTop U A (k ⋙ x) i hs).hom.app X) =
      (cmp (W k) (f i)).hom.app ((B₀).obj X) ≫
        (evalCover U A x ψ (k.obj i)).hom.app X ≫
          (D L₀).map ((atTop U A x (k.obj i) hs).hom.app X) := by
  have hn := (cmp (W k) (f i)).hom.naturality ((coverSectionsIso U A x ψ).hom.app X)
  erw [onSubopens, (D (f i)).map_comp, Category.assoc,
    lowerAt ψ k i _ _ _ (refineAt U k x i hs X), ← Category.assoc, hn, Category.assoc,
    evalCover_hom, Category.assoc ((D (f (k.obj i))).map _)]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta
