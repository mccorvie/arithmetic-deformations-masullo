module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeReindexTop

/-!
# Restriction of the descent isomorphism to a terminal open

Paper: Complete I.3.5.3.2, pp. 103–104. The specified derived limit projection followed by
evaluation at the terminal open is inverse to the descent isomorphism there.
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
local notation "W" t:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R : Type 2)) t
local notation "cmp" F:max G:max => Functor.mapDerivedCategoryCompIso F G
local notation "M" => (ModuleCat A : Type 2)

open GlobalComparison DirectComparison Masullo.ADI.Scholze
local notation "N" => (ModuleCat R : Type 2)
local notation "L₀" => (ModuleCat.restrictScalars ψ.toRingHom : M ⥤ N)
local notation "f" i:max => Functor.obj (CategoryTheory.evaluation _ N) i
local notation "B₀" => coverDerivedSections U A x ψ

/-- Evaluation of a cover of the terminal open at the given terminal index. -/
@[expose] def topCover (j : I) (hs : IsTerminal (x.obj j).unop)
    (X : DerivedCategory (Sheaf U (ModuleCat.{1} A))) :
    (D (f j)).obj ((B₀).obj X) ≅ (D L₀).obj ((RΓ U A).obj X) :=
  (evalCover U A x ψ j).app X ≪≫ (D L₀).mapIso ((atTop U A x j hs).app X)

theorem readTop (hlan : PreservesFiniteLimits (x.lan : (I ⥤ M) ⥤ (Cᵒᵖ ⥤ M)))
    (hlim : ∀ P₁ : Sheaf U M, IsIso (limit.pre P₁.obj x))
    (j : I) (hs : IsTerminal (x.obj j).unop)
    (X : DerivedCategory (Sheaf U (ModuleCat.{1} A))) :
    (coverDescent U A x ψ hlan hlim).hom.app X ≫
      (limitProjection R j).app ((B₀).obj X) ≫ (topCover ψ U x j hs X).hom = 𝟙 _ := by
  change _ ≫ _ ≫ (evalCover U A x ψ j).hom.app X ≫ (D L₀).map ((atTop U A x j hs).hom.app X) = _
  erw [← Category.assoc ((limitProjection R j).app _), ← Category.assoc,
    projection_terminal U A x ψ hlan hlim j hs X, ← Functor.map_comp,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  rfl

theorem subopen_top (y : J ⥤ Cᵒᵖ) (s : k ⋙ x ⟶ y) (hy : k ⋙ x = y) (heq : s = eqToHom hy)
    (i : J) (hs : IsTerminal (x.obj (k.obj i)).unop) (ht : IsTerminal (y.obj i).unop)
    (X : DerivedCategory (Sheaf U (ModuleCat.{1} A))) :
    (D (f i)).map (onSubopens ψ U k x y s X) ≫
        (scalarAt ψ i).hom.app ((sectionsOn A U y).obj X) ≫
          (D L₀).map ((atTop U A y i ht).hom.app X) =
      (cmp (W k) (f i)).hom.app ((B₀).obj X) ≫
        (topCover ψ U x (k.obj i) hs X).hom := by
  subst y s
  rw [Subsingleton.elim ht hs]
  exact subopenAt ψ U k x i hs X

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta
