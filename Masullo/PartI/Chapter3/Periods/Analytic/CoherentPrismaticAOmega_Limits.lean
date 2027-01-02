module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Augmentation
public import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.BoundedBelowRestriction
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.SheafificationOfTheCohomologyPresheaf

/-!
# Unbounded derived limits over finite intersection posets

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; BS Theorem 17.2, pp. 117–120.
The unbounded right derived limit on diagrams of large modules over a small
index category. It restricts to the bounded below `qDerivedLimit`, it is
contravariant in the index category, and over an index category with an
initial object it is evaluation at that object.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits Opposite DerivedCategory
open Stacks.DerivedFunctor
attribute [local instance] HasDerivedCategory.standard

section Instances

variable (I : Type) [SmallCategory I] (R : Type) [CommRing R]

/-- Diagrams of large modules over an essentially small index category form a
Grothendieck abelian category, including when the index category is empty. -/
theorem coverGrothendieck (D : Type*) [Category* D] [EssentiallySmall.{1} D] (A : Type 1)
    [CommRing A] : IsGrothendieckAbelian.{1} (D ⥤ ModuleCat.{1} A) := by
  let e := equivSmallModel.{1} Dᵒᵖ
  have : IsGrothendieckAbelian.{1} ((SmallModel.{1} Dᵒᵖ)ᵒᵖ ⥤ ModuleCat.{1} A) := by
    have := Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1}
      (⊥ : GrothendieckTopology (SmallModel.{1} Dᵒᵖ)) (ModuleCat.{1} A)
    exact IsGrothendieckAbelian.of_equivalence (sheafBotEquivalence (C := SmallModel.{1} Dᵒᵖ) _)
  exact IsGrothendieckAbelian.of_equivalence (e.rightOp.congrLeft (E := ModuleCat.{1} A)).symm

/-- Large modules over a small ring, via the universe lift of the ring. -/
instance coverDiagramGrothendieck : IsGrothendieckAbelian.{1} (I ⥤ ModuleCat.{1} R) := by
  have := coverGrothendieck I (ULift.{1} R)
  exact IsGrothendieckAbelian.of_equivalence
    ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv (ULift.ringEquiv (R := R)).symm :
      ModuleCat.{1} (ULift.{1} R) ≌ ModuleCat.{1} R).congrRight (E := I))

instance coverLimAdditive : (lim : (I ⥤ ModuleCat.{1} R) ⥤ ModuleCat.{1} R).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance

end Instances

section Restrict

variable {I J : Type*} [Category* I] [Category* J] {M : Type*} [Category* M]
  [HasLimitsOfShape I M] [HasLimitsOfShape J M]

/-- A functor of index categories acts on limit cones by `limit.pre`. -/
@[expose] def coverRestrict (w : I ⥤ J) :
    (lim : (J ⥤ M) ⥤ M) ⟶ (Functor.whiskeringLeft I J M).obj w ⋙ lim where
  app F := limit.pre F w
  naturality F G a := by
    apply limit.hom_ext
    intro i
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (limit.pre_π G w i)).trans
      ((limMap_π a _).trans ((limit.pre_π_assoc F w i _).symm.trans
        ((congrArg (_ ≫ ·) (limMap_π (Functor.whiskerLeft w a) i).symm).trans
          (Category.assoc _ _ _).symm))))

theorem coverRestrict_app (w : I ⥤ J) (F : J ⥤ M) :
    (coverRestrict w).app F = limit.pre F w := rfl

end Restrict

section DerivedLimit

variable (I : Type) [SmallCategory I] (R : Type) [CommRing R]

local notation "M" => (ModuleCat R : Type 2)
local notation "pre(" w ")" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R : Type 2)) w

/-- Paper: Complete I.3.5.3.2, p. 103. The unbounded right derived limit of a
coherent diagram, computed by K-injective resolutions in the Grothendieck
abelian category of diagrams. No boundedness is imposed. -/
@[expose] def coverDerivedLimit : DerivedCategory (I ⥤ M) ⥤ DerivedCategory M :=
  totalRightDerived (lim : (I ⥤ M) ⥤ M)

/-- On bounded below diagrams the unbounded derived limit is the derived limit
`qDerivedLimit` built from injective resolutions. -/
def coverDerivedLimitPlusIso : Plus.ι ⋙ coverDerivedLimit I R ≅ qDerivedLimit R I :=
  (rightDerivedFunctorPlusCompιIso (lim : (I ⥤ M) ⥤ M)).symm

variable {I} {I' : Type} [SmallCategory I']

/-- The degreewise comparison, followed by the derived unit on the reindexed
diagram. This is the map that the derived contravariance extends. -/
@[expose] def coverPullUnit (w : I' ⥤ I) :
    homotopyMap (lim : (I ⥤ M) ⥤ M) ⟶
      DerivedCategory.Qh ⋙ (pre(w)).mapDerivedCategory ⋙ coverDerivedLimit I' R :=
  Functor.whiskerRight (NatTrans.mapHomotopyCategory (coverRestrict w) (.up ℤ))
      DerivedCategory.Qh ≫
    Functor.whiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl (pre(w) ⋙ lim))
      (.up ℤ)).inv DerivedCategory.Qh ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft ((pre(w)).mapHomotopyCategory (.up ℤ))
      ((homotopyMap (lim : (I' ⥤ M) ⥤ M)).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (pre(w)).mapDerivedCategoryFactorsh.inv (coverDerivedLimit I' R) ≫
    (Functor.associator _ _ _).hom

/-- Contravariance of the unbounded derived limit along any functor of index
categories. It is obtained from the universal property of the derived functor,
without assuming that reindexing preserves K-injective complexes. -/
def coverDerivedLimitPull (w : I' ⥤ I) :
    coverDerivedLimit I R ⟶ (pre(w)).mapDerivedCategory ⋙ coverDerivedLimit I' R :=
  Functor.rightDerivedDesc _
    ((homotopyMap (lim : (I ⥤ M) ⥤ M)).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) _ (coverPullUnit R w)

/-- The defining equation of the contravariance on the homotopy category. -/
theorem coverDerivedLimitPull_fac (w : I' ⥤ I) :
    (homotopyMap (lim : (I ⥤ M) ⥤ M)).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) ≫
      Functor.whiskerLeft DerivedCategory.Qh (coverDerivedLimitPull R w) =
      coverPullUnit R w :=
  Functor.rightDerived_fac _ _ _ _ _

end DerivedLimit

section Initial

variable {I : Type} [SmallCategory I] (R : Type) [CommRing R] {i : I}

local notation "M" => (ModuleCat R : Type 2)

/-- At an initial object the limit projection is invertible. -/
def coverInitialIso (hi : IsInitial i) :
    (lim : (I ⥤ M) ⥤ M) ≅ (evaluation I M).obj i :=
  NatIso.ofComponents
    (fun F => @asIso _ _ _ _ (limit.π F i) (isIso_π_of_isInitial hi F))
    (fun a => limMap_π a i)

variable {A B : Type*} [Category* A] [Abelian A] [IsGrothendieckAbelian.{1} A]
  [Category* B] [Abelian B]

/-- The total right derived functor of an exact functor is the functor it
induces on derived categories. -/
def coverExactIso (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] :
    totalRightDerived F ≅ F.mapDerivedCategory :=
  letI := Functor.isRightDerivedFunctor_of_inverts
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) F.mapDerivedCategory
    F.mapDerivedCategoryFactorsh
  Functor.rightDerivedUnique _ _
    ((homotopyMap F).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)))
    F.mapDerivedCategoryFactorsh.inv (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))

/-- Over an index category with an initial object, the unbounded derived
limit is derived evaluation at that object. This applies to the single
intersection of a one-chart cover. -/
def coverDerivedLimitInitialIso (hi : IsInitial i) :
    coverDerivedLimit I R ≅ ((evaluation I M).obj i).mapDerivedCategory :=
  totalRightDerivedIsoOfIso _ (coverInitialIso R hi) ≪≫ coverExactIso _

/-- Defining formula of `coverInitialIso` (additive, task 2527). -/
theorem coverInitialIso_hom_app (hi : IsInitial i) (F : I ⥤ M) :
    (coverInitialIso R hi).hom.app F = limit.π F i := by rfl

/-- Defining formula of `coverExactIso` (additive, task 2527). -/
theorem coverExactIso_eq (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] :
    letI := Functor.isRightDerivedFunctor_of_inverts
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) F.mapDerivedCategory
      F.mapDerivedCategoryFactorsh
    coverExactIso F = Functor.rightDerivedUnique _ _
      ((homotopyMap F).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)))
      F.mapDerivedCategoryFactorsh.inv (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := by rfl

/-- Defining formula of `coverDerivedLimitInitialIso` (additive, task 2527). -/
theorem coverDerivedLimitInitialIso_eq (hi : IsInitial i) :
    coverDerivedLimitInitialIso R hi =
      totalRightDerivedIsoOfIso _ (coverInitialIso R hi) ≪≫ coverExactIso _ := by rfl

end Initial

end Masullo.Foundations.PrismaticSite
