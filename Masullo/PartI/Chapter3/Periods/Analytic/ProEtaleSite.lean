module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Adic
public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Kummer
public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Stages
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.LeftTExactness
import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Imports

/-!
# The analytic pro-étale projection on abelian sheaves

Paper: Theorem I.3.5.3.1, p. 102 (BMS §5.2). This is the projection to
the analytic étale site. The further specialization to the formal Zariski
site is a separate morphism. We take coefficients in the universe of the
objects of the pro-category. Both adjunctions use the restriction functor
on constants. The unbounded right derived functor uses K-injectives.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale

open CategoryTheory CategoryTheory.Limits Opposite

universe v u u' w

section

open Stacks.DerivedFunctor

private theorem abGrothendieck {B : Type u} [Category.{v} B] [EssentiallySmall.{w} B]
    (J : GrothendieckTopology B) [HasSheafify J AddCommGrpCat.{w}] :
    IsGrothendieckAbelian.{w} (Sheaf J AddCommGrpCat.{w}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{w} J AddCommGrpCat.{w}

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [IsGrothendieckAbelian.{w} B] [HasDerivedCategory A] [HasDerivedCategory B]

private def deriveAdjunction (L : A ⥤ B) (R : B ⥤ A) [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] (adj : L ⊣ R) :
    L.mapDerivedCategory ⊣ totalRightDerived R := by
  let H := homotopyMap R
  let V := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
  let W := HomotopyCategory.quasiIso B (ComplexShape.up ℤ)
  let α := L.mapDerivedCategoryFactorsh
  let β := H.totalRightDerivedUnit DerivedCategory.Qh W
  have : L.mapDerivedCategory.IsLeftDerivedFunctor α.hom V :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ α
  have : (L.mapDerivedCategory ⋙ totalRightDerived R).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α.hom (totalRightDerived R)) V :=
    Functor.isLeftDerivedFunctor_of_inverts _ _
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α (totalRightDerived R))
  have : (totalRightDerived R ⋙ L.mapDerivedCategory).IsRightDerivedFunctor
      (Functor.whiskerRight β L.mapDerivedCategory ≫ (Functor.associator _ _ _).hom) W :=
    Stacks.Cohomology.SiteCohomologyPresheaf.isRightDerivedFunctor_totalRightDerived_comp H _
  exact (adj.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ)).derived V W α.hom β

private def deriveCohomology (R : B ⥤ A) [R.Additive] (M : B) (n : ℕ) :
    (DerivedCategory.homologyFunctor A (n : ℤ)).obj
      ((totalRightDerived R).obj ((DerivedCategory.singleFunctor B 0).obj M)) ≅
        (R.rightDerived n).obj M :=
  homologyTotalRightDerivedSingleIso R _
    ((homotopyMap R).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso B (ComplexShape.up ℤ)))
    Stacks.Injectives.exists_kInjective_resolution_of_grothendieck M n

end

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C] (S : Data C)

instance etaleSheafify : HasSheafify (EtaleSite S) AddCommGrpCat.{max u (v+1)} :=
  hasSheafifyEssentiallySmallSite.{v,_,_,_,max u (v+1)} _ _

instance proSheafify : HasSheafify (ProEtaleSite S) AddCommGrpCat.{max u (v+1)} := by
  infer_instance

instance proGrothendieck :
    IsGrothendieckAbelian.{max u (v+1)} (Sheaf (ProEtaleSite S) AddCommGrpCat.{max u (v+1)}) :=
  abGrothendieck.{v, max u (v+1), max u (v+1)} (ProEtaleSite S)

/-- The direct image ν_* on sheaves of abelian groups. -/
@[expose] def pushforward :
    Sheaf (ProEtaleSite S) AddCommGrpCat.{max u (v+1)} ⥤
    Sheaf (EtaleSite S) AddCommGrpCat.{max u (v+1)} :=
  (ν S).sheafPushforwardContinuous _ _ _

/-- Direct image is computed by restriction to constant systems. -/
theorem pushforward_obj (M : Sheaf (ProEtaleSite S) AddCommGrpCat.{max u (v+1)}) (X : C) :
    ((pushforward S).obj M).obj.obj (op X) = M.obj.obj (op ((ν S).obj X)) := rfl

/-- Inverse image ν* on sheaves of abelian groups. -/
def inverseImage :
    Sheaf (EtaleSite S) AddCommGrpCat.{max u (v+1)} ⥤
    Sheaf (ProEtaleSite S) AddCommGrpCat.{max u (v+1)} :=
  (ν S).sheafPullback _ _ _

/-- The inverse image is left adjoint to restriction. -/
def adjunction : inverseImage S ⊣ pushforward S :=
  (ν S).sheafAdjunctionContinuous AddCommGrpCat.{max u (v+1)} (EtaleSite S) (ProEtaleSite S)

instance pushforwardRight : (pushforward S).IsRightAdjoint := (adjunction S).isRightAdjoint

instance inverseImageLeft : (inverseImage S).IsLeftAdjoint := (adjunction S).isLeftAdjoint

instance inverseImageLex : PreservesFiniteLimits (inverseImage S) := by
  have : PreservesFiniteLimits ((ν S).op.lan :
      (Cᵒᵖ ⥤ AddCommGrpCat.{max u (v+1)}) ⥤ _) :=
    Stacks.Sites.LowerShriek.preservesFiniteLimits_lan_ab_of_representablyFlat _
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits (ν S)
    AddCommGrpCat.{max u (v+1)} (EtaleSite S) (ProEtaleSite S)

instance pushforwardAdditive : (pushforward S).Additive := ⟨by intros; rfl⟩

instance inverseImageAdditive : (inverseImage S).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The higher direct images on abelian sheaves. -/
@[expose] def higherDirectImage (n : ℕ) :
    Sheaf (ProEtaleSite S) AddCommGrpCat.{max u (v+1)} ⥤
    Sheaf (EtaleSite S) AddCommGrpCat.{max u (v+1)} :=
  (pushforward S).rightDerived n

/-- The underived direct image is the zeroth higher direct image. -/
def higherDirectImageZero : higherDirectImage S 0 ≅ pushforward S :=
  (pushforward S).rightDerivedZeroIsoSelf

variable [HasDerivedCategory (Sheaf (ProEtaleSite S) AddCommGrpCat.{max u (v+1)})]
  [HasDerivedCategory (Sheaf (EtaleSite S) AddCommGrpCat.{max u (v+1)})]

/-- The unbounded derived pushforward Rν_* on the analytic pro-étale site. -/
@[expose] def Rν :
    DerivedCategory (Sheaf (ProEtaleSite S) AddCommGrpCat.{max u (v+1)}) ⥤
    DerivedCategory (Sheaf (EtaleSite S) AddCommGrpCat.{max u (v+1)}) :=
  Stacks.DerivedFunctor.totalRightDerived (pushforward S)

/-- The derived adjunction ν* ⊣ Rν_* with exact inverse image. -/
def derivedAdjunction : (inverseImage S).mapDerivedCategory ⊣ Rν S :=
  deriveAdjunction _ _ (adjunction S)

/-- Evaluating Rν_* on an abelian sheaf in degree zero computes the higher
direct images in every nonnegative degree. -/
def RνCohomology (M : Sheaf (ProEtaleSite S) AddCommGrpCat.{max u (v+1)}) (n : ℕ) :
    (DerivedCategory.homologyFunctor _ (n : ℤ)).obj
      ((Rν S).obj ((DerivedCategory.singleFunctor _ 0).obj M)) ≅
        (higherDirectImage S n).obj M :=
  deriveCohomology (pushforward S) M n

end Masullo.Foundations.PrismaticSite.ProEtale
