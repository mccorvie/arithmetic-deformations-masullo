module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Inverse
import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Universe_Imports

/-!
# Change of coefficient universe on the classical site

The étale comparison uses abelian groups in universe one. The singular sheaf
comparison uses universe zero. Specialize the Ext argument of StacksFrontier
`CategoryTheory/Sites/UniverseLiftCohomology` to opens, checking preservation of
injectives by the separator criterion.
-/

noncomputable section
namespace Masullo.Complete.EtaleToClassicalSite
open CategoryTheory Limits Abelian TopologicalSpace Stacks.Sheaves.UniverseLift

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Ab₀" => (AddCommGrpCat : Type 1)
local notation "J(" X ")" => Opens.grothendieckTopology X
local notation "U₁" => (AddCommGrpCat.uliftFunctor : Ab₀ ⥤ Ab₁)

attribute [local instance] HasDerivedCategory.standard HasExt.standard
variable (T : TopCat.{0})

private instance largeLocal : J(T).WEqualsLocallyBijective Ab₁ :=
  CategoryTheory.wEqualsLocallyBijective_addCommGrpCat_of_essentiallySmall.{1,0,0} _

private instance liftInjectives : (uliftSheafFunctor.{1,0} J(T)).PreservesInjectiveObjects := by
  have : HasSeparator (Sheaf J(T) Ab₀) :=
    @IsGrothendieckAbelian.hasSeparator.{0} _ _ _ inferInstance
  have : IsGrothendieckAbelian.{1} (Sheaf J(T) Ab₁) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
  exact preservesInjectiveObjects_uliftSheafFunctor_of_hasSeparator.{1,1,0} _

private def liftConstantIso :
    constantSheaf J(T) Ab₀ ⋙ (uliftSheafFunctor.{1,0} J(T)) ≅ U₁ ⋙ constantSheaf J(T) Ab₁ :=
  have := preservesSheafification_uliftFunctor.{0,0,0,1} (J := J(T))
  constantCommuteCompose J(T) U₁

private def intIso :
    (uliftSheafFunctor.{1,0} J(T)).obj ((constantSheaf J(T) Ab₀).obj (AddCommGrpCat.of (ULift.{0} ℤ))) ≅
      (constantSheaf J(T) Ab₁).obj (AddCommGrpCat.of (ULift.{1} ℤ)) :=
  (liftConstantIso T).app (AddCommGrpCat.of (ULift.{0} ℤ)) ≪≫
    (constantSheaf J(T) Ab₁).mapIso
      (AddEquiv.ulift.trans (AddEquiv.ulift.trans AddEquiv.ulift.symm)).toAddCommGrpIso

private def liftSheafH (F : Sheaf J(T) Ab₀) (n : ℕ) :
    Sheaf.H.{0} F n ≃+ Sheaf.H.{2} ((uliftSheafFunctor.{1,0} J(T)).obj F) n :=
  have : (uliftSheafFunctor.{1,0} J(T)).Full := (fullyFaithfulUliftSheafFunctor.{1,0} J(T)).full
  have : (uliftSheafFunctor.{1,0} J(T)).Faithful := (fullyFaithfulUliftSheafFunctor.{1,0} J(T)).faithful
  (AddEquiv.ofBijective _
    ((uliftSheafFunctor.{1,0} J(T)).mapExt_bijective_of_preservesInjectiveObjects.{0,2} _ F n)).trans
    (((extFunctor.{2} n).mapIso (intIso T).symm.op).app
      ((uliftSheafFunctor.{1,0} J(T)).obj F)).addCommGroupIsoToAddEquiv

private theorem liftSheafH_map {F G : Sheaf J(T) Ab₀} (u : F ⟶ G) (n : ℕ)
    (x : Sheaf.H.{0} F n) :
    liftSheafH T G n (Sheaf.H.map.{0} u n x) =
      Sheaf.H.map ((uliftSheafFunctor.{1,0} J(T)).map u) n (liftSheafH T F n x) := by
  have h (D : Sheaf J(T) Ab₀) (y : Sheaf.H.{0} D n) : liftSheafH T D n y =
      (Ext.mk₀ (intIso T).inv).comp (Ext.mapExactFunctor.{0,2} (uliftSheafFunctor.{1,0} J(T)) y) (zero_add n) := rfl
  rw [h, h, Sheaf.H.map_apply, Sheaf.H.map_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero]

/-- Change of coefficient universe for the classical cohomology of a constant sheaf. -/
public def liftComparison (A : Ab₀) (n : ℕ) :
    Sheaf.H.{0} ((constantSheaf J(T) Ab₀).obj A) n ≃+
      Sheaf.H.{2} ((constantSheaf J(T) Ab₁).obj ((U₁).obj A)) n :=
  (liftSheafH T _ n).trans
    ((Sheaf.functorH.{2,1} J(T) n).mapIso
      ((liftConstantIso T).app A)).addCommGroupIsoToAddEquiv

/-- Raising the universe commutes with every coefficient morphism. -/
public theorem liftComparison_map {A B : Ab₀} (u : A ⟶ B) (n : ℕ)
    (x : Sheaf.H.{0} ((constantSheaf J(T) Ab₀).obj A) n) :
    liftComparison T B n (Sheaf.H.map.{0} ((constantSheaf J(T) Ab₀).map u) n x) =
      Sheaf.H.map ((constantSheaf J(T) Ab₁).map ((U₁).map u)) n
        (liftComparison T A n x) := by
  have h (D : Ab₀) (y : Sheaf.H.{0} ((constantSheaf J(T) Ab₀).obj D) n) :
      liftComparison T D n y = Sheaf.H.map ((liftConstantIso T).hom.app D) n
        (liftSheafH T _ n y) := rfl
  rw [h, h, liftSheafH_map, ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply]
  exact congrArg (fun g ↦ Sheaf.H.map g n (liftSheafH T _ n x))
    ((liftConstantIso T).hom.naturality u)

end Masullo.Complete.EtaleToClassicalSite
