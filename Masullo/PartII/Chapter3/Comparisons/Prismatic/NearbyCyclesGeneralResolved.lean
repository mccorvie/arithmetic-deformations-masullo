module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology
import StacksFrontier.Homology.DerivedIndexing.Extend
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective

/-!
# An injective model for finite punctured coefficients on rings
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectChart

open CategoryTheory Category Limits Opposite DerivedCategory
open ArcTopology Masullo.ADIV.Interpolation.NearbyCycles.Descent
open ComplexShape (embeddingUpNat)

attribute [local instance] HasDerivedCategory.standard sheafify_large resolutions_large

universe u

section Abstract

variable {B C : Type*} [Category* B] [Category* C] [Abelian B] [Abelian C]
    {L : B ⥤ C} {U : C ⥤ B} [L.Additive] [U.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [TauCeti.HasKInjectiveResolutions C] [U.Full] [U.Faithful]

private def localModel (a : L ⊣ U) {D : DerivedCategory B} (hD : IsLocalComplex L D)
    {Z : B} (f : (singleFunctor B 0).obj Z ⟶ D) (hf : IsIso (L.mapDerivedCategory.map f))
    (I : InjectiveResolution (L.obj Z)) :
    D ≅ Q.obj (((U.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extend embeddingUpNat) := by
  let e := (asIso (L.mapDerivedCategory.map f)).symm ≪≫
    (L.mapDerivedCategorySingleFunctor 0).app Z ≪≫ asIso (Q.map I.ι')
  have := isIso_unit_of_local a D hD
  have h : I.cochainComplex.IsKInjective := by
    exact inferInstanceAs (CochainComplex.IsKInjective (I.cocomplex.extend embeddingUpNat))
  exact asIso ((derivedReflection a).unit.app D) ≪≫ U.rightDerivedFunctor.mapIso e ≪≫
    U.rightDerivedFunctorObjIso I.cochainComplex ≪≫
    Q.mapIso ((Stacks.DerivedIndexing.mapExtendNatIso U embeddingUpNat).app I.cocomplex).symm

end Abstract

/-- The finite coefficient complex on rings is represented by the underlying
presheaves of a nonnegative complex of injective sheaves for finite families. -/
theorem resolved (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m] :
    ∃ I : CochainComplex (Sheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}) ℕ,
      (∀ n, Injective (I.X n)) ∧ Nonempty (puncturedConstant.{u} p m ≅
        Q.obj ((underlying I).extend embeddingUpNat)) := by
  let L := presheafToSheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}
  have : EssentiallySmall.{u+1} CommRingCat.{u}ᵒᵖ := inferInstance
  have : IsGrothendieckAbelian.{u+1} (Sheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u+1} (familyTopology.{u} p) AddCommGrpCat.{u+1}
  have : EnoughInjectives (Sheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}) :=
    IsGrothendieckAbelian.enoughInjectives
  let I := InjectiveResolution.of (L.obj (ringConstant.{u} m))
  exact ⟨I.cocomplex, fun _ => inferInstance, ⟨localModel
    (sheafificationAdjunction (familyTopology.{u} p) AddCommGrpCat.{u+1})
    (puncturedConstant_local p m) (puncturedUnit p m) (puncturedUnit_isIso p m) I⟩⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectChart
