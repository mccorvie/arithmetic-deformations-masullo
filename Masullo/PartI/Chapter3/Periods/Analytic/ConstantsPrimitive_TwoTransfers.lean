module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ComparisonIso
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_InjectiveTransfer

/-!
# Two maps to the same cohomology group

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The first is the cohomology of scalar transfer. The second uses
the unit into the right derived direct image followed by a natural
comparison isomorphism.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Pretriangulated ConstantsArrow DerivedCategory.Plus
open Stacks.DerivedIndexing
attribute [local instance] HasDerivedCategory.standard Functor.commShiftRightDerivedFunctorPlus
  Functor.isTriangulated_rightDerivedFunctorPlus
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C D : Type 2} [Category.{1} C] [Category.{1} D] [Abelian C] [Abelian D]
    [EnoughInjectives C] [EnoughInjectives D] (P : D ⥤ C) [P.Additive]
local notation "I(" C ")" => DerivedCategory.Plus.singleFunctor C 0

variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)
    (G : C ⥤ ModuleCat.{1} R) [G.Additive] (H : D ⥤ ModuleCat.{1} S) [H.Additive]

local notation "MR" => (ModuleCat R : Type 2)
local notation "MS" => (ModuleCat S : Type 2)
local notation "L" => (ModuleCat.extendScalars f : MR ⥤ MS)
local notation "W" => (ModuleCat.restrictScalars f : MS ⥤ MR)

variable (i : ℤ)
local notation "V" => (Q ⋙ groups H i)
local notation "T" => (P.mapCochainComplexPlus ⋙ Q ⋙ groups G i)
local notation "B" => (ι ⋙ DerivedCategory.homologyFunctor MR i)

/-- First take scalar transfer and then cohomology. -/
@[expose] def scalarOnGroups (e : P ⋙ G ≅ H ⋙ W) (h : AcyclicImage P G) :
    T ⟶ V ⋙ W :=
  Functor.whiskerRight (scalarTransfer P G H W e.hom h) B ≫
    Functor.whiskerLeft (Q ⋙ H.rightDerivedFunctorPlus ⋙ ι)
      ((W).mapDerivedCategoryHomologyIso i).hom

/-- Compute the unit into the derived direct image and then compare
cohomology by any given natural isomorphism. -/
@[expose] def unitOnGroups (d : P.rightDerivedFunctorPlus ⋙ groups G i ≅ groups H i ⋙ W) :
    T ⟶ V ⋙ W :=
  Functor.whiskerRight P.mapCochainComplexPlusDerivedUnit (groups G i) ≫
    Functor.whiskerLeft Q d.hom

theorem scalarOnGroups_iso (e : P ⋙ G ≅ H ⋙ W) (h : AcyclicImage P G)
    (K : CochainComplex.Plus D) (hK : ∀ n : ℤ, Injective (K.obj.X n)) :
    IsIso ((scalarOnGroups P f G H i e h).app K) := by
  have := transfer_iso_on_injectives P G H W e h K hK
  let a := (B).mapIso (asIso ((scalarTransfer P G H W e.hom h).app K))
  let b := ((W).mapDerivedCategoryHomologyIso i).app (ι.obj (H.rightDerivedFunctorPlus.obj (Q.obj K)))
  exact inferInstanceAs (IsIso (a ≪≫ b).hom)

theorem unitOnGroups_iso (d : P.rightDerivedFunctorPlus ⋙ groups G i ≅ groups H i ⋙ W)
    (K : CochainComplex.Plus D) (hK : ∀ n : ℤ, Injective (K.obj.X n)) :
    IsIso ((unitOnGroups P f G H i d).app K) := by
  have hu : IsIso (P.mapCochainComplexPlusDerivedUnit.app K) := by
    have := Functor.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic P
      ((HomotopyCategory.Plus.quotient D).obj K) (fun i => by
        have := hK i
        exact P.rightAcyclic_of_injective _)
    rw [P.mapCochainComplexPlusDerivedUnit_app]
    infer_instance
  dsimp only [unitOnGroups, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  infer_instance

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
