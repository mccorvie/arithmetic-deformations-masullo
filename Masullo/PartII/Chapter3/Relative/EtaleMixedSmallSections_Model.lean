module

public import Masullo.PartII.Chapter2.Globalisation.GlobalMaps
public import StacksFrontier.AlgebraicGeometry.DeRham.ProperSmoothAffineDeRhamModel
import StacksFrontier.Topology.Sheaves.Functors.Module.FlatPullback
import StacksFrontier.Algebra.Homology.DerivedCategory.KInjectiveLocalization

/-!
# A resolution model for the proper smooth de Rham complex

The projection from the inverse image of the base preserves injectives.
One bounded below resolution therefore suffices for both derived operations
in the definition of the affine de Rham model of Stacks 0FLX and 0FM0.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SmallSections

open CategoryTheory Limits Opposite DerivedCategory AlgebraicGeometry
open Masullo.PartII.Chapter2
open Stacks.DeRhamDirectImage Stacks.DeRhamSmooth AlgebraicGeometry.DeRhamCohomologyDirectImage
open Stacks.Cohomology.DerivedDirectImageComposition

universe u
attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Global

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (q : X ⟶ Spec (.of A))

/-- On a K-injective complex the derived global sections agree with the
ordinary complex of sections over the affine base. -/
@[expose] def globalIso (I : CochainComplex X.Modules ℤ) [I.IsKInjective] :
    Q.obj (((globalSectionsOver q).mapHomologicalComplex (.up ℤ)).obj I) ≅
      (derivedGlobalSectionsOver q).obj (Q.obj I) :=
  letI F := globalSectionsOver q
  letI K := (HomotopyCategory.quotient X.Modules (.up ℤ)).obj I
  haveI : IsIso ((derivedGlobalSectionsOverUnit q).app K) :=
    Stacks.Cohomology.Localization.derivedUnit_isIsoOnKInjective (homotopyGlobalSectionsOver q)
      (derivedGlobalSectionsOver q) (derivedGlobalSectionsOverUnit q) I
  ((quotientCompQhIso _).app _).symm ≪≫
    (Qh.mapIso ((F.mapHomotopyCategoryFactors (.up ℤ)).app I)).symm ≪≫
    asIso ((derivedGlobalSectionsOverUnit q).app K) ≪≫
    (derivedGlobalSectionsOver q).mapIso ((quotientCompQhIso _).app I)

end Global

section Resolution

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [EnoughInjectives C]

/-- The bounded below direct image can be computed on a fixed resolution. -/
@[expose] def pushIso (F : C ⥤ D) [F.Additive] (K : CochainComplex.Plus C) :
    Plus.Q.obj (F.mapCochainComplexPlus.obj (injectiveModel K)) ≅
      F.rightDerivedFunctorPlus.obj (Plus.Q.obj K) :=
  @asIso _ _ _ _ _ (isIso_unit_injectiveModel F K) ≪≫
    F.rightDerivedFunctorPlus.mapIso (@asIso _ _ _ _ _ (isIso_Q_toInjectiveModel K)).symm

/-- An injective-preserving pushforward of the resolution is K-injective. -/
theorem pushed_kInjective (F : C ⥤ D) [F.Additive] [F.PreservesInjectiveObjects]
    (K : CochainComplex.Plus C) :
    (F.mapCochainComplexPlus.obj (injectiveModel K)).obj.IsKInjective := by
  let I := F.mapCochainComplexPlus.obj (injectiveModel K)
  obtain ⟨n, hn⟩ := I.property
  have : ∀ i, Injective (I.obj.X i) :=
    fun i ↦ F.injective_obj_of_injective (injectiveModel_injective K i)
  exact CochainComplex.isKInjective_of_injective I.obj n

end Resolution

section Model

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (q : X ⟶ Spec A)

/-- The morphism from the space with inverse image structure sheaf
preserves injectives under direct image. -/
theorem projection_injective : (relativePushforward q).PreservesInjectiveObjects :=
  RingedSpaceModuleAdjunction.modulePushforward_preservesInjectiveObjects
    (RingedSpace.inverseImageProjection (Spec A).toRingedSpace q.base)
    (fun x ↦ RingHom.Flat.of_bijective ((ConcreteCategory.isIso_iff_bijective _).mp
      (RingedSpace.isIso_stalkMap_inverseImageProjection (Spec A).toRingedSpace q.base x)))

/-- Ordinary sections of the pushed resolution compute the actual affine
de Rham model in the small module category. -/
@[expose] def modelIso [QuasiCompact q] [QuasiSeparated q] :
    Q.obj (((globalSectionsOver (𝟙 (Spec A))).mapHomologicalComplex (.up ℤ)).obj
      ((relativePushforward q).mapCochainComplexPlus.obj
        (injectiveModel (deRhamCochainComplexPlus q))).obj) ≅ affineDeRhamModel q :=
  haveI := projection_injective q
  @globalIso _ _ _ (𝟙 (Spec A)) _
    (pushed_kInjective (relativePushforward q) (deRhamCochainComplexPlus q)) ≪≫
    (derivedGlobalSectionsOver (𝟙 (Spec A))).mapIso
      (Plus.ι.mapIso (pushIso (relativePushforward q) (deRhamCochainComplexPlus q)))

end Model

end Masullo.PartII.Chapter3.EtaleMixed.SmallSections
