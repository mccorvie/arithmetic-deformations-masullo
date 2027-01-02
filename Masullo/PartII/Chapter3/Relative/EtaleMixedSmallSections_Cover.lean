module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmallSections_Coefficients
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmallSections_Affine

/-!
# The small affine cover model for relative de Rham cohomology

Over an affine base take derived sections of the diagram of sections in
the same universe as the base ring.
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


attribute [local instance 2000] abelianSheaf enoughSheaf
attribute [local instance 2000] Masullo.Foundations.ChartSite.instHasLimitsModule
  Masullo.Foundations.ChartSite.instGrothendieckDiagram

open AlgebraicGeometry.DeRhamKatzOdaCech
open Stacks.SheafOfModules.Tensor (ringSheaf)

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (q : X ⟶ Spec A)

variable {J : Type u} [PartialOrder J] [Finite J] (U : J ⥤ (X.Opens)ᵒᵖ)

/-- The diagram in integer degrees with its actual base action. -/
@[expose] def coverComplex : CochainComplex.Plus (J ⥤ ModuleCat.{u} A) :=
  (diagram (coeff q) U).mapCochainComplexPlus.obj (deRhamCochainComplexPlus q)

/-- Global sections of the resolution identify with sections of its pushforward. -/
@[expose] def resolutionSectionsIso :
    ((onOpen (coeff q) ⊤).mapCochainComplexPlus.obj
      (injectiveModel (deRhamCochainComplexPlus q))).obj ≅
    ((globalSectionsOver (𝟙 (Spec A))).mapHomologicalComplex (.up ℤ)).obj
      ((relativePushforward q).mapCochainComplexPlus.obj
        (injectiveModel (deRhamCochainComplexPlus q))).obj :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (sectionsIso q).app ((injectiveModel (deRhamCochainComplexPlus q)).obj.X i))
    (fun _ _ _ ↦ rfl)

/-- Sections over a finite affine cover closed under intersections
compute the affine model of Stacks 0FLX. -/
@[expose] def coverIso [QuasiCompact q] [QuasiSeparated q]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (h : Intersections U) (hc : (⨆ i, (U.obj i).unop) = ⊤)
    (ho : ∀ i, IsAffineOpen (U.obj i).unop) :
    (DiagramRoof.sections (coverComplex q U)).obj ≅ affineDeRhamModel q :=
  Plus.ι.mapIso (resolutionIso (coeff q) U h hc (deRhamCochainComplexPlus q)
    (fun i n ↦ open_acyclic q _ (ho i) n)) ≪≫
    Q.mapIso (resolutionSectionsIso q) ≪≫ modelIso q

end Masullo.PartII.Chapter3.EtaleMixed.SmallSections
