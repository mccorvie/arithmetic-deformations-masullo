module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmallSections_Cover
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof_Pull

/-!
# Comparing a restricted chart diagram with the small affine model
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

variable {J : Type u} [PartialOrder J] (U : J ⥤ (X.Opens)ᵒᵖ)

open DiagramRoof VerticalTotal HomologicalComplex
universe v

variable {K : Type v} [Category.{u} K] (w : J ⥤ K)
  (P : K ⥤ CochainComplex (ModuleCat.{u} A) ℕ)

local notation "E" => ComplexShape.embeddingUpNat

/-- Comparison after extension by zero, including the restriction functor. -/
@[expose] def extendedIso
    (i : degreewise.obj (w ⋙ P) ≅
      ((diagram (coeff q) U).mapHomologicalComplex (.up ℕ)).obj q.deRhamComplex) :
    (DiagramRoof.pre w A).mapCochainComplexPlus.obj (plus P) ≅ coverComplex q U :=
  letI L : CochainComplex (SheafOfModules.{u} (ringSheaf (baseSheaf q))) ℕ := q.deRhamComplex
  ObjectProperty.isoMk _
    ((mapHomologicalComplexExtendIso (DiagramRoof.pre w A) (degreewise.obj P) E).symm ≪≫
      (ComplexShape.Embedding.extendFunctor E _).mapIso i ≪≫
      mapHomologicalComplexExtendIso (diagram (coeff q) U) L E)

variable [Finite J]

/-- Under a termwise chain comparison natural in the opens, the restricted
diagram computes the actual affine de Rham model. -/
@[expose] def diagramIso [QuasiCompact q] [QuasiSeparated q]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (h : Intersections U) (hc : (⨆ i, (U.obj i).unop) = ⊤)
    (ho : ∀ i, IsAffineOpen (U.obj i).unop)
    (i : degreewise.obj (w ⋙ P) ≅
      ((diagram (coeff q) U).mapHomologicalComplex (.up ℕ)).obj q.deRhamComplex) :
    (sections ((DiagramRoof.pre w A).mapCochainComplexPlus.obj (plus P))).obj ≅
      affineDeRhamModel q :=
  Plus.ι.mapIso (DiagramRoof.compare (extendedIso q U w P i).hom inferInstance) ≪≫
    coverIso q U h hc ho

end Masullo.PartII.Chapter3.EtaleMixed.SmallSections
