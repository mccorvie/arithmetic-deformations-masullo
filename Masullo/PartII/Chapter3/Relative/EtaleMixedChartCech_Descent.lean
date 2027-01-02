module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Cover
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof_Descent
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Finite

/-!
# The affine test for the comparison with a finite cover

Complete II.3.5.2.2, pp. 189–190. This uses the actual restriction
to a diagram of opens. There is no comparison of resolutions to choose
over the category of charts.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open CategoryTheory AlgebraicGeometry DerivedCategory ChartIntersection DiagramRoof
open Masullo.PartII.Chapter2 (Chart)
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
open SpecialDiagonal SmoothLift PerfectTower

universe u
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] instHasLimitsModule
attribute [local instance] small_product

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} {C : Chart g} [IsProper f]
  {J : Type u} [SmallCategory J] (Z : J ⥤ Chart (fibreStructure f C))
  {R : Type u} [CommRing R] (M : CochainComplex.Plus (Chart (fibreStructure f C) ⥤ ModuleCat.{u} R))

local notation "Charts" => Chart (fibreStructure f C)
local notation "cx(" F ")" => Functor.mapCochainComplexPlus (DiagramRoof.pre F R)

/-- The restriction to a diagram of labelled opens is invertible once
the given augmentations on affine étale charts are invertible. -/
theorem restriction_isIso (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (e : ∀ x, IsIso (atChart (along (first.{u,u,u} Z h) M) x)) :
    IsIso (pull Z M) := by
  have hi : IsIso (pull (joint.{u,u,u} Z h) M) := DiagramRoof.descent (first.{u,u,u} Z h) M e
  rw [← facesIso_restriction Z M h]
  exact IsIso.comp_isIso

section Restriction

open FullComparison (ordinary forms rowFormsIso)

variable [Smooth g] [Smooth f] {a : SimplexCategory} {n : ℕ+}

/-- The chart comparison with the finite diagram of ordinary forms. -/
@[expose] def rowRestriction (a : SimplexCategory) (s : ChartSection C a.len n) :
    rowComplex f C a n ⟶ sections ((DiagramRoof.pre Z (levelRing C a n)).mapCochainComplexPlus.obj
      (plus (ordinary f C a n s))) :=
  (rowFormsIso f a s).hom ≫ pull Z (plus (ordinary f C a n s))

/-- Paper: Complete II.3.5.2.2, p. 189. To check the comparison with
ordinary forms on the finite cover it suffices to check the augmentations
on the induced covers of single affine tests. -/
theorem rowRestriction_isIso (a : SimplexCategory) (s : ChartSection C a.len n)
    (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (e : ∀ x, IsIso (atChart (along (first.{u,u,u} Z h) (plus (ordinary f C a n s))) x)) :
    IsIso (rowRestriction Z a s) := by
  have hi := restriction_isIso Z (plus (ordinary f C a n s)) h e
  unfold rowRestriction
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom (rowFormsIso f a s)) hi

end Restriction

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
