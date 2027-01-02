module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Ordinary
public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_TestCover
public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Descent

/-!
# Finite Čech comparison for the actual crystalline rows

Complete II.3.5.2.2, pp. 189–190. The same finite affine cover works
simultaneously for all orders, simplicial degrees and sections. The
comparison is the restriction of the specified row-to-forms isomorphism.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open DividedPowers Crystalline
open CategoryTheory Limits AlgebraicGeometry ChartIntersection SpecialDiagonal SmoothLift
open Masullo.PartII.Chapter2 (Chart)

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} {C : Chart g}
  [Smooth g] [Smooth f] {n : ℕ+}
  {W V P Q : Chart (fibreStructure f C)}

open DerivedCategory DiagramRoof PerfectTower
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram
attribute [local instance] small_product

variable [IsProper f] {ι : Type u} [Finite ι]
  (Z : {I : Finset ι // I.Nonempty} ⥤ Chart (fibreStructure f C))
  (a : SimplexCategory) (s : ChartSection C a.len n)

/-- The actual augmentation over each chart is invertible. -/
theorem affine_test (U : ι → (pullback f C.U.hom).Opens) (hc : (⨆ i, U i) = ⊤)
    (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i)))
    (W : Chart (fibreStructure f C)) :
    IsIso (atChart (along (first.{u,u,u} Z h) (plus (FullComparison.ordinary f C a n s))) W) := by
  classical
  let := Fintype.ofFinite ι
  refine atChart_of_degrees (first.{u,u,u} Z h) W (FullComparison.ordinary f C a n s) ?_
  intro k
  have H := computes_faces s W Z k U hc h hr
  exact descent_test a s k (first.{u,u,u} Z h) W H

/-- Restriction of the ordinary diagram to the given intersections is invertible. -/
theorem forms_restriction (U : ι → (pullback f C.U.hom).Opens) (hc : (⨆ i, U i) = ⊤)
    (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) :
    IsIso (pull Z (plus (FullComparison.ordinary f C a n s))) :=
  restriction_isIso Z _ h (affine_test Z a s U hc h hr)

/-- Paper: Complete II.3.5.2.2, p. 189. The specified comparison from the
crystalline row to the finite diagram of ordinary forms is invertible. -/
theorem row_restriction (U : ι → (pullback f C.U.hom).Opens) (hc : (⨆ i, U i) = ⊤)
    (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) :
    IsIso (rowRestriction Z a s) :=
  rowRestriction_isIso Z a s h (affine_test Z a s U hc h hr)

variable (f C) in
/-- Paper: Complete II.3.5.2.2, pp. 189–190. A finite affine presentation
computes all rows over C, including the case of an empty source fibre. -/
theorem exists_presentation :
    ∃ (ι : Type u) (_ : Finite ι) (U : ι → (pullback f C.U.hom).Opens)
      (Z : {I : Finset ι // I.Nonempty} ⥤ Chart (fibreStructure f C)),
      (∀ i, IsAffineOpen (U i)) ∧ (⨆ i, U i) = ⊤ ∧
      (∀ j, IsOpenImmersion (Z.obj j).U.hom ∧
        Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) ∧
      ∀ (a : SimplexCategory) (n : ℕ+) (s : ChartSection C a.len n),
        IsIso (rowRestriction Z a s) := by
  obtain ⟨I, hI, V, ho, hc⟩ := fibre_cover f C
  obtain ⟨T, ht⟩ := label_cover f C V ho
  exact ⟨I, hI, V, T, ho, hc, ht, fun b _ v ↦
    row_restriction T b v V hc (fun j ↦ (ht j).1) (fun j ↦ (ht j).2)⟩

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
