module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateHypercohomology_Sequence
public import Mathlib.CategoryTheory.Triangulated.TStructure.SpectralObject
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle
import StacksFrontier.Algebra.Homology.DerivedCategory.RightTExactCohomologyClass

/-!
# Truncation intervals for the derived functor of sections

Paper: Complete Proposition II.3.8.3.2, p. 210. Work in the unbounded derived category where the actual coefficient complex and chart evaluation live.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows DerivedCategory
open Masullo.ADIV.Interpolation.HodgeTateSpectral

universe u v w t s l

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {R : Type t} [CommRing R] [HasDerivedCategory.{l} (ModuleCat.{s} R)]
  (G : DerivedCategory A ⥤ DerivedCategory (ModuleCat.{s} R))
variable [G.CommShift ℤ] [G.IsTriangulated] (K : DerivedCategory A)

@[expose] def htIntervals : Abelian.SpectralObject (ModuleCat.{s} R) EInt :=
  (((TStructure.t.spectralObject K).mapTriangulatedFunctor
    G).mapHomologicalFunctor (homologyFunctor _ 0))

private theorem successor_le {n : ℤ} {i : EInt} (h : n < i) :
    ((n + 1 : ℤ) : EInt) ≤ i := by
  induction i using WithBotTop.rec with
  | bot => simp at h
  | top => exact le_top
  | coe i =>
    rw [WithBotTop.coe_lt_coe] at h
    exact WithBotTop.coe_le_coe.mpr (by omega)

theorem htIntervals_firstQuadrant [K.IsGE 0]
    (hG : ∀ (X : DerivedCategory A) (n : ℤ), X.IsGE n → (G.obj X).IsGE n) : (htIntervals G K).IsFirstQuadrant where
  isZero₁ i j hij hj n := by
    let T := TStructure.t (C := A)
    have h := (T.eTruncGE.obj i).map_isZero (T.isZero_eTruncLT_obj_obj K 0 j hj)
    have := T.isGE_of_isZero h (n + 1)
    have := hG
      ((T.eTruncGE.obj i).obj ((T.eTruncLT.obj j).obj K)) (n + 1) (by infer_instance)
    exact isZero_of_isGE (G.obj
      ((T.eTruncGE.obj i).obj ((T.eTruncLT.obj j).obj K))) (n + 1) n (by omega)
  isZero₂ i j hij n hi := by
    let T := TStructure.t (C := A)
    have := T.isGE_eTruncGE_obj_obj (n + 1) i (successor_le hi) ((T.eTruncLT.obj j).obj K)
    have := hG
      ((T.eTruncGE.obj i).obj ((T.eTruncLT.obj j).obj K)) (n + 1) (by infer_instance)
    exact isZero_of_isGE (G.obj
      ((T.eTruncGE.obj i).obj ((T.eTruncLT.obj j).obj K))) (n + 1) n (by omega)

def htIntervalStep (i j : ℤ) :
    ((htIntervals G K).H (i + j)).obj (mk₁ (homOfLE
      (show (j : EInt) ≤ ((j + 1 : ℤ) : EInt) by simp))) ≅
      (homologyFunctor _ i).obj (G.obj
        ((singleFunctor A 0).obj ((homologyFunctor A j).obj K))) :=
  (G ⋙ homologyFunctor _ (i + j)).mapIso
    ((truncGELTIsoHomologyFunctorCompSingleFunctor j).app K) ≪≫
  (singleFunctorCompHomologyFunctorShiftIsoOfEq G i j (i+j) rfl).app _

end Masullo.ADIV.PrimeComparison.HodgeTateChart
