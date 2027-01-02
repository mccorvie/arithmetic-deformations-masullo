module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsCone

/-!
# Strict cone comparison for acyclic rows

Paper: Complete I.2.1.2.1, pp. 55–56. A strict limit of a uniformly bounded below
diagram with Roos-acyclic terms computes the coherent limit. The comparison
is the vertex-supported cochain map.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Holim.RowLimit

open CategoryTheory Finset HomologicalComplex AlgebraicTopology
open Masullo.Foundations.ChartSite Masullo.Roos
open scoped Simplicial

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J]


variable (F : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
local notation "P" => System.ofFunctor F
local notation "G" q:max => F ⋙ HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) q
local notation "P₀" q:max => zeroSystem (G q)

open Limits
variable (C : Cone F)
local notation "E" m:max => HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) m

theorem coneLinear_injective (h : IsLimit C) (m : ℤ) :
    Function.Injective (coneLinear F C m) := by
  have := rowLift_iso F C h m
  intro x y he
  rw [coneLinear_apply, coneLinear_apply] at he
  exact (ConcreteCategory.bijective_of_isIso (rowLift F C m)).injective
    (vertices_injective F m he)

theorem coneLinear_exists (h : IsLimit C) (m : ℤ) (y : (P).total m)
    (hy : Above F m y) (hd : Above F (m+1) ((P).diffHom m y)) :
    ∃ x : C.pt.X m, coneLinear F C m x = y := by
  have := rowLift_iso F C h m
  obtain ⟨a,ha⟩ := vertex_surjective F y hy hd
  obtain ⟨x,hx⟩ := (ConcreteCategory.bijective_of_isIso (rowLift F C m)).surjective a
  exact ⟨x, (coneLinear_apply F C m x).trans ((congrArg (vertices F m) hx).trans ha)⟩

theorem sub_boundary (m : ℤ) (y : (P).total m) (v : (P).total (m-1)) :
    (P).diffHom m (y - (show (P).total m from ((P).lim.d (m-1) m).hom v)) =
      (P).diffHom m y := by
  rw [map_sub]
  have h := ConcreteCategory.congr_hom ((P).lim.d_comp_d (m-1) m (m+1)) v
  rw [System.lim_d] at h
  exact (congrArg ((P).diffHom m y - ·) h).trans (sub_zero _)

/-- The cone comparison is a quasi-isomorphism when each row is acyclic for limits. -/
theorem coneMap_quasiIso (h : IsLimit C) (ha : ∀ d, RoAcyclic (G d)) (b : ℤ)
    (hb : ∀ d < b, ∀ i, IsZero ((F.obj i).X d)) : QuasiIso (coneMap F C) := by
  refine (quasiIso_iff_exists _).mpr fun m x y _ hy => ?_
  rw [coneMap_f, System.lim_d] at hy
  have hy' : coneLinear F C (m+1) x = (P).diffHom m y := hy
  have hd : Above F (m+1) ((P).diffHom m y) := by
    rw [← hy', coneLinear_apply]
    exact vertices_above _ _
  obtain ⟨v,hv⟩ := reduce_to_vertices F ha hb y hd
  have hs := sub_boundary F m y v
  obtain ⟨u,hu⟩ := coneLinear_exists F C h m _ hv (by erw [hs]; exact hd)
  refine ⟨u,-v,coneLinear_injective F C h (m+1) ?_, ?_⟩
  · erw [← coneLinear_comm, hu, hs, hy']
  · erw [coneMap_f, map_neg]
    exact hu.trans (sub_eq_add_neg _ _)

end Masullo.Complete.EInfinity.Holim.RowLimit
