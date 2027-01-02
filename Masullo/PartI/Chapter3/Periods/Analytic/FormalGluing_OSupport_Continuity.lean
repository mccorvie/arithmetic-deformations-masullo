module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_ContinuityStep
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_ContinuityDescent
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeContinuity
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_Continuity_Imports

/-!
# Continuity of étale cohomology of affine schemes

Paper: Complete Theorem I.3.5.3.2, p. 103. The cohomology of the fixed integral étale cochains
commutes with directed colimits of rings, and so does the cohomology of its termwise torsion.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
universe u

local notation "𝒞" => RigidValue.integral

private theorem class_onto (K : CochainComplex AddCommGrpCat.{u} ℕ) (n : ℕ) (x : K.homology n) :
    ∃ z : K.cycles n, K.homologyπ n z = x :=
  (AddCommGrpCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance x

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
  {F : I ⥤ CommRingCat.{u}} (c : Cocone F) (hc : IsColimit c)

include hc in
private theorem stage_onto (n : ℕ) (x : ((𝒞).obj c.pt).homology n) :
    ∃ (i : I) (y : ((𝒞).obj (F.obj i)).homology n),
      homologyMap ((𝒞).map (c.ι.app i)) n y = x := by
  obtain ⟨z, rfl⟩ := class_onto _ n x
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j, g, w, hw, v, hv⟩ := stageLift n F c hc i 0 (((𝒞).obj c.pt).iCycles n z)
    (map_zero _) ((map_zero _).trans (ArcRelative.closed _ n z).symm)
  obtain ⟨y, rfl⟩ := ArcRelative.cycle _ n w (hw.trans (map_zero _))
  exact ⟨j, ((𝒞).obj (F.obj j)).homologyπ n y, (ArcRelative.image_eq _ n y z).mpr ⟨v, hv⟩⟩

include hc in
private theorem stage_zero (n : ℕ) (i : I) (x : ((𝒞).obj (F.obj i)).homology n)
    (hx : homologyMap ((𝒞).map (c.ι.app i)) n x = 0) :
    ∃ (j : I) (g : i ⟶ j), homologyMap ((𝒞).map (F.map g)) n x = 0 := by
  obtain ⟨z, rfl⟩ := class_onto _ n x
  obtain ⟨y, hy⟩ := (ArcRelative.image_zero _ n z).mp hx
  cases n with
  | zero =>
    rw [HomologicalComplex.shape _ (0-1) 0 (by simp)] at hy
    obtain ⟨j, g, h⟩ := integral_zero_stage hc i _ (ArcRelative.closed _ 0 z) hy.symm
    exact ⟨j, g, (ArcRelative.image_zero _ 0 z).mpr ⟨0, (map_zero _).trans h.symm⟩⟩
  | succ n =>
    obtain ⟨j, g, w, hw, -⟩ := stageLift n F c hc i _ y (ArcRelative.closed _ (n+1) z) hy.symm
    exact ⟨j, g, (ArcRelative.image_zero _ (n+1) z).mpr ⟨w, hw⟩⟩

include hc in
/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Integral étale cohomology of affine schemes
commutes with directed colimits of rings. -/
public theorem integral_continuity (n : ℕ) :
    Nonempty (IsColimit ((RigidValue.integral ⋙
      homologyFunctor AddCommGrpCat.{u+1} (.up ℕ) n).mapCocone c)) := by
  let H := RigidValue.integral.{u} ⋙ homologyFunctor AddCommGrpCat.{u+1} (.up ℕ) n
  have : PreservesFilteredColimitsOfSize.{u, u} (forget AddCommGrpCat.{u+1}) :=
    preservesFilteredColimitsOfSize_shrink.{u, u+1, u, u+1} _
  have : PreservesColimitsOfShape I (forget AddCommGrpCat.{u+1}) :=
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits I
  have : ReflectsColimitsOfShape I (forget AddCommGrpCat.{u+1}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  refine ⟨isColimitOfReflects (forget AddCommGrpCat.{u+1}) ?_⟩
  refine Types.FilteredColimit.isColimitOf' _ _ (fun x ↦ ?_) (fun i x y h ↦ ?_)
  · obtain ⟨i, y, hy⟩ := stage_onto c hc n x
    exact ⟨i, y, hy.symm⟩
  · let x' : ((𝒞).obj (F.obj i)).homology n := x
    let y' : ((𝒞).obj (F.obj i)).homology n := y
    have h' : homologyMap ((𝒞).map (c.ι.app i)) n x' =
      homologyMap ((𝒞).map (c.ι.app i)) n y' := h
    obtain ⟨j, g, hj⟩ := stage_zero c hc n i (x' - y') (by rw [map_sub, h', sub_self])
    rw [map_sub, sub_eq_zero] at hj
    exact ⟨j, g, hj⟩

include hc in
/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Torsion étale cohomology of affine schemes
commutes with directed colimits of rings. -/
public theorem etale_continuity (m : ℕ) [NeZero m] (n : ℕ) :
    Nonempty (IsColimit ((ArcSupport.etale.{u} m ⋙
      homologyFunctor AddCommGrpCat.{u+1} (.up ℕ) n).mapCocone c)) :=
  ValuativeContinuity.continuity c (fun k ↦ integral_continuity c hc k) m n

end Masullo.Complete.BettiLattices.FormalGluing.Support
