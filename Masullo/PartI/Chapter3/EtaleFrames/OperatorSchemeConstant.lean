module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitRestriction_Constant

/-!
# The derived cone on a constant diagram

Paper: Complete I.3.5.3.2, p. 104. The augmentation from a constant
complex to its derived limit is invertible on a category with a terminal
object. No boundedness of the complex is used.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.CechLimit.Restriction

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.PrismaticSite AOmega.DirectComparison
attribute [local instance] HasDerivedCategory.standard

variable (R : Type) [CommRing R] {I J : Type} [SmallCategory I] [SmallCategory J]

local notation "N" => (ModuleCat R : Type 2)
local notation "Z" => ComplexShape.up ℤ
local notation "q" C:max => HomotopyCategory.quotient C (ComplexShape.up ℤ)

/-- On a diagram with an initial object, ordinary limits already
compute the derived limit. -/
theorem unit_initial {i : I} (hi : IsInitial i) (Y : CochainComplex (I ⥤ N) ℤ) :
    IsIso (unit R Y) := by
  have hc : IsIso ((NatTrans.mapHomologicalComplex (coneProjection R i) Z).app Y) := by
    refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n => ?_
    exact isIso_π_of_isInitial hi (Y.X n)
  have hp := initial_inv R hi (Qh.obj ((q (I ⥤ N)).obj Y))
  erw [← isIso_comp_right_iff _ ((limitProjection R i).app (Qh.obj ((q (I ⥤ N)).obj Y)))]
  unfold unit
  erw [limitUnitAt_projection]
  have h := (q N).map_isIso ((NatTrans.mapHomologicalComplex (coneProjection R i) Z).app Y)
  exact IsIso.comp_isIso' (Qh.map_isIso ((q N).map
    ((NatTrans.mapHomologicalComplex (coneProjection R i) Z).app Y))) (by infer_instance)

variable (I) (K : CochainComplex (ModuleCat.{1} R) ℤ)
local notation "Δ" i:max => Functor.obj collectQ (Functor.obj (Functor.const i) K)

/-- The ordinary constant cone. -/
@[expose] def diagonal : K ⟶ (ordinary R I).obj (Δ I) where
  f n := limit.lift ((Δ I).X n) ⟨K.X n, {
    app _ := 𝟙 _
    naturality := fun _ _ _ => rfl }⟩
  comm' n m _ := by
    apply limit.hom_ext
    intro i
    erw [Category.assoc, limMap_π, ← Category.assoc, limit.lift_π,
      Category.assoc, limit.lift_π, Category.id_comp]

theorem diagonal_π (n : ℤ) (i : I) :
    (diagonal R I K).f n ≫ limit.π ((Δ I).X n) i = 𝟙 _ :=
  limit.lift_π _ _

theorem diagonal_restrict (u : J ⥤ I) :
    diagonal R I K ≫ restrict R u (Δ I) = diagonal R J K := by
  apply HomologicalComplex.hom_ext
  intro n
  apply limit.hom_ext
  intro j
  change ((diagonal R I K).f n ≫ limit.pre _ u) ≫ _ = _
  erw [Category.assoc, limit.pre_π, diagonal_π, diagonal_π]

theorem diagonal_initial {i : I} (hi : IsInitial i) : IsIso (diagonal R I K) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n => ?_
  have : IsIso (limit.π ((Δ I).X n) i) := isIso_π_of_isInitial hi _
  erw [← isIso_comp_right_iff _ (limit.π ((Δ I).X n) i), diagonal_π]
  exact (Iso.refl (K.X n)).isIso_hom

/-- The map from the constant complex to its unbounded derived limit. -/
theorem diagonal_total {j : I} (hj : IsTerminal j) :
    IsIso ((localize R).map (diagonal R I K) ≫ unit R (Δ I)) := by
  let L := Discrete PUnit.{1}
  let i := ⊥_ L
  let u := (Functor.const I).obj i
  have hi : IsInitial i := initialIsInitial
  have := diagonal_initial R L K hi
  have := unit_initial R hi (Δ L)
  have hu : IsIso (pull R u (Δ L)) := pull_constant R hi hj (Δ L)
  have h : IsIso ((localize R).map (diagonal R L K) ≫ unit R (Δ L) ≫ pull R u (Δ L)) := by
    infer_instance
  erw [unit_pull, ← Functor.map_comp_assoc, diagonal_restrict] at h
  exact h

end Masullo.Complete.EInfinity.CechLimit.Restriction
