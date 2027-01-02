module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralComparison
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology

/-!
# Preservation of local equivalences under restriction of models
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Change

open CategoryTheory Category Limits Opposite AlgebraicGeometry ArcTopology

universe u

variable {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p} (a : P ⟶ Q)
local notation "R" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "S" => Q.obj.carrier ⧸ Q.obj.prism.ideal

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

section Restriction

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
    {I : GrothendieckTopology C} {J : GrothendieckTopology D} (F : D ⥤ C)
    [F.IsCocontinuous J I]

theorem local_map {U V : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (f : U ⟶ V)
    (h : IsIso ((presheafToSheaf I _).map f)) :
    IsIso ((presheafToSheaf J _).map ((restrictPresheaf F).map f)) := by
  rw [← I.W_iff, I.W_iff_isLocallyBijective] at h
  obtain ⟨hi, hs⟩ := h
  rw [← J.W_iff, J.W_iff_isLocallyBijective]
  exact ⟨Presheaf.isLocallyInjective_whisker J I F f,
    Presheaf.isLocallySurjective_whisker J I F f⟩

/-- Cover lifting alone preserves the maps inverted by derived sheafification. -/
theorem local_derived {U V : DerivedCategory (Cᵒᵖ ⥤ AddCommGrpCat.{w})} (f : U ⟶ V)
    (h : IsIso ((presheafToSheaf I _).mapDerivedCategory.map f)) :
    IsIso ((presheafToSheaf J _).mapDerivedCategory.map
      ((restrictPresheaf F).mapDerivedCategory.map f)) := by
  rw [isIso_map_iff] at h ⊢
  intro n
  exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight
    ((restrictPresheaf F).mapDerivedCategoryHomologyIso n)
      (presheafToSheaf J AddCommGrpCat.{w})) f).mpr (local_map F _ (h n))

end Restriction

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Change
