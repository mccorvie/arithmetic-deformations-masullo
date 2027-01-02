module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralResolved
import Mathlib.CategoryTheory.Sites.LocallyBijective
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology

/-!
# Detecting invertibility on a site with singleton covers
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectChart

open CategoryTheory Category Limits Opposite DerivedCategory
open ArcTopology Masullo.ADIV.Interpolation.NearbyCycles.Descent
open ComplexShape (embeddingUpNat)

attribute [local instance] HasDerivedCategory.standard sheafify_large resolutions_large

universe u

variable {C : Type (u+1)} [Category.{u} C] (J : GrothendieckTopology C)

private theorem single_le {Y Z : C} (f : Y ⟶ Z) (S : Sieve Z) (h : S f) :
    Sieve.ofArrows _ (fun _ : Unit => f) ≤ S := by
  unfold Sieve.ofArrows
  rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  exact fun _ => h

private theorem cover_isIso {A B : Cᵒᵖ ⥤ AddCommGrpCat.{u+1}} (g : A ⟶ B)
    (h : ∀ Z : C, ∃ (Y : C) (f : Y ⟶ Z), Sieve.ofArrows _ (fun _ : Unit => f) ∈ J Z ∧
      IsIso (g.app (op Y))) :
    IsIso ((presheafToSheaf J _).map g) := by
  rw [← J.W_iff, J.W_iff_isLocallyBijective]
  constructor
  · refine ⟨fun {Z} x y he => ?_⟩
    obtain ⟨Y, f, hf, hy⟩ := h Z.unop
    refine J.superset_covering (single_le f _ ?_) hf
    apply (ConcreteCategory.bijective_of_isIso (g.app (op Y))).1
    exact (ConcreteCategory.congr_hom (g.naturality f.op) x).trans
      ((congrArg (B.map f.op) he).trans (ConcreteCategory.congr_hom (g.naturality f.op) y).symm)
  · refine ⟨fun {Z} x => ?_⟩
    obtain ⟨Y, f, hf, hy⟩ := h Z
    exact J.superset_covering (single_le f _
      ((ConcreteCategory.bijective_of_isIso (g.app (op Y))).2 (B.map f.op x))) hf

/-- For complexes with descent, it suffices to check a map
after a single covering refinement of every test. -/
theorem detect {A B : DerivedCategory (Cᵒᵖ ⥤ AddCommGrpCat.{u+1})} (g : A ⟶ B)
    (ha : IsLocalComplex (presheafToSheaf J _) A) (hb : IsLocalComplex (presheafToSheaf J _) B)
    (h : ∀ Z : C, ∃ (Y : C) (f : Y ⟶ Z), Sieve.ofArrows _ (fun _ : Unit => f) ∈ J Z ∧
      IsIso (((evaluation _ _).obj (op Y)).mapDerivedCategory.map g)) :
    IsIso g := by
  let L := presheafToSheaf J AddCommGrpCat.{u+1}
  have hg : IsIso (L.mapDerivedCategory.map g) := by
    rw [isIso_map_iff]
    intro n
    refine cover_isIso J _ fun Z => ?_
    obtain ⟨Y, f, hf, hy⟩ := h Z
    let E := (evaluation Cᵒᵖ AddCommGrpCat.{u+1}).obj (op Y)
    exact ⟨Y, f, hf, (NatIso.isIso_map_iff (E.mapDerivedCategoryHomologyIso n) g).mp
      ((homologyFunctor _ n).map_isIso (E.mapDerivedCategory.map g))⟩
  obtain ⟨i, hi, _⟩ := existsUnique_iso (sheafificationAdjunction J _) (𝟙 A) g
    (L.mapDerivedCategory.map_isIso (𝟙 A)) hg ha hb
  rw [id_comp] at hi
  exact hi ▸ i.isIso_hom

end Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectChart
