module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinComponents_Sections
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_FiniteType
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Open images for the small étale site and the site of opens

Paper: Complete I.3.5.3.2, p. 103. These two independent computations of
global sections of constant sheaves will apply to the degree-zero map.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinComponents

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry Stacks.EtaleCohomology
open Masullo.Complete.EtaleToClassicalSite

/-- The support of an open set is itself. -/
def opensImages (Z : Type) [TopologicalSpace Z] :
    Images (Opens.grothendieckTopology Z) ⊤ Z where
  support U := U
  open_support U := U.isOpen
  top := rfl
  nonempty _ hs := by
    rintro ⟨x, hx⟩
    obtain ⟨V, f, hf, -⟩ := hs x hx
    exact ⟨V, f, hf⟩
  cover _ := Iff.rfl
  overlap {U V x} hx hy :=
    ⟨U ⊓ V, homOfLE inf_le_left, homOfLE inf_le_right, x, hx, hy⟩

/-- An étale map has open image. Fibre products witness overlaps. -/
def etaleImages (X : Scheme.{0}) :
    Images X.smallEtaleTopology (Scheme.Etale.mk (𝟙 X)) X where
  support V := Set.range V.hom
  open_support V := V.hom.isOpenMap.isOpen_range
  top := Set.range_id
  nonempty S hs := by
    rintro ⟨-, y, rfl⟩
    obtain ⟨V, f, hf, -⟩ := (mem_smallEtaleTopology_iff S).mp hs y
    exact ⟨V, f, hf⟩
  cover S := by
    rw [mem_smallEtaleTopology_iff]
    have eq {V : X.Etale} (f : V ⟶ Scheme.Etale.mk (𝟙 X)) : f.left = V.hom :=
      (Category.comp_id f.left).symm.trans f.w
    constructor
    · intro hs x _
      obtain ⟨V, f, hf, y, hy⟩ := hs x
      exact ⟨V, f, hf, y, (congrArg (fun g : V.left ⟶ X => g y) (eq f).symm).trans hy⟩
    · intro hs x
      obtain ⟨V, f, hf, y, hy⟩ := hs x ⟨x, rfl⟩
      exact ⟨V, f, hf, y, (congrArg (fun g : V.left ⟶ X => g y) (eq f)).trans hy⟩
  overlap {U V x} hx hy := by
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback u v (hu.trans hv.symm)
    let W := Scheme.Etale.mk (pullback.fst U.hom V.hom ≫ U.hom)
    exact ⟨W, MorphismProperty.Over.homMk (pullback.fst _ _) rfl trivial,
      MorphismProperty.Over.homMk (pullback.snd _ _) pullback.condition.symm trivial,
      W.hom w, w, rfl⟩

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinComponents
