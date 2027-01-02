module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionDescent
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Lift

/-!
# Descent over opens with a finite set of generators

Paper: Complete Theorem II.3.8.2.1, p. 208. Use the same refinements that index the finite crystalline diagram.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.OpenDescent
open Masullo.Foundations.PrismaticSite.SectionModels
open ProjectionBC ProjectionDescent Prismatic CrystallineTower.Finite
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)

variable {Y : Scheme.{u}} (v : Y ⟶ X)

/-- The inverse images of the opens of the diagonal diagram. -/
@[expose] def family : (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖ ⥤ Y.Opens :=
  (AsSmall.down ⋙ chartOpens f v).leftOp

include N in
/-- The finite generating sets, as well as the opens, refine at each point. -/
theorem family_directed [Smooth f] : IsLocallyDirected (family f v) where
  thin a b := Quiver.Hom.unop_inj (ULift.ext (Subsingleton.elim _ _))
  cover y := by
    obtain ⟨C⟩ := (chartOpens_filtered f N v y).nonempty
    exact ⟨op (AsSmall.up.obj C.val), C.property⟩
  refine y C D hc hd := by
    let C' := (AsSmall.down : (AsSmall.{u + 1} (DiagonalChart f)) ⥤ _).obj C.unop
    let D' := (AsSmall.down : (AsSmall.{u + 1} (DiagonalChart f)) ⥤ _).obj D.unop
    obtain ⟨H, i, j, _⟩ := (chartOpens_filtered f N v y).cocone_objs ⟨C', hc⟩ ⟨D', hd⟩
    exact ⟨op (AsSmall.up.obj H.val), Quiver.Hom.op ⟨homOfLE (leOfHom i)⟩,
      Quiver.Hom.op ⟨homOfLE (leOfHom j)⟩, H.property⟩

end Masullo.ADIV.PrimeComparison.MarkedDescent
