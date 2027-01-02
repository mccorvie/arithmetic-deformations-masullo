module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Sections
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Spectra

/-!
# The affine members of the marked prismatic descent diagram

Paper: Complete Theorem II.3.8.2.1, p. 208. Identify the restrictions with the maps induced by restriction of functions.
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

open Masullo.Foundations.PrismaticSite.ContinuousForms

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  (p : Nat.Primes) [Fact p.val.Prime] (N : Normalization G)

local notation "A₀" => A ⧸ G.I
local notation "P₀" => completedBP p N
variable {C D : DiagonalChart f}

/-- Identify the two models of the same affine open over the base. -/
def memberSpec (C : DiagonalChart f) :
    Over.mk (C.affine.fromSpec ≫ f) ≅ Over.mk (C.U.ι ≫ f) :=
  Over.isoMk C.affine.isoSpec.symm (Category.assoc _ _ _).symm

/-- The change of model from the spectrum of the ring of sections to the open subscheme. -/
@[expose] def spectrumIso (C : DiagonalChart f) :
    adamsOver p N (C.affine.fromSpec ≫ f) ≅ adamsOver p N (C.U.ι ≫ f) :=
  letI := adamsAlgebra p N
  (ContinuousForms.completionFunctor (P₀) (A ⧸ G.I)).mapIso (memberSpec C)

private theorem spec_inclusion (C : DiagonalChart f) :
    (memberSpec C).hom ≫ Over.homMk (U := Over.mk (C.U.ι ≫ f)) (V := Over.mk f) C.U.ι rfl =
      Over.homMk (U := Over.mk (C.affine.fromSpec ≫ f)) (V := Over.mk f) C.affine.fromSpec rfl := by
  apply Over.OverMorphism.ext
  rfl

theorem spectrumIso_inclusion (C : DiagonalChart f) :
    (spectrumIso p N C).hom ≫ adamsMap C.U.ι p N f =
      adamsMap C.affine.fromSpec p N f := by
  let := adamsAlgebra p N
  let L := ContinuousForms.completionFunctor (P₀) (A ⧸ G.I)
  let k := Over.homMk (U := Over.mk (C.U.ι ≫ f)) (V := Over.mk f) C.U.ι rfl
  have t : L.map k = adamsMap C.U.ι p N f := (adamsMap_eq p N f C.U.ι).symm
  refine (congrArg ((spectrumIso p N C).hom ≫ ·) t.symm).trans ?_
  refine Eq.trans ?_ (adamsMap_eq p N f C.affine.fromSpec).symm
  exact (L.map_comp (memberSpec C).hom k).symm.trans (congrArg L.map (spec_inclusion C))

variable [Smooth f]

private theorem spec_square (a : C ⟶ D) :
    Over.homMk (U := Over.mk (D.affine.fromSpec ≫ f)) (V := Over.mk (C.affine.fromSpec ≫ f))
        (specMap a) (specMap_over a) ≫
      Over.homMk (U := Over.mk (C.affine.fromSpec ≫ f)) (V := Over.mk f) C.affine.fromSpec rfl =
    Over.homMk (U := Over.mk (D.affine.fromSpec ≫ f)) (V := Over.mk f) D.affine.fromSpec rfl :=
  Over.OverMorphism.ext (specMap_inclusion a)

theorem move_inclusion (a : C ⟶ D) :
    move p N a ≫ adamsMap C.affine.fromSpec p N f = adamsMap D.affine.fromSpec p N f := by
  let := adamsAlgebra p N
  let L := ContinuousForms.completionFunctor (P₀) (A ⧸ G.I)
  let e := Over.homMk (U := Over.mk (D.affine.fromSpec ≫ f))
    (V := Over.mk (C.affine.fromSpec ≫ f)) (specMap a) (specMap_over a)
  let k := Over.homMk (U := Over.mk (C.affine.fromSpec ≫ f)) (V := Over.mk f) C.affine.fromSpec rfl
  have t : L.map k = adamsMap C.affine.fromSpec p N f := (adamsMap_eq p N f C.affine.fromSpec).symm
  refine (congrArg (move p N a ≫ ·) t.symm).trans ?_
  refine Eq.trans ?_ (adamsMap_eq p N f D.affine.fromSpec).symm
  exact (L.map_comp e k).symm.trans (congrArg L.map (spec_square a))

end Masullo.ADIV.PrimeComparison.MarkedDescent
