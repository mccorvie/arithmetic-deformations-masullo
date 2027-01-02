module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodImage_DirectSum
public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction_Replacement

/-!
# The individual rows of the injection bar

Paper: Complete I.3.5.3.1, pp. 102–103. The coproduct over flags uses all possible initial objects.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

open Masullo.ADII.Higher InjectionBar AlgebraicTopology Opposite
open scoped Simplicial

variable {R : CommRingCat.{0}} {A B D : ChainAlgebra R}
local notation "Z" => ComplexShape.up ℤ

/-- A homogeneous piece of the row is a direct sum over flags. -/
def rowSum (A : ChainAlgebra R) (s : SimplexCategory) (n : ℤ) :
    (row A s).X n ≅ ∐ fun F : Flag s => (A.level F.start).X n :=
  PreservesCoproduct.iso (eval (ModuleCat.{0} R) Z n) (fun F : Flag s => A.level F.start)

theorem rowSum_put (A : ChainAlgebra R) {s : SimplexCategory} (n : ℤ) (F : Flag s) :
    put (rowSum A s n) F = (ι A F).f n := by
  unfold put rowSum
  rw [PreservesCoproduct.iso_inv]
  exact ι_comp_sigmaComparison (eval (ModuleCat.{0} R) Z n) (fun F : Flag s => A.level F.start) F

theorem rowSum_natural (f : A ⟶ B) {s : SimplexCategory} (n : ℤ) (F : Flag s) :
    put (rowSum A s n) F ≫ (rowMap f s).f n =
      (f.app F.start).f n ≫ put (rowSum B s n) F := by
  rw [rowSum_put, rowSum_put]
  exact congrArg (fun x => x.f n) (ι_rowMap f F)

theorem row_detect {f : A ⟶ B} {π : A ⟶ D} {r : R} (s : SimplexCategory) (n : ℤ)
    (h : ∀ I, Detect r ((f.app I).f n) ((π.app I).f n)) :
    Detect r ((rowMap f s).f n) ((rowMap π s).f n) :=
  Detect.directSum (rowSum A s n) (rowSum B s n) (rowSum D s n)
    (g := fun F => (f.app F.start).f n) (q := fun F => (π.app F.start).f n)
    (rowSum_natural f n) (rowSum_natural π n) (fun F => h F.start)

theorem row_onto {π : A ⟶ D} (s : SimplexCategory) (n : ℤ)
    (h : ∀ I, Function.Surjective ((π.app I).f n).hom) :
    Function.Surjective ((rowMap π s).f n).hom := by
  apply surjective_of_summands (rowSum D s n)
  intro F z
  obtain ⟨y,rfl⟩ := h F.start z
  exact ⟨(put (rowSum A s n) F).hom y, ConcreteCategory.congr_hom (rowSum_natural π n F) y⟩

theorem row_lift {π : A ⟶ D} (s : SimplexCategory) (n : ℤ)
    (h : ∀ I, LiftBoundaries ((π.app I).f n) ((D.level I).d n (n+1))) :
    LiftBoundaries ((rowMap π s).f n) ((row D s).d n (n+1)) := by
  apply LiftBoundaries.of_summands (rowSum D s n)
  intro F z
  obtain ⟨y,hy⟩ := h F.start z
  refine ⟨(ι A F).f n y, ?_⟩
  have he := ConcreteCategory.congr_hom (congrArg (fun x => x.f n) (ι_rowMap π F)) y
  rw [rowSum_put]
  exact (congrArg ((row D s).d n (n+1)).hom he).trans <|
    (ConcreteCategory.congr_hom ((ι D F).comm n (n+1)) _).trans <|
    (congrArg ((ι D F).f (n+1)).hom hy).trans
      (ConcreteCategory.congr_hom ((ι D F).comm n (n+1)) z).symm

end Masullo.Complete.EInfinity.BEDecalage.Residue
