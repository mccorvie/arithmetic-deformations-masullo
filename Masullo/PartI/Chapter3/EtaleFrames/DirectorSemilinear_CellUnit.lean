module

public import Masullo.PartI.Chapter3.EtaleFrames.DirectorSemilinear_CellTransport
public import Masullo.PartI.Chapter1.TaylorModel.Totalization.WeightUnit

/-!
# Transport preserves the unit at the empty set
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.AlgebraScalar.CellScalar

open CategoryTheory HomologicalComplex
open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted Cell
attribute [local instance] FintypeCat.fintype

variable {R S : CommRingCat.{0}} (φ : R →+* S) (o : Orders)

local notation "UC" t:max => Functor.mapHomologicalComplex (ModuleCat.restrictScalars t) (ComplexShape.up ℤ)
local notation "Δ" => SimplexCategory
local notation "cf" I:max => SimplexWeights.coefficients I
/-- The empty index as an object of the finite-set category, with the
same enumeration as the weights. -/
@[expose] def empty : FintypeCat.{0} := FintypeCat.of (Fin 0)
local notation "ε" => empty
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)

theorem move_unit {X : Δ ⥤ ChainAlgebra R} {Y : Δ ⥤ ChainAlgebra S}
    (u : X ⋙ cf ε ⟶ (Y ⋙ cf ε) ⋙ UC φ)
    (h : ∀ a, (u.app a).f 0 (X.obj a).unit = (Y.obj a).unit) :
    move φ (o ε) u 0 ((diagram R o).unit X) = (diagram S o).unit Y := by
  refine CochainComplex.HomComplex.Cochain.ext _ _ fun i j e => ?_
  subst j
  by_cases hi : 0 < i
  · have := diagram_bounded S o ε
    exact ((diagram S o).K ε |>.isZero_of_isStrictlyLE 0 i hi).eq_of_src _ _
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
  apply cellWeight_hom_ext S (o ε)
  intro a x
  have hn : n = 0 := by
    let _ : IsEmpty ε := inferInstanceAs (IsEmpty (Fin 0))
    have e' := x.1.property
    simpa only [Finset.univ_eq_empty, Finset.sum_empty] using e'.symm
  subst n
  let z : Cells ε a 0 := x
  change projection (cellWeight S (o ε)) (Y ⋙ cf ε) 0 0 0 rfl a
      (move φ (o ε) u 0 ((diagram R o).unit X)) (cellWeightGen S (o ε) z) =
    projection ((diagram S o).K ε) (Y ⋙ cf ε) 0 0 0 rfl a ((diagram S o).unit Y)
      (cellWeightGen S (o ε) z)
  have ev (B : CommRingCat.{0}) (Z : Δ ⥤ ChainAlgebra B) :
      projection (cellWeight B (o ε)) (Z ⋙ cf ε) 0 0 0 rfl a ((diagram B o).unit Z)
        (cellWeightGen B (o ε) z) = (Z.obj a).unit := by
    refine ((diagram B o).projection_unit Z a _).trans ?_
    exact (congrArg (fun t : B => t • (Z.obj a).unit)
      (weightAugmentation_gen B (o ε) z)).trans (one_smul B _)
  refine Eq.trans ?_ (ev S Y).symm
  have hz : (incl φ (o ε) 0).app a (cellWeightGen R (o ε) z) = cellWeightGen S (o ε) z :=
    incl_gen φ (o ε) z
  rw [← hz]
  exact (move_apply φ (o ε) u 0 ((diagram R o).unit X) 0 0 rfl a (cellWeightGen R (o ε) z)).trans
    ((congrArg ((u.app a).f 0) (ev R X)).trans (h a))

end Masullo.Complete.EInfinity.AlgebraScalar.CellScalar
