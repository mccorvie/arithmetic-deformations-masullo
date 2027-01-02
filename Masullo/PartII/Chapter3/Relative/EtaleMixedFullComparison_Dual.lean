module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmoothLift_Charts
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import TauCeti.RingTheory.DividedPowers.PDFiltration

/-!
# The two infinitesimal vertices on the étale base
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory AlgebraicGeometry Crystalline DividedPowers
open Masullo.PartII.Chapter2 (Chart)
open SpecialDiagonal SmoothLift
open scoped Simplicial Pointwise

universe u

variable {B R : Type u} [CommRing B] [CommRing R] [Algebra B R]

/-- Paper: Complete II.3.5.2.2, p. 190. The two vertices x and x + εv(x). -/
@[expose] def vertex (v : Derivation B R R) (i : Fin 2) : R →+* DualNumber R :=
  let d : Derivation B R R := if i = 0 then 0 else v
  { toFun x := ⟨x, d x⟩
    map_zero' := TrivSqZeroExt.ext rfl (map_zero d)
    map_one' := TrivSqZeroExt.ext rfl d.map_one_eq_zero
    map_add' x y := TrivSqZeroExt.ext rfl (map_add d x y)
    map_mul' x y := TrivSqZeroExt.ext rfl (by
      change d (x*y) = x • d y + MulOpposite.op y • d x
      rw [op_smul_eq_smul, d.leibniz]) }

theorem vertex_fst (v : Derivation B R R) (i : Fin 2) (x : R) :
    (vertex v i x).fst = x := rfl

theorem vertex_constants (v : Derivation B R R) (i : Fin 2) (x : B) :
    vertex v i (algebraMap B R x) = TrivSqZeroExt.inl (algebraMap B R x) :=
  TrivSqZeroExt.ext rfl (Derivation.map_algebraMap (if i = 0 then 0 else v) x)

theorem vertex_difference (v : Derivation B R R) (x : R) :
    vertex v 1 x - vertex v 0 x = TrivSqZeroExt.inr (v x) := by
  apply TrivSqZeroExt.ext
  · exact sub_self x
  · change (if (1 : Fin 2) = 0 then (0 : Derivation B R R) else v) x - (0 : R) = v x
    rw [ite_eq_right one_ne_zero, sub_zero]

theorem square_zero (R : Type u) [CommRing R] : TrivSqZeroExt.kerIdeal R R ^ 2 = 0 :=
  (TrivSqZeroExt.kerIdeal_sq R R).trans Ideal.zero_eq_bot.symm

/-- The divided power ring with trivial higher divided powers on ε. -/
@[expose] def dualTarget (R : Type u) [CommRing R] : DividedPowerRing.{u} := by
  classical
  exact DividedPowerRing.of (DualNumber R) (TrivSqZeroExt.kerIdeal R R)
    (DividedPowers.OfSquareZero.dividedPowers (square_zero R))

theorem dual_order (R : Type u) [CommRing R] : order (dualTarget R) 2 = ⊥ := by
  classical
  change (2 : DualNumber R) •
    (DividedPowers.OfSquareZero.dividedPowers (square_zero R)).pdFiltration 2 = ⊥
  rw [DividedPowers.OfSquareZero.pdFiltration_eq_bot (square_zero R) le_rfl, Submodule.smul_bot']

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
