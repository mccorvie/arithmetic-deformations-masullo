module

public import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Embedding
public import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Model
public import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Witt

/-!
# The framed étale Kummer tower

Complete I.3.5.3.1, p. 102, via BS Theorem 17.2, pp. 117–118,
and BMS Theorem 9.4(iii), p. 70.

For a very small frame F take d = F.d and g = F.torus. The towers use
just the étale coordinates, with no roots of additional generating units.
The same construction accepts any map g from the integral Laurent ring,
with étaleness used for regularity and perfectoidness.

* `Stage(p, c, d, g, n)` and `Limit(p, c, d, g)` are the p-completions of
  Aₙ ⊗[ℤ[T±]] R and A∞ ⊗[ℤ[T±]] R. Use the underlying natural number
  for p. The maps `toric` and `functions` are the structural maps and
  `step` and `intoLimit` are the transition maps.
* `groundEquiv` and `modelEquiv` identify stage zero with the completed
  scalar extension to O. Thus the left factor in `stageReduction` and
  `limitReduction` is the reduction of the period model. The base is
  the group algebra of the integral exponent lattice over O/pᵏ.
  `groundReduction` computes that left factor. For the original R/pᵏ
  use `stageReductionOverInt` and `limitReductionOverInt`.
* `stageBasis`, `stageFiniteFree`, `integral`, `tateLimit` and
  `genericTorsor` give the algebraic and analytic properties.
* `continuousLimit`, `wittAction_scalars`, `linearAction` and `coordinates`
  give the continuous action and its equations on Witt vectors.
* `mapChart` is functorial for a commuting triangle over the Laurent
  ring. Use `restrictionEquiv` for any level, `principal_formal` and
  `principal_generic` for compatibility with the period model.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EtaleKummerTower

open Ideal KummerTorus TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open CategoryTheory

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "U" => Limit(q, c, VerySmallFrame.d F, VerySmallFrame.torus F)

/-- A nonzero period model supplies the nonunit instance for the tilt. -/
theorem modelNonunit [Nontrivial Model] : Fact ¬IsUnit (q : U) := by
  have : Nontrivial Stage(q, c, F.d, F.torus, 0) :=
    (modelEquiv c F.d E F.torus).symm.injective.nontrivial
  have := limit_nontrivial c F.d F.torus F.torus_etale
  exact limitNonunit c F.d F.torus

/-- Paper: Complete I.3.5.3.1, p. 102, via BS Theorem 17.2, p. 119.
The positive generators give the q-scaling on the rank-one lifts of
the chosen frame, with the period parameter q = [ε]. -/
theorem frameCoordinates [Nontrivial Model] (i j : Fin F.d) :
    letI := modelNonunit c F
    letI := (scalars c F.d F.torus).toAlgebra
    let x := teich c F.d F.torus i
    DeltaRing.delta q x = 0 ∧
    WittVector.fontaineTheta U q x =
      functions q (limitMap c F.d) F.torus (F.x (MvPolynomial.X i)) ∧
    linearAction c F.d F.torus (direction c F.d j) x =
      if i = j then scalars c F.d F.torus (QBase.period c).q * x else x := by
  let := modelNonunit c F
  let := (scalars c F.d F.torus).toAlgebra
  refine ⟨delta_teich c F.d F.torus i, ?_, ?_⟩
  · rw [theta_teich, coordinate_zero, F.torus_apply]
  · rw [linearAction_apply]
    exact coordinates c F.d F.torus i j

end Masullo.Foundations.PrismaticSite.EtaleKummerTower
