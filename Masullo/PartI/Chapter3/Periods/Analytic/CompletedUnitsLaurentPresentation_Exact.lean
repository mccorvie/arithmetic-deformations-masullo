module

public import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation_Charts

/-!
# When the Laurent lifting problem is represented by a small envelope

Paper: BS Theorem 17.2, pp. 118–119. For exact ordinary lists we get
representability from BS Lemma 16.10. The key point is that each rank-one
variable is already invertible in the small envelope, by residue Frobenius.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Opposite TauCeti TauCeti.Perfectoid
open KummerTorus EtaleKummerTower EnlargedKummer PeriodChart
open scoped NormedField Valued nonZeroDivisors Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {R : smoothZ.FullSubcategory} (F : VerySmallFrame R.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "B" => QBase.period c
local notation "L" => completedPresentation (QBase.period c) F s

/-- Rank-one lifts of residue units are units in any q-test.
Frobenius takes the q-PD ideal into the prism ideal. -/
theorem isUnit_of_rankOne_residue {A : QBase p} (Y : QTest A)
    (x : Y.U.right.obj.carrier) (hd : DeltaRing.delta p.val x = 0)
    (hu : IsUnit (Ideal.Quotient.mk Y.J x)) : IsUnit x := by
  have h := hu.map (Y.residuePhi A)
  rw [QTest.residuePhi_mk] at h
  have := isLocalHom_of_le_jacobson Y.U.right.obj.prism.ideal_le_jacobson
  apply (isUnit_pow_iff p.property.ne_zero).mp
  have e : DeltaRing.frobenius p.val _ x = x ^ p.val := by
    rw [← sub_eq_zero, DeltaRing.frobenius_sub_pow, hd, mul_zero]
  rw [← e]
  exact IsUnit.of_map (Ideal.Quotient.mk Y.U.right.obj.prism.ideal) _ h

variable (a : OrdinaryCoordinates c F s) {m : SimplexCategory}
  {Y : ((qPoints (.period c)).obj (op R)).Elements}

/-- Exact polynomial lifts extend uniquely to the inverse variables. -/
@[expose] def polynomialToLaurent (y : QLifts B R (exactPolynomial c F s a) m Y) :
    LaurentLifts L m Y where
  x := y.x
  unit i j := by
    apply isUnit_of_rankOne_residue Y.obj _ (y.delta i j)
    let f := qPointHom B (R := R) (E := Y.obj) Y.val
    have e := (y.reduce i j).trans (congrArg f (exactPolynomial_coord c F s a j))
    exact (congrArg IsUnit e).mpr ((s.val.equivFin.symm j).val.isUnit.map f)
  delta := y.delta
  reduce i j := (y.reduce i j).trans (congrArg (qPointHom B (R := R) (E := Y.obj) Y.val)
    (exactPolynomial_coord c F s a j))

/-- The two pointed lifting problems agree in every degree. -/
@[expose] def exactLiftEquiv :
    QLifts B R (exactPolynomial c F s a) m Y ≃ LaurentLifts L m Y where
  toFun := polynomialToLaurent c F s a
  invFun y :=
    { x := y.x
      delta := y.delta
      reduce := fun i j => (y.reduce i j).trans (congrArg (qPointHom B (R := R) (E := Y.obj) Y.val)
        (exactPolynomial_coord c F s a j).symm) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- A representing Laurent envelope, on the nose on the polynomial test. -/
@[expose] def exactLaurentEnvelope (D : SmallEnvelope B R (exactPolynomial c F s a) m) :
    LaurentEnvelope L m where
  test := D.test
  residue := D.residue
  lift := polynomialToLaurent c F s a D.lift
  universal Y y := by
    exact D.universal Y ((exactLiftEquiv c F s a).symm y)

/-- The ordinary small-envelope existence input suffices for this list. -/
theorem exactLaurent_exists (a₀ : OrdinaryCoordinates c F s) (n : SimplexCategory) :
    Nonempty (LaurentEnvelope L n) :=
  ⟨exactLaurentEnvelope c F s a₀ (chosenSmall c (exactPolynomial c F s a₀) n)⟩

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

/-- The degree-zero map defining the Koszul comparison is exactly the
identity-vertex component of the Laurent comparison. -/
theorem exactLaurent_muZero (D : SmallEnvelope B R (exactPolynomial c F s a) ⦋0⦌) :
    laurentMu c F s (exactLaurentEnvelope c F s a D) (fun _ => 1) =
      muZero D (exactLifts c F s a) := by
  apply muZero_unique
  intro i j
  have h := laurentMu_X c F s (exactLaurentEnvelope c F s a D) (fun _ => 1) i j
  rw [wittAction_one] at h
  exact h

end Masullo.Foundations.PrismaticSite.AOmega
