module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTestEvaluation_Frobenius
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTestEvaluation_Algebra
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineDiagonalFrobenius

/-!
# Frobenius on the marked evaluations

Paper: Complete Theorem II.3.8.2.1, pp. 208–209, display (II.3.8.2.3).
The δ-structure on the integral points determines the action on the
quotient tests by surjectivity. On the completed PD envelopes this gives
the coefficient Frobenius and the power substitution on variables.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked.MarkedFamily

open CategoryTheory AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimewiseComparisonUncompleted
open Prismatic CrystallineFlatAlgebra

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G}

local notation "𝐏" => completedBP p N
local notation "𝐐" => crystallineBP p N
local notation "Y" => adamsOver p N f
local notation "Z" => twistedTarget f p N
local notation "L" => DiagonalChart f × SimplexCategory

section Identification

private theorem inversePhi (t : TestIdentification f N p) (T : FixedSpaceTest f N p)
    (x : (deltaRings 𝐏 Y).obj (t.equivalence.inverse.obj T)) :
    ((Iso.inverseCompIso t.ringIso).hom.app T).hom
        (testPhi (t.equivalence.inverse.obj T) x) =
      @DeltaRing.frobenius p.val T.ring _ _ T.delta
        (((Iso.inverseCompIso t.ringIso).hom.app T).hom x) := by
  let := T.delta
  let V := t.equivalence.inverse.obj T
  let g := t.equivalence.counitIso.hom.app T
  erw [Iso.inverseCompIso_hom_app t.ringIso T]
  change g.ring.hom ((t.ringIso.hom.app V).hom (DeltaRing.frobenius p.val
    ((toUnder 𝐏 Y).obj V).right.obj.carrier x)) = _
  erw [DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast, t.delta,
    map_add, map_pow, map_mul, map_natCast, g.delta, DeltaRing.frobenius_apply]
  rfl

end Identification

variable [Smooth f] (M : MarkedFamily p N f)

/-- Both the ring identification and the counit of the equivalence of test
categories preserve the δ-structure. -/
theorem adamsTestsIso_phi (i : L) (x : (M.adamsTests ⋙ deltaRings 𝐏 Y).obj i) :
    (M.adamsTestsIso.hom.app i).hom (testPhi (M.adamsTests.obj i) x) =
      @DeltaRing.frobenius p.val (M.algebras.obj i) _ _ ((M.diagram i.1).point i.2).delta
        ((M.adamsTestsIso.hom.app i).hom x) :=
  inversePhi (chosenTestIdentification f N p) (M.fixedTests.obj i) x

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Frobenius on the actual
twisted tests corresponds to the descended marked Frobenius. -/
theorem twistedTestsIso_phi (i : L) (x : (M.twistedTests ⋙ deltaRings 𝐐 Z).obj i) :
    (M.twistedTestsIso.hom.app i).hom (testPhi (M.twistedTests.obj i) x) =
      markedPhi (M.diagram i.1) i.2 ((M.twistedTestsIso.hom.app i).hom x) := by
  obtain ⟨y, rfl⟩ := M.quotientArrows_surjective i x
  let q := (M.quotientArrows.app i).right.hom
  refine (congrArg (M.quotientTestsIso.hom.app i).hom (q.map_frobenius y).symm).trans ?_
  refine (M.quotientTestsIso_apply i (testPhi (M.adamsTests.obj i) y)).trans ?_
  refine (congrArg (markedClass (M.diagram i.1) i.2) (M.adamsTestsIso_phi i y)).trans ?_
  refine (markedPhi_class (M.diagram i.1) i.2 _).symm.trans ?_
  exact congrArg (markedPhi (M.diagram i.1) i.2) (M.quotientTestsIso_apply i y).symm

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The composite identification
intertwines the test Frobenius with Frobenius on the completed PD envelope. -/
theorem twistedTests_fibreIso_phi (i : L) (x : (M.twistedTests ⋙ deltaRings 𝐐 Z).obj i) :
    (M.fibreIso.hom.app i).hom
        ((M.twistedTestsIso.hom.app i).hom (testPhi (M.twistedTests.obj i) x)) =
      diagonalPhi p N i.1 i.2.len
        ((M.fibreIso.hom.app i).hom ((M.twistedTestsIso.hom.app i).hom x)) := by
  rw [twistedTestsIso_phi, fibreIso_phi]

local notation "d" => indexDown (L)
local notation "E" => deltaRings 𝐐 Z
local notation "𝒟" => replacement (d ⋙ completedPDAlgebras p N f)

/-- Evaluation with coefficients identified with the completed ordinary
PD envelopes on each chart and simplex. -/
@[expose] def pdEvaluation : replacement E ⟶ 𝒟 :=
  M.quotientEvaluation ≫ (replacementMapIso (Functor.isoWhiskerLeft (d) M.fibreIso)).hom

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. On every string the image of
the Frobenius of a cochain is the diagonal Frobenius of its evaluation. -/
theorem pdEvaluation_phi (a : SimplexCategory) (x : (replacement E).obj a)
    (s : Fin (a.len + 1) ⥤ AsSmall.{u+1} (L)) :
    let i := (d).obj (s.obj (Fin.last a.len))
    (M.pdEvaluation.app a).hom
        (((stringPhi (𝟭 (Site 𝐐 Z)ᵒᵖ)).app a).hom x) s =
      diagonalPhi p N i.1 i.2.len ((M.pdEvaluation.app a).hom x s) := by
  intro i
  exact M.twistedTests_fibreIso_phi i (x (s ⋙ d ⋙ M.twistedTests))

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked.MarkedFamily
