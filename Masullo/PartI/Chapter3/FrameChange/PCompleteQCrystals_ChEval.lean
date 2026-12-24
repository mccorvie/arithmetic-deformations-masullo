module

public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChMixed_Site

/-!
# Evaluation of Chatzistamatiou crystals on toric lifts

Paper: Complete Lemma I.3.5.6.2, p. 110. Clause c2.
-/

public section
noncomputable section

namespace Masullo.ADII.Scholze.PComplete.Ch

open CategoryTheory Opposite
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise

local notation "B(" T ")" => QPDTest.ring (Test.pair T)

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. Clause c2. Evaluation of an
associated Chatzistamatiou crystal in any second frame is finite projective. -/
theorem chEvaluation_finite_projective {p : Nat.Primes} {R : Type} [CommRing R]
    {d e : ℕ} {F : ZFrame d R} {G : ZFrame e R} {X : QObj F}
    (A : ChAssociated p X) (L : Lift p G) :
    Module.Finite B(L.T) (chValue A.crystal (Lift.chTest L)) ∧
      Module.Projective B(L.T) (chValue A.crystal (Lift.chTest L)) :=
  A.crystal.property.2 (op (op (Lift.chTest L)))

end Masullo.ADII.Scholze.PComplete.Ch
