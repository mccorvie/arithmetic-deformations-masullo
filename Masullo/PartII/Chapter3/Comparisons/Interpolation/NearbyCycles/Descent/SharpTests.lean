module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpPrism
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericFunctor
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericResidue

/-! Complete II.3.8.4.1. Multiplicative comparison with the actual
completed generic fibre on the perfect test category. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Sharp
open TauCeti CategoryTheory Coherent Reflection
universe u

/-- Incorporate the completion used by the generic étale functor. -/
public def completed {p : ℕ} {A B E : Type u} [CommRing A] [CommRing B]
    [CommRing E] [Algebra A E] {q : A →+* B}
    (X : Model p q (algebraMap B (Localization.Away (p : B))) E) :
    Model p q ((Big.toPunctured p).app (CommRingCat.of B)).hom E := by
  have := X.complete
  let i := (Big.punctured_complete p (CommRingCat.of B)).choose
  have hi := (Big.punctured_complete p (CommRingCat.of B)).choose_spec
  let e := i.toEquiv.subtypeEquiv (p := IsIdempotentElem) (q := IsIdempotentElem) (fun x => by
    change x * x = x ↔ i x * i x = i x
    rw [← map_mul, i.injective.eq_iff])
  exact {
    complete := X.complete
    perfect := X.perfect
    integral := X.integral
    reduce := X.reduce
    generic := i.toMonoidHom.comp X.generic
    extend := fun x ↦ (congrArg i (X.extend x)).trans (hi _)
    idem := X.idem.trans e
    idem_apply := fun x ↦ congrArg i (X.idem_apply x) }

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}

local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

/-- Sharp for each perfect test, with the same Laurent ring and generic
fibre as the two complexes being compared. -/
public def test (he : H = Ideal.span {e}) (X : 𝒫) :
    Model p.val (Ideal.Quotient.mk (H.map (algebraMap T X.obj.ring)))
      ((Big.toPunctured p.val).app ((Generic.perfectResidue p R).obj X)).hom (Localization (Completed.orbit p e X.obj.ring)) := by
  let := X.obj.point.delta
  have hloc : IsLocalization (Submonoid.closure (Set.range (fun n : ℕ =>
      (DeltaRing.frobenius p.val X.obj.ring)^[n] (algebraMap T X.obj.ring e))))
      (Localization (Completed.orbit p e X.obj.ring)) := Choices.orbit_localizes X.obj.point e
  apply completed
  rw [← X.obj.point.ideal_eq]
  exact prism X.obj.point.prism ⟨_, equation X.obj he⟩
    (Localization (Completed.orbit p e X.obj.ring)) X.obj.point.bounded
    (DeltaRing.isPerfect_iff.mp X.property)

section

/-- Unfold the sharp model at one test. Only its underlying prism enters the construction. -/
public theorem test_def (he : H = Ideal.span {e}) (X : 𝒫) :
    test he X = (by
      let := X.obj.point.delta
      have hloc : IsLocalization (Submonoid.closure (Set.range (fun n : ℕ =>
          (DeltaRing.frobenius p.val X.obj.ring)^[n] (algebraMap T X.obj.ring e))))
          (Localization (Completed.orbit p e X.obj.ring)) := Choices.orbit_localizes X.obj.point e
      apply completed
      rw [← X.obj.point.ideal_eq]
      exact prism X.obj.point.prism ⟨_, equation X.obj he⟩
        (Localization (Completed.orbit p e X.obj.ring)) X.obj.point.bounded
        (DeltaRing.isPerfect_iff.mp X.property)) := by rfl

end

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Sharp
