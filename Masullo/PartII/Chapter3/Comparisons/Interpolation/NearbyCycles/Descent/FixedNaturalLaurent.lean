module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalChart

/-! Complete II.3.8.4.1, p. 211. The restriction square on the original Laurent diagrams. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u

open Coherent
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R B : CommAlgCat.{u} (T ⧸ H)} {e : T}
    {D : RelativeCech p R} {E : RelativeCech p B}
    (f : R ⟶ B) (a : chart D ⟶ chart E ⋙ forgetMark f)


/-- Change the universal chart before passing to perfect terms. -/
@[expose] def laurentMap (L : RelativeLaurent D e) (K : RelativeLaurent E e) : L.rings ⟶ K.rings :=
  (Global.orbitIso L).hom ≫ Functor.whiskerRight a (coefficients p R e) ≫
    (Global.orbitIso K).inv

theorem laurent_comm (L : RelativeLaurent D e) (K : RelativeLaurent E e) : L.frob ≫ laurentMap f a L K = laurentMap f a L K ≫ K.frob := by
  have h : Functor.whiskerLeft (chart D) (operation p R e) ≫
      Functor.whiskerRight a (coefficients p R e) =
    Functor.whiskerRight a (coefficients p R e) ≫
      Functor.whiskerLeft (chart E) (operation p B e) :=
    NatTrans.ext (funext fun i ↦ ((operation p R e).naturality (a.app i)).symm)
  unfold laurentMap
  apply (cancel_mono (Global.orbitIso K).hom).mp
  erw [assoc, assoc, assoc, Iso.inv_hom_id, comp_id, assoc, assoc, assoc,
    Global.orbitIso_comm, Iso.inv_hom_id_assoc, ← assoc, Global.orbitIso_comm,
    assoc, h]

/-- The same change on the perfected chart. -/
@[expose] def perfectMap (he : H = Ideal.span {e}) : Reflection.rings he D ⟶ Reflection.rings he E :=
  Functor.whiskerRight (testLift f he a) (LiftConstants.laurentDiagram p R e)

theorem perfect_comm (he : H = Ideal.span {e}) :
    Reflection.action he D ≫ perfectMap f a he =
      perfectMap f a he ≫ Reflection.action he E :=
  NatTrans.ext (funext fun i ↦
    ((LiftConstants.testAction p R e).naturality ((testLift f he a).app i)).symm)

theorem laurent_square (he : H = Ideal.span {e}) (L : RelativeLaurent D e) (K : RelativeLaurent E e) :
    laurentMap f a L K ≫ Reflection.comparison he K =
      Reflection.comparison he L ≫ perfectMap f a he := by
  unfold laurentMap Reflection.comparison
  erw [assoc, assoc, Iso.inv_hom_id_assoc, assoc]
  congr 1
  have h := congrArg (fun t ↦ Functor.whiskerRight t (coefficients p R e))
    (perfectLift_square f he a)
  erw [Functor.whiskerRight_comp, Functor.whiskerRight_comp] at h
  exact h.symm

/-- Restriction of the original integral fixed points. -/
@[expose] def laurentRestriction (L : RelativeLaurent D e) (K : RelativeLaurent E e) : Choices.fixedObject L.frob ⟶ Choices.fixedObject K.frob :=
  Choices.induced _ _ _ (laurent_comm f a L K)

theorem specialization_square (he : H = Ideal.span {e}) (L : RelativeLaurent D e) (K : RelativeLaurent E e) :
    laurentRestriction f a L K ≫ Reflection.toPerfect he K =
      Reflection.toPerfect he L ≫ Choices.induced _ _ _ (perfect_comm f a he) := by
  unfold laurentRestriction Reflection.toPerfect
  rw [Choices.induced_comp, Choices.induced_comp]
  congr 1
  exact laurent_square f a he L K

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
