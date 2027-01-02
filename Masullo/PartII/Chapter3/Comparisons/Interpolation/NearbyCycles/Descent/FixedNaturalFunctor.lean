module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalAffine
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalCompose

/-! Complete II.3.8.4.1, p. 211. Functoriality and independence of the target chart. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


open Coherent ArtinSchreier
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {R B : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}
    {D : RelativeCech p R} {E : RelativeCech p B}
local notation "red" => FiniteFixed.derivedReduction

variable {C : CommAlgCat.{u} (T ⧸ P.ideal)} {F : RelativeCech p C}
    (f : R ⟶ B) (g : B ⟶ C)

/-- The restriction carries the actual family of units to the target unit. -/
theorem markedRestriction_one (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (L : RelativeLaurent D e) (K : RelativeLaurent E e)
    (W : Model p R e) (Z : Model p B e) (r : ℕ) :
    (red (p.val ^ r)).map (markedOne W) ≫ markedRestriction P f E he hp r =
      (red (p.val ^ r)).map (markedOne Z) := by
  let a := chartLift f D E
  have h : fixedOne L.frob ≫ laurentRestriction f a L K = fixedOne K.frob :=
    fixedOne_natural _ _ _ (laurent_comm f a L K)
  rw [← toMarked_one he L W, Functor.map_comp, assoc, ← toMarked_natural P he hp f a L K,
    ← assoc, ← Functor.map_comp, h, ← Functor.map_comp, toMarked_one]

variable [Algebra.Smooth (T ⧸ P.ideal) R]

theorem markedRestriction_id (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (L : RelativeLaurent D e)
    (r : ℕ) : markedRestriction P (𝟙 R) D he hp r = 𝟙 _ := by
  have := toMarked_iso P he hb hp L r
  apply (cancel_epi ((red (p.val ^ r)).map (toMarked he L))).mp
  rw [← toMarked_natural P he hp _ (identityChart D) L L, laurentRestriction_id,
    CategoryTheory.Functor.map_id, id_comp, comp_id]

theorem markedRestriction_comp (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (L : RelativeLaurent D e) (K : RelativeLaurent E e) (N : RelativeLaurent F e) (r : ℕ) :
    markedRestriction P f E he hp r ≫ markedRestriction P g F he hp r =
      markedRestriction P (f ≫ g) F he hp r := by
  let a := chartLift f D E
  let b := chartLift g E F
  have := toMarked_iso P he hb hp L r
  apply (cancel_epi ((red (p.val ^ r)).map (toMarked he L))).mp
  rw [← assoc, ← toMarked_natural P he hp _ a L K, assoc, ← toMarked_natural P he hp _ b K N,
    ← assoc, ← Functor.map_comp, laurentRestriction_comp, toMarked_natural]

/-- For smooth source and target the restriction is independent of both
presentations. Its definition already avoids a source presentation. -/
theorem markedRestriction_independent [Algebra.Smooth (T ⧸ P.ideal) B]
    (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) {U : RelativeCech p B}
    (L : RelativeLaurent D e) (K : RelativeLaurent E e) (N : RelativeLaurent U e) (r : ℕ) :
    markedRestriction P f E he hp r = markedRestriction P f U he hp r := by
  have h := markedRestriction_comp P f (𝟙 B) he hb hp L K N r
  rw [markedRestriction_id P he hb hp N, comp_id, comp_id] at h
  exact h

theorem valueMap_independent [Algebra.Smooth (T ⧸ P.ideal) B]
    (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (L : RelativeLaurent D e) (K : RelativeLaurent E e) (r : ℕ)
    (a b : chart D ⟶ chart E ⋙ forgetMark f) :
    valueMap _ _ _ (laurent_comm f a L K) (p.val ^ r) =
      valueMap _ _ _ (laurent_comm f b L K) (p.val ^ r) := by
  apply (cancel_epi (affine P he hb hp L r).hom).mp
  exact (affine_natural P he hb hp f a L K r).symm.trans (affine_natural P he hb hp f b L K r)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
