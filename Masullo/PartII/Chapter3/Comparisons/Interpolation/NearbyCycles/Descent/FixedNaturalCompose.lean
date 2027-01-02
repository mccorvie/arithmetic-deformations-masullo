module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalLaurent

/-! Complete II.3.8.4.1, p. 211. Identity and composition on the integral Laurent charts. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


open Coherent
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R B C : CommAlgCat.{u} (T ⧸ H)} {e : T}
    {D : RelativeCech p R} {E : RelativeCech p B} {F : RelativeCech p C}
    (f : R ⟶ B) (g : B ⟶ C)
    (a : chart D ⟶ chart E ⋙ forgetMark f) (b : chart E ⟶ chart F ⋙ forgetMark g)

/-- Lift the identity using the unchanged marking. -/
@[expose] def identityChart (D : RelativeCech p R) :
    chart D ⟶ chart D ⋙ forgetMark (𝟙 R) :=
  𝟙 (chart D)

/-- The composite chart uses the composite of the underlying prism maps. -/
@[expose] def composeChart : chart D ⟶ chart F ⋙ forgetMark (f ≫ g) :=
  a ≫ Functor.whiskerRight b (forgetMark f)

variable (L : RelativeLaurent D e) (K : RelativeLaurent E e) (N : RelativeLaurent F e)

theorem laurentMap_id : laurentMap (𝟙 R) (identityChart D) L L = 𝟙 _ := by
  have h : Functor.whiskerRight (identityChart D) (coefficients p R e) =
      𝟙 (chart D ⋙ coefficients p R e) :=
    NatTrans.ext (funext fun i ↦ (coefficients p R e).map_id ((chart D).obj i))
  unfold laurentMap
  erw [h, id_comp, Iso.hom_inv_id]

theorem laurentMap_comp :
    laurentMap f a L K ≫ laurentMap g b K N =
      laurentMap (f ≫ g) (composeChart f g a b) L N := by
  have h : Functor.whiskerRight (composeChart f g a b) (coefficients p R e) =
      Functor.whiskerRight a (coefficients p R e) ≫
        Functor.whiskerRight b (coefficients p B e) :=
    NatTrans.ext (funext fun i ↦ (coefficients p R e).map_comp (a.app i)
      ((forgetMark f).map (b.app i)))
  unfold laurentMap
  erw [assoc, assoc, Iso.inv_hom_id_assoc, h, assoc (Functor.whiskerRight a _)]

private theorem induced_congr {X Y : CosimplicialObject CommRingCat.{u}} {v : X ⟶ X} {w : Y ⟶ Y}
    {s t : X ⟶ Y} {hs : v ≫ s = s ≫ w} {ht : v ≫ t = t ≫ w} (h : s = t) :
    Choices.induced v w s hs = Choices.induced v w t ht := by
  subst t
  rfl

theorem laurentRestriction_id : laurentRestriction (𝟙 R) (identityChart D) L L = 𝟙 _ :=
  (induced_congr (ht := by simp) (laurentMap_id L)).trans (Choices.induced_id L.frob)

theorem laurentRestriction_comp :
    laurentRestriction f a L K ≫ laurentRestriction g b K N =
      laurentRestriction (f ≫ g) (composeChart f g a b) L N := by
  unfold laurentRestriction
  rw [Choices.induced_comp]
  exact induced_congr (laurentMap_comp f g a b L K N)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
