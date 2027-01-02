module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TestChart

/-! Complete II.3.8.4.1. Restriction of the coefficient diagram to
the universal Čech terms recovers every given Laurent presentation. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Global
open CategoryTheory TauCeti PrimeComparison Coherent Choices
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {D : RelativeCech p R} {e : T}
    (L : RelativeLaurent D e)

local notation:max "O" a:arg => Completed.orbit p e (D.rings.obj a)

private def level (a : SimplexCategory) :
    L.rings.obj a ≅ (chart D ⋙ coefficients p R e).obj a :=
  let := (L.loc a).toAlgebra
  have : IsLocalization (O a) (L.rings.obj a) := L.localizes a
  (IsLocalization.algEquiv (O a) (L.rings.obj a)
    (Localization (O a))).toRingEquiv.toCommRingCatIso

private theorem level_loc (a : SimplexCategory) (x : D.rings.obj a) :
    (level L a).hom.hom (L.loc a x) = (canonical (D.point a) e).loc x := by
  let := (L.loc a).toAlgebra
  have : IsLocalization (O a) (L.rings.obj a) := L.localizes a
  exact (IsLocalization.algEquiv (O a) (L.rings.obj a) (Localization (O a))).commutes x

/-- The Laurent rings identify with the values of the orbit localization
on the representing objects, compatibly with every simplex operator. -/
public def orbitIso : L.rings ≅ chart D ⋙ coefficients p R e :=
  NatIso.ofComponents (level L) fun {a b} θ ↦ by
    apply CommRingCat.hom_ext
    let := (L.loc a).toAlgebra
    have : IsLocalization (O a) (L.rings.obj a) := L.localizes a
    refine IsLocalization.ringHom_ext (S := L.rings.obj a) (O a) (RingHom.ext fun x ↦ ?_)
    change (level L b).hom.hom ((L.rings.map θ).hom (L.loc a x)) =
      changeRing (p := p) e (D.rings.map θ) ((level L a).hom.hom (L.loc a x))
    rw [L.natural, level_loc, level_loc, changeRing_loc]

/-- The comparison matches the endomorphisms before taking any reductions. -/
public theorem orbitIso_comm :
    L.frob ≫ (orbitIso L).hom = (orbitIso L).hom ≫
      Functor.whiskerLeft (chart D) (operation p R e) := by
  refine NatTrans.ext (funext fun a ↦ CommRingCat.hom_ext ?_)
  let := (L.loc a).toAlgebra
  have : IsLocalization (O a) (L.rings.obj a) := L.localizes a
  refine IsLocalization.ringHom_ext (S := L.rings.obj a) (O a) (RingHom.ext fun x ↦ ?_)
  change (level L a).hom.hom ((L.frob.app a).hom (L.loc a x)) =
    (canonical (D.point a) e).frob ((level L a).hom.hom (L.loc a x))
  rw [L.frob_loc, level_loc, level_loc]
  exact ((canonical (D.point a) e).comm x).symm

/-- On integral elements the orbit comparison is the canonical localization map. -/
public theorem orbitIso_loc (a : SimplexCategory) (x : D.rings.obj a) :
    ((orbitIso L).hom.app a).hom (L.loc a x) = (canonical (D.point a) e).loc x := by
  exact level_loc L a x

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Global
