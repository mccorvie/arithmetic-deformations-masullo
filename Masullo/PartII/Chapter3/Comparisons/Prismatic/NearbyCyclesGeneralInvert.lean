module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralLimit
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicConstants_Charts
public import TauCeti.Algebra.Ring.Hom
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Integral points and inversion of the parameter
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open TensorProduct

universe u

open AdicConstants Filter

variable {A B R S W : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing S] [CommRing W]
    {p : ℕ}

local notation:max "loc" R:arg => Localization.Away (p : R)
local notation:max "j" R:arg => algebraMap R (loc R)

theorem invert_comp (p : ℕ) (g : B →+* R) (f : A →+* B) :
    invertMap p (g.comp f) = (invertMap p g).comp (invertMap p f) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : A))
  exact RingHom.ext fun a => by simp only [RingHom.comp_apply, invertMap_apply]

theorem invert_alg (f : A →+* B) :
    (invertMap p f).comp (j A) = (j B).comp f := RingHom.ext (invertMap_apply p f)

theorem invert_ext (h : IsRegular (p : B)) {x y : A →+* B} (e : invertMap p x = invertMap p y) :
    x = y := by
  have hi := (IsLocalization.Away.injective_iff_isRegular (S := loc B) (p : B)).mpr h
  exact RingHom.ext fun a => hi (by rw [← invertMap_apply, ← invertMap_apply, e])

theorem invert_surj (f : A →+* B) (h : Function.Surjective f) :
    Function.Surjective (invertMap p f) := by
  intro z
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (p : B) z
  obtain ⟨a, rfl⟩ := h b
  have hd : (j A) (p : A) ^ n ∣ (j A) a :=
    (IsLocalization.Away.algebraMap_pow_isUnit (p : A) n).dvd
  obtain ⟨r, hr⟩ := hd
  refine ⟨r, (IsLocalization.Away.algebraMap_pow_isUnit (p : B) n).mul_left_inj.mp ?_⟩
  rw [hb]
  have he := congrArg (invertMap p f) hr
  rw [invertMap_apply, map_mul, map_pow, invertMap_apply, map_natCast, mul_comm] at he
  exact he.symm

theorem integral_lift (f : A →+* B) (hf : f.IsIntegral)
    (x : A →+* R) (hR : IsIntegrallyClosedIn R (loc R)) (b : loc B →+* loc R)
    (hb : b.comp (invertMap p f) = invertMap p x) :
    ∃ y : B →+* R, y.comp f = x ∧ invertMap p y = b := by
  let c := b.comp (j B)
  have he : c.comp f = (j R).comp x := by
    dsimp only [c]
    rw [RingHom.comp_assoc, ← invert_alg, ← RingHom.comp_assoc, hb, invert_alg]
  have hi := IsIntegralClosure.algebraMap_injective R R (loc R)
  have h (t : B) : ∃ r, (j R) r = c t := by
    have ht := (hf t).map c
    rw [he] at ht
    exact IsIntegrallyClosedIn.isIntegral_iff.mp ht.of_comp
  let y := c.codRestrictOfInjective (j R) hi h
  have hy : (j R).comp y = c := c.codRestrictOfInjective_comp _ hi h
  refine ⟨y, RingHom.ext fun a => hi ((RingHom.congr_fun hy _).trans (RingHom.congr_fun he a)), ?_⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : B))
  exact (invert_alg _).trans hy

section Cells

variable [Fact p.Prime] {ι : Type u} (T : ι → Type u)
    [∀ i, CommRing (T i)] [∀ i, TauCeti.IsCell p (T i)]

theorem cell_plus (p : ℕ) [Fact p.Prime] (W : Type u) [CommRing W] [TauCeti.IsCell p W] :
    PlusRing p W := by
  have : IsDomain W := TauCeti.IsCell.toIsDomain (p := p)
  have : ValuationRing W := TauCeti.IsCell.toValuationRing (p := p)
  have hp := TauCeti.IsCell.p_ne_zero (p := p) (V := W)
  refine ⟨TauCeti.IsCell.toIsAdicComplete, IsRegular.of_ne_zero hp, ?_⟩
  exact IsIntegrallyClosedIn.of_isLocalization_of_le_nonZeroDivisors
    (powers_le_nonZeroDivisors_of_noZeroDivisors hp)

theorem cell_product_plus : PlusRing p (∀ i, T i) := by
  let D := ∀ i, T i
  have hi (i : ι) := (IsLocalization.Away.injective_iff_isRegular
    (S := loc (T i)) (p : T i)).mpr (cell_plus p (T i)).2.1
  have inj : Function.Injective (j D) := by
    intro x y e
    funext i
    apply hi i
    exact (invertMap_apply p (Pi.evalRingHom T i) x).symm.trans
      ((congrArg (invertMap p (Pi.evalRingHom T i)) e).trans (invertMap_apply _ _ _))
  refine ⟨cell_product_complete T,
    (IsLocalization.Away.injective_iff_isRegular (S := loc D) (p : D)).mp inj,
    isIntegrallyClosedIn_iff.mpr ⟨inj, ?_⟩⟩
  intro z hz
  let g (i : ι) := invertMap p (Pi.evalRingHom T i)
  have h (i : ι) : ∃ y, (j (T i)) y = g i z := by
    have := (cell_plus p (T i)).2.2
    have h := RingHom.IsIntegralElem.map (f := j D) (x := z) hz (g i)
    rw [show (g i).comp (j D) = (j (T i)).comp (Pi.evalRingHom T i) from invert_alg _] at h
    exact IsIntegrallyClosedIn.isIntegral_iff.mp h.of_comp
  choose y hy using h
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (p : D) z
  have hby : y * (p : D) ^ n = b := by
    funext i
    apply hi i
    change (j (T i)) (y i * (p : T i) ^ n) = (j (T i)) (b i)
    have he := congrArg (g i) hb
    rw [map_mul, map_pow] at he
    rw [map_mul, map_pow, hy]
    simpa only [map_natCast, Pi.evalRingHom_apply] using! he.trans (invertMap_apply p (Pi.evalRingHom T i) b)
  refine ⟨y, (IsLocalization.Away.algebraMap_pow_isUnit (p : D) n).mul_left_inj.mp ?_⟩
  rw [hb, ← map_pow, ← map_mul, hby]

end Cells

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
