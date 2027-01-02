module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralGermChart
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAdicBoundsRational

/-!
# Forcing equality of two finite étale maps by a rational bound
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open CategoryTheory Category Limits Opposite Filter

open AdicConstants

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}
local notation "k" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation:max "Sp" A:arg => Functor.obj (models P) (op A)
local notation:max "sp" f:arg => CategoryTheory.Functor.map (models P) (Quiver.Hom.op f)
variable {W D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    [TauCeti.IsCell p W] [TauCeti.IsCell p D] {X Y Z : PadicFormalTarget P}
variable {A B C : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

local notation:max "loc" R:arg => Localization.Away (p : R)
local notation:max "ιp" R:arg => algebraMap R (loc R)

section Rings

variable {R L : Type u} [CommRing R] [CommRing L]

private theorem clear (a : R →+* L) (h : IsRegular (p : L))
    {e : loc R} {n : ℕ} {t : R} (ht : e * ιp R (p : R) ^ n = ιp R t)
    (he : invertMap p a e = 1) : a t ∣ (p : L) ^ n := by
  have hi := (IsLocalization.Away.injective_iff_isRegular (S := loc L) (p : L)).mpr h
  apply dvd_of_eq
  apply hi
  rw [← invertMap_apply, ← ht, map_mul, he, one_mul, map_pow, invertMap_apply,
    map_natCast, map_pow]

private theorem impose (a : R →+* L) {e : loc R} {n : ℕ} {t : R}
    (ht : e * ιp R (p : R) ^ n = ιp R t)
    (he : IsIdempotentElem e) (h : a t ∣ (p : L) ^ n) : invertMap p a e = 1 := by
  have hu := isUnit_of_dvd_unit (map_dvd (ιp L) h)
    (by rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit _).pow n)
  rw [← invertMap_apply, ← ht, map_mul] at hu
  apply (isUnit_of_mul_isUnit_left hu).mul_right_inj.mp
  rw [mul_one, ← map_mul, he.eq]

end Rings

theorem finite_eq_bound {f : A ⟶ B} (hf : FiniteEtaleChart (P := P) f)
    (x y : B ⟶ C) (hxy : f ≫ x = f ≫ y) (a : C ⟶ W) (h : x ≫ a = y ≫ a) :
    ∃ (t : C) (n : ℕ), a.hom t ∣ (p : W) ^ n ∧
      ∀ {L : CommAlgCat.{u} k} (b : C ⟶ L), PlusRing p L →
        b.hom t ∣ (p : L) ^ n → x ≫ b = y ≫ b := by
  have funext (E : CommAlgCat.{u} k) {F G : B ⟶ E} (e : F = G) :
      invertMap p F.hom.toRingHom = invertMap p G.hom.toRingHom := by rw [e]
  have e : (invertMap p y.hom.toRingHom).comp (invertMap p f.hom.toRingHom) =
      (invertMap p x.hom.toRingHom).comp (invertMap p f.hom.toRingHom) := by
    rw [← invert_comp, ← invert_comp]
    exact congrArg (fun l => invertMap p l.hom.toRingHom) hxy.symm
  obtain ⟨u, hu, h1⟩ := equalizer _ (finite_generic hf).2 _ _ e
  obtain ⟨n, t, ht⟩ := IsLocalization.Away.surj (p : C) u
  refine ⟨t, n, clear a.hom.toRingHom (cell_plus p W).2.1 ht ((h1 _).mpr ?_), ?_⟩
  · rw [← invert_comp, ← invert_comp]
    exact funext _ h
  · intro L b hL hb
    have E := (h1 _).mp (impose b.hom.toRingHom ht hu hb)
    rw [← invert_comp, ← invert_comp] at E
    exact CommAlgCat.hom_ext (AlgHom.ext (RingHom.congr_fun (invert_ext hL.2.1 E)))

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
