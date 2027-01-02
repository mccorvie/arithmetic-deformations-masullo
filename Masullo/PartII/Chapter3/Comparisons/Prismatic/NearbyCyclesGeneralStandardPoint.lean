module

public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Pointed standard étale presentations at local rings
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open TensorProduct

universe u

open Polynomial

variable {R B W : Type u} [CommRing R] [CommRing B] [CommRing W] [IsLocalRing W]

/-- A standard étale neighbourhood, retaining the original map to the local ring. -/
theorem standard_point (i : R →+* B) (hi : i.Etale) (x : R →+* W) (t : B →+* W)
    (ht : t.comp i = x) :
    ∃ (F G : R[X]) (z : W), F.Monic ∧ F.eval₂ x z = 0 ∧
      IsUnit (F.derivative.eval₂ x z) ∧ IsUnit (G.eval₂ x z) ∧
      ∀ {D : Type u} [CommRing D] (j : R →+* D) (a : D →+* W) (y : D),
        a.comp j = x → a y = z → F.eval₂ j y = 0 → IsUnit (G.eval₂ j y) →
          ∃ b : B →+* D, b.comp i = j ∧ a.comp b = t := by
  let := i.toAlgebra
  let := x.toAlgebra
  have : Algebra.Etale R B := hi
  let q : B →ₐ[R] W := { t with commutes' := RingHom.congr_fun ht }
  let m := (IsLocalRing.maximalIdeal W).comap t
  have : m.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨g, hg, hs⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) m
  obtain ⟨P⟩ := hs.nonempty_standardEtalePresentation
  have hu : IsUnit (q g) := not_not.mp hg
  let l : Localization.Away g →ₐ[R] W := IsLocalization.Away.liftAlgHom g hu
  have hz := P.hasMap.map l
  refine ⟨P.f, P.g, l P.x, P.monic_f, hz.1, hz.isUnit_derivative_f, hz.2, ?_⟩
  intro D c j a y h1 h2 h3 h4
  let := j.toAlgebra
  let v : D →ₐ[R] W := { a with commutes' := RingHom.congr_fun h1 }
  let b := (P.P.lift y ⟨h3, h4⟩).comp P.equivRing.toAlgHom
  have he : v.comp b = l := by
    apply P.hom_ext
    change a (P.P.lift y ⟨h3, h4⟩ (P.equivRing P.x)) = _
    rw [P.equivRing_x]
    exact (congrArg a (P.P.lift_X y ⟨h3, h4⟩)).trans h2
  let r := b.comp (IsScalarTower.toAlgHom R B (Localization.Away g))
  refine ⟨r.toRingHom, r.comp_algebraMap, RingHom.ext fun s => ?_⟩
  exact (DFunLike.congr_fun he (algebraMap B (Localization.Away g) s)).trans
    (IsLocalization.Away.lift_eq (S := Localization.Away g) (g := q.toRingHom) g hu s)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
