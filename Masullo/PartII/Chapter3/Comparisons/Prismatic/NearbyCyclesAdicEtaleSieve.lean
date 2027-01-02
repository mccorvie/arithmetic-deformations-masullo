module

public import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Standard étale neighbourhoods in covering sieves

Complete, Theorem II.3.8.4.1, p. 211. For the cover lifting step on the generic
fibre, choose a standard étale chart through a given geometric point. Its two
polynomials give a criterion for a ring map to belong contravariantly to the sieve.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AdicConstants

open AlgebraicGeometry CategoryTheory Polynomial

universe u

section Geometry

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω]

private theorem lift_through_family {X : Scheme.{u}} {ι : Type u} {Y : ι → Scheme.{u}}
    (f : ∀ i, Y i ⟶ X) (hf : Sieve.ofArrows Y f ∈ Scheme.etaleTopology X)
    (x : Spec (CommRingCat.of Ω) ⟶ X) :
    ∃ (i : ι) (y : Spec (CommRingCat.of Ω) ⟶ Y i), y ≫ f i = x := by
  obtain ⟨Z, g, hg, z, hz⟩ := (Scheme.geometricFiber Ω).jointly_surjective _ hf x
  obtain ⟨i, a, rfl⟩ := Sieve.ofArrows.exists hg
  let w : Spec (CommRingCat.of Ω) ⟶ Z := z
  exact ⟨i, w ≫ a, (Category.assoc w a (f i)).trans hz⟩

private theorem affine_etale_lift {R : Type u} [CommRing R]
    (S : Sieve (Spec (CommRingCat.of R))) (hs : S ∈ Scheme.etaleTopology _) (x : R →+* Ω) :
    ∃ (B : CommRingCat.{u}) (i : R →+* B) (t : B →+* Ω),
      Etale (Spec.map (CommRingCat.ofHom i)) ∧ S (Spec.map (CommRingCat.ofHom i)) ∧
        t.comp i = x := by
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hs
  obtain ⟨a, y, hy⟩ := lift_through_family 𝒰.f 𝒰.mem_grothendieckTopology
    (Spec.map (CommRingCat.ofHom x))
  let 𝒱 := (𝒰.X a).affineOpenCover
  obtain ⟨b, z, hz⟩ := lift_through_family 𝒱.f
    (Scheme.zariskiTopology_le_etaleTopology _ 𝒱.openCover.mem_grothendieckTopology) y
  have he : Etale (𝒱.f b ≫ 𝒰.f a) := inferInstance
  have hm : S (𝒱.f b ≫ 𝒰.f a) :=
    S.downward_closed (h𝒰 _ _ (Presieve.ofArrows.mk a)) _
  have hcomp : z ≫ (𝒱.f b ≫ 𝒰.f a) = Spec.map (CommRingCat.ofHom x) := by
    rw [← Category.assoc, hz, hy]
  obtain ⟨i, hi⟩ := Spec.map_surjective (𝒱.f b ≫ 𝒰.f a)
  obtain ⟨t, rfl⟩ := Spec.map_surjective z
  rw [← hi] at he hm hcomp
  rw [← Spec.map_comp] at hcomp
  exact ⟨𝒱.X b, i.hom, t.hom, he, hm, congrArg CommRingCat.Hom.hom (Spec.map_injective hcomp)⟩

end Geometry

section Algebra

variable {R : Type u} [CommRing R]

/-- Shrink at the kernel of the point. The map out of the original algebra
records how the localized monogenic algebra lies over the affine chart. -/
private theorem standard_neighbourhood {B Ω : Type u} [CommRing B] [Algebra R B]
    [Algebra.Etale R B] [Field Ω] [Algebra R Ω] (t : B →ₐ[R] Ω) :
    ∃ (P : StandardEtalePair R) (z : Ω), P.HasMap z ∧
      Nonempty (B →ₐ[R] Localization.Away (AdjoinRoot.mk P.f P.g)) := by
  have : (RingHom.ker t.toRingHom).IsPrime := RingHom.ker_isPrime _
  obtain ⟨b, hb, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R)
    (RingHom.ker t.toRingHom)
  obtain ⟨P⟩ := hstd.nonempty_standardEtalePresentation
  have hu : IsUnit (t b) := isUnit_iff_ne_zero.mpr hb
  let l : Localization.Away b →ₐ[R] Ω := IsLocalization.Away.liftAlgHom b hu
  let e := P.equivRing.trans P.P.equivAwayAdjoinRoot
  exact ⟨P.P, l P.x, P.hasMap.map l,
    ⟨e.toAlgHom.comp (IsScalarTower.toAlgHom R B (Localization.Away b))⟩⟩

/-- A root with invertible denominator first defines a map on the monic
quotient and then extends across the indicated localization. -/
private theorem factor_root (P : StandardEtalePair R) {A : Type u} [CommRing A] [Algebra R A]
    (y : A) (hy : P.HasMap y) :
    Nonempty (Localization.Away (AdjoinRoot.mk P.f P.g) →ₐ[R] A) := by
  let l := AdjoinRoot.liftAlgHom P.f (Algebra.ofId R A) y hy.1
  have hu : IsUnit (l (AdjoinRoot.mk P.f P.g)) := hy.2
  exact ⟨IsLocalization.Away.liftAlgHom _ hu⟩

end Algebra

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. At a geometric point of an affine
scheme, an étale covering sieve admits a monic equation with a simple root and
a denominator nonzero there. Every solution over any ring inverting the
denominator gives an arrow in the original sieve. -/
theorem etale_sieve_neighbourhood {R Ω : Type u} [CommRing R] [Field Ω] [IsAlgClosed Ω]
    (S : Sieve (Spec (CommRingCat.of R))) (hs : S ∈ Scheme.etaleTopology _) (x : R →+* Ω) :
    ∃ (f g : R[X]) (z : Ω), f.Monic ∧ f.eval₂ x z = 0 ∧
      f.derivative.eval₂ x z ≠ 0 ∧ g.eval₂ x z ≠ 0 ∧
      ∀ {A : Type u} [CommRing A] (j : R →+* A) (y : A),
        f.eval₂ j y = 0 → IsUnit (g.eval₂ j y) → S (Spec.map (CommRingCat.ofHom j)) := by
  obtain ⟨B, i, t, he, hm, ht⟩ := affine_etale_lift S hs x
  let := i.toAlgebra
  let := x.toAlgebra
  have : Algebra.Etale R B := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale.{u})).mp he)
  let a : B →ₐ[R] Ω := { t with commutes' := RingHom.congr_fun ht }
  obtain ⟨P, z, hz, ⟨k⟩⟩ := standard_neighbourhood a
  refine ⟨P.f, P.g, z, P.monic_f, hz.1, hz.isUnit_derivative_f.ne_zero, hz.2.ne_zero, ?_⟩
  intro A _ j y hy hu
  let := j.toAlgebra
  obtain ⟨l⟩ := factor_root P y ⟨hy, hu⟩
  have h : (l.comp k).toRingHom.comp i = j := (l.comp k).comp_algebraMap
  rw [← h, CommRingCat.ofHom_comp, Spec.map_comp]
  exact S.downward_closed hm _

end Masullo.Foundations.PrismaticSite.AdicConstants
