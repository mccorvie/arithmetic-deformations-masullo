module

public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Unramified.Finite

/-!
# Finite equations and separation for étale branches
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open TensorProduct

universe u

open MvPolynomial

variable {A B R L : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing L]

/-- A finite list of errors suffices to descend a map from a finitely
presented algebra to any intermediate quotient killing the errors. -/
theorem descend_errors (f : A →+* B) (hf : f.FinitePresentation)
    (x : A →+* R) (q : R →+* L) (hq : Function.Surjective q)
    (b : B →+* L) (hb : b.comp f = q.comp x) :
    ∃ t : Finset R, (∀ a ∈ t, q a = 0) ∧
      ∀ {S : Type u} [CommRing S] (g : R →+* S) (v : S →+* L), v.comp g = q →
      (∀ a ∈ t, g a = 0) → ∃ y : B →+* S, y.comp f = g.comp x ∧ v.comp y = b := by
  classical
  let _ := f.toAlgebra
  have : Algebra.FinitePresentation A B := hf
  obtain ⟨n, a, ha, s, hs⟩ := Algebra.FinitePresentation.out (R := A) (A := B)
  choose z hz using fun i : Fin n => hq (b (a (X i)))
  let m := eval₂Hom x z
  have hc (r : A) : a (C r) = f r := a.commutes r
  have hm : q.comp m = b.comp a.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change q (eval₂Hom x z (C r)) = b (a (C r))
      rw [eval₂Hom_C, hc]
      exact RingHom.congr_fun hb.symm _
    · intro i
      change q (eval₂Hom x z (X i)) = _
      rw [eval₂Hom_X']
      exact hz i
  refine ⟨s.image m, ?_, ?_⟩
  · intro r hr
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hr
    have hd : a.toRingHom w = 0 := RingHom.mem_ker.mp (hs ▸ Ideal.subset_span hw)
    rw [← RingHom.comp_apply, hm, RingHom.comp_apply, hd, map_zero]
  · intro S _ g v hv hg
    have hk : RingHom.ker a.toRingHom ≤ RingHom.ker (g.comp m) := by
      rw [← hs]
      exact Ideal.span_le.mpr fun r hr =>
        RingHom.mem_ker.mpr (hg _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩))
    let y := a.toRingHom.liftOfSurjective ha ⟨g.comp m, hk⟩
    have hy : y.comp a.toRingHom = g.comp m := RingHom.liftOfSurjective_comp _ _ _
    refine ⟨y, RingHom.ext fun r => ?_, RingHom.ext fun t => ?_⟩
    · change y (f r) = g (x r)
      rw [← hc]
      exact (RingHom.congr_fun hy (C r)).trans (congrArg g (eval₂Hom_C x z r))
    · obtain ⟨w, rfl⟩ := ha t
      have e : v.comp (y.comp a.toRingHom) = b.comp a.toRingHom := by
        rw [hy, ← RingHom.comp_assoc, hv, hm]
      exact RingHom.congr_fun e w

/-- The equalizer of two sections of a finite étale algebra is cut
out by an idempotent, including after arbitrary changes of target. -/
theorem equalizer (f : A →+* B) (he : f.Etale) (x y : B →+* R) (h : y.comp f = x.comp f) :
    ∃ e : R, IsIdempotentElem e ∧ ∀ {S : Type u} [CommRing S] (g : R →+* S),
      g e = 1 ↔ g.comp x = g.comp y := by
  let _ := f.toAlgebra
  let _ := (x.comp f).toAlgebra
  have : Algebra.Etale A B := he
  let a : B →ₐ[A] R := { x with commutes' := fun _ => rfl }
  let b : B →ₐ[A] R := { y with commutes' := RingHom.congr_fun h }
  open Algebra.FormallyUnramified in
    refine ⟨equalizerIdempotent a b, isIdempotentElem_equalizerIdempotent a b, ?_⟩
  intro S _ g
  let _ := (g.comp (x.comp f)).toAlgebra
  let t : R →ₐ[A] S := { g with commutes' := fun _ => rfl }
  open Algebra.FormallyUnramified in
    rw [show g (equalizerIdempotent a b) = equalizerIdempotent (t.comp a) (t.comp b) from
      map_equalizerIdempotent a b t, equalizerIdempotent_eq_one_iff]
  exact ⟨fun w => congrArg AlgHom.toRingHom w, fun w => AlgHom.ext (RingHom.congr_fun w)⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
