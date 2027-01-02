module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.TensorProduct.Pi
import TauCeti.RingTheory.Etale.FiniteEtaleSplit.ConstantRank
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreGenerate
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreNorm
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_AndreSeparate

/-!
# Finite étale splittings with integral coordinates

Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary algebra for Direct §3.
The polynomials are chosen before the extension of the integral base.
After they split, refine each discriminant open by simultaneous root assignments.
Clearing the denominators of these opens twice gives a cover on the generic
fibre, with coordinates in the original extension ring.
-/

public section

open Polynomial TensorProduct

namespace Masullo.Foundations.PrismaticSite.AOmega.Andre.Splitting

section Denominators

variable {D L I J : Type} [CommRing D] [CommRing L] [Algebra D L]

/-- Multiply the numerator by the element being inverted. This ensures that a
map inverting the result factors through both localizations. -/
private theorem clear_cover (q : D) [IsLocalization.Away q L]
    (e : I → L) (he : Ideal.span (Set.range e) = ⊤) :
    ∃ d : I → D, (∀ i, q ∣ d i) ∧ (∃ n : ℕ, q ^ n ∈ Ideal.span (Set.range d)) ∧
      ∀ i (U : Type) [CommRing U] (g : D →+* U), IsUnit (g (d i)) →
        ∃ h : L →+* U, h.comp (algebraMap D L) = g ∧ IsUnit (h (e i)) := by
  choose n a ha using fun i => IsLocalization.Away.surj q (e i)
  let d (i : I) := q * a i
  refine ⟨d, fun i => dvd_mul_right _ _, ?_, ?_⟩
  · let J := Ideal.span (Set.range d)
    have htop : J.map (algebraMap D L) = ⊤ := by
      apply top_unique
      rw [← he]
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have hq := IsLocalization.Away.algebraMap_isUnit (S := L) q
      have hd := Ideal.mem_map_of_mem (algebraMap D L) (show d i ∈ J from Ideal.mem_span_range_self)
      rw [show d i = q * a i from rfl, map_mul, ← ha, mul_comm (e i)] at hd
      exact (Ideal.unit_mul_mem_iff_mem _ (hq.pow (n i))).mp
        ((Ideal.unit_mul_mem_iff_mem _ hq).mp hd)
    have hone : algebraMap D L 1 ∈ J.map (algebraMap D L) := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers q) L J 1).mp hone
    exact ⟨k, by simpa only [mul_one] using hk⟩
  · intro i U _ g hg
    have hq := isUnit_of_dvd_unit (map_dvd g (show q ∣ d i from dvd_mul_right _ _)) hg
    let h : L →+* U := IsLocalization.Away.lift q hq
    refine ⟨h, IsLocalization.Away.lift_comp q hq, ?_⟩
    have hu : IsUnit (g (a i)) := isUnit_of_dvd_unit (map_dvd g (dvd_mul_left _ _)) hg
    refine isUnit_of_dvd_unit ?_ hu
    refine ⟨h (algebraMap D L q ^ n i), ?_⟩
    rw [← map_mul, ha]
    exact (IsLocalization.Away.lift_eq q hq _).symm

/-- A cover of each member of a principal cover is again a cover. -/
private theorem combine_cover (q : I → D) (hq : Ideal.span (Set.range q) = ⊤)
    (d : I → J → D) (hd : ∀ i, ∃ n : ℕ, q i ^ n ∈ Ideal.span (Set.range (d i))) :
    Ideal.span (Set.range fun t : I × J => d t.1 t.2) = ⊤ := by
  apply Ideal.radical_eq_top.mp
  apply top_unique
  rw [← hq]
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  obtain ⟨n, hn⟩ := hd i
  refine ⟨n, Ideal.span_mono ?_ hn⟩
  rintro _ ⟨j, rfl⟩
  exact ⟨(i, j), rfl⟩

end Denominators

variable {R B T : Type} [CommRing R] [CommRing B] [CommRing T] [Algebra R B] {m r : ℕ}

/-- The proposed coordinate vectors over T give the specified splitting over U. -/
private def Lifts (R : Type) [CommRing R] [Algebra R B] {U : Type} [CommRing U] [Algebra R U]
    (b : Fin m → B) (g : T →+* U) (v : Fin r → Fin m → T) : Prop :=
  ∃ s : (U ⊗[R] B) ≃ₐ[U] (Fin r → U), ∀ a k, s (1 ⊗ₜ[R] b k) a = g (v a k)

section Transport

variable {V U : Type} [CommRing V] [CommRing U] [Algebra R V] [Algebra R U]

/-- Extend a splitting along a compatible ring map, tracking each coordinate. -/
private theorem extend_splitting (s : (V ⊗[R] B) ≃ₐ[V] (Fin r → V))
    (h : V →+* U) (hh : h.comp (algebraMap R V) = algebraMap R U) :
    ∃ t : (U ⊗[R] B) ≃ₐ[U] (Fin r → U), ∀ (z : B) (a : Fin r),
      t (1 ⊗ₜ[R] z) a = h (s (1 ⊗ₜ[R] z) a) := by
  let algVU := h.toAlgebra
  have tower : IsScalarTower R V U := IsScalarTower.of_algebraMap_eq fun x =>
    (DFunLike.congr_fun hh x).symm
  refine ⟨(Algebra.TensorProduct.cancelBaseChange R V U U B).symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : U ≃ₐ[U] U) s).trans
      (Algebra.TensorProduct.piScalarRight V U U (Fin r))), fun z a => ?_⟩
  rw [AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_symm_tmul,
    AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.piScalarRight_tmul_apply, map_one, Algebra.smul_def, mul_one]
  rfl

private theorem eq_on_open (h : V →+* U) {d x y : V} (hd : IsUnit (h d))
    (he : algebraMap V (Localization.Away d) x = algebraMap V (Localization.Away d) y) :
    h x = h y := by
  have hm := congrArg (IsLocalization.Away.lift (S := Localization.Away d) d hd) he
  simpa only [IsLocalization.Away.lift_eq] using hm

end Transport

section Refinement

variable {W V : Type} [CommRing W] [CommRing V] [Algebra R W] [Algebra R V]
  [Module.Finite R B] [Module.Projective R B] [Algebra.Etale R B]

/-- Split on a discriminant open. Every assignment of roots specifies a principal
open where subtracting the root at the zero entry lifts all the coordinates. -/
private theorem on_discriminant [Module.FaithfullyFlat R W]
    (hr : Module.rankAtStalk (R := R) B = r)
    (e : (W ⊗[R] B) ≃ₐ[W] (Fin r → W))
    {b : Fin m → B} (k₀ : Fin m) (h₀ : b k₀ = 0) (y : B)
    (l : T →+* V) (a : Fin m → Fin r → T)
    (ha : ∀ k, (Norm.P R (y + b k)).map (algebraMap R V) =
      ∏ j, (X - C (l (a k j))))
    (hδ : ∀ k, IsUnit (algebraMap R V (Norm.δ R (y + b k)))) :
    ∃ (d : (Fin m × Fin r → Fin r) → V)
      (ν : (Fin m × Fin r → Fin r) → Fin r → Fin m → T),
      Ideal.span (Set.range d) = ⊤ ∧
      ∀ i (U : Type) [CommRing U] [Algebra R U] (h : V →+* U),
        h.comp (algebraMap R V) = algebraMap R U → IsUnit (h (d i)) →
        Lifts R b (h.comp l) (ν i) := by
  let z (k : Fin m) := y + b k
  let s := Generate.splitting (Norm.aeval_P hr (z k₀)) e
    (Norm.map_P e (z k₀)) (Norm.map_δ e (z k₀)) (hδ k₀) (ha k₀)
  have hz (k : Fin m) : aeval (1 ⊗ₜ[R] z k : V ⊗[R] B) (Norm.P R (z k)) = 0 := by
    rw [← aeval_map_algebraMap (A := V)]
    exact Generate.tensor_root V (Norm.aeval_P hr _)
  obtain ⟨d, hd, heq⟩ := Generate.principal_refinement_of_discriminants s
    (fun k => 1 ⊗ₜ[R] z k) (P := fun k => Norm.P R (z k)) hz
    (w := fun k => Norm.val e (z k)) (δ := fun k => Norm.δ R (z k))
    (fun k => Norm.map_P e (z k)) (fun k => Norm.map_δ e (z k)) hδ
    (a := fun k j => l (a k j)) ha
  refine ⟨d, fun i j k => a k (i (k, j)) - a k₀ (i (k₀, j)), hd, ?_⟩
  intro i U _ _ h hh hi
  obtain ⟨t, ht⟩ := extend_splitting s h hh
  refine ⟨t, fun j k => ?_⟩
  have hv (u : Fin m) : t (1 ⊗ₜ[R] z u) j = h (l (a u (i (u, j)))) :=
    (ht _ j).trans (eq_on_open h hi ((heq i).2 u j))
  have hb : b k = z k - z k₀ := by simp only [z, h₀, add_zero, add_sub_cancel_left]
  rw [hb, TensorProduct.tmul_sub, map_sub, Pi.sub_apply, hv, hv, map_sub]
  rfl

variable {L : Type} [CommRing L] [Algebra R L]

/-- Clear the denominators of the root assignments over one discriminant open. -/
private theorem refine_one [Module.FaithfullyFlat R W]
    (hr : Module.rankAtStalk (R := R) B = r) (e : (W ⊗[R] B) ≃ₐ[W] (Fin r → W))
    {b : Fin m → B} (k₀ : Fin m) (h₀ : b k₀ = 0) (y : B)
    (l : T →+* L) (a : Fin m → Fin r → T)
    (ha : ∀ k, (Norm.P R (y + b k)).map (algebraMap R L) =
      ∏ j, (X - C (l (a k j)))) :
    ∃ (d : (Fin m × Fin r → Fin r) → L)
      (ν : (Fin m × Fin r → Fin r) → Fin r → Fin m → T),
      (∃ n : ℕ, algebraMap R L (∏ k, Norm.δ R (y + b k)) ^ n ∈ Ideal.span (Set.range d)) ∧
      ∀ i (U : Type) [CommRing U] [Algebra R U] (g : L →+* U),
        g.comp (algebraMap R L) = algebraMap R U → IsUnit (g (d i)) →
        Lifts R b (g.comp l) (ν i) := by
  let Δ := algebraMap R L (∏ k, Norm.δ R (y + b k))
  let V := Localization.Away Δ
  have hδ (k : Fin m) : IsUnit (algebraMap R V (Norm.δ R (y + b k))) := by
    have hu : IsUnit (algebraMap R V (∏ j, Norm.δ R (y + b j))) := by
      rw [IsScalarTower.algebraMap_apply R L V]
      exact IsLocalization.Away.algebraMap_isUnit Δ
    rw [map_prod] at hu
    exact IsUnit.prod_iff.mp hu k (Finset.mem_univ k)
  let v := (algebraMap L V).comp l
  have hv (k : Fin m) : (Norm.P R (y + b k)).map (algebraMap R V) =
      ∏ j, (X - C (v (a k j))) := by
    rw [IsScalarTower.algebraMap_eq R L V, ← Polynomial.map_map, ha]
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, v, RingHom.comp_apply]
  obtain ⟨f, ν, hf, hs⟩ := on_discriminant hr e k₀ h₀ y v a hv hδ
  obtain ⟨d, _, hd, hlift⟩ := clear_cover Δ f hf
  refine ⟨d, ν, hd, ?_⟩
  intro i U _ _ g hg hi
  obtain ⟨h, hh, hu⟩ := hlift i U g hi
  have hc : h.comp (algebraMap R V) = algebraMap R U := by
    rw [IsScalarTower.algebraMap_eq R L V, ← RingHom.comp_assoc, hh, hg]
  have he : h.comp v = g.comp l := by rw [← hh, RingHom.comp_assoc]
  rw [← he]
  exact hs i U h hc hu

/-- All the refined opens together cover the generic fibre. -/
private theorem generic_cover [Module.FaithfullyFlat R W] {I : Type}
    (hr : Module.rankAtStalk (R := R) B = r) (e : (W ⊗[R] B) ≃ₐ[W] (Fin r → W))
    {b : Fin m → B} (k₀ : Fin m) (h₀ : b k₀ = 0)
    (y : I → B) (hy : Ideal.span (Set.range fun i => ∏ k, Norm.δ R (y i + b k)) = ⊤)
    (l : T →+* L) (a : I × Fin m → Fin r → T)
    (ha : ∀ i k, (Norm.P R (y i + b k)).map (algebraMap R L) =
      ∏ j, (X - C (l (a (i, k) j)))) :
    ∃ (d : I × (Fin m × Fin r → Fin r) → L)
      (ν : I × (Fin m × Fin r → Fin r) → Fin r → Fin m → T),
      Ideal.span (Set.range d) = ⊤ ∧
      ∀ i (U : Type) [CommRing U] [Algebra R U] (g : L →+* U),
        g.comp (algebraMap R L) = algebraMap R U → IsUnit (g (d i)) →
        Lifts R b (g.comp l) (ν i) := by
  choose d ν hd hs using fun i => refine_one hr e k₀ h₀ (y i) l (fun k => a (i, k)) (ha i)
  refine ⟨fun i => d i.1 i.2, fun i => ν i.1 i.2, ?_, fun i => hs i.1 i.2⟩
  apply combine_cover (fun i => algebraMap R L (∏ k, Norm.δ R (y i + b k))) _ d hd
  have h := congrArg (Ideal.map (algebraMap R L)) hy
  rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h
  exact h

end Refinement

variable {A : Type} [CommRing A] [Algebra A R]

section Assembly

variable {W : Type} [CommRing W] [Algebra R W]
  [Module.Finite R B] [Module.Projective R B] [Algebra.Etale R B]

/-- Choose all equations over the integral base. If the generic fibre is empty,
the empty family suffices, so no degree assertion over the zero ring is needed. -/
private theorem equations [Module.FaithfullyFlat R W] [Algebra A B] [IsScalarTower A R B]
    [IsIntegrallyClosedIn A R] (hr : Module.rankAtStalk (R := R) B = r)
    (e : (W ⊗[R] B) ≃ₐ[W] (Fin r → W)) (hunit : ∀ n : ℕ, 0 < n → IsUnit (n : R))
    {b : Fin m → B} (hb : ∀ k, IsIntegral A (b k)) (hspan : Submodule.span R (Set.range b) = ⊤) :
    ∃ (I : Type) (_ : Fintype I) (y : I → B) (Q : I × Fin m → A[X]),
      Ideal.span (Set.range fun i => ∏ k, Norm.δ R (y i + b k)) = ⊤ ∧
      (∀ t, (Q t).map (algebraMap A R) = Norm.P R (y t.1 + b t.2)) ∧
      ∀ t, (Q t).Monic ∧ (Q t).natDegree = r := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    refine ⟨Empty, inferInstance, Empty.elim, fun t => t.1.elim, ?_,
      fun t => t.1.elim, fun t => t.1.elim⟩
    exact Subsingleton.elim _ _
  | inr h =>
    obtain ⟨s, hs⟩ := Separate.exists_finset_span_discriminants hunit e hspan (Norm.δ R)
      (Norm.map_δ e)
    rw [Set.image_eq_range] at hs
    choose Q hQ hm using fun t : s × Fin m =>
      Norm.exists_monic_lift_P hr ((Separate.isIntegral_y hb t.1).add (hb t.2))
    exact ⟨s, inferInstance, fun i => Separate.y b i, Q, hs, hQ, hm⟩

/-- Map the equations to the generic fibre and use the resulting cover.
Compatibility on A determines the map on R by the localization property. -/
private theorem after_roots [Module.FaithfullyFlat R W] {I : Type} [Fintype I]
    (p : ℕ) [IsLocalization.Away (p : A) R]
    (hr : Module.rankAtStalk (R := R) B = r) (e : (W ⊗[R] B) ≃ₐ[W] (Fin r → W))
    {b : Fin m → B} (k₀ : Fin m) (h₀ : b k₀ = 0)
    (y : I → B) (hy : Ideal.span (Set.range fun i => ∏ k, Norm.δ R (y i + b k)) = ⊤)
    (Q : I × Fin m → A[X])
    (hQ : ∀ t, (Q t).map (algebraMap A R) = Norm.P R (y t.1 + b t.2))
    (f : A →+* T) (hsplit : ∀ t, ∃ a : Fin r → T, (Q t).map f = ∏ j, (X - C (a j))) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → T) (ν : ι → Fin r → Fin m → T),
      (∀ i, (p : T) ∣ d i) ∧ (∃ K : ℕ, (p : T) ^ K ∈ Ideal.span (Set.range d)) ∧
      ∀ i (U : Type) [CommRing U] [Algebra R U] (g : T →+* U),
        g.comp f = (algebraMap R U).comp (algebraMap A R) →
        IsUnit (g (d i)) → Lifts R b g (ν i) := by
  let L := Localization.Away (p : T)
  let l := algebraMap T L
  have hp : IsUnit ((l.comp f) (p : A)) := by
    rw [RingHom.comp_apply, map_natCast]
    exact IsLocalization.Away.algebraMap_isUnit _
  let algRL := (IsLocalization.Away.lift (S := R) (p : A) hp).toAlgebra
  have hc : (algebraMap R L).comp (algebraMap A R) = l.comp f :=
    IsLocalization.Away.lift_comp _ hp
  choose a ha using hsplit
  have hv (i : I) (k : Fin m) : (Norm.P R (y i + b k)).map (algebraMap R L) =
      ∏ j, (X - C (l (a (i, k) j))) := by
    rw [← hQ (i, k), Polynomial.map_map, hc, ← Polynomial.map_map, ha]
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  obtain ⟨u, ν, hu, hs⟩ := generic_cover hr e k₀ h₀ y hy l a hv
  obtain ⟨d, hd, hpow, hlift⟩ := clear_cover (p : T) u hu
  refine ⟨I × (Fin m × Fin r → Fin r), inferInstance, d, ν, hd, hpow, ?_⟩
  intro i U _ _ g hg hi
  obtain ⟨h, hh, hiu⟩ := hlift i U g hi
  have hR : h.comp (algebraMap R L) = algebraMap R U := by
    apply IsLocalization.ringHom_ext (.powers (p : A))
    rw [RingHom.comp_assoc, hc, ← RingHom.comp_assoc, hh, hg]
  rw [← hh]
  exact hs i U h hR hiu

end Assembly

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Auxiliary splitting step of Direct §3.
For a finite étale algebra of constant rank and an integral spanning family
containing zero, choose finitely many monic equations of that rank over A.
After any map splitting these equations, finitely many multiples of p generate
an ideal containing a power of p. Each determines a splitting after every
compatible base change inverting that multiple, with prescribed lifts in T
of all coordinates of the spanning family. The rank may also be zero. -/
theorem exists_monic_splitting_cover [Algebra A B] [IsScalarTower A R B]
    [Module.Finite R B] [Algebra.Etale R B] [IsIntegrallyClosedIn A R]
    (p : ℕ) [IsLocalization.Away (p : A) R]
    (hr : Module.rankAtStalk (R := R) B = r) (hunit : ∀ n : ℕ, 0 < n → IsUnit (n : R))
    (b : Fin m → B) (hb : ∀ k, IsIntegral A (b k))
    (hspan : Submodule.span R (Set.range b) = ⊤) (hzero : ∃ k, b k = 0) :
    ∃ (J : Type) (_ : Fintype J) (Q : J → A[X]),
      (∀ j, (Q j).Monic ∧ (Q j).natDegree = r) ∧
      ∀ (T : Type) [CommRing T] (f : A →+* T),
        (∀ j, ∃ a : Fin r → T, (Q j).map f = ∏ u, (X - C (a u))) →
        ∃ (ι : Type) (_ : Fintype ι) (d : ι → T) (ν : ι → Fin r → Fin m → T),
          (∀ i, (p : T) ∣ d i) ∧ (∃ K : ℕ, (p : T) ^ K ∈ Ideal.span (Set.range d)) ∧
          ∀ i (U : Type) [CommRing U] [Algebra R U] (g : T →+* U),
            g.comp f = (algebraMap R U).comp (algebraMap A R) → IsUnit (g (d i)) →
            ∃ s : (U ⊗[R] B) ≃ₐ[U] (Fin r → U),
              ∀ a k, s (1 ⊗ₜ[R] b k) a = g (ν i a k) := by
  have hfp : Module.FinitePresentation R B := .of_finite_of_finitePresentation R B
  have hproj : Module.Projective R B := Module.Flat.projective_of_finitePresentation
  obtain ⟨W, _, _, _, _, _, ⟨e⟩⟩ :=
    TauCeti.Algebra.exists_faithfullyFlat_etale_algEquiv_pi
      (R := R) (S := B) (ι := Fin r) (by simpa only [Nat.card_fin] using hr)
  obtain ⟨I, _, y, Q, hy, hQ, hm⟩ := equations hr e hunit hb hspan
  obtain ⟨k₀, h₀⟩ := hzero
  exact ⟨I × Fin m, inferInstance, Q, hm, fun _ _ f hs =>
    after_roots p hr e k₀ h₀ y hy Q hQ f hs⟩

end Masullo.Foundations.PrismaticSite.AOmega.Andre.Splitting
