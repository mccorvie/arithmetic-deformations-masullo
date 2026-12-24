module

public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre_Reduction
import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre_Relations_Imports

/-! # Relation lifts and the conormal differential

Complete III.4.4.1.1, p. 337. Use polynomials over the disc before
reduction. Clearing denominators produces representatives divisible by t.
The *difference* of two readings of a divided representative is independent
of the lift and factors through the conormal module.
-/

public section
noncomputable section
namespace Masullo.ADIII.HTPresentation

open CategoryTheory SimplexCategory MvPolynomial
open scoped Simplicial TensorProduct

variable {S O T ι : Type} [CommRing S] [CommRing O] [CommRing T] [Algebra O T]

section Clearing

/-- The coefficients killed by projection to a localized principal quotient
can be cleared simultaneously by a scalar mapping to one. -/
theorem clearProjection [IsNoetherianRing S] {L : Type} [CommRing L] [Algebra S L]
    (U : Submonoid S) [IsLocalization U L] (t : S) (J : Ideal L)
    (hJ : J = (Ideal.span {t}).map (algebraMap S L))
    (hs : Function.Surjective ((Ideal.Quotient.mk J).comp (algebraMap S L))) :
    let f := (Ideal.Quotient.mk J).comp (algebraMap S L)
    ∃ r, f r = 1 ∧ ∀ x, f x = 0 → t ∣ r * x := by
  intro f
  obtain ⟨s, hs'⟩ := (RingHom.ker f).fg_of_isNoetherianRing
  have h (x : S) (hx : x ∈ s) : ∃ u ∈ U, t ∣ u * x := by
    have h₀ : x ∈ RingHom.ker f := hs' ▸ Ideal.subset_span hx
    have h₁ : algebraMap S L x ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp h₀)
    rw [hJ, IsLocalization.algebraMap_mem_map_algebraMap_iff U] at h₁
    exact h₁.imp fun _ h => ⟨h.1, Ideal.mem_span_singleton.mp h.2⟩
  choose! u hu hd using h
  let m := ∏ x ∈ s, u x
  have hm : m ∈ U := U.prod_mem hu
  have hi : IsUnit (f m) := (IsLocalization.map_units L (⟨m, hm⟩ : U)).map (Ideal.Quotient.mk J)
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp hi
  obtain ⟨w, hw⟩ := hs z
  refine ⟨m * w, (map_mul f _ _).trans (by rw [show f w = z from hw, hz]), ?_⟩
  intro x hx
  have hmem : x ∈ Ideal.span (s : Set S) := hs'.symm ▸ RingHom.mem_ker.mpr hx
  clear hx
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    exact (hd x hx).trans (mul_dvd_mul_right
      ((Finset.dvd_prod_of_mem u hx).trans (dvd_mul_right m w)) _)
  | zero => rw [mul_zero]; exact dvd_zero _
  | add x y _ _ hx hy => rw [mul_add]; exact dvd_add hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_left_comm]; exact dvd_mul_of_dvd_right hx _

private theorem clearTensor (f : S →+* O) (hf : Function.Surjective f)
    (t r : S) (hr : ∀ x, f x = 0 → t ∣ r * x) (B : Type) [CommRing B] [Algebra S B] :
    let : Algebra S O := f.toAlgebra
    ∀ x : B, (1 : O) ⊗ₜ[S] x = 0 → ∃ y : B, r • x = t • y := by
  intro inst x hx
  have hker : x ∈ (RingHom.ker (algebraMap S O)).map (algebraMap S B) := by
    rw [← Algebra.TensorProduct.ker_includeRight_of_surjective (T := B)
      (show Function.Surjective (algebraMap S O) from hf)]
    exact hx
  rw [Ideal.map] at hker
  clear hx
  induction hker using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨a, ha⟩ := hr z hz
    exact ⟨algebraMap S B a, by rw [Algebra.smul_def, Algebra.smul_def, ← map_mul, ha, map_mul]⟩
  | zero => exact ⟨0, by rw [smul_zero, smul_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by rw [smul_add, hu, hv, smul_add]⟩
  | smul a x _ hx =>
    obtain ⟨u, hu⟩ := hx
    exact ⟨a * u, by rw [smul_comm r, hu, smul_comm a t, smul_eq_mul]⟩

end Clearing

section Conormal

variable (P : Algebra.Generators O T ι) {B D : Type} [CommRing B] [Algebra S B]
    [CommRing D] [Algebra T D]

private theorem descendConormal (Q : Algebra.Extension.{0} O T) (l : Q.ker → D)
    (ha : ∀ x y, l (x+y) = l x + l y)
    (hm : ∀ (p : Q.Ring) x, l (p • x) = algebraMap Q.Ring T p • l x) :
    ∃ Δ : Q.Cotangent →ₗ[T] D, ∀ x, Δ (.mk x) = l x := by
  let : Module Q.Ring D := Module.compHom D (algebraMap Q.Ring T)
  have : IsScalarTower Q.Ring T D := IsScalarTower.of_compHom Q.Ring T D
  let L : Q.ker →ₗ[Q.Ring] D :=
    { toFun := l, map_add' := ha, map_smul' := hm }
  let k := Algebra.Extension.Cotangent.mk (P := Q)
  have h : LinearMap.ker k ≤ LinearMap.ker L := by
    rw [Algebra.Extension.Cotangent.ker_mk]
    refine Submodule.smul_le.mpr fun p hp y _ => ?_
    exact LinearMap.mem_ker.mpr ((hm p y).trans
      (by rw [show algebraMap Q.Ring T p = 0 from hp, zero_smul]))
  let j := k.liftOfSurjective Algebra.Extension.Cotangent.mk_surjective ⟨L, h⟩
  refine ⟨j.extendScalarsOfSurjective Q.algebraMap_surjective, fun x => ?_⟩
  exact LinearMap.equivOfSurjective_apply _ h

private theorem readPolynomial (f : S →+* O) (p : ι → B) (u : B →+* D)
    (hs : ∀ s, u (algebraMap S B s) = algebraMap T D (algebraMap O T (f s)))
    (hp : ∀ i, u (p i) = algebraMap T D (P.val i)) (F : MvPolynomial ι S) :
    u (aeval p F) = algebraMap T D (aeval P.val (MvPolynomial.map f F)) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [aeval_C, map_C, aeval_C, hs]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, map_add]
  | mul_X x i hx => rw [map_mul, aeval_X, map_mul, hx, hp, map_mul, map_X, map_mul, aeval_X, map_mul]

private theorem independent (f : S →+* O) (t r : S)
    (hr : f r = 1) (hc : ∀ x, f x = 0 → t ∣ r * x)
    (ht : IsSMulRegular B t) (p : ι → B) (u v : B →+* D)
    (hu : ∀ F : MvPolynomial ι S,
      u (aeval p F) = algebraMap T D (aeval P.val (MvPolynomial.map f F)))
    (hv : ∀ F : MvPolynomial ι S,
      v (aeval p F) = algebraMap T D (aeval P.val (MvPolynomial.map f F)))
    (F G : MvPolynomial ι S) (x y : B)
    (he : MvPolynomial.map f F = MvPolynomial.map f G)
    (hx : aeval p F = t • x) (hy : aeval p G = t • y) :
    u x - v x = u y - v y := by
  have hz : MvPolynomial.map f (F - G) = 0 := by rw [map_sub, he, sub_self]
  have hd : C t ∣ C r * (F - G) := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_C_mul]
    apply hc
    rw [← coeff_map, hz]
    rfl
  obtain ⟨q, hq⟩ := hd
  have h : r • (x - y) = aeval p q := by
    apply ht
    have he' := congrArg (aeval p) hq
    rw [map_mul, aeval_C, map_sub, hx, hy, ← smul_sub, map_mul, aeval_C,
      ← Algebra.smul_def, ← Algebra.smul_def] at he'
    exact (smul_comm t r _).trans he'
  have h₁ (a : B →+* D) (ha : ∀ F : MvPolynomial ι S,
      a (aeval p F) = algebraMap T D (aeval P.val (MvPolynomial.map f F))) :
      a x - a y = algebraMap T D (aeval P.val (MvPolynomial.map f q)) := by
    have hs := ha (C r)
    rw [aeval_C, map_C, hr, map_one, map_one, map_one] at hs
    rw [← ha, ← h, Algebra.smul_def, map_mul, hs, one_mul, map_sub]
  rw [← sub_eq_zero, sub_sub_sub_comm, h₁ u hu, h₁ v hv, sub_self]

private theorem conormal (f : S →+* O) (hf : Function.Surjective f) (t r : S)
    (hr : f r = 1) (hc : ∀ x, f x = 0 → t ∣ r * x)
    (ht : IsSMulRegular B t) (p : ι → B) (u v : B →+* D)
    (hu : ∀ F : MvPolynomial ι S,
      u (aeval p F) = algebraMap T D (aeval P.val (MvPolynomial.map f F)))
    (hv : ∀ F : MvPolynomial ι S,
      v (aeval p F) = algebraMap T D (aeval P.val (MvPolynomial.map f F)))
    (lift : ∀ x : P.toExtension.ker, ∃ (F : MvPolynomial ι S) (y : B),
      MvPolynomial.map f F = x.val ∧ aeval p F = t • y) :
    ∃ Δ : P.toExtension.Cotangent →ₗ[T] D, ∀ (x : P.toExtension.ker) (F : MvPolynomial ι S) (y : B),
      MvPolynomial.map f F = x.val → aeval p F = t • y → Δ (.mk x) = u y - v y := by
  choose F y hF hy using lift
  let l (x : P.toExtension.ker) := u (y x) - v (y x)
  have hl (x : P.toExtension.ker) (G : MvPolynomial ι S) (z : B)
      (hG : MvPolynomial.map f G = x.val) (hz : aeval p G = t • z) :
      l x = u z - v z :=
    independent P f t r hr hc ht p u v hu hv _ _ _ _ ((hF x).trans hG.symm) (hy x) hz
  have ha (x z : P.toExtension.ker) : l (x+z) = l x + l z := by
    rw [hl _ (F x + F z) (y x + y z) (by rw [map_add, hF, hF]; rfl)
      (by rw [map_add, hy, hy, smul_add]), map_add, map_add, add_sub_add_comm]
  have hm (a : P.toExtension.Ring) (x : P.toExtension.ker) :
      l (a • x) = algebraMap P.toExtension.Ring T a • l x := by
    obtain ⟨G, hG⟩ := MvPolynomial.map_surjective (σ := ι) f hf a
    have hg : aeval P.val (MvPolynomial.map f G) = algebraMap P.toExtension.Ring T a :=
      (congrArg (aeval P.val) hG).trans (P.algebraMap_apply a).symm
    rw [hl _ (G * F x) (aeval p G * y x) (by rw [map_mul, hG, hF]; rfl)
      (by rw [map_mul, hy, mul_smul_comm]), map_mul, map_mul, hu, hv, hg, ← mul_sub,
      ← Algebra.smul_def]
  obtain ⟨Δ, hΔ⟩ := descendConormal P.toExtension l ha hm
  exact ⟨Δ, fun x G z hg hz => (hΔ x).trans (hl x G z hg hz)⟩

private theorem existsLift (f : S →+* O) (hf : Function.Surjective f) (t r : S)
    (hr : f r = 1) (hc : ∀ x, f x = 0 → t ∣ r * x)
    (p : ι → B) (b : T →ₐ[O] (let : Algebra S O := f.toAlgebra; O ⊗[S] B))
    (hb : let : Algebra S O := f.toAlgebra
          ∀ i, b (P.val i) = (1 : O) ⊗ₜ[S] p i)
    (x : P.toExtension.ker) :
    ∃ (F : MvPolynomial ι S) (y : B), MvPolynomial.map f F = x.val ∧ aeval p F = t • y := by
  let : Algebra S O := f.toAlgebra
  let j := (Algebra.TensorProduct.includeRight : B →ₐ[S] O ⊗[S] B)
  obtain ⟨F, hF⟩ := MvPolynomial.map_surjective (σ := ι) f hf x.val
  have he (q : MvPolynomial ι S) : j (aeval p q) = b (aeval P.val (MvPolynomial.map f q)) := by
    induction q using MvPolynomial.induction_on with
    | C a => rw [aeval_C, map_C, aeval_C, AlgHom.commutes, AlgHom.commutes]; rfl
    | add q w hq hw => rw [map_add, map_add, hq, hw, map_add, map_add, map_add]
    | mul_X q i hq =>
      rw [map_mul, aeval_X, map_mul, hq, map_mul, map_X, map_mul, aeval_X, map_mul, hb]
      rfl
  have hz : j (aeval p F) = 0 := (he F).trans (by
    rw [hF, P.aeval_val_eq_zero (show x.val ∈ P.ker from x.property), map_zero])
  obtain ⟨y, hy⟩ := clearTensor f hf t r hc B _ hz
  exact ⟨C r * F, y, by rw [map_mul, map_C, hr, map_one, one_mul, hF],
    by rw [map_mul, aeval_C, ← Algebra.smul_def, hy]⟩

private def jac (W : ι → D) (F : MvPolynomial ι O) : D :=
  P.cotangentSpaceBasis.constr T W
    ((1 : T) ⊗ₜ[P.toExtension.Ring] KaehlerDifferential.D O P.toExtension.Ring F)

private theorem cotangentRules (Q : Algebra.Extension.{0} O T)
    (u : Q.CotangentSpace →ₗ[T] D) (x y : Q.Ring) :
    let j := fun z => u ((1 : T) ⊗ₜ[Q.Ring] KaehlerDifferential.D O Q.Ring z)
    j (x + y) = j x + j y ∧ j (x * y) =
      algebraMap T D (algebraMap Q.Ring T x) * j y +
      algebraMap T D (algebraMap Q.Ring T y) * j x := by
  dsimp only
  constructor
  · rw [map_add, TensorProduct.tmul_add, map_add]
  · rw [Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul T x,
      ← IsScalarTower.algebraMap_smul T y, map_add, map_smul, map_smul,
      Algebra.smul_def, Algebra.smul_def]

private theorem jac_mul (W : ι → D) (F G : MvPolynomial ι O) :
    jac P W (F * G) = algebraMap T D (aeval P.val F) * jac P W G +
      algebraMap T D (aeval P.val G) * jac P W F := by
  rw [← P.algebraMap_apply, ← P.algebraMap_apply]
  exact (cotangentRules P.toExtension (P.cotangentSpaceBasis.constr T W) F G).2

/-- Compute the divided difference before setting t to zero. -/
private theorem polynomialBoundary (f : S →+* O) (t : S)
    (p q w : ι → B) (hw : ∀ i, q i - p i = t • w i)
    (u : B →+* D)
    (hs : ∀ s, u (algebraMap S B s) = algebraMap T D (algebraMap O T (f s)))
    (hp : ∀ i, u (p i) = algebraMap T D (P.val i))
    (hq : ∀ i, u (q i) = algebraMap T D (P.val i))
    (F : MvPolynomial ι S) :
    ∃ z : B, aeval q F - aeval p F = t • z ∧
      u z = jac P (u ∘ w) (MvPolynomial.map f F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, by rw [aeval_C, aeval_C, sub_self, smul_zero], ?_⟩
    have hc : KaehlerDifferential.D O P.toExtension.Ring (C (f a)) = 0 := Derivation.map_algebraMap ..
    simp only [jac, map_C, hc, TensorProduct.tmul_zero, map_zero]
  | add x y hx hy =>
    obtain ⟨a, ha, ea⟩ := hx
    obtain ⟨b, hb, eb⟩ := hy
    refine ⟨a+b, by rw [map_add, map_add, add_sub_add_comm, ha, hb, smul_add], ?_⟩
    rw [map_add, ea, eb, map_add]
    exact (cotangentRules P.toExtension (P.cotangentSpaceBasis.constr T (u ∘ w))
      (MvPolynomial.map f x) (MvPolynomial.map f y)).1.symm
  | mul_X x i hx =>
    obtain ⟨a, ha, ea⟩ := hx
    refine ⟨aeval q x * w i + p i * a, ?_, ?_⟩
    · rw [map_mul, map_mul, aeval_X, aeval_X, smul_add, ← mul_smul_comm, ← mul_smul_comm,
        ← hw, ← ha]
      ring
    · have he : jac P (u ∘ w) (X i) = u (w i) :=
        (congrArg (P.cotangentSpaceBasis.constr T (u ∘ w))
          (P.cotangentSpaceBasis_apply i).symm).trans (Module.Basis.constr_basis _ _ _ _)
      rw [map_add, map_mul, map_mul, hp, readPolynomial P f q u hs hq, ea,
        map_mul, map_X, jac_mul, aeval_X, he]

end Conormal

section Points

variable {f : S →+* O} {X : SimplexCategory ⥤ CommAlgCat.{0} S}
    (a : Chart (reduce f X) T) {D : CommAlgCat.{0} T}

/-- Reading a point on the unmodified simplex, before scalar extension. -/
@[expose] def readPoint {n : SimplexCategory} (u : a.diagram.obj n ⟶ D) :
    X.obj n →+* D :=
  u.hom.toRingHom.comp (red f X n)

private theorem readScalar {n : SimplexCategory} (u : a.diagram.obj n ⟶ D) (s : S) :
    readPoint a u (algebraMap S (X.obj n) s) = algebraMap T D (algebraMap O T (f s)) := by
  let : Algebra S O := f.toAlgebra
  have he : red f X n (algebraMap S (X.obj n) s) = algebraMap O ((reduce f X).obj n) (f s) :=
    (Algebra.TensorProduct.includeRight : X.obj n →ₐ[S] O ⊗[S] X.obj n).commutes s
  exact (congrArg u.hom (he.trans ((a.action n).commutes (f s)).symm)).trans (u.hom.commutes _)

private theorem readVertex {n : SimplexCategory} (u : a.diagram.obj n ⟶ D)
    (k : Fin (n.len+1)) (y : X.obj ⦋0⦌) :
    readPoint a u ((vertex X n k).hom y) = readPoint a (vertex a.diagram n k ≫ u) y := by
  let : Algebra S O := f.toAlgebra
  exact congrArg u.hom (Algebra.TensorProduct.map_tmul (AlgHom.id O O) (vertex X n k).hom 1 y).symm

variable (P : Algebra.Generators O T ι) (p : ι → X.obj ⦋0⦌)

private theorem readPowerAt
    (ha : ∀ i, a.base (P.val i) = red f X ⦋0⦌ (p i))
    (u : a.diagram.obj ⦋0⦌ ⟶ D) (i : ι) :
    readPoint a u (p i) = algebraMap T D (P.val i) :=
  (congrArg u.hom ((ha i).symm.trans (a.action_zero _).symm)).trans (u.hom.commutes _)

private theorem readAtEdge
    (ha : ∀ i, a.base (P.val i) = red f X ⦋0⦌ (p i))
    (t : S) (ht : IsSMulRegular (X.obj ⦋1⦌) t)
    (z : ι → X.obj ⦋1⦌)
    (hz : ∀ i, (vertex X ⦋1⦌ 1).hom (p i) - (vertex X ⦋1⦌ 0).hom (p i) = t • z i)
    (u : a.diagram.obj ⦋1⦌ ⟶ D)
    (F : MvPolynomial ι S) (y : X.obj ⦋0⦌) (hy : aeval p F = t • y) :
    readPoint a (vertex a.diagram ⦋1⦌ 1 ≫ u) y - readPoint a (vertex a.diagram ⦋1⦌ 0 ≫ u) y =
      jac P (readPoint a u ∘ z) (MvPolynomial.map f F) := by
  let v := fun k : Fin 2 => (vertex X ⦋1⦌ k).hom
  have hp (k : Fin 2) (i : ι) : readPoint a u ((v k ∘ p) i) = algebraMap T D (P.val i) :=
    (readVertex a u k (p i)).trans (readPowerAt a P p ha _ _)
  obtain ⟨b, hb, eb⟩ := polynomialBoundary P f t (v 0 ∘ p) (v 1 ∘ p) z hz
    (readPoint a u) (readScalar a u) (hp 0) (hp 1) F
  have he (k : Fin 2) : aeval (v k ∘ p) F = t • v k y := by
    exact (MvPolynomial.comp_aeval_apply p (v k) F).symm.trans (by rw [hy, map_smul])
  rw [he, he, ← smul_sub] at hb
  rw [← readVertex, ← readVertex, ← map_sub, ← eb]
  exact congrArg (readPoint a u) (ht hb)

private theorem readings
    (ha : ∀ i, a.base (P.val i) = red f X ⦋0⦌ (p i))
    (t : S) (ht : IsSMulRegular (X.obj ⦋0⦌) t)
    (hf : Function.Surjective f) (r : S) (hr : f r = 1) (hc : ∀ x, f x = 0 → t ∣ r * x)
    (u v : a.diagram.obj ⦋0⦌ ⟶ D) :
    ∃ Δ : P.toExtension.Cotangent →ₗ[T] D,
      (∀ x : P.toExtension.ker, ∃ (F : MvPolynomial ι S) (y : X.obj ⦋0⦌),
        MvPolynomial.map f F = x.val ∧ aeval p F = t • y) ∧
      ∀ (x : P.toExtension.ker) (F : MvPolynomial ι S) (y : X.obj ⦋0⦌),
        MvPolynomial.map f F = x.val → aeval p F = t • y →
        Δ (.mk x) = readPoint a u y - readPoint a v y := by
  have hl := existsLift P f hf t r hr hc p a.base ha
  obtain ⟨Δ, hΔ⟩ := conormal P f hf t r hr hc ht p (readPoint a u) (readPoint a v)
    (readPolynomial P f p _ (readScalar a u) (readPowerAt a P p ha u))
    (readPolynomial P f p _ (readScalar a v) (readPowerAt a P p ha v)) hl
  exact ⟨Δ, hl, hΔ⟩

/-- The last vertex supplies the new roots. With the roots fixed, the new
divided differences can be specified without prescribing the relation lifts. -/
@[expose] def RootExtension (π : O) (d : ℕ → ℕ)
    (Y : SimplexCategory ⥤ CommAlgCat.{0} T)
    (roots : ι → Y.obj ⦋0⦌) (w : ι → Y.obj ⦋1⦌) (n : ℕ) : Prop :=
  ∀ (C : CommAlgCat.{0} T), IsSMulRegular C (algebraMap O T π) →
    let q := algebraMap T C (algebraMap O T π)
    let e := edge Y w (Fin.last n)
    let V := vertex Y ⦋n+1⦌ (Fin.last _)
    (∀ (φ : Y.obj ⦋n+1⦌ ⟶ C) i, Divided q d (φ.hom (e i))) ∧
    ∀ (u : Y.obj ⦋n⦌ ⟶ C) (b : Y.obj ⦋0⦌ ⟶ C) (W : ι → C),
      (∀ i, Divided q d (W i)) →
        ∃! φ : Y.obj ⦋n+1⦌ ⟶ C, Y.map (initial n) ≫ φ = u ∧
          (∀ i, (V ≫ φ).hom (roots i) = b.hom (roots i)) ∧ ∀ i, φ.hom (e i) = W i

/-- A degree-zero test on pairs of points. The lifts are still taken
before reduction by t. The test involves no conormal module or simplices
of positive degree. -/
@[expose] def VertexTest (π : O) (d : ℕ → ℕ) (t : S) (roots : ι → a.diagram.obj ⦋0⦌) : Prop :=
  ∀ (C : CommAlgCat.{0} T), IsSMulRegular C (algebraMap O T π) →
    ∀ u v : a.diagram.obj ⦋0⦌ ⟶ C,
      let q := algebraMap T C (algebraMap O T π)
      let lift := fun (F : MvPolynomial ι S) (y : X.obj ⦋0⦌) =>
        aeval P.val (MvPolynomial.map f F) = 0 ∧ aeval p F = t • y
      (∀ F y, lift F y → Divided q d (readPoint a u y - readPoint a v y)) ∧
      ((∀ i, u.hom (roots i) = v.hom (roots i)) →
        (∀ F y, lift F y → readPoint a u y = readPoint a v y) → u = v)

private theorem readLast (ha : ∀ i, a.base (P.val i) = red f X ⦋0⦌ (p i))
    (t : S) (ht : IsSMulRegular (X.obj ⦋1⦌) t) (z : ι → X.obj ⦋1⦌)
    (hz : ∀ i, (vertex X ⦋1⦌ 1).hom (p i) - (vertex X ⦋1⦌ 0).hom (p i) = t • z i)
    (n : ℕ) (u : a.diagram.obj ⦋n⦌ ⟶ D) (φ : a.diagram.obj ⦋n+1⦌ ⟶ D)
    (hu : a.diagram.map (initial n) ≫ φ = u)
    (x : P.toExtension.ker) (F : MvPolynomial ι S) (y : X.obj ⦋0⦌)
    (hF : MvPolynomial.map f F = x.val) (hy : aeval p F = t • y) :
    let w := edge a.diagram (fun i => red f X ⦋1⦌ (z i)) (Fin.last n)
    let V := vertex a.diagram ⦋n+1⦌ (Fin.last _)
    let v := vertex a.diagram ⦋n⦌ (Fin.last _)
    ((P.cotangentSpaceBasis.constr T (φ.hom ∘ w)).comp P.toExtension.cotangentComplex) (.mk x) =
      readPoint a (V ≫ φ) y - readPoint a (v ≫ u) y := by
  intro w V v
  let m := a.diagram.map (mkOfSucc (Fin.last n))
  have h₀ : vertex a.diagram ⦋1⦌ 0 ≫ m = v ≫ a.diagram.map (initial n) :=
    (a.diagram.map_comp _ _).symm.trans
      (a.diagram.map_comp (const ⦋0⦌ ⦋n⦌ (Fin.last _)) (initial n))
  have h₁ : vertex a.diagram ⦋1⦌ 1 ≫ m = V := (a.diagram.map_comp _ _).symm
  have e := readAtEdge a P p ha t ht z hz (m ≫ φ) F y hy
  rw [← Category.assoc, h₁, ← Category.assoc, h₀, Category.assoc, hu, hF] at e
  exact e.symm

/-- Paper: Complete III.4.4.1.1, p. 337. Compute the functional on the
twisted conormal module and impose the last vertex on a simplex with
prescribed roots. Its relation lifts agree precisely when the Jacobian
of the edge coordinates equals the functional. -/
theorem edgeOfRoots (ha : ∀ i, a.base (P.val i) = red f X ⦋0⦌ (p i))
    (t : S) (ht : IsSMulRegular (X.obj ⦋0⦌) t) (ht' : IsSMulRegular (X.obj ⦋1⦌) t)
    (hf : Function.Surjective f) (hclear : ∃ r, f r = 1 ∧ ∀ x, f x = 0 → t ∣ r * x)
    (z : ι → X.obj ⦋1⦌)
    (hz : ∀ i, (vertex X ⦋1⦌ 1).hom (p i) - (vertex X ⦋1⦌ 0).hom (p i) = t • z i)
    (π : O) (d : ℕ → ℕ) (roots : ι → a.diagram.obj ⦋0⦌) (n : ℕ)
    (hV : VertexTest a P p π d t roots)
    (hE : RootExtension π d a.diagram roots (fun i => red f X ⦋1⦌ (z i)) n) :
    EdgeEquations π d P a.diagram (fun i => red f X ⦋1⦌ (z i)) n := by
  intro C hC u b q i V w
  let v := vertex a.diagram ⦋n⦌ (Fin.last _) ≫ u
  obtain ⟨r, hr, hc⟩ := hclear
  obtain ⟨Δ, lift, hΔ⟩ := readings a P p ha t ht hf r hr hc b v
  obtain ⟨hd, he⟩ := hE C hC
  have rel (x : P.toExtension.ker) (F : MvPolynomial ι S) (h : MvPolynomial.map f F = x.val) :
      aeval P.val (MvPolynomial.map f F) = 0 :=
    (congrArg (aeval P.val) h).trans (P.aeval_val_eq_zero x.property)
  refine ⟨Δ, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨x, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective x
    obtain ⟨F, y, hF, hy⟩ := lift x
    rw [hΔ x F y hF hy]
    exact (hV C hC b v).1 F y ⟨rel _ _ hF, hy⟩
  · intro φ hφ hb
    refine ⟨hd φ, LinearMap.ext fun x => ?_⟩
    obtain ⟨x, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective x
    obtain ⟨F, y, hF, hy⟩ := lift x
    have e := readLast a P p ha t ht' z hz n u φ hφ x F y hF hy
    rw [← hb] at hΔ
    exact e.trans (hΔ x F y hF hy).symm
  · intro W hW H
    obtain ⟨φ, ⟨hi, hr, hw⟩, hun⟩ := he u b W hW
    refine ⟨φ, ⟨hi, (hV C hC (V ≫ φ) b).2 hr ?_, hw⟩, ?_⟩
    · rintro F y ⟨hF, hy⟩
      let x : P.toExtension.ker := ⟨MvPolynomial.map f F, (P.algebraMap_apply _).trans hF⟩
      have hx : φ.hom ∘ w = W := funext hw
      have e := readLast a P p ha t ht' z hz n u φ hi x F y rfl hy
      exact sub_left_inj.mp (e.symm.trans ((LinearMap.congr_fun
        (show (P.cotangentSpaceBasis.constr T (φ.hom ∘ w)).comp P.toExtension.cotangentComplex =
          Δ by rw [hx, H]) (.mk x)).trans (hΔ x F y rfl hy)))
    · rintro ψ ⟨hi', hb', hw'⟩
      exact hun ψ ⟨hi', fun j => DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hb') _, hw'⟩

end Points
end Masullo.ADIII.HTPresentation
