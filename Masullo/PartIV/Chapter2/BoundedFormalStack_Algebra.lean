module

public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
import Masullo.PartIV.Chapter2.BoundedFormalStack_Algebra_Imports

/-! Complete IV.2.4.4. Algebraic lemmas for monic windows, frame congruences, and contraction. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open scoped Polynomial TensorProduct Matrix

section Projectivity

open LinearMap TensorProduct

variable {B F : Type*} [CommRing B] [AddCommGroup F] [Module B F]

private theorem flat_cokernel_of_ideal_lifts [Module.Flat B F] (d : F →ₗ[B] F)
    (h : ∀ (I : Ideal B) (x : F), d x ∈ I • (⊤ : Submodule B F) →
      ∃ y ∈ I • (⊤ : Submodule B F), d y = d x) :
    Module.Flat B (F ⧸ d.range) := by
  let Q := F ⧸ d.range
  let q : F →ₗ[B] Q := d.range.mkQ
  have hq : Function.Surjective q := Submodule.mkQ_surjective _
  have hex : Function.Exact d q := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ]
  apply Module.Flat.iff_rTensor_injective'.2
  intro I
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨w, rfl⟩ := lTensor_surjective I hq z
  let i : I ⊗[B] F →ₗ[B] F := (TensorProduct.lid B F).toLinearMap ∘ₗ I.subtype.rTensor F
  have hi : Function.Injective i := (TensorProduct.lid B F).injective.comp
    (Module.Flat.rTensor_preserves_injective_linearMap _ I.subtype_injective)
  have hI : i.range = I • (⊤ : Submodule B F) := by
    dsimp only [i]
    rw [LinearMap.range_comp, Submodule.map_range_rTensor_subtype_lid]
  have hcomm : q ∘ₗ i = (TensorProduct.lid B Q).toLinearMap ∘ₗ I.subtype.rTensor Q ∘ₗ q.lTensor I := by
    ext x y
    simp [i]
  have hy : q (i w) = 0 := by
    rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply, LinearMap.comp_apply, hz, map_zero]
  obtain ⟨x, hx⟩ := (hex (i w)).mp hy
  have hxmem : d x ∈ I • (⊤ : Submodule B F) := by
    rw [hx, ← hI]
    exact LinearMap.mem_range_self i w
  obtain ⟨v, hv, hdv⟩ := h I x hxmem
  rw [← hI] at hv
  obtain ⟨w', hw'⟩ := hv
  have hdcomm : i ∘ₗ d.lTensor I = d ∘ₗ i := by
    ext x y
    simp [i]
  have hw : d.lTensor I w' = w := hi (by
    rw [← LinearMap.comp_apply, hdcomm, LinearMap.comp_apply, hw', hdv, hx])
  exact (lTensor_exact I hex hq w).mpr ⟨w', hw⟩

theorem finite_free_cokernel_projective_of_reductions [Module.Free B F] [Module.Finite B F]
    (d e : F →ₗ[B] F) (hde : ∀ x, d (e x) = 0)
    (h : ∀ I : Ideal B, ∀ x, d x ∈ I • (⊤ : Submodule B F) →
      ∃ y, x - e y ∈ I • (⊤ : Submodule B F)) :
    Module.Projective B (F ⧸ d.range) := by
  have : Module.Flat B (F ⧸ d.range) := flat_cokernel_of_ideal_lifts d fun I x hx => by
    obtain ⟨y, hy⟩ := h I x hx
    exact ⟨x - e y, hy, by rw [map_sub, hde, sub_zero]⟩
  have : Module.Finite B d.range := Module.Finite.range d
  have : Module.FinitePresentation B (F ⧸ d.range) :=
    Module.finitePresentation_of_free_of_surjective (Submodule.mkQ d.range)
      (Submodule.mkQ_surjective _) (by rw [Submodule.ker_mkQ]; exact Submodule.FG.of_finite)
  exact Module.Flat.projective_of_finitePresentation

end Projectivity

section Window

variable {B : Type*} [CommRing B]

theorem distinguished_polynomial_map {C : Type*} [CommRing C]
    (f : B →+* C) {J : Ideal B} {T : B[X]} (hT : T.IsDistinguishedAt J) :
    (T.map f).IsDistinguishedAt (J.map f) :=
  ⟨⟨fun {i} hi => by
    rw [Polynomial.coeff_map]
    exact Ideal.mem_map_of_mem f (hT.1.1 (hi.trans_le Polynomial.natDegree_map_le))⟩,
    hT.monic.map f⟩

theorem distinguished_window_reduction {J : Ideal B} [IsAdicComplete J B] {T : B[X]}
    (hT : T.IsDistinguishedAt J) (I : Ideal B)
    [IsAdicComplete (J.map (Ideal.Quotient.mk I)) (B ⧸ I)] :
    let f := Ideal.Quotient.mk I
    let T' := T.map f
    let S := PowerSeries B ⧸ Ideal.span {(T : PowerSeries B)}
    let S' := PowerSeries (B ⧸ I) ⧸ Ideal.span {(T' : PowerSeries (B ⧸ I))}
    ∃ q : S →+* S', Function.Surjective q ∧
      (∀ x, q x = 0 ↔ x ∈ I • (⊤ : Submodule B S)) ∧
      ∀ x : PowerSeries B, q (Ideal.Quotient.mk _ x) =
        Ideal.Quotient.mk _ (PowerSeries.map f x) := by
  intro f T' S S'
  let e : AdjoinRoot T ≃ₐ[B] S := hT.algEquivQuotient
  let e' : AdjoinRoot T' ≃ₐ[B ⧸ I] S' := (distinguished_polynomial_map f hT).algEquivQuotient
  let w : (AdjoinRoot T ⧸ I.map (AdjoinRoot.of T)) ≃+* AdjoinRoot T' :=
    AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot I T
  let j : S →+* S' := Ideal.quotientMap _ (PowerSeries.map f) (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, ← Polynomial.polynomial_map_coe]
    exact Ideal.subset_span (Set.mem_singleton _))
  let m := Ideal.Quotient.mk (I.map (AdjoinRoot.of T))
  have hcomm (x : AdjoinRoot T) : j (e x) = e' (w (m x)) := by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    have hw : w (m (AdjoinRoot.mk T p)) = AdjoinRoot.mk T' (p.map f) :=
      AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot_mk_of I T p
    rw [hw]
    change j (Ideal.Quotient.mk _ (p : PowerSeries B)) =
      Ideal.Quotient.mk _ ((p.map f : (B ⧸ I)[X]) : PowerSeries (B ⧸ I))
    rw [Ideal.quotientMap_mk]
    exact congrArg (Ideal.Quotient.mk (Ideal.span {(T' : PowerSeries (B ⧸ I))}))
      Polynomial.polynomial_map_coe.symm
  refine ⟨j, ?_, ?_, fun _ => Ideal.quotientMap_mk⟩
  · intro y
    obtain ⟨y, rfl⟩ := e'.surjective y
    obtain ⟨y, rfl⟩ := w.surjective y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := I.map (AdjoinRoot.of T)) y
    exact ⟨e y, hcomm y⟩
  · intro x
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [hcomm, map_eq_zero_iff _ e'.injective, map_eq_zero_iff _ w.injective]
    change Ideal.Quotient.mk (I.map (AdjoinRoot.of T)) x = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
    have hmaps : (I.map (AdjoinRoot.of T)).map e.toRingHom = I.map (algebraMap B S) := by
      rw [Ideal.map_map]
      congr 1
      exact RingHom.ext (e.commutes)
    rw [← hmaps, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, he⟩ => e.injective he ▸ hy⟩

theorem nilpotent_ideal_adic_complete (a : B) (ha : IsNilpotent a) :
    IsAdicComplete (Ideal.span {a}) B := by
  obtain ⟨m, hm⟩ := ha
  apply TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := m)
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, hm, Ideal.span_singleton_eq_bot.mpr rfl]

theorem distinguished_series_regular {J : Ideal B} [IsHausdorff J B] {T : B[X]}
    (hT : T.IsDistinguishedAt J) : IsRegular (T : PowerSeries B) := by
  refine (Commute.isRegular_iff (fun b => Commute.all _ b)).mpr ?_
  intro u v huv
  have hz := ((T : PowerSeries B).isWeierstrassDivisionAt_zero J).degree_lt
  have he : (T : PowerSeries B) * u + ((0 : B[X]) : PowerSeries B) =
      (T : PowerSeries B) * v + ((0 : B[X]) : PowerSeries B) :=
    congrArg (fun f : PowerSeries B => f + ((0 : B[X]) : PowerSeries B)) huv
  exact (hT.isWeierstrassDivisorAt'.eq_of_mul_add_eq_mul_add hz hz he).1

end Window

section Frame
open scoped Matrix
variable {B : Type*} [CommRing B] {r : ℕ}
local notation "MatP" => Matrix (Fin r) (Fin r) B[X]
local notation "MatS" => Matrix (Fin r) (Fin r) (PowerSeries B)
local notation "i₀" => Polynomial.coeToPowerSeries.ringHom (R := B)
local notation "sX" => (PowerSeries.X : PowerSeries B)
local notation "pX" => (Polynomial.X : B[X])

theorem polynomial_map_mulVec (M : MatP) (x : Fin r → B[X]) :
    i₀ ∘ M.mulVec x = (M.map i₀).mulVec (i₀ ∘ x) :=
  funext (RingHom.map_mulVec i₀ M x)

theorem polynomial_coe_smul (n : ℕ) (v : Fin r → B[X]) :
    i₀ ∘ (pX^n • v) = sX^n • (i₀ ∘ v) := by
  funext j
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_pow,
    show i₀ pX = sX from Polynomial.coe_X]

theorem polynomial_frame_divisibility {U : Submodule B[X] (Fin r → B[X])}
    {A : MatS} (hU : ∀ v, v ∈ U ↔ ∃ w, i₀ ∘ v = A.mulVec w)
    (n : ℕ) (v : Fin r → B[X]) :
    (∃ z ∈ U, v = pX^n • z) ↔ ∃ w, i₀ ∘ v = sX^n • A.mulVec w := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw⟩ := (hU z).mp hz
    exact ⟨w, by rw [polynomial_coe_smul, hw]⟩
  · rintro ⟨w, hw⟩
    have hd (j : Fin r) : pX^n ∣ v j := by
      have hs : sX^n ∣ (v j : PowerSeries B) := ⟨A.mulVec w j, congrFun hw j⟩
      rw [Polynomial.X_pow_dvd_iff]
      exact fun k hk => (Polynomial.coeff_coe _ _).symm.trans
        (PowerSeries.X_pow_dvd_iff.mp hs k hk)
    choose z hz using hd
    have hv : v = pX^n • z := funext hz
    refine ⟨z, (hU z).mpr ⟨w, ?_⟩, hv⟩
    rw [hv, polynomial_coe_smul] at hw
    exact funext fun j => PowerSeries.X_pow_mul_injective (congrFun hw j)

theorem polynomial_frame_matrix_error {U : Submodule B[X] (Fin r → B[X])}
    {A : MatS} (hU : ∀ v, v ∈ U ↔ ∃ w, i₀ ∘ v = A.mulVec w)
    (n : ℕ) (M : MatP) :
    (∀ x, ∃ z ∈ U, M.mulVec x = pX^n • z) ↔
      ∃ Z : MatS, M.map i₀ = sX^n • (A * Z) := by
  constructor
  · intro h
    have hc (j : Fin r) : ∃ w, (M.map i₀).col j = sX^n • A.mulVec w := by
      obtain ⟨w, hw⟩ := (polynomial_frame_divisibility hU n _).mp (h (Pi.single j 1))
      rw [polynomial_map_mulVec] at hw
      have hs : i₀ ∘ (Pi.single j (1 : B[X])) = Pi.single j 1 := by
        funext k
        simp only [Function.comp_apply, Pi.single_apply, apply_ite i₀, map_one, map_zero]
      rw [hs, Matrix.mulVec_single_one] at hw
      exact ⟨w, hw⟩
    choose w hw using hc
    refine ⟨Matrix.of (fun a b => w b a), ?_⟩
    apply Matrix.ext
    intro a b
    exact congrFun (hw b) a
  · rintro ⟨Z, hZ⟩ x
    apply (polynomial_frame_divisibility hU n _).mpr
    refine ⟨Z.mulVec (i₀ ∘ x), ?_⟩
    rw [polynomial_map_mulVec, hZ, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

end Frame

section FrameIteration
open scoped Matrix
variable {B : Type*} [CommRing B] {r : ℕ}

theorem iterate_frame_spanning (U : Submodule B[X] (Fin r → B[X]))
    (M : Matrix (Fin r) (Fin r) B[X]) (n : ℕ)
    (hspan : ∀ y ∈ U, ∃ x, ∃ z ∈ U, y = M.mulVec x + (Polynomial.X : B[X])^n • z) :
    ∀ m y, y ∈ U → ∃ x, ∃ z ∈ U, y = M.mulVec x + (Polynomial.X : B[X])^(n*m) • z := by
  intro m
  induction m with
  | zero =>
    intro y hy
    exact ⟨0, y, hy, by rw [Nat.mul_zero, pow_zero, one_smul, Matrix.mulVec_zero, zero_add]⟩
  | succ m ih =>
    intro y hy
    obtain ⟨x, z, hz, he⟩ := hspan y hy
    obtain ⟨v, w, hw, he'⟩ := ih z hz
    refine ⟨x + (Polynomial.X : B[X])^n • v, w, hw, ?_⟩
    rw [he, he', Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_smul,
      Nat.mul_succ, pow_add, mul_comm ((Polynomial.X : B[X]) ^ (n*m)), add_assoc]

end FrameIteration

section ReverseFrame
open scoped Matrix
variable {B : Type*} [CommRing B] {r : ℕ}
local notation "MatP" => Matrix (Fin r) (Fin r) B[X]
local notation "MatS" => Matrix (Fin r) (Fin r) (PowerSeries B)
local notation "i₀" => Polynomial.coeToPowerSeries.ringHom (R := B)
local notation "sX" => (PowerSeries.X : PowerSeries B)
local notation "pX" => (Polynomial.X : B[X])

theorem distinguished_dvd_X_pow (a : B) (ha : IsNilpotent a)
    {T : B[X]} (hT : T.IsDistinguishedAt (Ideal.span {a})) :
    ∃ k : ℕ, T ∣ pX^k := by
  let S := AdjoinRoot T
  let x : S := AdjoinRoot.root T
  have hx : Polynomial.aeval x T = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  obtain ⟨e, he⟩ := ha
  have hmem := hT.toIsWeaklyEisensteinAt.pow_natDegree_le_of_aeval_zero_of_monic_mem_map hx hT.monic
    T.natDegree Polynomial.natDegree_map_le
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hmem
  obtain ⟨y, hy⟩ := hmem
  have hzero : x^(T.natDegree * e) = 0 := by
    rw [pow_mul, hy, mul_pow, ← map_pow, he, map_zero, zero_mul]
  refine ⟨T.natDegree * e, ?_⟩
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_pow, AdjoinRoot.mk_X]
  exact hzero

theorem one_sub_X_pow_matrix_unit (n : ℕ) (hn : 0 < n) (Z : MatS) :
    IsUnit (1 - sX^n • Z) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_sub _ (map_sub _),
    Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_smulₛₗ PowerSeries.constantCoeff PowerSeries.constantCoeff _ (fun _ => map_mul _ _ _),
    map_pow, PowerSeries.constantCoeff_X, zero_pow hn.ne', zero_smul, sub_zero, Matrix.det_one]
  exact isUnit_one

end ReverseFrame

section PolynomialRemainder

theorem distinguished_polynomial_pow {V : Type*} [CommRing V] {I : Ideal V}
    {P : V[X]} (hP : P.IsDistinguishedAt I) (a : ℕ) : (P ^ a).IsDistinguishedAt I := by
  induction a with
  | zero =>
    rw [pow_zero]
    exact ⟨⟨fun {_} hi => by rw [Polynomial.natDegree_one] at hi; omega⟩, Polynomial.monic_one⟩
  | succ a ih =>
    rw [pow_succ]
    exact ih.mul hP

theorem bounded_frobenius_remainder {O V : Type*} [CommRing O] [CommRing V] [Algebra O V]
    (π : O) [IsAdicComplete (Ideal.span {π}) O] [Module.Finite O V] [Algebra.Etale O V]
    (P : V[X]) (hp : P.Monic)
    (he : ∀ i < P.natDegree, algebraMap O V π ∣ P.coeff i)
    (t : PowerSeries V) (ht : Associated t (P : PowerSeries V))
    (N n : ℕ) (hn : 0 < n) :
    ∃ Ψ : V[X], Polynomial.X * P ∣ Ψ ∧
      ((PowerSeries.X : PowerSeries V)^n * (P : PowerSeries V)^(2*N)) ∣
        PowerSeries.X*t - (Ψ : PowerSeries V) := by
  let I := Ideal.span {algebraMap O V π}
  have : Module.FinitePresentation O V := Module.FinitePresentation.of_finite_of_finitePresentation O V
  have : Module.Projective O V := Module.Flat.projective_of_finitePresentation
  have : IsAdicComplete I V := by
    have : IsAdicComplete (Ideal.span {π}) V := IsAdicComplete.of_finite_projective _ _
    dsimp only [I]
    rw [← Set.image_singleton, ← Ideal.map_span]
    exact (IsAdicComplete.map_algebraMap_iff (Ideal.span {π}) V).mpr inferInstance
  have hP : P.IsDistinguishedAt I :=
    ⟨⟨fun {i} hi => Ideal.mem_span_singleton.mpr (he i hi)⟩, hp⟩
  have hX : (Polynomial.X : V[X]).IsDistinguishedAt I := by
    refine ⟨⟨?_⟩, Polynomial.monic_X⟩
    intro i hi
    have hi0 : i = 0 := by have := hi.trans_le Polynomial.natDegree_X_le; omega
    rw [hi0, Polynomial.coeff_X_zero]
    exact I.zero_mem
  let Q : V[X] := Polynomial.X^(n-1) * P^(2*N-1)
  have hQ : Q.IsDistinguishedAt I :=
    (distinguished_polynomial_pow hX _).mul (distinguished_polynomial_pow hP _)
  obtain ⟨w, hw⟩ := ht.symm
  let H := hQ.isWeierstrassDivisorAt'
  let R := H.mod (w : PowerSeries V)
  let q := H.div (w : PowerSeries V)
  have hdiv : (w : PowerSeries V) = (Q : PowerSeries V) * q + (R : PowerSeries V) :=
    (H.isWeierstrassDivisionAt_div_mod (w : PowerSeries V)).eq_mul_add
  refine ⟨Polynomial.X * P * R, dvd_mul_right _ _, ?_⟩
  have hQcoe : (Q : PowerSeries V) = PowerSeries.X^(n-1) * (P : PowerSeries V)^(2*N-1) := by
    dsimp only [Q]
    rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_pow, Polynomial.coe_X]
  have hpoly : ((Polynomial.X * P * R : V[X]) : PowerSeries V) =
      PowerSeries.X * (P : PowerSeries V) * (R : PowerSeries V) := by
    rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_X]
  rw [← hw, hpoly, ← mul_assoc, ← mul_sub, hdiv, add_sub_cancel_right]
  rw [← mul_assoc, hQcoe]
  have hPpow : (P : PowerSeries V)^(2*N) ∣ (P : PowerSeries V)^(1+(2*N-1)) :=
    pow_dvd_pow _ (by omega)
  have hprod : PowerSeries.X * (P : PowerSeries V) *
      (PowerSeries.X^(n-1) * (P : PowerSeries V)^(2*N-1)) =
        PowerSeries.X^n * (P : PowerSeries V)^(1+(2*N-1)) := by
    calc
      _ = (PowerSeries.X^1 * PowerSeries.X^(n-1)) *
          ((P : PowerSeries V)^1 * (P : PowerSeries V)^(2*N-1)) := by
        simp only [pow_one]
        ac_rfl
      _ = _ := by rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hn]
  rw [hprod]
  exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ hPpow) _

end PolynomialRemainder

section NilpotentChart

theorem nilpotent_chart_data {B : Type*} [CommRing B]
    (a : B) (nil : IsNilpotent a) (P : B[X])
    (hp : P.IsDistinguishedAt (Ideal.span {a})) (h₀ : a ∣ P.coeff 0)
    (t : PowerSeries B) (ht : Associated t (P : PowerSeries B))
    (σ : B →+* B) (hσ : σ a = a) :
    let I := (Ideal.span {a}).comap PowerSeries.constantCoeff
    ∃ φ : PowerSeries B →+* PowerSeries B,
      (∀ f, φ f = PowerSeries.subst (PowerSeries.X*t) (PowerSeries.map σ f)) ∧
      IsAdicComplete I (PowerSeries B) ∧ PowerSeries.X ∈ I ∧ t ∈ I ∧
      φ PowerSeries.X = PowerSeries.X*t ∧ I.map φ ≤ I ∧ IsRegular t := by
  intro I
  let J := Ideal.span {a}
  have : IsAdicComplete J B := by
    obtain ⟨m, hm⟩ := nil
    apply TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := m)
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, hm, Ideal.span_singleton_eq_bot.mpr rfl]
  have hI : IsAdicComplete I (PowerSeries B) := PowerSeries.isAdicComplete_comap_constantCoeff J
  have hX : (PowerSeries.X : PowerSeries B) ∈ I := by
    rw [Ideal.mem_comap, PowerSeries.constantCoeff_X]
    exact J.zero_mem
  obtain ⟨w, hw⟩ := ht.symm
  have htI : t ∈ I := by
    rw [← hw, Ideal.mem_comap, map_mul, Polynomial.constantCoeff_coe]
    exact J.mul_mem_right _ (Ideal.mem_span_singleton.mpr h₀)
  have hsub : PowerSeries.constantCoeff (PowerSeries.X*t) = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]
  let hs := PowerSeries.HasSubst.of_constantCoeff_zero hsub
  let φ := (PowerSeries.substAlgHom hs (R := B)).toRingHom.comp (PowerSeries.map σ)
  have hφ (f : PowerSeries B) : φ f = PowerSeries.subst (PowerSeries.X*t) (PowerSeries.map σ f) := by
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, PowerSeries.coe_substAlgHom]
  refine ⟨φ, hφ, hI, hX, htI, ?_, ?_, ?_⟩
  · rw [hφ, PowerSeries.map_X, PowerSeries.subst_X hs]
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    have hf₀ : a ∣ PowerSeries.constantCoeff f := Ideal.mem_span_singleton.mp hf
    have hconst : PowerSeries.constantCoeff (φ f) = PowerSeries.constantCoeff (PowerSeries.map σ f) := by
      rw [hφ]
      exact (PowerSeries.constantCoeff_subst_of_constantCoeff_zero hsub (PowerSeries.map σ f)).trans
        (Algebra.algebraMap_self_apply _)
    change PowerSeries.constantCoeff (φ f) ∈ J
    rw [hconst, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, Ideal.mem_span_singleton]
    simpa only [hσ] using map_dvd σ hf₀
  · have hP : IsRegular (P : PowerSeries B) := by
      refine (Commute.isRegular_iff (fun b => Commute.all _ b)).mpr ?_
      intro u v huv
      have hz := ((P : PowerSeries B).isWeierstrassDivisionAt_zero J).degree_lt
      have he : (P : PowerSeries B) * u + ((0 : B[X]) : PowerSeries B) =
          (P : PowerSeries B) * v + ((0 : B[X]) : PowerSeries B) :=
        congrArg (fun f : PowerSeries B => f + ((0 : B[X]) : PowerSeries B)) huv
      exact (hp.isWeierstrassDivisorAt'.eq_of_mul_add_eq_mul_add hz hz he).1
    rw [← hw]
    exact hP.mul w.isRegular

end NilpotentChart

section Arrow
open scoped Matrix
variable {B : Type*} [CommRing B] {r : ℕ}
local notation "MP" => Matrix (Fin r) (Fin r) B[X]
local notation "MS" => Matrix (Fin r) (Fin r) (PowerSeries B)
local notation "sX" => (PowerSeries.X : PowerSeries B)
local notation "i₀" => Polynomial.coeToPowerSeries.ringHom (R := B)
local notation "GLS" => GL (Fin r) (PowerSeries B)

theorem substitution_polynomial_error (σ : B →+* B) (Ψ : B[X])
    {t : PowerSeries B} (φ : PowerSeries B →+* PowerSeries B) (hφX : φ sX = sX * t)
    (hφC : ∀ b, φ (PowerSeries.C b) = PowerSeries.C (σ b))
    (d : PowerSeries B) (hd : d ∣ sX * t - (Ψ : PowerSeries B)) :
    ∀ p : B[X], d ∣ φ (i₀ p) -
      i₀ ((Polynomial.eval₂RingHom (Polynomial.C.comp σ) Ψ) p) := by
  let q := Ideal.Quotient.mk (Ideal.span {d})
  let f := Polynomial.eval₂RingHom (Polynomial.C.comp σ) Ψ
  have he : q.comp (φ.comp i₀) = q.comp ((i₀).comp f) := by
    apply Polynomial.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C, hφC, f, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply]
    · simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X, hφX, f, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hd)
  intro p
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp
    (DFunLike.congr_fun he p))

theorem matrix_sub_divisibility (d : PowerSeries B) (F H : MS)
    (h : ∀ i j, d ∣ (F-H) i j) : ∃ Q : MS, F-H = d • Q := by
  choose q hq using h
  exact ⟨Matrix.of q, Matrix.ext fun i j => hq i j⟩

end Arrow

end Masullo.PartIV.Shtukas
