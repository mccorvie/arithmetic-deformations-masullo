module

public import Masullo.PartIV.Chapter1.LocalCompletionCoefficients
import Masullo.PartIV.Chapter1.LocalCompletionComparison_Orbits_Imports

/-! Finite fibres on the local test site. Two sheets belong to the same
orbit if no compatible idempotent separates them. We use finite products
and the open and closed image of a finite étale map. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion

open Masullo.ADIII CategoryTheory
open scoped TensorProduct

universe u

section

open Algebra.FormallyUnramified

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]

private theorem idem_one {Ω : Type u} [Field Ω] (f : A →+* Ω) {e : A}
    (he : IsIdempotentElem e) : f e ≠ 0 ↔ f e = 1 := by
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map f) with h|h <;> simp [h]

private theorem idem_ext {e d : A} (he : IsIdempotentElem e) (hd : IsIdempotentElem d)
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : A →+* Ω), x e = 1 ↔ x d = 1) : e = d := by
  apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem he hd
  apply TopologicalSpace.Opens.ext
  ext p
  let L := p.asIdeal.ResidueField
  let i := algebraMap L (AlgebraicClosure L)
  let f := i.comp (algebraMap A L)
  have hf (a : A) : f a ≠ 0 ↔ a ∉ p.asIdeal := by
    rw [show f a = i (algebraMap A L a) from rfl, map_ne_zero_iff i i.injective]
    apply not_congr
    exact (RingHom.mem_ker (f := algebraMap A L) (r := a)).symm.trans (by
      rw [show RingHom.ker (algebraMap A L) = p.asIdeal from p.asIdeal.ker_algebraMap_residueField])
  show p ∈ PrimeSpectrum.basicOpen e ↔ p ∈ PrimeSpectrum.basicOpen d
  rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.mem_basicOpen, ← hf, ← hf,
    idem_one f he, idem_one f hd]
  exact h _ f

private theorem fibre_power [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
    (h : A →ₐ[R] A)
    (hi : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra R Ω],
      Function.Injective (fun x : A →ₐ[R] Ω ↦ x.comp h)) :
    ∃ n : ℕ, 0 < n ∧ h ^ n = AlgHom.id R A := by
  classical
  have : Module.FinitePresentation R A := .of_finite_of_finitePresentation _ _
  obtain ⟨m, hm⟩ :=
    (Module.isLocallyConstant_rankAtStalk (R := R) (M := A)).range_finite.bddAbove
  refine ⟨m.factorial, Nat.factorial_pos _, equalizerIdempotent_eq_one_iff.mp ?_⟩
  apply idem_ext (isIdempotentElem_equalizerIdempotent _ _) IsIdempotentElem.one
  intro Ω _ _ x
  let _ := (x.comp (algebraMap R A)).toAlgebra
  let y : A →ₐ[R] Ω := { toRingHom := x, commutes' := fun _ ↦ rfl }
  let _ := Fintype.ofFinite (A →ₐ[R] Ω)
  let f : (A →ₐ[R] Ω) → (A →ₐ[R] Ω) := fun b ↦ b.comp h
  have hle : Fintype.card (A →ₐ[R] Ω) ≤ m := by
    rw [← Nat.card_eq_fintype_card, TauCeti.Algebra.Etale.card_algHom_eq_rankAtStalk]
    exact hm (Set.mem_range_self _)
  have hp : f^[m.factorial] y = y := by
    obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial hle
    rw [ha, Function.iterate_mul, Function.injective_iff_iterate_factorial_card_eq_id.mp (hi Ω)]
    exact Function.iterate_fixed rfl _
  have hv (n : ℕ) : y.comp (h ^ n) = f^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, Function.iterate_succ_apply', ← ih]; rfl
  show y (equalizerIdempotent _ _) = 1 ↔ y 1 = 1
  rw [map_one, eq_self, iff_true, map_equalizerIdempotent, equalizerIdempotent_eq_one_iff, hv, hp]
  rfl

/-- If the absolute cardinality power factors through a semilinear
endomorphism followed by a relative endomorphism of a finite étale
algebra, all elements fixed by the first map satisfy a common separable
equation over the finite field. -/
theorem invariant_equation [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
    {k : Type u} [Field k] [Finite k] (i : k →+* A) (s : A →+* A) (h : A →ₐ[R] A)
    (hf : ∀ a, h (s a) = a ^ Nat.card k) (z : A) (hz : s z = z) :
    ∃ P : Polynomial k, P.Monic ∧ P.Separable ∧ P.eval₂ i z = 0 := by
  classical
  let _ := Fintype.ofFinite k
  obtain ⟨n, hn, he⟩ := fibre_power h (by
    intro Ω _ _ _ x y hxy
    let _ := (x.toRingHom.comp i).toAlgebra
    apply AlgHom.ext
    intro b
    have e : x (h (s b)) = y (h (s b)) := AlgHom.congr_fun hxy (s b)
    rw [hf, map_pow, map_pow, Nat.card_eq_fintype_card] at e
    apply (FiniteField.frobeniusAlgHom k Ω).injective
    show (FiniteField.frobeniusAlgHom k Ω) (x b) = (FiniteField.frobeniusAlgHom k Ω) (y b)
    rw [FiniteField.coe_frobeniusAlgHom]
    exact e)
  have iter (m : ℕ) : (h ^ m) z = z ^ (Nat.card k ^ m) := by
    induction m with
    | zero => rw [pow_zero, pow_zero, pow_one]; rfl
    | succ m ih =>
      have ht := hf z
      rw [hz] at ht
      rw [pow_succ, pow_succ]
      show (h ^ m) (h z) = _
      rw [ht, map_pow, ih, pow_mul]
  let N := Nat.card k ^ n
  have hN : 1 < N := one_lt_pow₀ (by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card) hn.ne'
  have hc : (N : k) = 0 := by
    rw [show N = Nat.card k ^ n from rfl, Nat.cast_pow, Nat.card_eq_fintype_card,
      FiniteField.cast_card_eq_zero, zero_pow hn.ne']
  refine ⟨Polynomial.X ^ N - Polynomial.X, Polynomial.monic_X_pow_sub ?_, ?_, ?_⟩
  · rw [Polynomial.degree_X]
    exact_mod_cast hN
  · unfold Polynomial.Separable
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, hc, map_zero, zero_mul,
      Polynomial.derivative_X, zero_sub]
    exact ⟨0, -1, by rw [zero_mul, neg_mul_neg, one_mul, zero_add]⟩
  · have hz' := iter n
    rw [he, AlgHom.id_apply] at hz'
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, sub_eq_zero]
    exact hz'.symm

private theorem image_indicator [Algebra R A] [Algebra R B] [Algebra.Etale R A]
    [Algebra.Etale R B] [Module.Finite R B] (f : A →ₐ[R] B) {e : B} (he : IsIdempotentElem e) :
    ∃ d : A, IsIdempotentElem d ∧
      ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : A →+* Ω), x d = 1 ↔
        ∃ y : B →+* Ω, y.comp f.toRingHom = x ∧ y e = 1 := by
  let _ := f.toRingHom.toAlgebra
  let _ : IsScalarTower R A B := .of_algebraMap_eq' f.comp_algebraMap.symm
  let _ := Algebra.Etale.of_restrictScalars R A B
  let _ := Module.Finite.of_restrictScalars_finite R A B
  let I := Ideal.span {1 - e}
  let T := B ⧸ I
  let _ : Algebra.Etale A T := TauCeti.Algebra.Etale.quotient_span_singleton he.one_sub
  have : Module.FinitePresentation A T := .of_finite_of_finitePresentation _ _
  have hc := (Module.isLocallyConstant_rankAtStalk (R := A) (M := T)).isClopen_fiber 0
  obtain ⟨d, hd, hu⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hc.compl
  refine ⟨d, hd, ?_⟩
  intro Ω _ _ x
  let _ := x.toAlgebra
  let p := (IsLocalRing.closedPoint Ω).comap x
  have hx : x d = 1 ↔ p ∈ PrimeSpectrum.basicOpen d := by
    rw [PrimeSpectrum.mem_basicOpen, ← idem_one x hd]
    show x d ≠ 0 ↔ x d ∉ IsLocalRing.maximalIdeal Ω
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  rw [hx, ← SetLike.mem_coe, ← hu]
  show Module.rankAtStalk T p ≠ 0 ↔ _
  have hr : Nat.card (T →ₐ[A] Ω) = Module.rankAtStalk T p :=
    TauCeti.Algebra.Etale.card_algHom_eq_rankAtStalk Ω
  rw [← hr, ← Nat.pos_iff_ne_zero, Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨y⟩, -⟩
    refine ⟨y.toRingHom.comp (Ideal.Quotient.mk I), RingHom.ext fun a ↦ y.commutes a, ?_⟩
    have h : Ideal.Quotient.mk I (1 - e) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [map_sub, map_one] at h
    rw [RingHom.comp_apply, ← sub_eq_zero.mp h, map_one]
  · rintro ⟨y, hy, h⟩
    have hI : I ≤ RingHom.ker y := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
      show y (1 - e) = 0
      rw [map_sub, map_one, h, sub_self]))
    exact ⟨⟨{ toRingHom := Ideal.Quotient.lift I y (fun _ hz ↦ hI hz)
              commutes' := RingHom.congr_fun hy }⟩, inferInstance⟩

private theorem idem_over_fibre [IsDomain R] [Algebra R A] [Algebra.Etale R A]
    [Module.Finite R A] (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra R Ω]
    {e : A} (he : IsIdempotentElem e) (h : ∀ x : A →ₐ[R] Ω, x e = 1) : e = 1 := by
  obtain ⟨d, hd, hs⟩ := image_indicator (Algebra.ofId R A) he.one_sub
  have hz : d = 0 := by
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp hd with h0|h1
    · exact h0
    obtain ⟨y, hy, hy'⟩ := (hs Ω (algebraMap R Ω)).mp (by rw [h1, map_one])
    let x : A →ₐ[R] Ω := { toRingHom := y, commutes' := RingHom.congr_fun hy }
    have he' : y e = 1 := h x
    rw [map_sub, he', map_one, sub_self] at hy'
    exact (zero_ne_one hy').elim
  apply idem_ext he (by exact IsIdempotentElem.one)
  intro C _ _ x
  rw [map_one, eq_self, iff_true]
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map x) with h0|h1
  · have h' := (hs C _).mpr ⟨x, rfl, by rw [map_sub, h0, map_one, sub_zero]⟩
    rw [hz, map_zero] at h'
    exact (zero_ne_one h').elim
  exact h1

open Algebra.TensorProduct in
/-- For finite étale algebras over a domain, a morphism separating the
geometric points of a single fibre is surjective. The complement of the
diagonal in the relative square has open and closed image on the base. -/
theorem surjective_of_fibre_separation [IsDomain R] [Algebra R A] [Algebra R B]
    [Algebra.Etale R A] [Algebra.Etale R B] [Module.Finite R B]
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra R Ω] (q : A →ₐ[R] B)
    (h : Function.Injective (fun x : B →ₐ[R] Ω ↦ x.comp q)) : Function.Surjective q := by
  let _ := q.toRingHom.toAlgebra
  let _ : IsScalarTower R A B := .of_algebraMap_eq' q.comp_algebraMap.symm
  let _ := Algebra.Etale.of_restrictScalars R A B
  let _ := Module.Finite.of_restrictScalars_finite R A B
  let _ : Algebra.Etale R (B ⊗[A] B) := Algebra.Etale.comp R B _
  let _ : Module.Finite R (B ⊗[A] B) := Module.Finite.trans B _
  let l : B →ₐ[A] B ⊗[A] B := includeLeft
  let r : B →ₐ[A] B ⊗[A] B := includeRight
  have he : equalizerIdempotent l r = 1 := by
    apply idem_over_fibre (R := R) Ω (isIdempotentElem_equalizerIdempotent _ _)
    intro x
    let _ := (x.toRingHom.comp (algebraMap A (B ⊗[A] B))).toAlgebra
    let y : B ⊗[A] B →ₐ[A] Ω := { toRingHom := x.toRingHom, commutes' := fun _ ↦ rfl }
    show y (equalizerIdempotent _ _) = 1
    rw [map_equalizerIdempotent, equalizerIdempotent_eq_one_iff]
    have eq : (x.comp (l.restrictScalars R)).comp q = (x.comp (r.restrictScalars R)).comp q :=
      AlgHom.ext fun a ↦ congrArg x ((l.commutes a).trans (r.commutes a).symm)
    exact AlgHom.ext fun b ↦ DFunLike.congr_fun (h eq) b
  have eq := equalizerIdempotent_eq_one_iff.mp he
  apply (Algebra.isEpi_iff_surjective_algebraMap_of_finite (R := A) (A := B)).mp
  exact (Algebra.isEpi_iff_forall_one_tmul_eq A B).mpr fun b ↦ (AlgHom.congr_fun eq b).symm

end

open NumberField IsDedekindDomain Algebra.FormallyUnramified
variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {D : Place g} {Q : Presentation D} {Y Z : Cover M Q}

/-- An open and closed piece of a finite cover, compatible with all test
maps including the scalar action. -/
structure Cover.Piece (Y : Cover M Q) where
  e : ∀ U : X M Q.base, (Y.alg U).obj
  idem : ∀ U, IsIdempotentElem (e U)
  natural : ∀ {U W} (a : Arrow Q U W), Y.pull a (e U) = e W

section

variable {U W : X M Q.base} {Ω : Type u} [Field Ω]

private theorem pull_base (Y : Cover M Q) (a : Arrow Q U W) (r : U.test.carrier) :
    Y.pull a (algebraMap U.test.carrier _ r) =
      algebraMap W.test.carrier (Y.alg W).obj (a.φ.toRingHom r) := by
  let _ := a.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := Y.descent.cartesian a
  rw [← he]
  calc
    _ = e ((r • (1 : W.test.carrier)) ⊗ₜ[U.test.carrier] 1) :=
      congrArg e ((congrArg ((1 : W.test.carrier) ⊗ₜ[U.test.carrier] ·)
        (Algebra.algebraMap_eq_smul_one r)).trans (TensorProduct.tmul_smul _ _ _))
    _ = _ := by
      rw [Algebra.smul_def, mul_one]
      exact e.commutes (a.φ.toRingHom r)

private theorem restrict_scalar (a : Arrow Q U W) (Y : Cover M Q) (x : (Y.alg W).obj →+* Ω) :
    (x.comp (Y.pull a)).comp (algebraMap U.test.carrier _) =
      (x.comp (algebraMap W.test.carrier _)).comp a.φ.toRingHom := by
  apply RingHom.ext
  intro r
  exact congrArg x (pull_base Y a r)

private theorem extend_eval (a : Arrow Q U W) (Y : Cover M Q)
    (x : W.test.carrier →+* Ω) (y : (Y.alg U).obj →+* Ω)
    (h : y.comp (algebraMap U.test.carrier _) = x.comp a.φ.toRingHom) :
    ∃ z : (Y.alg W).obj →+* Ω, z.comp (algebraMap W.test.carrier _) = x ∧
      z.comp (Y.pull a) = y := by
  let _ := a.φ.toRingHom.toAlgebra
  let _ := x.toAlgebra
  let _ := (x.comp a.φ.toRingHom).toAlgebra
  let _ : IsScalarTower U.test.carrier W.test.carrier Ω := .of_algebraMap_eq' rfl
  obtain ⟨e, he⟩ := Y.descent.cartesian a
  let t : (Y.alg U).obj →ₐ[U.test.carrier] Ω := { toRingHom := y, commutes' := RingHom.congr_fun h }
  let w := (AlgHom.liftEquiv U.test.carrier W.test.carrier (Y.alg U).obj Ω t).comp e.symm.toAlgHom
  refine ⟨w.toRingHom, w.comp_algebraMap, RingHom.ext fun b ↦ ?_⟩
  rw [RingHom.comp_apply, ← he, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply, AlgHom.liftEquiv_tmul, one_smul]
  rfl

private theorem eval_ext (a : Arrow Q U W) (Y : Cover M Q) {x y : (Y.alg W).obj →+* Ω}
    (h : x.comp (algebraMap W.test.carrier _) = y.comp (algebraMap W.test.carrier _))
    (he : x.comp (Y.pull a) = y.comp (Y.pull a)) : x = y := by
  let _ := a.φ.toRingHom.toAlgebra
  obtain ⟨e, ht⟩ := Y.descent.cartesian a
  apply RingHom.ext
  intro b
  obtain ⟨t, rfl⟩ := e.surjective b
  induction t using TensorProduct.inductionOn with
  | tmul s u =>
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, ht, Algebra.smul_def, map_mul, map_mul]
    exact congrArg₂ (· * ·) (RingHom.congr_fun h s) (RingHom.congr_fun he u)
  | add t u ht hu => rw [map_add, map_add, map_add, ht, hu]

section

variable {L : Type u} [Field L] (l : L →+* Q.base.R)

/-- An algebraic function on an equivariant cover, given by one
separable equation and a root compatible with every pullback. -/
structure Cover.AlgebraicSection (l : L →+* Q.base.R) (Y : Cover M Q) where
  poly : Polynomial L
  monic : poly.Monic
  sep : poly.Separable
  val : ∀ U : X M Q.base, (Y.alg U).obj
  natural : ∀ {U W : X M Q.base} (a : Arrow Q U W), Y.pull a (val U) = val W
  root : ∀ U, poly.eval₂ ((algebraMap U.test.carrier _).comp (U.coeff.comp l)) (val U) = 0

private theorem pull_coeff (a : Arrow Q U W) (Y : Cover M Q) :
    (Y.pull a).comp ((algebraMap U.test.carrier _).comp (U.coeff.comp l)) =
      (algebraMap W.test.carrier _).comp (W.coeff.comp l) := by
  apply RingHom.ext
  intro r
  simp only [RingHom.comp_apply, pull_base]
  exact congrArg (algebraMap W.test.carrier _) (RingHom.congr_fun a.coeff (l r))

/-- A single invariant value on a universal chart defines an algebraic
function on the entire cover, provided it satisfies a separable equation. -/
theorem Cover.algebraicSection_of_chart (Y : Cover M Q)
    (reach : ∀ (W : X M Q.base) (a : (D.v.adicCompletion F)ˣ), ∃ f : Arrow Q U W, f.a = a)
    (unique : ∀ (W : X M Q.base) (f h : Arrow Q U W), f.a = h.a → f.φ = h.φ)
    (z : (Y.alg U).obj) (hz : ∀ a : Arrow Q U U, Y.pull a z = z)
    (P : Polynomial L) (hm : P.Monic) (hs : P.Separable)
    (hp : P.eval₂ ((algebraMap U.test.carrier _).comp (U.coeff.comp l)) z = 0) :
    ∃ s : Cover.AlgebraicSection l Y, ∀ {W} (a : Arrow Q U W), s.val W = Y.pull a z := by
  choose f hf using fun W ↦ reach W 1
  have he (W) (a : Arrow Q U W) : Y.pull (f W) z = Y.pull a z := by
    obtain ⟨b, hb⟩ := reach U a.a
    obtain ⟨c, hc, hc'⟩ := (arrow_laws (Q := Q) U).2 b (f W)
    have hca : a.a = c.a := by rw [hc, hb, hf, mul_one]
    rw [Y.descent.composition b (f W) a (hca.trans hc) ((unique W _ _ hca).trans hc'),
      RingHom.comp_apply, hz]
  refine ⟨⟨P, hm, hs, fun W ↦ Y.pull (f W) z, ?_, ?_⟩, fun a ↦ he _ a⟩
  · intro W V a
    obtain ⟨c, hc, hc'⟩ := (arrow_laws (Q := Q) U).2 (f W) a
    rw [he V c, Y.descent.composition _ _ _ hc hc', RingHom.comp_apply]
  · intro W
    have h := congrArg (Y.pull (f W)) hp
    rw [Polynomial.hom_eval₂, pull_coeff, map_zero] at h
    exact h

open Algebra.TensorProduct

private theorem root_map (s : Cover.AlgebraicSection l Y)
    [Module.Finite L (AdjoinRoot s.poly)] [Algebra.Etale L (AdjoinRoot s.poly)]
    (R : Cover M Q) (c : Constants l (CommAlgCat.FiniteEtale.of L (AdjoinRoot s.poly)) R)
    (U : X M Q.base) :
    ∃ m : (R.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj, ∀ t : AdjoinRoot s.poly,
      m (c.inc U t) = AdjoinRoot.lift _ _ (s.root U) t := by
  let _ := (U.coeff.comp l).toAlgebra
  let _ := ((algebraMap U.test.carrier (Y.alg U).obj).comp (U.coeff.comp l)).toAlgebra
  let _ : IsScalarTower L U.test.carrier (Y.alg U).obj := .of_algebraMap_eq' rfl
  let a : AdjoinRoot s.poly →ₐ[L] (Y.alg U).obj := {
    toRingHom := AdjoinRoot.lift _ _ (s.root U)
    commutes' := fun _ ↦ AdjoinRoot.lift_of (s.root U) }
  obtain ⟨e, he⟩ := c.baseChange U
  let m := lift (Algebra.ofId U.test.carrier (Y.alg U).obj) a (fun _ _ ↦ .all _ _)
  refine ⟨m.comp e.symm.toAlgHom, fun t ↦ ?_⟩
  rw [← he, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  exact (lift_tmul (Algebra.ofId U.test.carrier (Y.alg U).obj) a (fun _ _ ↦ .all _ _) 1 t).trans
    ((congrArg (· * a t) (map_one _)).trans (one_mul _))

/-- An algebraic function separating two sheets gives a morphism
separating them into a single finite étale coefficient cover. -/
theorem Point.separating_coefficient (q : Point M Q) {Y : Cover M Q}
    (x y : q.fiber.obj Y) (s : Cover.AlgebraicSection l Y)
    (h : q.value Y x (s.val q.x) ≠ q.value Y y (s.val q.x)) :
    ∃ (T : CommAlgCat.FiniteEtale.{u} L) (R : Cover M Q),
      Nonempty (Constants l T R) ∧ ∃ m : Y ⟶ R, q.fiber.map m x ≠ q.fiber.map m y := by
  let _ := s.monic.finite_adjoinRoot
  let _ := s.monic.etale_adjoinRoot_iff.mpr s.sep
  let T := CommAlgCat.FiniteEtale.of L (AdjoinRoot s.poly)
  obtain ⟨R, ⟨c⟩⟩ := constants_exist M l T
  choose m hm using root_map l s R c
  have hn {U W} (a : Arrow Q U W) (z : (R.alg U).obj) :
      m W (R.pull a z) = Y.pull a (m U z) := by
    have he : (Y.pull a).comp (AdjoinRoot.lift _ _ (s.root U)) =
        AdjoinRoot.lift _ _ (s.root W) := by
      apply AdjoinRoot.ringHom_ext
      · apply RingHom.ext
        intro t
        simp only [RingHom.comp_apply, AdjoinRoot.lift_of]
        exact RingHom.congr_fun (pull_coeff l a Y) t
      rw [RingHom.comp_apply, AdjoinRoot.lift_root, AdjoinRoot.lift_root, s.natural]
    let _ := (U.coeff.comp l).toAlgebra
    obtain ⟨e, ht⟩ := c.baseChange U
    obtain ⟨z, rfl⟩ := e.surjective z
    induction z using TensorProduct.inductionOn with
    | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb]
    | tmul r t =>
      rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, ht, Algebra.smul_def,
        map_mul, pull_base, map_mul, AlgHom.commutes, ← RingHom.comp_apply (R.pull a) (c.inc U),
        c.natural, hm, map_mul, AlgHom.commutes, hm, map_mul, pull_base]
      exact congrArg (_ * ·) (RingHom.congr_fun he t).symm
  let f : Y ⟶ R := ⟨m, hn⟩
  refine ⟨T, R, ⟨c⟩, f, fun e ↦ h ?_⟩
  have hv : f.app q.x (c.inc q.x (AdjoinRoot.root s.poly)) = s.val q.x :=
    (hm q.x _).trans (AdjoinRoot.lift_root _)
  rw [← hv]
  exact AlgHom.congr_fun e _

end

private theorem push_test (f : Z ⟶ Y) (e : Z.Piece) (a : Arrow Q U W) (x : (Y.alg W).obj →+* Ω) :
    (∃ y : (Z.alg U).obj →+* Ω, y.comp (f.app U).toRingHom = x.comp (Y.pull a) ∧ y (e.e U) = 1) ↔
      ∃ y : (Z.alg W).obj →+* Ω, y.comp (f.app W).toRingHom = x ∧ y (e.e W) = 1 := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hb : y.comp (algebraMap U.test.carrier _) =
        (x.comp (algebraMap W.test.carrier _)).comp a.φ.toRingHom := by
      rw [← restrict_scalar, ← hy, RingHom.comp_assoc, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
    obtain ⟨z, hz, hz'⟩ := extend_eval a Z _ y hb
    refine ⟨z, eval_ext a Y ?_ ?_, ?_⟩
    · rw [RingHom.comp_assoc, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, hz]
    · apply RingHom.ext
      intro b
      exact (congrArg z (f.natural a b)).trans ((RingHom.congr_fun hz' _).trans
        (RingHom.congr_fun hy b))
    · rw [← e.natural a]
      exact (RingHom.congr_fun hz' _).trans he
  · rintro ⟨z, rfl, hz⟩
    refine ⟨z.comp (Z.pull a), RingHom.ext fun b ↦ congrArg z (f.natural a b).symm, ?_⟩
    rw [RingHom.comp_apply, e.natural, hz]

private theorem push_piece (f : Z ⟶ Y) (e : Z.Piece) :
    ∃ d : Y.Piece, ∀ (q : Point M Q) (x : q.fiber.obj Y), q.value Y x (d.e q.x) = 1 ↔
      ∃ y : q.fiber.obj Z, q.fiber.map f y = x ∧ q.value Z y (e.e q.x) = 1 := by
  choose d hd hs using fun U ↦ image_indicator (f.app U) (e.idem U)
  have hn {U W : X M Q.base} (a : Arrow Q U W) : Y.pull a (d U) = d W := by
    apply idem_ext ((hd U).map _) (hd W)
    intro Ω _ _ x
    exact (hs U Ω (x.comp (Y.pull a))).trans ((push_test f e a x).trans (hs W Ω x).symm)
  refine ⟨⟨d, hd, hn⟩, fun q x ↦ ?_⟩
  refine (hs q.x q.Ω x.toRingHom).trans ⟨?_, ?_⟩
  · rintro ⟨y, hy, he⟩
    have hb : y.comp (algebraMap q.x.test.carrier _) = algebraMap q.x.test.carrier q.Ω := by
      apply RingHom.ext
      intro b
      exact (congrArg y ((f.app q.x).commutes b).symm).trans
        ((RingHom.congr_fun hy _).trans (x.commutes b))
    exact ⟨{ toRingHom := y, commutes' := RingHom.congr_fun hb }, AlgHom.ext (RingHom.congr_fun hy), he⟩
  · rintro ⟨y, rfl, he⟩
    exact ⟨y.toRingHom, rfl, he⟩

end

section

-- The equalizer of two arrows is a piece. Its formation commutes with
-- arbitrary base change since the algebra is generated by the old sections.
private theorem equalizer_piece_spec (f h : Z ⟶ Y) :
    ∃ e : Z.Piece, (∀ U, e.e U = equalizerIdempotent (f.app U) (h.app U)) ∧
    ∀ (q : Point M Q) (z : q.fiber.obj Z),
      q.value Z z (e.e q.x) = 1 ↔ q.fiber.map f z = q.fiber.map h z := by
  let d (U : X M Q.base) := equalizerIdempotent (f.app U) (h.app U)
  have hd (U) : IsIdempotentElem (d U) := isIdempotentElem_equalizerIdempotent _ _
  have spec (U) {Ω : Type u} [Field Ω] (x : (Z.alg U).obj →+* Ω) :
      x (d U) = 1 ↔ x.comp (f.app U).toRingHom = x.comp (h.app U).toRingHom := by
    let _ := (x.comp (algebraMap U.test.carrier _)).toAlgebra
    let x' : (Z.alg U).obj →ₐ[U.test.carrier] Ω := { toRingHom := x, commutes' := fun _ ↦ rfl }
    show x' (equalizerIdempotent _ _) = 1 ↔ _
    rw [map_equalizerIdempotent, equalizerIdempotent_eq_one_iff]
    exact ⟨fun he ↦ RingHom.ext (AlgHom.congr_fun he), fun he ↦ AlgHom.ext (RingHom.congr_fun he)⟩
  have hn {U W} (a : Arrow Q U W) : Z.pull a (d U) = d W := by
    apply idem_ext ((hd U).map _) (hd W)
    intro Ω _ _ x
    rw [← RingHom.comp_apply, spec U, spec W]
    constructor
    · intro he
      apply eval_ext a Y
      · apply RingHom.ext
        intro b
        exact congrArg x (((f.app W).commutes b).trans ((h.app W).commutes b).symm)
      · apply RingHom.ext
        intro b
        exact (congrArg x (f.natural a b)).trans ((RingHom.congr_fun he b).trans
          (congrArg x (h.natural a b).symm))
    · intro he
      apply RingHom.ext
      intro b
      exact (congrArg x (f.natural a b).symm).trans ((RingHom.congr_fun he _).trans
        (congrArg x (h.natural a b)))
  refine ⟨⟨d, hd, hn⟩, fun _ ↦ rfl, fun q z ↦ ?_⟩
  exact (spec q.x z.toRingHom).trans
    ⟨fun he ↦ AlgHom.ext (RingHom.congr_fun he), fun he ↦ RingHom.ext (AlgHom.congr_fun he)⟩

private theorem equalizer_piece (f h : Z ⟶ Y) :
    ∃ e : Z.Piece, ∀ (q : Point M Q) (z : q.fiber.obj Z),
      q.value Z z (e.e q.x) = 1 ↔ q.fiber.map f z = q.fiber.map h z := by
  obtain ⟨e, -, he⟩ := equalizer_piece_spec f h
  exact ⟨e, he⟩

variable {U : X M Q.base}

private theorem chart_card (q : Point M Q) (a : Arrow Q U q.x) (B : Cover M Q) (n : ℕ)
    (h : ∀ t : PrimeSpectrum U.test.carrier, Module.rankAtStalk (B.alg U).obj t = n) :
    Nat.card (q.fiber.obj B) = n := by
  let r := algebraMap q.x.test.carrier q.Ω
  let _ := (r.comp a.φ.toRingHom).toAlgebra
  let f : q.fiber.obj B → ((B.alg U).obj →ₐ[U.test.carrier] q.Ω) := fun x ↦
    { toRingHom := x.toRingHom.comp (B.pull a)
      commutes' := RingHom.congr_fun ((restrict_scalar a B x.toRingHom).trans (by
        exact congrArg (fun u : q.x.test.carrier →+* q.Ω ↦ u.comp a.φ.toRingHom) x.comp_algebraMap)) }
  have hb : Function.Bijective f := by
    constructor
    · intro x y he
      have hx : x.toRingHom.comp (algebraMap q.x.test.carrier _) = r := x.comp_algebraMap
      have hy : y.toRingHom.comp (algebraMap q.x.test.carrier _) = r := y.comp_algebraMap
      have e := eval_ext a B (hx.trans hy.symm) (congrArg AlgHom.toRingHom he)
      exact AlgHom.ext (RingHom.congr_fun e)
    · intro y
      obtain ⟨z, hz, he⟩ := extend_eval a B r y.toRingHom y.comp_algebraMap
      let x : (B.alg q.x).obj →ₐ[q.x.test.carrier] q.Ω :=
        { toRingHom := z, commutes' := RingHom.congr_fun hz }
      exact ⟨x, AlgHom.ext (RingHom.congr_fun he)⟩
  rw [Nat.card_congr (Equiv.ofBijective f hb), TauCeti.Algebra.Etale.card_algHom_eq_rankAtStalk, h]

private theorem chart_map_eq (q : Point M Q) (a : Arrow Q U q.x) (m n : Y ⟶ Y)
    (h : m.app U = n.app U) (x : q.fiber.obj Y) : q.fiber.map m x = q.fiber.map n x := by
  obtain ⟨d, hd, hs⟩ := equalizer_piece_spec m n
  apply (hs q x).mp
  have he : d.e U = 1 := (hd U).trans (equalizerIdempotent_eq_one_iff.mpr h)
  rw [← d.natural a, he, map_one]
  exact map_one (show (Y.alg q.x).obj →ₐ[q.x.test.carrier] q.Ω from x)

/-- On a connected equivariant cover, a faithful action on the chart
algebra by a group of order equal to the rank labels every geometric
fibre. Pullback reverses the order, giving right translations. -/
theorem Point.chart_labels (q : Point M Q) (a : Arrow Q U q.x) (B : Cover M Q)
    {G : Type u} [Group G] [Finite G]
    (r : G →* ((B.alg U).obj ≃ₐ[U.test.carrier] (B.alg U).obj)) (hi : Function.Injective r)
    (hr : ∀ t : PrimeSpectrum U.test.carrier, Module.rankAtStalk (B.alg U).obj t = Nat.card G)
    (hc : ∀ d : B.Piece, d.e U = 0 ∨ d.e U = 1)
    (m : G → (B ⟶ B)) (hm : ∀ g, (m g).app U = (r g).toAlgHom) :
    ∃ e : G ≃ q.fiber.obj B, ∀ b a, q.fiber.map (m b) (e a) = e (a * b) := by
  have hn := chart_card q a B _ hr
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp (hn.symm ▸ (Nat.card_pos (α := G)) :
    0 < Nat.card (q.fiber.obj B))).1
  let f (g : G) := q.fiber.map (m g) x
  have hf : Function.Injective f := by
    intro g k he
    obtain ⟨d, hd, hs⟩ := equalizer_piece_spec (m g) (m k)
    rcases hc d with h0|h1
    · have hx := (hs q x).mpr he
      rw [← d.natural a, h0, map_zero] at hx
      have hx' : q.value B x 0 = 0 :=
        map_zero (show (B.alg q.x).obj →ₐ[q.x.test.carrier] q.Ω from x)
      exact (zero_ne_one (hx'.symm.trans hx)).elim
    have h := equalizerIdempotent_eq_one_iff.mp ((hd U).symm.trans h1)
    rw [hm, hm] at h
    exact hi (AlgEquiv.ext fun z ↦ AlgHom.congr_fun h z)
  let e := Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf, hn.symm⟩)
  refine ⟨e, fun b g ↦ chart_map_eq q a (m g ≫ m b) (m (g*b)) ?_ x⟩
  show ((m g).app U).comp ((m b).app U) = (m (g * b)).app U
  rw [hm, hm, hm, map_mul]
  rfl

variable (q : Point M Q)

private def samePiece {Y : Cover M Q} (x y : q.fiber.obj Y) : Prop :=
  ∀ d : Y.Piece, q.value Y x (d.e q.x) = 1 ↔ q.value Y y (d.e q.x) = 1

private theorem samePiece_eq {x y : q.fiber.obj Z} (h : samePiece q x y) (f g : Z ⟶ Y) :
    q.fiber.map f x = q.fiber.map g x ↔ q.fiber.map f y = q.fiber.map g y := by
  obtain ⟨d, hd⟩ := equalizer_piece f g
  exact (hd q x).symm.trans ((h d).trans (hd q y))

private theorem separate {x y : q.fiber.obj Y} (h : ¬samePiece q x y) :
    ∃ d : Y.Piece, q.value Y x (d.e q.x) = 1 ∧ q.value Y y (d.e q.x) = 0 := by
  unfold samePiece at h
  obtain ⟨d, hd⟩ := not_forall.mp h
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp ((d.idem q.x).map x.toRingHom) with hx|hx
  · have hy : y.toRingHom (d.e q.x) = 1 := by
      by_contra he
      exact hd (iff_of_false (hx.trans_ne zero_ne_one) he)
    refine ⟨⟨fun U ↦ 1 - d.e U, fun U ↦ (d.idem U).one_sub, ?_⟩, ?_, ?_⟩
    · intro U W a
      rw [map_sub, map_one, d.natural]
    · exact (map_sub x.toRingHom 1 _).trans
        ((congrArg₂ (· - ·) (map_one x.toRingHom) hx).trans (sub_zero _))
    · exact (map_sub y.toRingHom 1 _).trans
        ((congrArg₂ (· - ·) (map_one y.toRingHom) hy).trans (sub_self _))
  · refine ⟨d, hx, ?_⟩
    exact (IsIdempotentElem.iff_eq_zero_or_one.mp ((d.idem q.x).map y.toRingHom)).resolve_right
      fun hy ↦ hd (iff_of_true hx hy)

private theorem isolate (x : q.fiber.obj Y) :
    ∃ d : Y.Piece, q.value Y x (d.e q.x) = 1 ∧
      ∀ y : q.fiber.obj Y, q.value Y y (d.e q.x) = 1 → samePiece q x y := by
  classical
  let _ := Fintype.ofFinite (q.fiber.obj Y)
  suffices ∀ s : Finset (q.fiber.obj Y), ∃ d : Y.Piece, q.value Y x (d.e q.x) = 1 ∧
      ∀ y ∈ s, q.value Y y (d.e q.x) = 1 → samePiece q x y by
    obtain ⟨d, hd, hs⟩ := this Finset.univ
    exact ⟨d, hd, fun y ↦ hs y (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⟨fun _ ↦ 1, fun _ ↦ .one, fun a ↦ map_one (Y.pull a)⟩, map_one x.toRingHom,
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert y s _ ih =>
    obtain ⟨d, hd, hs⟩ := ih
    by_cases h : samePiece q x y
    · refine ⟨d, hd, fun z hz ↦ ?_⟩
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact fun _ ↦ h
      exact hs z hz
    obtain ⟨e, he, hy⟩ := separate q h
    refine ⟨⟨fun U ↦ d.e U * e.e U, fun U ↦ (d.idem U).mul (e.idem U), ?_⟩, ?_, ?_⟩
    · intro U W a
      rw [map_mul, d.natural, e.natural]
    · exact (map_mul x.toRingHom _ _).trans ((congrArg₂ (· * ·) hd he).trans (one_mul _))
    · intro z hz h₁
      have h₂ : z.toRingHom (d.e q.x) * z.toRingHom (e.e q.x) = 1 :=
        (map_mul z.toRingHom _ _).symm.trans h₁
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact (zero_ne_one ((mul_zero _).symm.trans ((congrArg (_ * ·) hy.symm).trans h₂))).elim
      apply hs z hz
      exact (IsIdempotentElem.iff_eq_zero_or_one.mp ((d.idem q.x).map z.toRingHom)).resolve_left
        fun h₀ ↦ zero_ne_one ((zero_mul _).symm.trans ((congrArg (· * _) h₀.symm).trans h₂))

private theorem lift_piece (f : Z ⟶ Y) (z : q.fiber.obj Z) (y : q.fiber.obj Y)
    (h : samePiece q (q.fiber.map f z) y) :
    ∃ w : q.fiber.obj Z, q.fiber.map f w = y ∧ samePiece q z w := by
  obtain ⟨e, he, hs⟩ := isolate q z
  obtain ⟨d, hd⟩ := push_piece f e
  obtain ⟨w, hw, hw'⟩ := (hd q y).mp ((h d).mp ((hd q _).mpr ⟨z, rfl, he⟩))
  exact ⟨w, hw, hs _ hw'⟩

end

section

open scoped CategoryTheory.PreGaloisCategory

variable {J : Type (u + 1)} [Category.{u+1} J] {Φ : J ⥤ FintypeCat.{u}}
local notation "I" => (Σ Y : J, Φ.obj Y)

-- A partial assignment preserves and reflects the graph of each arrow.
private def respects (i j : I) (x : Φ.obj i.1) (y : Φ.obj j.1) : Prop :=
  ∀ f : i.1 ⟶ j.1, Φ.map f i.2 = j.2 ↔ Φ.map f x = y

private theorem assemble_aut (v : (∀ i : I, Φ.obj i.1)) (hv : ∀ i j, respects i j (v i) (v j)) :
    ∃ γ : Aut Φ, ∀ i : I, γ.asIso.hom.app i.1 i.2 = v i := by
  let w (Y : J) (x : Φ.obj Y) : Φ.obj Y := v ⟨Y, x⟩
  have hi (Y : J) : Function.Injective (w Y) := by
    intro x y he
    have h := hv ⟨Y, x⟩ ⟨Y, y⟩ (𝟙 Y)
    rw [Φ.map_id] at h
    exact h.mpr he
  let e (Y : J) := Equiv.ofBijective _ (hi Y).bijective_of_finite
  refine ⟨Aut.of (NatIso.ofComponents (fun Y ↦ FintypeCat.equivEquivIso (e Y)) ?_), fun _ ↦ rfl⟩
  intro Y Z f
  exact ConcreteCategory.hom_ext _ _ fun x ↦
    ((hv ⟨Y, x⟩ ⟨Z, Φ.map f x⟩ f).mp rfl).symm

private theorem compact_aut (a : I) (b : Φ.obj a.1)
    (h : ∀ s : Finset I, ∃ v : (∀ i : I, Φ.obj i.1), v a = b ∧
      ∀ i ∈ s, ∀ j ∈ s, respects i j (v i) (v j)) :
    ∃ γ : Aut Φ, γ.asIso.hom.app a.1 a.2 = b := by
  classical
  let T (s : Finset I) : Set (∀ i : I, Φ.obj i.1) :=
    {v | v a = b ∧ ∀ i ∈ s, ∀ j ∈ s, respects i j (v i) (v j)}
  have hc (s) : IsClosed (T s) := by
    show IsClosed ({v : ∀ i : I, Φ.obj i.1 | v a = b} ∩
      {v : ∀ i : I, Φ.obj i.1 | ∀ i ∈ s, ∀ j ∈ s, respects i j (v i) (v j)})
    refine IsClosed.inter (isClosed_eq (continuous_apply a) continuous_const) ?_
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun j ↦
      isClosed_iInter fun _ ↦ ?_
    let w : (∀ i : I, Φ.obj i.1) → Φ.obj i.1 × Φ.obj j.1 := fun v ↦ (v i, v j)
    have hw : Continuous w := (continuous_apply i).prodMk (continuous_apply j)
    exact (isClosed_discrete {t : Φ.obj i.1 × Φ.obj j.1 | respects i j t.1 t.2}).preimage hw
  have hd : Directed (· ⊇ ·) T := by
    have hm {s t : Finset I} (hst : s ⊆ t) : T t ⊆ T s :=
      fun _ hv ↦ ⟨hv.1, fun i hi j hj ↦ hv.2 i (hst hi) j (hst hj)⟩
    exact fun s t ↦ ⟨s ∪ t, hm Finset.subset_union_left, hm Finset.subset_union_right⟩
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T hd h
    (fun s ↦ (hc s).isCompact) hc
  have hw (s : Finset I) : v ∈ T s := Set.mem_iInter.mp hv s
  obtain ⟨γ, hγ⟩ := assemble_aut v fun i j ↦ (hw {i, j}).2 i (by simp) j (by simp)
  exact ⟨γ, (hγ a).trans (hw ∅).1⟩

end

section

variable (q : Point M Q)

local notation "I" => (Σ Y : Cover M Q, q.fiber.obj Y)

private theorem finite_tuple (x : q.fiber.obj Y)
    (pair : ∀ (Y Z : Cover M Q) (x : q.fiber.obj Y) (z : q.fiber.obj Z),
      ∃ (W : Cover M Q) (w : q.fiber.obj W) (f : W ⟶ Y) (g : W ⟶ Z),
        q.fiber.map f w = x ∧ q.fiber.map g w = z)
    (s : Finset I) :
    ∃ (W : Cover M Q) (w : q.fiber.obj W) (f : W ⟶ Y), q.fiber.map f w = x ∧
      ∀ i ∈ s, ∃ g : W ⟶ i.1, q.fiber.map g w = i.2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Y, x, 𝟙 Y, rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert i s _ ih =>
    obtain ⟨Z, z, f, hf, hs⟩ := ih
    obtain ⟨W, w, g, h, hg, hh⟩ := pair Z i.1 z i.2
    refine ⟨W, w, g ≫ f, (congrArg (q.fiber.map f) hg).trans hf, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨h, hh⟩
    obtain ⟨l, hl⟩ := hs j hj
    exact ⟨g ≫ l, (congrArg (q.fiber.map l) hg).trans hl⟩

/-- Two sheets in the same open and closed pieces are related by an
automorphism of the entire fibre functor. The only product input needed
is a joint lift of any two sheets. -/
theorem Point.exists_aut_of_pieces
    (pair : ∀ (Y Z : Cover M Q) (x : q.fiber.obj Y) (z : q.fiber.obj Z),
      ∃ (W : Cover M Q) (w : q.fiber.obj W) (f : W ⟶ Y) (g : W ⟶ Z),
        q.fiber.map f w = x ∧ q.fiber.map g w = z)
    (x y : q.fiber.obj Y) (h : ∀ d : Y.Piece,
      q.value Y x (d.e q.x) = 1 ↔ q.value Y y (d.e q.x) = 1) :
    ∃ γ : Aut q.fiber, γ.asIso.hom.app Y x = y := by
  classical
  let a : I := ⟨Y, x⟩
  apply compact_aut (Φ := q.fiber) a y
  intro s
  obtain ⟨W, w, f, hf, hs⟩ := finite_tuple q x pair (insert a s)
  obtain ⟨w', hw, hw'⟩ := lift_piece q f w y (by rw [hf]; exact h)
  choose g hg using hs
  let v (i : I) := if hi : i ∈ insert a s then q.fiber.map (g i hi) w' else i.2
  refine ⟨v, ?_, ?_⟩
  · have ha : a ∈ insert a s := Finset.mem_insert_self _ _
    rw [show v a = q.fiber.map (g a ha) w' from dite_eq_left ha]
    exact ((samePiece_eq q hw' (g a ha) f).mp ((hg _ _).trans hf.symm)).trans hw
  · intro i hi j hj l
    have h₁ : i ∈ insert a s := Finset.mem_insert_of_mem hi
    have h₂ : j ∈ insert a s := Finset.mem_insert_of_mem hj
    have ht := samePiece_eq q hw' (g i h₁ ≫ l) (g j h₂)
    show q.fiber.map l i.2 = j.2 ↔ q.fiber.map l (v i) = v j
    simp only [v, dite_eq_left h₁, dite_eq_left h₂]
    exact (show q.fiber.map l i.2 = j.2 ↔
      q.fiber.map l (q.fiber.map (g i h₁) w) = q.fiber.map (g j h₂) w by rw [hg, hg]).trans ht

end

end Masullo.PartIV.Chapter1.LocalCompletion
