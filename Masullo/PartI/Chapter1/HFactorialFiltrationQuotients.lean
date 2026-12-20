module

public import Masullo.PartI.Chapter1.HFactorialFiltration
import Masullo.PartI.Chapter1.HFactorialFiltrationQuotients_Imports

/-! Complete, Part I, Chapter 1.

Lemma I.1.3.1.1, p. 36 (TeX lines 2412–2419), last clause: `(F^{r+1}B : h) = F^r B` for the printed
algebra `B = qD(P,J)` of Definition I.1.2.1.2, the tensor product over `P` of the algebras of
fractions `E_p^f` (in Lean `U.toAmbient.Bf U.J`).

`OrderRing.F_colon_h` proves this equality for the order rings of `HFactorialFiltration`. Those
reach the printed `B` only through `OrderRing.localB`, for a finite polynomial `P`. Here `τ_r` and
`F^r B` are defined on `B` for every presentation, by the construction of §I.1.3.1, and the clause is
proved under the two alternatives of Definition I.1.2.1.1: a finite or countable relatively regular
sequence of equations on an ind-smooth `P`, or a finite polynomial `P`.

The other clauses of the lemma concern only `P₀` and `C`. They are in `HFactorialFiltration`. -/

public section
noncomputable section
namespace Masullo.ADII

open scoped TensorProduct
local notation "S" => Polynomial ℤ
universe u v
variable {P : Type u} [CommRing P] [Algebra S P] {R : Type v} [CommRing R] [Algebra S R]

section DenominatorHelpers

/-- Modulo `h` the denominator `t_m` is the nonzero integer `t_m(1)`. Thus the denominators become
units in a rational algebra in which `h` is nilpotent. -/
private theorem sw326_25_isUnit {A : Type*} [CommRing A] [Algebra ℚ A] (c : P →+* A)
    (hc : IsNilpotent (c (algebraMap S P h))) {u : P} (hu : u ∈ adamsDenoms P) :
    IsUnit (c u) := by
  rw [adamsDenoms_def] at hu
  induction hu using Submonoid.closure_induction with
  | one => rw [map_one]; exact isUnit_one
  | mul a b _ _ ha hb => rw [map_mul]; exact ha.mul hb
  | mem a ha =>
    obtain ⟨m, hm, rfl⟩ := ha
    let z : ℤ := (Polynomial.cyclotomic m ℤ).eval 1
    have hz : z ≠ 0 := by
      rcases Nat.lt_or_ge 2 m with h2 | h2
      · exact (Polynomial.cyclotomic_pos h2 (1 : ℤ)).ne'
      · obtain rfl : m = 2 := le_antisymm h2 hm
        simp only [z, Polynomial.cyclotomic_two, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_one]
        decide
    obtain ⟨b, hb⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℤ))
      (p := Polynomial.cyclotomic m ℤ)
    let k : S →+* A := c.comp (algebraMap S P)
    have hzu : IsUnit (k (Polynomial.C z)) := by
      have he : k (Polynomial.C z) = algebraMap ℚ A (z : ℚ) := by
        rw [map_intCast]
        exact eq_intCast (k.comp Polynomial.C) z
      rw [he]
      exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hz)).map (algebraMap ℚ A)
    have hk : k (Polynomial.cyclotomic m ℤ) = k (Polynomial.C z) + k h * k b := by
      rw [← map_mul, ← map_add]
      refine congrArg k ?_
      rw [h, ← map_one Polynomial.C, ← hb, add_sub_cancel]
    change IsUnit (k (Polynomial.cyclotomic m ℤ))
    rw [hk]
    exact ((Commute.all _ _).isNilpotent_mul_right hc).isUnit_add_left_of_commute hzu
      (Commute.all _ _)

/-- Every element of `B` has a cyclotomic denominator. -/
private theorem sw326_25_denom (L : Ambient P) (J : Ideal P) (x : L.Bf J) :
    ∃ u ∈ adamsDenoms P, ∃ a : P,
      algebraMap P (L.Bf J) u * x = algebraMap P (L.Bf J) a := by
  obtain ⟨⟨a, u⟩, hau⟩ := IsLocalization.surj (adamsDenoms P) (L.multiplication J x)
  refine ⟨u.val, u.property, a, L.multiplication_injective J ?_⟩
  rw [map_mul, AlgHom.commutes, AlgHom.commutes, mul_comm]
  exact hau

private theorem sw326_25_rationalMap_includeRight {K K' : Type*} [CommRing K] [CommRing K']
    (f : K →+* K') (x : K) :
    rationalMap f (Algebra.TensorProduct.includeRight x) =
      Algebra.TensorProduct.includeRight (f x) :=
  Algebra.TensorProduct.map_tmul _ _ _ _

private theorem sw326_25_includeRight_mk {K : Type*} [CommRing K] (I : Ideal K) {x : K}
    (hx : x ∈ I) : (Algebra.TensorProduct.includeRight : K ⧸ I →ₐ[ℤ] ℚ ⊗[ℤ] (K ⧸ I))
      (Ideal.Quotient.mk I x) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

end DenominatorHelpers

/-! ### The maps `τ_r` and the ideals `F^r B` -/

/-- Paper: Complete Proposition I.1.2.4.1, Equation (I.1.2.4.2), p. 34. The equality
`(B/h^r B)_ℚ = (P/h^r P)_ℚ` for the printed `B`: the map induced by `P → B` is an isomorphism. This
part of the proposition needs no condition on the equations, since the denominators `Φ_m(q)`,
`m > 1`, are units in `(P/h^r P)_ℚ`. -/
theorem Presentation.Bf_rational_trunc (U : Presentation P R) (r : ℕ) :
    Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of P P)
      (T' := U.toAmbient.Bf U.J) (Algebra.ofId _ _) r).toRingHom) := by
  let L := U.toAmbient
  let B := L.Bf U.J
  let P₀ := trunc (CommAlgCat.of P P) r
  let A := ℚ ⊗[ℤ] P₀
  let D := ℚ ⊗[ℤ] trunc B r
  let c : P →+* A :=
    Algebra.TensorProduct.includeRight.toRingHom.comp (reduction (CommAlgCat.of P P) r)
  let i : A →ₐ[ℚ] D := rationalMap (truncMap (T := CommAlgCat.of P P) (T' := B)
    (Algebra.ofId _ _) r).toRingHom
  have hi (x : P) : i (c x) =
      Algebra.TensorProduct.includeRight (reduction B r (algebraMap P B x)) :=
    sw326_25_rationalMap_includeRight _ _
  have hc : c (algebraMap S P h) ^ r = 0 := by
    rw [← map_pow]
    exact sw326_25_includeRight_mk (level (algebraMap S P h) r)
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) r)
  let g₀ : Localization (adamsDenoms P) →+* A := IsLocalization.lift (M := adamsDenoms P) (g := c)
    (fun u => sw326_25_isUnit c ⟨r, hc⟩ u.property)
  let g₁ : B →+* A := g₀.comp (L.multiplication U.J).toRingHom
  have hg₁ (x : P) : g₁ (algebraMap P B x) = c x :=
    (congrArg g₀ ((L.multiplication U.J).commutes x)).trans (IsLocalization.lift_eq _ x)
  let g : trunc B r →+* A := Ideal.Quotient.lift _ g₁ (by
    intro x hx
    rw [level, Ideal.span_singleton_pow] at hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_pow, hg₁, hc, zero_mul])
  let k : D →ₐ[ℚ] A := g.toIntAlgHom.liftEquiv ℤ ℚ (trunc B r) A
  have hk (x : B) : k (Algebra.TensorProduct.includeRight (reduction B r x)) = g₁ x :=
    (AlgHom.liftEquiv_tmul g.toIntAlgHom (1 : ℚ) (reduction B r x)).trans (one_smul ℚ (g₁ x))
  have hleft : k.comp i = AlgHom.id ℚ A := by
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change k (i (c a)) = c a
    rw [hi, hk, hg₁]
  have hright : i.comp k = AlgHom.id ℚ D := by
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change i (k (Algebra.TensorProduct.includeRight (reduction B r b))) =
      Algebra.TensorProduct.includeRight (reduction B r b)
    obtain ⟨u, hu, a, ha⟩ := sw326_25_denom L U.J b
    have hunit : IsUnit (i (c u)) := (sw326_25_isUnit c ⟨r, hc⟩ hu).map i
    apply hunit.mul_left_cancel
    rw [hk, ← map_mul i, ← hg₁ u, ← map_mul g₁, ha, hg₁ a, hi a, hg₁ u, hi u, ← map_mul, ← map_mul,
      ha]
  have hl : Function.LeftInverse k i := DFunLike.congr_fun hleft
  have hr : Function.RightInverse k i := DFunLike.congr_fun hright
  exact ⟨hl.injective, hr.surjective⟩

/-- Paper: Complete §I.1.3.1, Equation (I.1.3.1.1), p. 36. The map
`τ_r : B → T_r = (P/(h,J)^r) ⊗ ℚ` on the printed `B`: reduce modulo `h^r`, apply
`(B/h^r B)_ℚ = (P/h^r P)_ℚ`, and reduce modulo `(h,J)^r`. The presentation is arbitrary. -/
@[expose] def Presentation.tauB (U : Presentation P R) (r : ℕ) : U.toAmbient.Bf U.J →+* U.T r :=
  U.orderProjection (U.toAmbient.Bf U.J) r (U.Bf_rational_trunc r)

/-- Paper: Complete §I.1.3.1, Equation (I.1.3.1.1), p. 36. On the coefficients `τ_r` is the
canonical map `P → (P/(h,J)^r) ⊗ ℚ`. -/
theorem Presentation.tauB_algebraMap (U : Presentation P R) (r : ℕ) (x : P) :
    U.tauB r (algebraMap P (U.toAmbient.Bf U.J) x) = U.toT r x := by
  let T := U.toAmbient.Bf U.J
  let f := rationalMap (truncMap (T := CommAlgCat.of P P) (T' := T)
    (Algebra.ofId _ _) r).toRingHom
  let e := AlgEquiv.ofBijective f (U.Bf_rational_trunc r)
  have he : e.symm (Algebra.TensorProduct.includeRight (reduction T r (algebraMap P T x))) =
      Algebra.TensorProduct.includeRight (reduction (CommAlgCat.of P P) r x) := by
    apply e.injective
    exact (e.apply_symm_apply _).trans (sw326_25_rationalMap_includeRight _ _).symm
  let quotient : trunc (CommAlgCat.of P P) r →+* P ⧸ U.a ^ r :=
    Ideal.Quotient.factor (Ideal.pow_right_mono le_sup_right r)
  change rationalMap quotient
    (e.symm (Algebra.TensorProduct.includeRight (reduction T r (algebraMap P T x)))) = _
  rw [he]
  exact sw326_25_rationalMap_includeRight _ _

/-- Paper: Complete §I.1.3.1, Equation (I.1.3.1.1), p. 36. The ideal `F^r B = ker τ_r` of elements
of rational order at least `r` along `(h,J)`, on the printed `B`. -/
@[expose] def Presentation.orderB (U : Presentation P R) (r : ℕ) : Ideal (U.toAmbient.Bf U.J) :=
  RingHom.ker (U.tauB r)

/-- Paper: Complete §I.1.3.1, Equation (I.1.3.1.1), p. 36. An element belongs to `F^r B` when `τ_r`
sends it to zero. -/
theorem Presentation.mem_orderB_iff (U : Presentation P R) (r : ℕ) (x : U.toAmbient.Bf U.J) :
    x ∈ U.orderB r ↔ U.tauB r x = 0 :=
  RingHom.mem_ker

section OrderHelpers

private theorem sw326_25_toT_zero (U : Presentation P R) (r : ℕ) {x : P} (hx : x ∈ U.a ^ r) :
    U.toT r x = 0 :=
  sw326_25_includeRight_mk (U.a ^ r) hx

private theorem sw326_25_toT_h_pow (U : Presentation P R) (r : ℕ) :
    U.toT r (algebraMap S P h ^ r) = 0 :=
  sw326_25_toT_zero U r
    (Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) r)

private theorem sw326_25_toT_isUnit (U : Presentation P R) (r : ℕ) {u : P}
    (hu : u ∈ adamsDenoms P) : IsUnit (U.toT r u) :=
  sw326_25_isUnit (U.toT r)
    ⟨r, (map_pow (U.toT r) _ _).symm.trans (sw326_25_toT_h_pow U r)⟩ hu

/-- The order of an element can be tested on a numerator. -/
private theorem sw326_25_mem_orderB (U : Presentation P R) (r : ℕ) {x : U.toAmbient.Bf U.J}
    {u a : P} (hu : u ∈ adamsDenoms P)
    (ha : algebraMap P (U.toAmbient.Bf U.J) u * x = algebraMap P (U.toAmbient.Bf U.J) a) :
    x ∈ U.orderB r ↔ U.toT r a = 0 := by
  have h2 := congrArg (U.tauB r) ha
  rw [map_mul, U.tauB_algebraMap, U.tauB_algebraMap] at h2
  rw [U.mem_orderB_iff, ← h2]
  exact (sw326_25_toT_isUnit U r hu).mul_right_eq_zero.symm

/-- On coefficients every order ring over `U` has the order given by `P → T_r`, also at `r = 0`. -/
private theorem sw326_25_mem_F (U : Presentation P R) {A : CommAlgCat.{u} P} (X : OrderRing U A)
    (r : ℕ) (a : P) : algebraMap P A a ∈ X.F r ↔ U.toT r a = 0 := by
  cases r with
  | zero =>
    exact iff_of_true Submodule.mem_top
      (sw326_25_toT_zero U 0 (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top))
  | succ k => exact (congrArg (· = 0) (X.tau_coeff ⟨k + 1, k.succ_pos⟩ a)).to_iff

/-- The equality `(𝔞_ℚ^{r+1} : h) = 𝔞_ℚ^r` on elements of `P`, for either kind of presentation. -/
private theorem sw326_25_toT_colon (U : Presentation P R)
    (hU : (∃ V : Setup P R, V.toPresentation = U) ∨
      ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) (r : ℕ) (a : P) :
    U.toT (r + 1) (algebraMap S P h * a) = 0 ↔ U.toT r a = 0 := by
  obtain ⟨A, ⟨X⟩⟩ : ∃ A : CommAlgCat.{u} P, Nonempty (OrderRing U A) := by
    rcases hU with ⟨V, rfl⟩ | poly
    · exact ⟨_, ⟨OrderRing.onB V⟩⟩
    · exact ⟨_, ⟨OrderRing.localB U poly⟩⟩
  rw [← sw326_25_mem_F U X, ← sw326_25_mem_F U X, ← X.F_colon_h r, Submodule.mem_colon_singleton,
    smul_eq_mul, ← map_mul, mul_comm]

end OrderHelpers

/-- Paper: Complete §I.1.3.1, Equation (I.1.3.1.1), p. 36. The map `τ_r` is the only ring
homomorphism `B → T_r` with the canonical restriction to `P`. -/
theorem Presentation.tauB_unique (U : Presentation P R) (r : ℕ)
    (f : U.toAmbient.Bf U.J →+* U.T r)
    (hf : ∀ x : P, f (algebraMap P (U.toAmbient.Bf U.J) x) = U.toT r x) : f = U.tauB r := by
  apply RingHom.ext
  intro x
  obtain ⟨u, hu, a, ha⟩ := sw326_25_denom U.toAmbient U.J x
  apply (sw326_25_toT_isUnit U r hu).mul_left_cancel
  have h1 := congrArg f ha
  have h2 := congrArg (U.tauB r) ha
  rw [map_mul, hf, hf] at h1
  rw [map_mul, U.tauB_algebraMap, U.tauB_algebraMap] at h2
  exact h1.trans h2.symm

/-- Paper: Complete §I.1.3.1, p. 36. The convention `F^0 B = B` agrees with `F^r B = ker τ_r` at
`r = 0`, where `T_0 = 0`. -/
theorem Presentation.orderB_zero (U : Presentation P R) : U.orderB 0 = ⊤ := by
  rw [Ideal.eq_top_iff_one, U.mem_orderB_iff, ← map_one (algebraMap P (U.toAmbient.Bf U.J)),
    U.tauB_algebraMap]
  exact sw326_25_toT_zero U 0 (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)

/-- Paper: Complete §I.1.3.1, p. 36. For a finite polynomial ambient algebra the ideals `F^r B` are
those of the order ring `OrderRing.localB`. -/
theorem Presentation.orderB_eq_localB (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) (r : ℕ) :
    U.orderB r = (OrderRing.localB U poly).F r := by
  cases r with
  | zero => exact U.orderB_zero
  | succ k =>
    have he : (OrderRing.localB U poly).tau ⟨k + 1, k.succ_pos⟩ = U.tauB (k + 1) :=
      U.tauB_unique (k + 1) _ ((OrderRing.localB U poly).tau_coeff ⟨k + 1, k.succ_pos⟩)
    exact congrArg RingHom.ker he.symm

/-! ### The last clause of Lemma I.1.3.1.1 -/

/-- Paper: Complete Lemma I.1.3.1.1, Equation (I.1.3.1.3), p. 36. Last clause:
`(F^{r+1}B : h) = F^r B` for every `r ≥ 0`, where `B = qD(P,J)` is the tensor product over `P` of the
algebras of fractions `E_p^f` and `F^r B` is the kernel of `τ_r : B → (P/(h,J)^r) ⊗ ℚ`. The
hypothesis lists the two kinds of presentation in Definition I.1.2.1.1. Either `J` is generated by a
finite or countable sequence, possibly empty, whose finite initial segments are regular relative to
`S`, with `P` any ind-smooth Λ-`S`-algebra, or `P` is a polynomial algebra in finitely many variables
and no equations are chosen. -/
theorem Presentation.orderB_colon_h (U : Presentation P R)
    (hU : (∃ V : Setup P R, V.toPresentation = U) ∨
      ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) (r : ℕ) :
    (U.orderB (r + 1)).colon {algebraMap P (U.toAmbient.Bf U.J) (algebraMap S P h)} =
      U.orderB r := by
  ext x
  obtain ⟨u, hu, a, ha⟩ := sw326_25_denom U.toAmbient U.J x
  have ha' : algebraMap P (U.toAmbient.Bf U.J) u *
      (algebraMap P (U.toAmbient.Bf U.J) (algebraMap S P h) * x) =
        algebraMap P (U.toAmbient.Bf U.J) (algebraMap S P h * a) := by
    rw [map_mul, ← ha, mul_left_comm]
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm x, sw326_25_mem_orderB U (r + 1) hu ha',
    sw326_25_mem_orderB U r hu ha]
  exact sw326_25_toT_colon U hU r a

/-! ### A witness with infinitely many equations -/

/-- At order one the augmentation `B → R₀ → ℚ` separates `1` from zero, for `R = S`. -/
private theorem sw326_25_toT_one (U : Presentation P S) : U.toT 1 1 ≠ 0 := by
  let φ : P →+* ℚ := ((Int.castRingHom ℚ).comp (Polynomial.evalRingHom 1)).comp U.ε.toRingHom
  have hφ : U.a ^ 1 ≤ RingHom.ker φ := by
    rw [pow_one, Presentation.a, sup_le_iff, Ideal.span_singleton_le_iff_mem]
    constructor
    · intro x hx
      have hx' : U.ε.toRingHom x = 0 := hx
      rw [RingHom.mem_ker, RingHom.comp_apply, hx', map_zero]
    · have hε : U.ε.toRingHom (algebraMap S P h) = h := U.ε.commutes h
      rw [RingHom.mem_ker, RingHom.comp_apply, hε, RingHom.comp_apply, h,
        Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
        sub_self, map_zero]
  let b : P ⧸ U.a ^ 1 →+* ℚ := Ideal.Quotient.lift _ φ fun _ hx => RingHom.mem_ker.mp (hφ hx)
  let g : ℚ ⊗[ℤ] (P ⧸ U.a ^ 1) →ₐ[ℚ] ℚ := b.toIntAlgHom.liftEquiv ℤ ℚ _ ℚ
  intro h0
  have h1 : g (U.toT 1 1) = 1 := (congrArg g (map_one (U.toT 1))).trans (map_one g)
  exact zero_ne_one (((congrArg g h0).trans (map_zero g)).symm.trans h1)

/-- Paper: Complete Lemma I.1.3.1.1, p. 36. Witness for the last clause. The polynomial algebra over
`S` in countably many variables, with the infinite sequence of equations `X_0, X_1, …`, satisfies the
hypothesis and is not a finite polynomial presentation. For every `r` the element `h^r` belongs to
`F^r B` and not to `F^{r+1} B`. Hence the ideals `F^r B` are distinct, and for `r ≥ 1` both sides of
the clause are proper and nonzero. -/
theorem orderB_countable_witness :
    ∃ V : Setup (MvPolynomial ℕ S) S,
      let U := V.toPresentation
      let t := algebraMap (MvPolynomial ℕ S) (U.toAmbient.Bf U.J) (algebraMap S _ h)
      V.indices = Set.univ ∧ (∀ i, V.x i = MvPolynomial.X i.val) ∧
        ((∃ W : Setup (MvPolynomial ℕ S) S, W.toPresentation = U) ∨
          ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] MvPolynomial ℕ S)) ∧
        (¬ ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] MvPolynomial ℕ S)) ∧
        (∀ r : ℕ, t ^ r ∈ U.orderB r ∧ t ^ r ∉ U.orderB (r + 1)) ∧
        ∀ r : ℕ, U.orderB (r + 1) ≠ ⊤ ∧ U.orderB r ≠ ⊥ := by
  obtain ⟨V, hind, hx, -⟩ := countable_setup
  let U := V.toPresentation
  let B := U.toAmbient.Bf U.J
  let t : B := algebraMap (MvPolynomial ℕ S) B (algebraMap S _ h)
  have hmem (r : ℕ) : t ^ r ∈ U.orderB r := by
    rw [U.mem_orderB_iff, ← map_pow, U.tauB_algebraMap]
    exact sw326_25_toT_h_pow U r
  have hnot (r : ℕ) : t ^ r ∉ U.orderB (r + 1) := by
    induction r with
    | zero =>
      rw [pow_zero, U.mem_orderB_iff, ← map_one (algebraMap (MvPolynomial ℕ S) B),
        U.tauB_algebraMap]
      exact sw326_25_toT_one U
    | succ k ih =>
      intro hk
      apply ih
      rw [← U.orderB_colon_h (Or.inl ⟨V, rfl⟩) (k + 1), Submodule.mem_colon_singleton, smul_eq_mul,
        ← pow_succ]
      exact hk
  refine ⟨V, hind, hx, Or.inl ⟨V, rfl⟩, ?_, fun r => ⟨hmem r, hnot r⟩, fun r => ⟨?_, ?_⟩⟩
  · rintro ⟨n, ⟨e⟩⟩
    have h1 : Algebra.trdeg S (MvPolynomial (Fin n) S) = Algebra.trdeg S (MvPolynomial ℕ S) :=
      e.trdeg_eq
    rw [MvPolynomial.trdeg_of_isDomain, MvPolynomial.trdeg_of_isDomain] at h1
    simp only [Cardinal.mk_fin, Cardinal.mk_nat, Cardinal.lift_natCast, Cardinal.lift_aleph0] at h1
    exact (Cardinal.natCast_lt_aleph0 (n := n)).ne h1
  · intro htop
    exact hnot r (htop ▸ Submodule.mem_top)
  · intro hbot
    have h0 : t ^ r = 0 := (Submodule.mem_bot B).mp (hbot ▸ hmem r)
    exact hnot r (h0 ▸ (U.orderB (r + 1)).zero_mem)

end Masullo.ADII
