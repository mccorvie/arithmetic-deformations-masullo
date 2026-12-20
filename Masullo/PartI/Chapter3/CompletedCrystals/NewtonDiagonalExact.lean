module

public import Masullo.PartI.Chapter3.CompletedCrystals.NewtonDiagonal
public import Masullo.PartI.Chapter1.Completion.HabiroEnvelope
import Masullo.PartI.Chapter3.CompletedCrystals.NewtonDiagonalExact_Imports

/-! # The completed diagonals of an étale chart (Complete §I.3.4.2, p. 93)

This file states the first sentence of Lemma I.3.4.2.2 for the rings of equation (I.3.4.2.3):
"The maps on the polynomial simplices extend uniquely to the indicated étale lifts of the
endpoints." A frame `F` is the étale chart `x : ℤ[x₁, …, x_d] → R` of the passage.

* `polyEnvelope d a` is `Bᵃ`, the tensor product of the prime-wise envelopes on `a + 1` copies of
  `S[x]` for the ideal of their diagonal, and `polySimplexMap` are its simplex maps.
* `F.diagonalRing (a, s, r)` is `R ⊗_{ℤ[x]} Bᵃ/(G_r Bᵃ + hˢ Bᵃ)`, along the first position. The
  ideal is the printed `G_r`. `Diagonal` in `NewtonDiagonal` uses the cofinal ideals `H_r` instead.
* `F.completedDiagonal` is the cosimplicial ring `D_xᵃ = lim_s lim_r` of these quotients.
* `existsUnique_completedEndpoint` is the étale lift of a position to `D_xᵃ`.
* `existsUnique_completedSimplexMap` is the assertion on simplex maps of `D_x^•`. The same assertion
  holds at each `(s, r)` by `existsUnique_endpointLift` and `existsUnique_simplexMap`.

The precisions `s` and `r` run through the positive integers, which are cofinal. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Frame
open CategoryTheory Limits Opposite Masullo.ADII.Affine Masullo.ADII.ToricPresentation
open scoped Simplicial TensorProduct
local notation "Shape" => SimplexCategory × (ℕ+)ᵒᵖ × (ℕ+)ᵒᵖ
local notation "S" => Polynomial ℤ
local notation "N(" e ")" =>
  Finset.card (Finset.univ.image (MvPolynomial.X (R := ℤ) (σ := Fin e)))
local notation "P(" e ", " a ")" =>
  MvPolynomial (Fin ((SimplexCategory.len a + 1) * N(e))) (Polynomial ℤ)

/-- Paper: Complete §I.3.4.2, p. 93. The `a + 1` copies of the polynomial algebra `S[x₁, …, x_e]`
with the product evaluation to one copy. It is the presentation used by `polynomialStage e`. -/
@[expose] def diagonalPresentation (e : ℕ) (a : SimplexCategory) :=
  (stage ⟨_, (polynomial_labels e).1⟩ ⟨_, (polynomial_labels e).2⟩).blocks a.len

/-- Paper: Complete §I.3.4.2, p. 93. The variable `x_i` of the copy of `S[x]` at position `j`. -/
@[expose] def coordinateIndex (e : ℕ) (a : SimplexCategory) (j : Fin (a.len + 1)) (i : Fin e) :
    Fin ((a.len + 1) * N(e)) :=
  finProdFinEquiv (j, (Finset.univ.image (MvPolynomial.X (R := ℤ) (σ := Fin e))).equivFin
    ⟨MvPolynomial.X i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)

/-- Paper: Complete §I.3.4.2, p. 93. The presentation sends the variable `x_i` at every position to
the same element `x_i` of `S[x]`. Its kernel is the ideal of the diagonal. -/
theorem diagonalPresentation_eval (e : ℕ) (a : SimplexCategory) (j : Fin (a.len + 1)) (i : Fin e) :
    (diagonalPresentation e a).ε (MvPolynomial.X (coordinateIndex e a j i)) =
      (1 : S) ⊗ₜ[ℤ] (MvPolynomial.X i : MvPolynomial (Fin e) ℤ) := by
  refine (DFunLike.congr_fun (blocks_eval _ _) _).trans ((MvPolynomial.aeval_X _ _).trans ?_)
  rw [coordinateIndex, Equiv.symm_apply_apply]
  refine (stage_eval _ _ _).trans ?_
  rw [Equiv.symm_apply_apply]

/-- Paper: Complete §I.3.4.2, p. 93. The ring `Bᵃ`: the tensor product of the prime-wise envelopes
of (I.1.2.1.2), taken over the polynomial algebra of the `a + 1` copies for the ideal of their
diagonal. -/
@[expose] def polyEnvelope (e : ℕ) (a : SimplexCategory) : CommRingCat.{0} :=
  CommRingCat.of ((diagonalPresentation e a).toAmbient.Bf (diagonalPresentation e a).J)

/-- Paper: Complete §I.3.4.2, p. 93. The polynomials on the `a + 1` copies as elements of `Bᵃ`. -/
@[expose] def polyCoeff (e : ℕ) (a : SimplexCategory) :
    P(e, a) →+* polyEnvelope e a :=
  algebraMap P(e, a) ((diagonalPresentation e a).toAmbient.Bf (diagonalPresentation e a).J)

/-- Paper: Complete §I.3.4.2, p. 93. The parameter `x_i` at position `j`, as an element of `Bᵃ`. -/
@[expose] def polyPoint (e : ℕ) (a : SimplexCategory) (j : Fin (a.len + 1)) (i : Fin e) :
    polyEnvelope e a :=
  polyCoeff e a (MvPolynomial.X (coordinateIndex e a j i))

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. The ideal `G_r Bᵃ + hˢ Bᵃ`. -/
@[expose] def diagonalIdeal (e : ℕ) (a : SimplexCategory) (s r : ℕ+) : Ideal (polyEnvelope e a) :=
  (diagonalPresentation e a).fractional.G r.val ⊔
    Ideal.span {polyCoeff e a (algebraMap S P(e, a) h)} ^ s.val

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. The ring `Bᵃ/(G_r Bᵃ + hˢ Bᵃ)`. An index `(a, s,
r)` carries the simplex degree, the precision in `h` and the factorial precision. -/
@[expose] def polyQuotient (e : ℕ) (t : Shape) : CommRingCat.{0} :=
  CommRingCat.of (polyEnvelope e t.1 ⧸ diagonalIdeal e t.1 t.2.1.unop t.2.2.unop)


section Lifting

/-- Two ring maps out of an étale algebra which agree on the base and differ by nilpotent elements
are equal. The target ideal need not be finitely generated. -/
private theorem sw327_38_etale_unique {A R D : Type} [CommRing A] [CommRing R] [CommRing D]
    (c : A →+* R) (hc : c.Etale) (φ ψ : R →+* D) (h : φ.comp c = ψ.comp c)
    (hn : ∀ r, IsNilpotent (φ r - ψ r)) : φ = ψ := by
  algebraize [c]
  let _ : Algebra A D := (φ.comp c).toAlgebra
  let Φ : R →ₐ[A] D := { φ with commutes' := fun _ => rfl }
  let Ψ : R →ₐ[A] D := { ψ with commutes' := fun a => (RingHom.congr_fun h a).symm }
  obtain ⟨t, ht, ht1⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.mp
    (inferInstance : Algebra.FormallyUnramified A R)
  let m : R ⊗[A] R →ₐ[A] D := Algebra.TensorProduct.lift Φ Ψ fun _ _ => Commute.all _ _
  have hm (a b : R) : m (a ⊗ₜ b) = φ a * ψ b := Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have hnil (z : R ⊗[A] R) : IsNilpotent (φ (Algebra.TensorProduct.lmul' A z) - m z) := by
    induction z with
    | tmul a b =>
      rw [hm, Algebra.TensorProduct.lmul'_apply_tmul, map_mul, ← mul_sub]
      exact (Commute.all _ _).isNilpotent_mul_left (hn b)
    | add x y hx hy =>
      rw [map_add, map_add, map_add, add_sub_add_comm]
      exact (Commute.all _ _).isNilpotent_add hx hy
  have hu : IsUnit (m t) := by
    have h1 := hnil t
    rw [ht1, map_one] at h1
    have h2 := h1.isUnit_one_sub
    rwa [sub_sub_cancel] at h2
  refine RingHom.ext fun r => ?_
  have h0 := congrArg m (ht r)
  rw [map_mul, map_sub, hm, hm, map_one, map_one, map_zero, one_mul, mul_one] at h0
  exact (sub_eq_zero.mp (hu.mul_left_eq_zero.mp h0)).symm

/-- An étale algebra lifts across a nilpotent ideal. -/
private theorem sw327_38_etale_lift {A R D : Type} [CommRing A] [CommRing R] [CommRing D]
    (c : A →+* R) (hc : c.Etale) (I : Ideal D) (hI : IsNilpotent I) (a : A →+* D)
    (φ₀ : R →+* D) (h₀ : ∀ b, φ₀ (c b) - a b ∈ I) :
    ∃ φ : R →+* D, φ.comp c = a ∧ ∀ r, φ r - φ₀ r ∈ I := by
  algebraize [c]
  let _ : Algebra A D := a.toAlgebra
  let g : R →ₐ[A] D ⧸ I :=
    { (Ideal.Quotient.mk I).comp φ₀ with
      commutes' := fun b => Ideal.Quotient.eq.mpr (h₀ b) }
  let L := Algebra.FormallySmooth.lift I hI g
  exact ⟨L.toRingHom, RingHom.ext fun b => L.commutes b, fun r =>
    Ideal.Quotient.eq.mp (Algebra.FormallySmooth.mk_lift I hI g r)⟩

end Lifting

section PolynomialSimplices

/-- The substitution of blocks is a map of presentations. -/
private theorem sw327_38_exists_rename (e : ℕ) {a b : SimplexCategory} (θ : a ⟶ b) :
    ∃ g : PresentationMap (diagonalPresentation e a).toAmbient (diagonalPresentation e a).J
        (diagonalPresentation e b).toAmbient (diagonalPresentation e b).J,
      g.toRingHom = (MvPolynomial.rename (blockIndex θ.toOrderHom) (R := S)).toRingHom :=
  ToricPresentation.exists_rename _ _ (blockIndex_eval _ _)

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The map `Bᵃ → Bᵇ` on the polynomial simplices given by a
simplex operator `θ`, acting on each fraction through its numerator. -/
def polySimplexMap (e : ℕ) {a b : SimplexCategory} (θ : a ⟶ b) :
    polyEnvelope e a →+* polyEnvelope e b :=
  fractionalMap (sw327_38_exists_rename e θ).choose

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. On polynomials the simplex map moves the copy at
position `j` to the copy at position `θ j`. -/
theorem polySimplexMap_coeff (e : ℕ) {a b : SimplexCategory} (θ : a ⟶ b) (x) :
    polySimplexMap e θ (polyCoeff e a x) =
      polyCoeff e b (MvPolynomial.rename (blockIndex θ.toOrderHom) x) :=
  (RingHom.congr_fun (Masullo.Complete.Globalisation.fractionalMap_eq_tensorMap _) _).trans
    ((PresentationMap.tensorMap_algebraMap _ x).trans
      (congrArg (polyCoeff e b) (RingHom.congr_fun (sw327_38_exists_rename e θ).choose_spec x)))

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The simplex map sends `x_i` at position `j` to `x_i` at
position `θ j`. -/
theorem polySimplexMap_point (e : ℕ) {a b : SimplexCategory} (θ : a ⟶ b) (j : Fin (a.len + 1))
    (i : Fin e) : polySimplexMap e θ (polyPoint e a j i) = polyPoint e b (θ.toOrderHom j) i := by
  rw [polyPoint, polySimplexMap_coeff, MvPolynomial.rename_X, polyPoint, blockIndex,
    coordinateIndex, Equiv.symm_apply_apply, coordinateIndex]

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The simplex maps respect the ideals `G_r + hˢ`, also
when the precisions decrease. -/
theorem polySimplexMap_ideal (e : ℕ) {a b : SimplexCategory} (θ : a ⟶ b) {s s' r r' : ℕ+}
    (hs : s' ≤ s) (hr : r' ≤ r) :
    diagonalIdeal e a s r ≤ (diagonalIdeal e b s' r').comap (polySimplexMap e θ) := by
  refine sup_le ?_ ?_
  · obtain ⟨hb, -, -⟩ := Masullo.Complete.Globalisation.change_quotients
      (sw327_38_exists_rename e θ).choose (PNat.coe_le_coe _ _ |>.mpr hr)
    exact hb.trans (Ideal.comap_mono le_sup_left)
  · refine (Ideal.pow_le_pow_right (PNat.coe_le_coe _ _ |>.mpr hs)).trans ?_
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span, Set.image_singleton,
      polySimplexMap_coeff, AlgHom.commutes]
    exact le_sup_right

open Masullo.Complete.Globalisation in
/-- The map of a simplex operator is read off in the common localization. -/
private theorem sw327_38_incl (e : ℕ) {a b : SimplexCategory} (θ : a ⟶ b) (x : polyEnvelope e a) :
    inclF (diagonalPresentation e b) (toF (diagonalPresentation e b) (polySimplexMap e θ x)) =
      (sw327_38_exists_rename e θ).choose.adamsMap
        (inclF (diagonalPresentation e a) (toF (diagonalPresentation e a) x)) :=
  (congrArg (inclF (diagonalPresentation e b)) (toF_natural _ x)).trans (inclF_mapF _ _)

open Masullo.Complete.Globalisation in
private theorem sw327_38_envelope_ext (e : ℕ) (a : SimplexCategory) {x y : polyEnvelope e a}
    (h : inclF (diagonalPresentation e a) (toF (diagonalPresentation e a) x) =
      inclF (diagonalPresentation e a) (toF (diagonalPresentation e a) y)) : x = y :=
  (toF_bijective (diagonalPresentation e a)).1 (inclF_injective _ h)

private theorem sw327_38_rename_apply (e : ℕ) {a b : SimplexCategory} (θ : a ⟶ b) (x) :
    (sw327_38_exists_rename e θ).choose.toRingHom x =
      MvPolynomial.rename (blockIndex θ.toOrderHom) x :=
  RingHom.congr_fun (sw327_38_exists_rename e θ).choose_spec x

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The identity operator acts as the identity on `Bᵃ`. -/
theorem polySimplexMap_id (e : ℕ) (a : SimplexCategory) (x : polyEnvelope e a) :
    polySimplexMap e (𝟙 a) x = x := by
  have h : (sw327_38_exists_rename e (𝟙 a)).choose.adamsMap = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (adamsDenoms P(e, a)) (RingHom.ext fun x => ?_)
    have hi : blockIndex (e := N(e))
        (SimplexCategory.Hom.toOrderHom (𝟙 a)) = id := by
      funext k
      exact finProdFinEquiv.apply_symm_apply k
    rw [RingHom.comp_apply, PresentationMap.adamsMap_algebraMap, sw327_38_rename_apply, hi,
      MvPolynomial.rename_id_apply]
    rfl
  exact sw327_38_envelope_ext e a
    ((sw327_38_incl e (𝟙 a) x).trans (RingHom.congr_fun h _))

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The simplex maps on the `Bᵃ` respect composition. -/
theorem polySimplexMap_comp (e : ℕ) {a b c : SimplexCategory} (θ : a ⟶ b) (η : b ⟶ c)
    (x : polyEnvelope e a) :
    polySimplexMap e (θ ≫ η) x = polySimplexMap e η (polySimplexMap e θ x) := by
  have h : (sw327_38_exists_rename e (θ ≫ η)).choose.adamsMap =
      (sw327_38_exists_rename e η).choose.adamsMap.comp
        (sw327_38_exists_rename e θ).choose.adamsMap := by
    refine IsLocalization.ringHom_ext (adamsDenoms P(e, a)) (RingHom.ext fun x => ?_)
    have hi : blockIndex (e := N(e))
        (SimplexCategory.Hom.toOrderHom (θ ≫ η)) =
          blockIndex η.toOrderHom ∘ blockIndex θ.toOrderHom := by
      funext k
      simp only [blockIndex, Function.comp_apply, Equiv.symm_apply_apply]
      rfl
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      PresentationMap.adamsMap_algebraMap, PresentationMap.adamsMap_algebraMap,
      PresentationMap.adamsMap_algebraMap, sw327_38_rename_apply, sw327_38_rename_apply,
      sw327_38_rename_apply, hi, MvPolynomial.rename_rename]
  refine sw327_38_envelope_ext e c ((sw327_38_incl e (θ ≫ η) x).trans ?_)
  rw [sw327_38_incl, sw327_38_incl]
  exact RingHom.congr_fun h _

open Masullo.Complete.Globalisation in
/-- Every element of the envelope becomes a polynomial after multiplication by cyclotomic
denominators. -/
private theorem sw327_38_clear (e : ℕ) (a : SimplexCategory) (b : polyEnvelope e a) :
    ∃ c ∈ adamsDenoms P(e, a), ∃ x, b * polyCoeff e a c = polyCoeff e a x := by
  let U := diagonalPresentation e a
  obtain ⟨⟨x, c⟩, hx⟩ := IsLocalization.surj (adamsDenoms P(e, a)) (inclF U (toF U b))
  refine ⟨c, c.property, x, sw327_38_envelope_ext e a ?_⟩
  have hc (y : P(e, a)) : inclF U (toF U (polyCoeff e a y)) = algebraMap _ _ y :=
    (congrArg (inclF U) ((toF U).commutes y)).trans ((inclF U).commutes y)
  exact (congrArg (inclF U) (map_mul (toF U) b _)).trans ((map_mul (inclF U) _ _).trans
    ((congrArg (inclF U (toF U b) * ·) (hc c)).trans (hx.trans (hc x).symm)))

open Masullo.Complete.Globalisation in
/-- The cyclotomic denominators are cancellable in the envelope. -/
private theorem sw327_38_cancel (e : ℕ) (a : SimplexCategory) {c} (hc : c ∈ adamsDenoms P(e, a))
    {y z : polyEnvelope e a} (h : y * polyCoeff e a c = z * polyCoeff e a c) : y = z := by
  let U := diagonalPresentation e a
  let i : polyEnvelope e a →+* Localization (adamsDenoms P(e, a)) :=
    (inclF U).toRingHom.comp (toF U).toRingHom
  have hi : i (polyCoeff e a c) = algebraMap _ _ c :=
    (congrArg (inclF U) ((toF U).commutes c)).trans ((inclF U).commutes c)
  have hu : IsUnit (i (polyCoeff e a c)) :=
    hi ▸ IsLocalization.map_units (Localization (adamsDenoms P(e, a))) ⟨c, hc⟩
  refine sw327_38_envelope_ext e a (hu.mul_right_cancel ?_)
  exact (map_mul i y _).symm.trans ((congrArg i h).trans (map_mul i z _))

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The map on the polynomial simplices is determined by the
substitution of the copies: it is the only ring map `Bᵃ → Bᵇ` with these values on polynomials. -/
theorem polySimplexMap_unique (e : ℕ) {a b : SimplexCategory} (θ : a ⟶ b)
    (g : polyEnvelope e a →+* polyEnvelope e b) (hg : ∀ x, g (polyCoeff e a x) =
      polyCoeff e b (MvPolynomial.rename (blockIndex θ.toOrderHom) x)) :
    g = polySimplexMap e θ := by
  refine RingHom.ext fun y => ?_
  obtain ⟨c, hc, x, hx⟩ := sw327_38_clear e a y
  let c' := MvPolynomial.rename (blockIndex θ.toOrderHom) c
  have hc' : c' ∈ adamsDenoms P(e, b) := by
    have h : c' = (sw327_38_exists_rename e θ).choose.toRingHom c :=
      (sw327_38_rename_apply e θ c).symm
    rw [h]
    exact (sw327_38_exists_rename e θ).choose.maps_adamsDenoms hc
  have h1 (k : polyEnvelope e a →+* polyEnvelope e b) (hk : ∀ x, k (polyCoeff e a x) =
      polyCoeff e b (MvPolynomial.rename (blockIndex θ.toOrderHom) x)) :
      k y * polyCoeff e b c' =
        polyCoeff e b (MvPolynomial.rename (blockIndex θ.toOrderHom) x) := by
    rw [← hk, ← hk, ← map_mul, hx]
  exact sw327_38_cancel e b hc' ((h1 g hg).trans (h1 _ (polySimplexMap_coeff e θ)).symm)

private theorem sw327_38_cyclotomic_eval (m : ℕ) (hm : 1 < m) :
    (Polynomial.cyclotomic m ℤ).eval 1 ≠ 0 := by
  rcases (Nat.succ_le_of_lt hm).eq_or_lt with rfl | h2
  · rw [Polynomial.cyclotomic_two, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    decide
  · exact (Polynomial.cyclotomic_pos h2 1).ne'

/-- Ring maps from the envelope to a domain of characteristic zero which vanish on `h` are
determined by the polynomial variables. -/
private theorem sw327_38_envelope_hom_ext (e : ℕ) (a : SimplexCategory) {T : Type} [CommRing T]
    [IsDomain T] [CharZero T] {f g : polyEnvelope e a →+* T}
    (hX : ∀ k, f (polyCoeff e a (MvPolynomial.X k)) = g (polyCoeff e a (MvPolynomial.X k)))
    (hf : f (polyCoeff e a (algebraMap S P(e, a) h)) = 0)
    (hg : g (polyCoeff e a (algebraMap S P(e, a) h)) = 0) : f = g := by
  have hs (k : polyEnvelope e a →+* T) (hk : k (polyCoeff e a (algebraMap S P(e, a) h)) = 0)
      (s : S) : k (polyCoeff e a (algebraMap S P(e, a) s)) = ((s.eval 1 : ℤ) : T) := by
    have : ((k.comp (polyCoeff e a)).comp (algebraMap S P(e, a))) =
        (Int.castRingHom T).comp (Polynomial.evalRingHom 1) := by
      refine Polynomial.ringHom_ext (fun n => ?_) ?_
      · exact RingHom.congr_fun (RingHom.ext_int
          (((k.comp (polyCoeff e a)).comp (algebraMap S P(e, a))).comp Polynomial.C)
          (((Int.castRingHom T).comp (Polynomial.evalRingHom 1)).comp Polynomial.C)) n
      · have h1 : k (polyCoeff e a (algebraMap S P(e, a) (Polynomial.X - 1))) = 0 := hk
        rw [map_sub, map_sub, map_sub, map_one, map_one, map_one, sub_eq_zero] at h1
        simp only [RingHom.comp_apply, h1, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_one]
    exact RingHom.congr_fun this s
  have hP : f.comp (polyCoeff e a) = g.comp (polyCoeff e a) :=
    MvPolynomial.ringHom_ext (fun s => (hs f hf s).trans (hs g hg s).symm) hX
  refine RingHom.ext fun b => ?_
  obtain ⟨c, hc, x, hx⟩ := sw327_38_clear e a b
  have hne : f (polyCoeff e a c) ≠ 0 := by
    refine Submonoid.closure_induction (motive := fun y _ => f (polyCoeff e a y) ≠ 0) ?_ ?_ ?_ hc
    · rintro _ ⟨m, hm, rfl⟩
      rw [hs f hf]
      exact Int.cast_ne_zero.mpr (sw327_38_cyclotomic_eval m hm)
    · rw [map_one, map_one]
      exact one_ne_zero
    · intro y z _ _ hy hz
      rw [map_mul, map_mul]
      exact mul_ne_zero hy hz
  apply mul_right_cancel₀ hne
  calc f b * f (polyCoeff e a c) = f (polyCoeff e a x) := by rw [← map_mul, hx]
    _ = g (polyCoeff e a x) := RingHom.congr_fun hP x
    _ = g b * g (polyCoeff e a c) := by rw [← hx, map_mul]
    _ = g b * f (polyCoeff e a c) := congrArg (g b * ·) (RingHom.congr_fun hP c).symm

end PolynomialSimplices

section PolynomialQuotients

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The residue map `Bᵃ → Bᵃ/(G_r Bᵃ + hˢ Bᵃ)`. -/
def polyResidue (e : ℕ) (t : Shape) : polyEnvelope e t.1 →+* polyQuotient e t :=
  Ideal.Quotient.mk _

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Characterizing equation of the residue map. -/
theorem polyResidue_def (e : ℕ) (t : Shape) (x : polyEnvelope e t.1) :
    polyResidue e t x = Ideal.Quotient.mk (diagonalIdeal e t.1 t.2.1.unop t.2.2.unop) x := by
  rfl

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Every residue has a representative in `Bᵃ`. -/
theorem polyResidue_surjective (e : ℕ) (t : Shape) : Function.Surjective (polyResidue e t) :=
  Ideal.Quotient.mk_surjective

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The kernel of the residue map is `G_r Bᵃ + hˢ Bᵃ`. -/
theorem polyResidue_eq_zero_iff (e : ℕ) (t : Shape) (x : polyEnvelope e t.1) :
    polyResidue e t x = 0 ↔ x ∈ diagonalIdeal e t.1 t.2.1.unop t.2.2.unop :=
  Ideal.Quotient.eq_zero_iff_mem

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The maps of the polynomial simplices at finite
precision. A morphism of indices carries a simplex operator and reductions of both precisions. -/
def polyQuotientMap (e : ℕ) {t u : Shape} (f : t ⟶ u) : polyQuotient e t →+* polyQuotient e u :=
  Ideal.quotientMap _ (polySimplexMap e f.1)
    (polySimplexMap_ideal e f.1 (leOfHom f.2.1.unop) (leOfHom f.2.2.unop))

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. On residues the finite map is the simplex map of the
`Bᵃ`. -/
theorem polyQuotientMap_residue (e : ℕ) {t u : Shape} (f : t ⟶ u) (x : polyEnvelope e t.1) :
    polyQuotientMap e f (polyResidue e t x) = polyResidue e u (polySimplexMap e f.1 x) :=
  Ideal.quotientMap_mk

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The map `ℤ[x] → Bᵃ/(G_r Bᵃ + hˢ Bᵃ)` given by the copy
at position `j`. -/
def position (e : ℕ) (t : Shape) (j : Fin (t.1.len + 1)) :
    MvPolynomial (Fin e) ℤ →+* polyQuotient e t :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun i => polyResidue e t (polyPoint e t.1 j i)

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The position map sends a parameter to its value at that
position. -/
theorem position_X (e : ℕ) (t : Shape) (j : Fin (t.1.len + 1)) (i : Fin e) :
    position e t j (MvPolynomial.X i) = polyResidue e t (polyPoint e t.1 j i) :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem sw327_38_mv_ext {σ C : Type} [CommRing C] {f g : MvPolynomial σ ℤ →+* C}
    (hX : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g :=
  MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp MvPolynomial.C)
    (g.comp MvPolynomial.C)) n) hX

private theorem sw327_38_map_position (e : ℕ) {t u : Shape} (f : t ⟶ u) (j : Fin (t.1.len + 1)) :
    (polyQuotientMap e f).comp (position e t j) = position e u (f.1.toOrderHom j) :=
  sw327_38_mv_ext fun i => by
    rw [RingHom.comp_apply, position_X, polyQuotientMap_residue, polySimplexMap_point, position_X]

private theorem sw327_38_ideal_le (e : ℕ) (t : Shape) :
    diagonalIdeal e t.1 t.2.1.unop t.2.2.unop ≤ (polynomialStage e t).orderRing.mixedIdeal
      ((polynomialStage e t).m, (polynomialStage e t).n) :=
  sup_le (((polynomialStage e t).orderRing.G_le_H _).trans le_sup_right) le_sup_left

/-- A coordinate as a label of the polynomial chart. -/
private def sw327_38_label (e : ℕ) (i : Fin e) :
    {x // x ∈ Finset.univ.image (MvPolynomial.X (R := ℤ) (σ := Fin e))} :=
  ⟨MvPolynomial.X i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

/-- The residue in the stage of the labelled site. -/
private def sw327_38_stageResidue (e : ℕ) (t : Shape) :
    polyEnvelope e t.1 →+* (polynomialStage e t).ring :=
  Ideal.Quotient.mk (show Ideal (polyEnvelope e t.1) from
    (polynomialStage e t).orderRing.mixedIdeal ((polynomialStage e t).m, (polynomialStage e t).n))

private theorem sw327_38_stageResidue_eq_zero (e : ℕ) (t : Shape) (x : polyEnvelope e t.1) :
    sw327_38_stageResidue e t x = 0 ↔ x ∈ (show Ideal (polyEnvelope e t.1) from
      (polynomialStage e t).orderRing.mixedIdeal
        ((polynomialStage e t).m, (polynomialStage e t).n)) :=
  Ideal.Quotient.eq_zero_iff_mem

private theorem sw327_38_stageResidue_point (e : ℕ) (t : Shape) (j : Fin (t.1.len + 1))
    (i : Fin e) : sw327_38_stageResidue e t (polyPoint e t.1 j i) =
      (polynomialStage e t).variableAt j (sw327_38_label e i) := by
  refine Eq.trans ?_ ((polynomialStage e t).variableAt_def j _).symm
  exact (congrArg (fun z : (polynomialStage e t).orderRing.mixedLimit =>
    z.val ((polynomialStage e t).m.val, (polynomialStage e t).n.val))
      (((CompletionPair.localPolynomial (polynomialStage e t).presentation.toPresentation
        ⟨_, ⟨AlgEquiv.refl⟩⟩).mixedEquiv).commutes _)).symm

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The augmentation of the polynomial simplex to `ℤ[x]`, at
`q = 1` and equal positions. -/
def polyAugmentation (e : ℕ) (t : Shape) : polyQuotient e t →+* MvPolynomial (Fin e) ℤ :=
  Ideal.Quotient.lift _ ((polynomialStage e t).augmentation.comp (sw327_38_stageResidue e t))
    fun x hx => (congrArg (polynomialStage e t).augmentation
      ((sw327_38_stageResidue_eq_zero e t x).mpr (sw327_38_ideal_le e t hx))).trans (map_zero _)

private theorem sw327_38_polyAugmentation_residue (e : ℕ) (t : Shape) (x : polyEnvelope e t.1) :
    polyAugmentation e t (polyResidue e t x) =
      (polynomialStage e t).augmentation (sw327_38_stageResidue e t x) :=
  Ideal.Quotient.lift_mk _ _ _

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The augmentation sends `x_i` at every position to
`x_i`. -/
theorem polyAugmentation_point (e : ℕ) (t : Shape) (j : Fin (t.1.len + 1)) (i : Fin e) :
    polyAugmentation e t (polyResidue e t (polyPoint e t.1 j i)) = MvPolynomial.X i := by
  rw [sw327_38_polyAugmentation_residue, sw327_38_stageResidue_point]
  exact (polynomialStage e t).augmentation_variable j (sw327_38_label e i)

/-- The value of the augmentation does not depend on the two precisions. -/
private theorem sw327_38_augmentation_precision (e : ℕ) (a : SimplexCategory)
    (p p' : (ℕ+)ᵒᵖ × (ℕ+)ᵒᵖ) (x : polyEnvelope e a) :
    (polynomialStage e (a, p)).augmentation (sw327_38_stageResidue e (a, p) x) =
      (polynomialStage e (a, p')).augmentation (sw327_38_stageResidue e (a, p') x) :=
  ((polynomialStage e (a, p)).augmentation_mk x).trans
    ((polynomialStage e (a, p')).augmentation_mk x).symm

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Proof: The kernel of the augmentation of `Bᵃ/(G_r + hˢ)`
is a nil ideal, by Lemma I.3.2.1.1 and `H_{3r} ⊆ G_r`. -/
theorem polyAugmentation_nil (e : ℕ) (t : Shape) (z : polyQuotient e t)
    (hz : polyAugmentation e t z = 0) : IsNilpotent z := by
  obtain ⟨x, rfl⟩ := polyResidue_surjective e t z
  let t' : Shape := (t.1, t.2.1, op (3 * t.2.2.unop))
  have h1 : (polynomialStage e t').augmentation (sw327_38_stageResidue e t' x) = 0 :=
    (sw327_38_augmentation_precision e t.1 t'.2 t.2 x).trans
      ((sw327_38_polyAugmentation_residue e t x).symm.trans hz)
  have h2 := (polynomialStage e t').ker_pow _ h1
  have h3 := (sw327_38_stageResidue_eq_zero e t' _).mp ((map_pow _ x _).trans h2)
  have h4 : x ^ (t'.2.2.unop.val * t'.2.1.unop.val) ∈
      diagonalIdeal e t.1 t.2.1.unop t.2.2.unop := by
    have hle : (show Ideal (polyEnvelope e t.1) from (polynomialStage e t').orderRing.mixedIdeal
        ((polynomialStage e t').m, (polynomialStage e t').n)) ≤
          diagonalIdeal e t.1 t.2.1.unop t.2.2.unop :=
      sup_le le_sup_right (le_trans
        ((polynomialStage e t').orderRing.H_three_le_G t.2.2.unop.val) le_sup_left)
    exact hle h3
  exact ⟨_, (map_pow (polyResidue e t) x _).symm.trans ((polyResidue_eq_zero_iff e t _).mpr h4)⟩

private theorem sw327_38_residue_parameter (e : ℕ) (t : Shape) :
    polyAugmentation e t (polyResidue e t (polyCoeff e t.1 (algebraMap S P(e, t.1) h))) = 0 := by
  have hz : polyResidue e t (polyCoeff e t.1 (algebraMap S P(e, t.1) h)) ^ t.2.1.unop.val = 0 := by
    rw [← map_pow, polyResidue_eq_zero_iff]
    exact Ideal.mem_sup_right (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _)
  have := congrArg (polyAugmentation e t) hz
  rw [map_pow, map_zero] at this
  exact eq_zero_of_pow_eq_zero this

/-- Every polynomial variable is a coordinate at some position. -/
private theorem sw327_38_point_surjective (e : ℕ) (a : SimplexCategory)
    (k : Fin ((a.len + 1) * N(e))) :
    ∃ j i, polyCoeff e a (MvPolynomial.X k) = polyPoint e a j i := by
  obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨v, hv⟩, rfl⟩ := (Finset.univ.image
    (MvPolynomial.X (R := ℤ) (σ := Fin e))).equivFin.surjective l
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
  exact ⟨j, i, rfl⟩

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Proof: The augmentations are compatible with all maps of
the polynomial simplices. -/
theorem polyAugmentation_map (e : ℕ) {t u : Shape} (f : t ⟶ u) (b : polyQuotient e t) :
    polyAugmentation e u (polyQuotientMap e f b) = polyAugmentation e t b := by
  obtain ⟨x, rfl⟩ := polyResidue_surjective e t b
  rw [polyQuotientMap_residue]
  refine RingHom.congr_fun (sw327_38_envelope_hom_ext e t.1
    (f := ((polyAugmentation e u).comp (polyResidue e u)).comp (polySimplexMap e f.1))
    (g := (polyAugmentation e t).comp (polyResidue e t)) (fun k => ?_) ?_ ?_) x
  · obtain ⟨j, i, hk⟩ := sw327_38_point_surjective e t.1 k
    simp only [RingHom.comp_apply, hk, polySimplexMap_point, polyAugmentation_point]
  · simp only [RingHom.comp_apply, polySimplexMap_coeff, AlgHom.commutes]
    exact sw327_38_residue_parameter e u
  · exact sw327_38_residue_parameter e t

end PolynomialQuotients

section FiniteDiagonal

variable (F : Frame)

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. The ring `R ⊗_{ℤ[x]} Bᵃ/(G_r Bᵃ + hˢ Bᵃ)`. The
algebra `R` is étale over `ℤ[x]` by the chart and the second factor is an algebra through the first
position. -/
@[expose] def diagonalRing (t : Shape) : CommRingCat.{0} :=
  letI : Algebra (MvPolynomial (Fin F.dim) ℤ) F.R.obj := F.coord.toAlgebra
  letI : Algebra (MvPolynomial (Fin F.dim) ℤ) (polyQuotient F.dim t) :=
    (position F.dim t 0).toAlgebra
  CommRingCat.of (F.R.obj ⊗[MvPolynomial (Fin F.dim) ℤ] polyQuotient F.dim t)

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. The map `r ↦ r ⊗ 1`. -/
def fromChart (t : Shape) : F.R.obj →+* F.diagonalRing t :=
  letI : Algebra (MvPolynomial (Fin F.dim) ℤ) F.R.obj := F.coord.toAlgebra
  letI : Algebra (MvPolynomial (Fin F.dim) ℤ) (polyQuotient F.dim t) :=
    (position F.dim t 0).toAlgebra
  (Algebra.TensorProduct.includeLeftRingHom :
    F.R.obj →+* F.R.obj ⊗[MvPolynomial (Fin F.dim) ℤ] polyQuotient F.dim t)

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. The map `b ↦ 1 ⊗ b` from the polynomial simplex. -/
def fromPoly (t : Shape) : polyQuotient F.dim t →+* F.diagonalRing t :=
  letI : Algebra (MvPolynomial (Fin F.dim) ℤ) F.R.obj := F.coord.toAlgebra
  letI : Algebra (MvPolynomial (Fin F.dim) ℤ) (polyQuotient F.dim t) :=
    (position F.dim t 0).toAlgebra
  (Algebra.TensorProduct.includeRight :
    polyQuotient F.dim t →ₐ[MvPolynomial (Fin F.dim) ℤ]
      F.R.obj ⊗[MvPolynomial (Fin F.dim) ℤ] polyQuotient F.dim t).toRingHom

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. The diagonal ring is the extension of scalars of
the polynomial simplex along the first position. -/
theorem diagonalRing_isPushout (t : Shape) :
    IsPushout (CommRingCat.ofHom F.coord) (CommRingCat.ofHom (position F.dim t 0))
      (CommRingCat.ofHom (F.fromChart t)) (CommRingCat.ofHom (F.fromPoly t)) := by
  let _ : Algebra (MvPolynomial (Fin F.dim) ℤ) F.R.obj := F.coord.toAlgebra
  let _ : Algebra (MvPolynomial (Fin F.dim) ℤ) (polyQuotient F.dim t) :=
    (position F.dim t 0).toAlgebra
  exact CommRingCat.isPushout_tensorProduct (MvPolynomial (Fin F.dim) ℤ) F.R.obj
    (polyQuotient F.dim t)

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. The product of the images of `r` and `b` is the
pure tensor `r ⊗ b`. -/
theorem fromChart_mul_fromPoly (t : Shape) (r : F.R.obj) (b : polyQuotient F.dim t) :
    letI : Algebra (MvPolynomial (Fin F.dim) ℤ) F.R.obj := F.coord.toAlgebra
    letI : Algebra (MvPolynomial (Fin F.dim) ℤ) (polyQuotient F.dim t) :=
      (position F.dim t 0).toAlgebra
    F.fromChart t r * F.fromPoly t b =
      (r ⊗ₜ b : F.R.obj ⊗[MvPolynomial (Fin F.dim) ℤ] polyQuotient F.dim t) := by
  let _ : Algebra (MvPolynomial (Fin F.dim) ℤ) F.R.obj := F.coord.toAlgebra
  let _ : Algebra (MvPolynomial (Fin F.dim) ℤ) (polyQuotient F.dim t) :=
    (position F.dim t 0).toAlgebra
  exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one, one_mul])

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. The diagonal ring consists of sums of the products
`r ⊗ b`. -/
theorem diagonalRing_induction (t : Shape) {p : F.diagonalRing t → Prop}
    (tmul : ∀ r b, p (F.fromChart t r * F.fromPoly t b)) (add : ∀ x y, p x → p y → p (x + y))
    (z : F.diagonalRing t) : p z := by
  let _ : Algebra (MvPolynomial (Fin F.dim) ℤ) F.R.obj := F.coord.toAlgebra
  let _ : Algebra (MvPolynomial (Fin F.dim) ℤ) (polyQuotient F.dim t) :=
    (position F.dim t 0).toAlgebra
  refine TensorProduct.inductionOn (motive := p) z (fun r b => ?_) add
  · have := tmul r b
    rwa [F.fromChart_mul_fromPoly t r b] at this

private theorem sw327_38_chart_coord (t : Shape) (p : MvPolynomial (Fin F.dim) ℤ) :
    F.fromChart t (F.coord p) = F.fromPoly t (position F.dim t 0 p) :=
  CategoryTheory.congr_fun (F.diagonalRing_isPushout t).w p

private theorem sw327_38_hom_ext (t : Shape) {T : Type} [CommRing T] {f g : F.diagonalRing t →+* T}
    (h₁ : ∀ r, f (F.fromChart t r) = g (F.fromChart t r))
    (h₂ : ∀ b, f (F.fromPoly t b) = g (F.fromPoly t b)) : f = g :=
  RingHom.ext fun z => F.diagonalRing_induction t (p := fun z => f z = g z)
    (fun r b => by rw [map_mul, map_mul, h₁, h₂])
    (fun x y hx hy => by rw [map_add, map_add, hx, hy]) z

private theorem sw327_38_exists_desc (t : Shape) {T : Type} [CommRing T] (f : F.R.obj →+* T)
    (g : polyQuotient F.dim t →+* T) (h : f.comp F.coord = g.comp (position F.dim t 0)) :
    ∃ k : F.diagonalRing t →+* T, (∀ r, k (F.fromChart t r) = f r) ∧
      ∀ b, k (F.fromPoly t b) = g b := by
  have P := F.diagonalRing_isPushout t
  let k := P.desc (CommRingCat.ofHom f) (CommRingCat.ofHom g) (CommRingCat.hom_ext h)
  exact ⟨k.hom, fun r => CategoryTheory.congr_fun (P.inl_desc _ _ _) r,
    fun b => CategoryTheory.congr_fun (P.inr_desc _ _ _) b⟩

private theorem sw327_38_augmentation_position (e : ℕ) (t : Shape) (j : Fin (t.1.len + 1)) :
    (polyAugmentation e t).comp (position e t j) = RingHom.id _ :=
  sw327_38_mv_ext fun i => by
    rw [RingHom.comp_apply, position_X, polyAugmentation_point, RingHom.id_apply]

private theorem sw327_38_exists_augmentation (t : Shape) :
    ∃ k : F.diagonalRing t →+* F.R.obj, (∀ r, k (F.fromChart t r) = r) ∧
      ∀ b, k (F.fromPoly t b) = F.coord (polyAugmentation F.dim t b) :=
  F.sw327_38_exists_desc t (RingHom.id _) (F.coord.comp (polyAugmentation F.dim t)) (by
    rw [RingHom.id_comp, RingHom.comp_assoc, sw327_38_augmentation_position, RingHom.comp_id])

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Proof: The augmentation `R ⊗_{ℤ[x]} Bᵃ/(G_r Bᵃ + hˢ Bᵃ)
→ R`. -/
def diagonalAugmentation (t : Shape) : F.diagonalRing t →+* F.R.obj :=
  (F.sw327_38_exists_augmentation t).choose

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Proof: The augmentation is the identity on the first
factor. -/
theorem diagonalAugmentation_chart (t : Shape) (r : F.R.obj) :
    F.diagonalAugmentation t (F.fromChart t r) = r :=
  (F.sw327_38_exists_augmentation t).choose_spec.1 r

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Proof: On the polynomial simplex the augmentation is the
polynomial augmentation followed by the chart. -/
theorem diagonalAugmentation_poly (t : Shape) (b : polyQuotient F.dim t) :
    F.diagonalAugmentation t (F.fromPoly t b) = F.coord (polyAugmentation F.dim t b) :=
  (F.sw327_38_exists_augmentation t).choose_spec.2 b

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Proof: The kernel of the augmentation is a nil ideal. -/
theorem diagonalAugmentation_nil (t : Shape) (z : F.diagonalRing t)
    (hz : F.diagonalAugmentation t z = 0) : IsNilpotent z := by
  let q := Ideal.Quotient.mk (nilradical (F.diagonalRing t))
  have h : q = (q.comp (F.fromChart t)).comp (F.diagonalAugmentation t) := by
    refine F.sw327_38_hom_ext t (fun r => ?_) fun b => ?_
    · rw [RingHom.comp_apply, diagonalAugmentation_chart, RingHom.comp_apply]
    · rw [RingHom.comp_apply, diagonalAugmentation_poly, RingHom.comp_apply, sw327_38_chart_coord,
        Ideal.Quotient.eq, ← map_sub, mem_nilradical]
      refine (polyAugmentation_nil F.dim t _ ?_).map _
      rw [map_sub, ← RingHom.comp_apply (polyAugmentation F.dim t) (position F.dim t 0),
        sw327_38_augmentation_position, RingHom.id_apply, sub_self]
  have h0 : q z = 0 := by rw [h, RingHom.comp_apply, hz, map_zero]
  exact mem_nilradical.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)

private theorem sw327_38_endpoint_exists (t : Shape) (j : Fin (t.1.len + 1)) :
    ∃ φ : F.R.obj →+* F.diagonalRing t, φ.comp F.coord = (F.fromPoly t).comp (position F.dim t j) ∧
      ∀ r, F.diagonalAugmentation t (φ r) = r := by
  let δ : Fin F.dim → F.diagonalRing t := fun i =>
    F.fromPoly t (position F.dim t 0 (MvPolynomial.X i) - position F.dim t j (MvPolynomial.X i))
  let I : Ideal (F.diagonalRing t) := Ideal.span (Set.range δ)
  have haug (p) : polyAugmentation F.dim t (position F.dim t 0 p - position F.dim t j p) = 0 := by
    rw [map_sub, ← RingHom.comp_apply (polyAugmentation F.dim t) (position F.dim t 0),
      ← RingHom.comp_apply (polyAugmentation F.dim t) (position F.dim t j),
      sw327_38_augmentation_position, sw327_38_augmentation_position, sub_self]
  have hI : IsNilpotent I := by
    refine (Ideal.FG.isNilpotent_iff_le_nilradical
      (Submodule.fg_span (Set.finite_range δ))).mpr (Ideal.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact mem_nilradical.mpr ((polyAugmentation_nil F.dim t _ (haug _)).map _)
  have hIaug : I ≤ RingHom.ker (F.diagonalAugmentation t) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (by rw [diagonalAugmentation_poly, haug, map_zero])
  have h₀ : (Ideal.Quotient.mk I).comp ((F.fromChart t).comp F.coord) =
      (Ideal.Quotient.mk I).comp ((F.fromPoly t).comp (position F.dim t j)) :=
    sw327_38_mv_ext fun i => by
      simp only [RingHom.comp_apply]
      rw [sw327_38_chart_coord, Ideal.Quotient.eq, ← map_sub]
      exact Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨φ, h₁, h₂⟩ := sw327_38_etale_lift F.coord F.etale I hI
    ((F.fromPoly t).comp (position F.dim t j)) (F.fromChart t)
    (fun b => Ideal.Quotient.eq.mp (RingHom.congr_fun h₀ b))
  refine ⟨φ, h₁, fun r => ?_⟩
  have := RingHom.mem_ker.mp (hIaug (h₂ r))
  rwa [map_sub, diagonalAugmentation_chart, sub_eq_zero] at this

private theorem sw327_38_lift_unique (t : Shape) {φ ψ : F.R.obj →+* F.diagonalRing t}
    (h : φ.comp F.coord = ψ.comp F.coord)
    (ha : ∀ r, F.diagonalAugmentation t (φ r) = F.diagonalAugmentation t (ψ r)) : φ = ψ :=
  sw327_38_etale_unique F.coord F.etale φ ψ h fun r =>
    F.diagonalAugmentation_nil t _ (by rw [map_sub, ha, sub_self])

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Clause c1, endpoints at precision `(s, r)`: For every
position `j` there is exactly one ring map `R → R ⊗_{ℤ[x]} Bᵃ/(G_r Bᵃ + hˢ Bᵃ)` which sends the
parameters to their values at position `j` and reduces to the identity on `R`. -/
theorem existsUnique_endpointLift (t : Shape) (j : Fin (t.1.len + 1)) :
    ∃! φ : F.R.obj →+* F.diagonalRing t,
      (∀ i, φ (F.coord (MvPolynomial.X i)) =
        F.fromPoly t (polyResidue F.dim t (polyPoint F.dim t.1 j i))) ∧
      ∀ r, F.diagonalAugmentation t (φ r) = r := by
  obtain ⟨φ, h₁, h₂⟩ := F.sw327_38_endpoint_exists t j
  refine ⟨φ, ⟨fun i => ?_, h₂⟩, fun ψ hψ => F.sw327_38_lift_unique t ?_ fun r => ?_⟩
  · rw [← position_X]
    exact RingHom.congr_fun h₁ _
  · rw [h₁]
    refine sw327_38_mv_ext fun i => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, position_X, hψ.1]
  · rw [hψ.2, h₂]

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The étale lift of the endpoint at position `j`, at
precision `(s, r)`. -/
def endpointLift (t : Shape) (j : Fin (t.1.len + 1)) : F.R.obj →+* F.diagonalRing t :=
  (F.existsUnique_endpointLift t j).exists.choose

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The lift sends each parameter to its value at position
`j`. -/
theorem endpointLift_coordinate (t : Shape) (j : Fin (t.1.len + 1)) (i : Fin F.dim) :
    F.endpointLift t j (F.coord (MvPolynomial.X i)) =
      F.fromPoly t (polyResidue F.dim t (polyPoint F.dim t.1 j i)) :=
  (F.existsUnique_endpointLift t j).exists.choose_spec.1 i

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The lift reduces to the identity on `R`. -/
theorem endpointLift_augmentation (t : Shape) (j : Fin (t.1.len + 1)) (r : F.R.obj) :
    F.diagonalAugmentation t (F.endpointLift t j r) = r :=
  (F.existsUnique_endpointLift t j).exists.choose_spec.2 r

private theorem sw327_38_endpointLift_unique (t : Shape) (j : Fin (t.1.len + 1))
    {χ : F.R.obj →+* F.diagonalRing t}
    (h₁ : ∀ i, χ (F.coord (MvPolynomial.X i)) =
      F.fromPoly t (polyResidue F.dim t (polyPoint F.dim t.1 j i)))
    (h₂ : ∀ r, F.diagonalAugmentation t (χ r) = r) : χ = F.endpointLift t j :=
  (F.existsUnique_endpointLift t j).unique ⟨h₁, h₂⟩
    ⟨F.endpointLift_coordinate t j, F.endpointLift_augmentation t j⟩

private theorem sw327_38_endpointLift_coord (t : Shape) (j : Fin (t.1.len + 1)) :
    (F.endpointLift t j).comp F.coord = (F.fromPoly t).comp (position F.dim t j) :=
  sw327_38_mv_ext fun i => by
    rw [RingHom.comp_apply, RingHom.comp_apply, endpointLift_coordinate, position_X]

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. At the first position the lift is the first factor of
the tensor product. -/
theorem endpointLift_zero (t : Shape) : F.endpointLift t 0 = F.fromChart t :=
  F.sw327_38_lift_unique t ((F.sw327_38_endpointLift_coord t 0).trans
    (RingHom.ext fun p => (F.sw327_38_chart_coord t p).symm)) fun r => by
      rw [endpointLift_augmentation, diagonalAugmentation_chart]

private theorem sw327_38_exists_simplexMap {t u : Shape} (f : t ⟶ u) :
    ∃ g : F.diagonalRing t →+* F.diagonalRing u,
      (∀ r, g (F.fromChart t r) = F.endpointLift u (f.1.toOrderHom 0) r) ∧
      ∀ b, g (F.fromPoly t b) = F.fromPoly u (polyQuotientMap F.dim f b) :=
  F.sw327_38_exists_desc t (F.endpointLift u (f.1.toOrderHom 0))
    ((F.fromPoly u).comp (polyQuotientMap F.dim f)) (by
      rw [sw327_38_endpointLift_coord, RingHom.comp_assoc, sw327_38_map_position])

private theorem sw327_38_map_augmentation {t u : Shape} (f : t ⟶ u)
    {g : F.diagonalRing t →+* F.diagonalRing u}
    (h₁ : ∀ r, g (F.fromChart t r) = F.endpointLift u (f.1.toOrderHom 0) r)
    (h₂ : ∀ b, g (F.fromPoly t b) = F.fromPoly u (polyQuotientMap F.dim f b)) (z) :
    F.diagonalAugmentation u (g z) = F.diagonalAugmentation t z := by
  refine RingHom.congr_fun (F.sw327_38_hom_ext t (f := (F.diagonalAugmentation u).comp g)
    (g := F.diagonalAugmentation t) (fun r => ?_) fun b => ?_) z
  · rw [RingHom.comp_apply, h₁, endpointLift_augmentation, diagonalAugmentation_chart]
  · rw [RingHom.comp_apply, h₂, diagonalAugmentation_poly, diagonalAugmentation_poly,
      polyAugmentation_map]

/-- A map over the polynomial simplices which induces the identity on `R` carries every endpoint
lift to the endpoint lift at the image position. -/
private theorem sw327_38_map_endpoint {t u : Shape} (f : t ⟶ u)
    {g : F.diagonalRing t →+* F.diagonalRing u}
    (h₂ : ∀ b, g (F.fromPoly t b) = F.fromPoly u (polyQuotientMap F.dim f b))
    (ha : ∀ z, F.diagonalAugmentation u (g z) = F.diagonalAugmentation t z)
    (j : Fin (t.1.len + 1)) (r : F.R.obj) :
    g (F.endpointLift t j r) = F.endpointLift u (f.1.toOrderHom j) r := by
  refine RingHom.congr_fun (F.sw327_38_lift_unique u (φ := g.comp (F.endpointLift t j))
    (ψ := F.endpointLift u (f.1.toOrderHom j)) ?_ fun r => ?_) r
  · refine sw327_38_mv_ext fun i => ?_
    simp only [RingHom.comp_apply]
    rw [endpointLift_coordinate, endpointLift_coordinate, h₂, polyQuotientMap_residue,
      polySimplexMap_point]
  · rw [RingHom.comp_apply, ha, endpointLift_augmentation, endpointLift_augmentation]

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Clause c1, at precision `(s, r)`: Every map of the
polynomial simplices extends to exactly one ring map of the base changes to `R` which carries the
étale lift of the endpoint at `j` to the étale lift of the endpoint at `θ j`. This includes the
operators which move the first position, and reductions of either precision. -/
theorem existsUnique_simplexMap {t u : Shape} (f : t ⟶ u) :
    ∃! g : F.diagonalRing t →+* F.diagonalRing u,
      (∀ b, g (F.fromPoly t b) = F.fromPoly u (polyQuotientMap F.dim f b)) ∧
      ∀ j r, g (F.endpointLift t j r) = F.endpointLift u (f.1.toOrderHom j) r := by
  obtain ⟨g, h₁, h₂⟩ := F.sw327_38_exists_simplexMap f
  refine ⟨g, ⟨h₂, F.sw327_38_map_endpoint f h₂ (F.sw327_38_map_augmentation f h₁ h₂)⟩,
    fun k hk => F.sw327_38_hom_ext t (fun r => ?_) fun b => ?_⟩
  · rw [← endpointLift_zero, hk.2, endpointLift_zero, h₁]
  · rw [hk.1, h₂]

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The extension of a map of the polynomial simplices to
the étale chart. -/
def simplexMap {t u : Shape} (f : t ⟶ u) : F.diagonalRing t →+* F.diagonalRing u :=
  (F.existsUnique_simplexMap f).exists.choose

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The extension restricts to the given map of polynomial
simplices. -/
theorem simplexMap_poly {t u : Shape} (f : t ⟶ u) (b : polyQuotient F.dim t) :
    F.simplexMap f (F.fromPoly t b) = F.fromPoly u (polyQuotientMap F.dim f b) :=
  (F.existsUnique_simplexMap f).exists.choose_spec.1 b

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The extension carries endpoint lifts to endpoint
lifts. -/
theorem simplexMap_endpoint {t u : Shape} (f : t ⟶ u) (j : Fin (t.1.len + 1)) (r : F.R.obj) :
    F.simplexMap f (F.endpointLift t j r) = F.endpointLift u (f.1.toOrderHom j) r :=
  (F.existsUnique_simplexMap f).exists.choose_spec.2 j r

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The extension induces the identity on `R`. -/
theorem simplexMap_augmentation {t u : Shape} (f : t ⟶ u) (z : F.diagonalRing t) :
    F.diagonalAugmentation u (F.simplexMap f z) = F.diagonalAugmentation t z :=
  F.sw327_38_map_augmentation f (fun r => by rw [← endpointLift_zero, simplexMap_endpoint])
    (F.simplexMap_poly f) z

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Clause c1, proof: The extension is already unique among
the ring maps over the polynomial simplex map which induce the identity on `R`. -/
theorem existsUnique_simplexMap_augmentation {t u : Shape} (f : t ⟶ u) :
    ∃! g : F.diagonalRing t →+* F.diagonalRing u,
      (∀ b, g (F.fromPoly t b) = F.fromPoly u (polyQuotientMap F.dim f b)) ∧
      ∀ z, F.diagonalAugmentation u (g z) = F.diagonalAugmentation t z :=
  ⟨F.simplexMap f, ⟨F.simplexMap_poly f, F.simplexMap_augmentation f⟩, fun _ hg =>
    (F.existsUnique_simplexMap f).unique ⟨hg.1, F.sw327_38_map_endpoint f hg.1 hg.2⟩
      ⟨F.simplexMap_poly f, F.simplexMap_endpoint f⟩⟩

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Proof: The identity operator extends to the identity. -/
theorem simplexMap_id (t : Shape) : F.simplexMap (𝟙 t) = RingHom.id _ := by
  refine (F.existsUnique_simplexMap (𝟙 t)).unique
    ⟨F.simplexMap_poly _, F.simplexMap_endpoint _⟩ ⟨fun b => ?_, fun j r => rfl⟩
  obtain ⟨x, rfl⟩ := polyResidue_surjective F.dim t b
  rw [polyQuotientMap_residue, RingHom.id_apply]
  exact congrArg (fun y => F.fromPoly t (polyResidue F.dim t y))
    (polySimplexMap_id F.dim t.1 x).symm

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Proof: The simplicial identities and the compatibility
with the precisions follow from the polynomial identities and uniqueness. -/
theorem simplexMap_comp {t u w : Shape} (f : t ⟶ u) (g : u ⟶ w) :
    F.simplexMap (f ≫ g) = (F.simplexMap g).comp (F.simplexMap f) := by
  refine (F.existsUnique_simplexMap (f ≫ g)).unique
    ⟨F.simplexMap_poly _, F.simplexMap_endpoint _⟩ ⟨fun b => ?_, fun j r => ?_⟩
  · obtain ⟨x, rfl⟩ := polyResidue_surjective F.dim t b
    rw [RingHom.comp_apply, simplexMap_poly, simplexMap_poly, polyQuotientMap_residue,
      polyQuotientMap_residue, polyQuotientMap_residue]
    exact congrArg (fun y => F.fromPoly w (polyResidue F.dim w y))
      (polySimplexMap_comp F.dim f.1 g.1 x).symm
  · rw [RingHom.comp_apply, simplexMap_endpoint, simplexMap_endpoint]
    rfl

end FiniteDiagonal

section CompletedDiagonal

variable (F : Frame)

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. The rings `R ⊗_{ℤ[x]} Bᵃ/(G_r Bᵃ + hˢ Bᵃ)` as a
diagram in the simplex degree and the two precisions. -/
@[expose] def diagonalDiagram : Shape ⥤ CommRingCat.{0} where
  obj := F.diagonalRing
  map f := CommRingCat.ofHom (F.simplexMap f)
  map_id t := CommRingCat.hom_ext (F.simplexMap_id t)
  map_comp f g := CommRingCat.hom_ext (F.simplexMap_comp f g)

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. The transition maps in `s` and `r` are the identity
on the factor `R`. -/
theorem simplexMap_precision_chart (a : SimplexCategory) {p p' : (ℕ+)ᵒᵖ × (ℕ+)ᵒᵖ} (f : p ⟶ p')
    (r : F.R.obj) :
    F.simplexMap (t := (a, p)) (u := (a, p')) (𝟙 a, f) (F.fromChart (a, p) r) =
      F.fromChart (a, p') r := by
  rw [← endpointLift_zero, ← endpointLift_zero, simplexMap_endpoint]
  rfl

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. The transition maps in `s` and `r` are the quotient
maps on the factor `Bᵃ/(G_r Bᵃ + hˢ Bᵃ)`. -/
theorem simplexMap_precision_poly (a : SimplexCategory) {p p' : (ℕ+)ᵒᵖ × (ℕ+)ᵒᵖ} (f : p ⟶ p')
    (x : polyEnvelope F.dim a) :
    F.simplexMap (t := (a, p)) (u := (a, p')) (𝟙 a, f)
        (F.fromPoly (a, p) (polyResidue F.dim (a, p) x)) =
      F.fromPoly (a, p') (polyResidue F.dim (a, p') x) := by
  rw [simplexMap_poly, polyQuotientMap_residue]
  exact congrArg (fun y => F.fromPoly (a, p') (polyResidue F.dim (a, p') y))
    (polySimplexMap_id F.dim a x)

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. The cosimplicial ring `D_xᵃ = lim_s lim_r R
⊗_{ℤ[x]} Bᵃ/(G_r Bᵃ + hˢ Bᵃ)`. -/
@[expose] def completedDiagonal : SimplexCategory ⥤ CommRingCat.{0} :=
  Functor.curry.obj F.diagonalDiagram ⋙ Functor.curry ⋙
    (Functor.whiskeringRight _ _ _).obj lim ⋙ lim

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. In degree `a` the ring is the iterated limit, first
over the factorial precision and then over the precision in `h`. -/
theorem completedDiagonal_obj (a : SimplexCategory) :
    F.completedDiagonal.obj a =
      limit (Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a) ⋙ lim) := by
  rfl

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. The projection of `D_xᵃ` to precision `(s, r)`. -/
def completedProj (a : SimplexCategory) (s r : ℕ+) :
    F.completedDiagonal.obj a →+* F.diagonalRing (a, op s, op r) :=
  (limit.π (Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a) ⋙ lim) (op s) ≫
    limit.π ((Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a)).obj (op s))
      (op r)).hom

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. The projection is the composite of the projections
of the two limits. -/
theorem completedProj_def (a : SimplexCategory) (s r : ℕ+) :
    F.completedProj a s r =
      (limit.π (Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a) ⋙ lim) (op s) ≫
        limit.π ((Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a)).obj (op s))
          (op r)).hom := by
  rfl

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. An element of `D_xᵃ` is determined by its
residues. -/
theorem completed_ext {a : SimplexCategory} {x y : F.completedDiagonal.obj a}
    (h : ∀ s r, F.completedProj a s r x = F.completedProj a s r y) : x = y := by
  refine Concrete.limit_ext
    (Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a) ⋙ lim) x y ?_
  rintro ⟨s⟩
  refine Concrete.limit_ext
    ((Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a)).obj (op s)) _ _ ?_
  rintro ⟨r⟩
  exact h s r

private theorem sw327_38_map_pi {a b : SimplexCategory} (θ : a ⟶ b) (s r : (ℕ+)ᵒᵖ) :
    F.completedDiagonal.map θ ≫
      limit.π (Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj b) ⋙ lim) s ≫
        limit.π ((Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj b)).obj s) r =
    (limit.π (Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a) ⋙ lim) s ≫
        limit.π ((Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a)).obj s) r) ≫
      F.diagonalDiagram.map (X := (a, s, r)) (Y := (b, s, r)) (θ, 𝟙 (s, r)) := by
  let α := Functor.curry.map ((Functor.curry.obj F.diagonalDiagram).map θ)
  have h₁ : F.completedDiagonal.map θ ≫ limit.π
      (Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj b) ⋙ lim) s =
        limit.π (Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a) ⋙ lim) s ≫
          lim.map (α.app s) := limMap_π _ _
  have h₂ : lim.map (α.app s) ≫ limit.π
      ((Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj b)).obj s) r =
        limit.π ((Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a)).obj s) r ≫
          (α.app s).app r := limMap_π _ _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

private theorem sw327_38_transition_pi (a : SimplexCategory) {s s' r r' : (ℕ+)ᵒᵖ} (f : s ⟶ s')
    (g : r ⟶ r') :
    (limit.π (Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a) ⋙ lim) s ≫
        limit.π ((Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a)).obj s) r) ≫
      F.diagonalDiagram.map (X := (a, s, r)) (Y := (a, s', r')) (𝟙 a, f, g) =
    limit.π (Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a) ⋙ lim) s' ≫
        limit.π ((Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a)).obj s') r' := by
  let K := Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a)
  have h₁ : limit.π (K ⋙ lim) s ≫ lim.map (K.map f) = limit.π (K ⋙ lim) s' := limit.w (K ⋙ lim) f
  have h₂ : lim.map (K.map f) ≫ limit.π (K.obj s') r =
      limit.π (K.obj s) r ≫ (K.map f).app r := limMap_π _ _
  have h₃ : limit.π (K.obj s') r ≫ (K.obj s').map g = limit.π (K.obj s') r' := limit.w (K.obj s') g
  have h₄ : F.diagonalDiagram.map (X := (a, s, r)) (Y := (a, s', r')) (𝟙 a, f, g) =
      (K.map f).app r ≫ (K.obj s').map g := by
    change _ = F.diagonalDiagram.map (X := (a, s, r)) (Y := (a, s', r)) (𝟙 a, f, 𝟙 r) ≫
      F.diagonalDiagram.map (X := (a, s', r)) (Y := (a, s', r')) (𝟙 a, 𝟙 s', g)
    rw [← Functor.map_comp]
    rfl
  rw [h₄]
  change (limit.π (K ⋙ lim) s ≫ limit.π (K.obj s) r) ≫ (K.map f).app r ≫ (K.obj s').map g =
    limit.π (K ⋙ lim) s' ≫ limit.π (K.obj s') r'
  rw [← h₁, ← h₃, Category.assoc, Category.assoc, ← Category.assoc (limit.π (K.obj s) r), ← h₂,
    Category.assoc]

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. The residues of an element of `D_xᵃ` are
compatible. -/
theorem completedProj_transition (a : SimplexCategory) {s s' r r' : ℕ+} (hs : s' ≤ s) (hr : r' ≤ r)
    (z : F.completedDiagonal.obj a) :
    F.simplexMap (t := (a, op s, op r)) (u := (a, op s', op r'))
      (𝟙 a, (homOfLE hs).op, (homOfLE hr).op) (F.completedProj a s r z) =
        F.completedProj a s' r' z :=
  CategoryTheory.congr_fun (F.sw327_38_transition_pi a (homOfLE hs).op (homOfLE hr).op) z

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. A simplex map of `D_x^•` acts on the residues at `(s,
r)` by the finite extension. -/
theorem completedDiagonal_map_proj {a b : SimplexCategory} (θ : a ⟶ b) (s r : ℕ+)
    (z : F.completedDiagonal.obj a) :
    F.completedProj b s r (F.completedDiagonal.map θ z) =
      F.simplexMap (t := (a, op s, op r)) (u := (b, op s, op r)) (θ, 𝟙 _)
        (F.completedProj a s r z) :=
  CategoryTheory.congr_fun (F.sw327_38_map_pi θ (op s) (op r)) z

private theorem sw327_38_exists_lift (a : SimplexCategory) {T : Type} [CommRing T]
    (ψ : ∀ p : (ℕ+)ᵒᵖ × (ℕ+)ᵒᵖ, T →+* F.diagonalRing (a, p))
    (hψ : ∀ {p p'} (f : p ⟶ p') x,
      F.simplexMap (t := (a, p)) (u := (a, p')) (𝟙 a, f) (ψ p x) = ψ p' x) :
    ∃ Ψ : T →+* F.completedDiagonal.obj a, ∀ s r x,
      F.completedProj a s r (Ψ x) = ψ (op s, op r) x := by
  let K := Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a)
  let c (s : (ℕ+)ᵒᵖ) : Cone (K.obj s) :=
    { pt := CommRingCat.of T
      π := { app := fun r => CommRingCat.ofHom (ψ (s, r))
             naturality := fun r r' g => CommRingCat.hom_ext (RingHom.ext fun x =>
               (hψ (p := (s, r)) (p' := (s, r')) (𝟙 s, g) x).symm) } }
  let C : Cone (K ⋙ lim) :=
    { pt := CommRingCat.of T
      π := { app := fun s => limit.lift (K.obj s) (c s)
             naturality := fun s s' f => by
               refine limit.hom_ext fun r => ?_
               have h₂ : lim.map (K.map f) ≫ limit.π (K.obj s') r =
                 limit.π (K.obj s) r ≫ (K.map f).app r := limMap_π _ _
               change (𝟙 _ ≫ limit.lift (K.obj s') (c s')) ≫ _ =
                 (limit.lift (K.obj s) (c s) ≫ lim.map (K.map f)) ≫ _
               rw [Category.id_comp, Category.assoc, h₂, limit.lift_π, ← Category.assoc,
                 limit.lift_π]
               exact CommRingCat.hom_ext (RingHom.ext fun x =>
                 (hψ (p := (s, r)) (p' := (s', r)) (f, 𝟙 r) x).symm) } }
  refine ⟨(limit.lift (K ⋙ lim) C).hom, fun s r x => ?_⟩
  have h : limit.lift (K ⋙ lim) C ≫ limit.π (K ⋙ lim) (op s) ≫ limit.π (K.obj (op s)) (op r) =
      CommRingCat.ofHom (ψ (op s, op r)) := by
    rw [← Category.assoc, limit.lift_π]
    exact limit.lift_π _ _
  exact CategoryTheory.congr_fun h x

private theorem sw327_38_exists_polynomial (a : SimplexCategory) :
    ∃ Ψ : polyEnvelope F.dim a →+* F.completedDiagonal.obj a, ∀ s r x,
      F.completedProj a s r (Ψ x) =
        F.fromPoly (a, op s, op r) (polyResidue F.dim (a, op s, op r) x) :=
  F.sw327_38_exists_lift a (fun p => (F.fromPoly (a, p)).comp (polyResidue F.dim (a, p)))
    fun f x => F.simplexMap_precision_poly a f x

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The map from the polynomial simplex `Bᵃ` to `D_xᵃ`. -/
def completedPolynomial (a : SimplexCategory) :
    polyEnvelope F.dim a →+* F.completedDiagonal.obj a :=
  (F.sw327_38_exists_polynomial a).choose

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The residue of the image of `b` is `1 ⊗ b`. -/
theorem completedPolynomial_proj (a : SimplexCategory) (s r : ℕ+) (x : polyEnvelope F.dim a) :
    F.completedProj a s r (F.completedPolynomial a x) =
      F.fromPoly (a, op s, op r) (polyResidue F.dim (a, op s, op r) x) :=
  (F.sw327_38_exists_polynomial a).choose_spec s r x

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Proof: The augmentation `D_xᵃ → R`. -/
def completedAugmentation (a : SimplexCategory) : F.completedDiagonal.obj a →+* F.R.obj :=
  (F.diagonalAugmentation (a, op 1, op 1)).comp (F.completedProj a 1 1)

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Proof: The augmentation of `D_xᵃ` can be computed at
every precision. -/
theorem completedAugmentation_proj (a : SimplexCategory) (s r : ℕ+)
    (z : F.completedDiagonal.obj a) :
    F.diagonalAugmentation (a, op s, op r) (F.completedProj a s r z) =
      F.completedAugmentation a z := by
  rw [completedAugmentation, RingHom.comp_apply,
    ← F.completedProj_transition a one_le one_le, simplexMap_augmentation]

/-- A lift to the completed diagonal has the finite endpoint lift as its residue. -/
private theorem sw327_38_endpoint_proj (a : SimplexCategory) (j : Fin (a.len + 1))
    (ψ : F.R.obj →+* F.completedDiagonal.obj a)
    (h₁ : ∀ i, ψ (F.coord (MvPolynomial.X i)) = F.completedPolynomial a (polyPoint F.dim a j i))
    (h₂ : ∀ r, F.completedAugmentation a (ψ r) = r) (s r : ℕ+) (x : F.R.obj) :
    F.completedProj a s r (ψ x) = F.endpointLift (a, op s, op r) j x := by
  have hχ : (F.completedProj a s r).comp ψ = F.endpointLift (a, op s, op r) j :=
    F.sw327_38_endpointLift_unique (a, op s, op r) j
      (fun i => (congrArg (F.completedProj a s r) (h₁ i)).trans
        (F.completedPolynomial_proj a s r _))
      fun y => (F.completedAugmentation_proj a s r (ψ y)).trans (h₂ y)
  exact RingHom.congr_fun hχ x

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Clause c1, endpoints: For every position `j` there is
exactly one ring map `R → D_xᵃ` which sends the parameters to their values at position `j` and
reduces to the identity on `R`. This is the étale lift of the endpoint. -/
theorem existsUnique_completedEndpoint (a : SimplexCategory) (j : Fin (a.len + 1)) :
    ∃! φ : F.R.obj →+* F.completedDiagonal.obj a,
      (∀ i, φ (F.coord (MvPolynomial.X i)) = F.completedPolynomial a (polyPoint F.dim a j i)) ∧
      ∀ r, F.completedAugmentation a (φ r) = r := by
  obtain ⟨φ, hφ⟩ := F.sw327_38_exists_lift a (fun p => F.endpointLift (a, p) j)
    fun f x => F.simplexMap_endpoint (t := (a, _)) (u := (a, _)) (𝟙 a, f) j x
  refine ⟨φ, ⟨fun i => F.completed_ext fun s r => ?_, fun x => ?_⟩, fun ψ hψ =>
    RingHom.ext fun x => F.completed_ext fun s r => ?_⟩
  · rw [hφ, endpointLift_coordinate, completedPolynomial_proj]
  · rw [← F.completedAugmentation_proj a 1 1, hφ, endpointLift_augmentation]
  · rw [hφ, F.sw327_38_endpoint_proj a j ψ hψ.1 hψ.2]

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The étale lift `R → D_xᵃ` of the endpoint at position
`j`. -/
def completedEndpoint (a : SimplexCategory) (j : Fin (a.len + 1)) :
    F.R.obj →+* F.completedDiagonal.obj a :=
  (F.existsUnique_completedEndpoint a j).exists.choose

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The lift sends each parameter to its value at position
`j`. -/
theorem completedEndpoint_coordinate (a : SimplexCategory) (j : Fin (a.len + 1)) (i : Fin F.dim) :
    F.completedEndpoint a j (F.coord (MvPolynomial.X i)) =
      F.completedPolynomial a (polyPoint F.dim a j i) :=
  (F.existsUnique_completedEndpoint a j).exists.choose_spec.1 i

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The lift reduces to the identity on `R`. -/
theorem completedEndpoint_augmentation (a : SimplexCategory) (j : Fin (a.len + 1)) (r : F.R.obj) :
    F.completedAugmentation a (F.completedEndpoint a j r) = r :=
  (F.existsUnique_completedEndpoint a j).exists.choose_spec.2 r

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. At each precision the lift is the finite endpoint
lift. -/
theorem completedEndpoint_proj (a : SimplexCategory) (j : Fin (a.len + 1)) (s r : ℕ+)
    (x : F.R.obj) :
    F.completedProj a s r (F.completedEndpoint a j x) = F.endpointLift (a, op s, op r) j x :=
  F.sw327_38_endpoint_proj a j _ (F.completedEndpoint_coordinate a j)
    (F.completedEndpoint_augmentation a j) s r x

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The simplex maps of `D_x^•` extend those of `B^•`. -/
theorem completedDiagonal_map_polynomial {a b : SimplexCategory} (θ : a ⟶ b)
    (x : polyEnvelope F.dim a) :
    F.completedDiagonal.map θ (F.completedPolynomial a x) =
      F.completedPolynomial b (polySimplexMap F.dim θ x) :=
  F.completed_ext fun s r => by
    rw [completedDiagonal_map_proj, completedPolynomial_proj, completedPolynomial_proj,
      simplexMap_poly, polyQuotientMap_residue]

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The simplex maps of `D_x^•` carry endpoint lifts to
endpoint lifts. -/
theorem completedDiagonal_map_endpoint {a b : SimplexCategory} (θ : a ⟶ b) (j : Fin (a.len + 1))
    (x : F.R.obj) :
    F.completedDiagonal.map θ (F.completedEndpoint a j x) =
      F.completedEndpoint b (θ.toOrderHom j) x :=
  F.completed_ext fun s r => by
    rw [completedDiagonal_map_proj, completedEndpoint_proj, completedEndpoint_proj,
      simplexMap_endpoint]

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The simplex maps of `D_x^•` induce the identity on
`R`. -/
theorem completedDiagonal_map_augmentation {a b : SimplexCategory} (θ : a ⟶ b)
    (z : F.completedDiagonal.obj a) :
    F.completedAugmentation b (F.completedDiagonal.map θ z) = F.completedAugmentation a z := by
  rw [← F.completedAugmentation_proj b 1 1, completedDiagonal_map_proj, simplexMap_augmentation,
    completedAugmentation_proj]

private theorem sw327_38_proj_mono (a : SimplexCategory) {s s' r r' : ℕ+} (hs : s' ≤ s)
    (hr : r' ≤ r) {z : F.completedDiagonal.obj a} (hz : F.completedProj a s r z = 0) :
    F.completedProj a s' r' z = 0 := by
  rw [← F.completedProj_transition a hs hr, hz, map_zero]

/-- Continuous maps agree if they agree on `R` and `Bᵃ`. -/
private theorem sw327_38_completed_unique {a b : SimplexCategory}
    {g k : F.completedDiagonal.obj a →+* F.completedDiagonal.obj b}
    (hp : ∀ x, g (F.completedPolynomial a x) = k (F.completedPolynomial a x))
    (he : ∀ x, g (F.completedEndpoint a 0 x) = k (F.completedEndpoint a 0 x))
    (hg : ∀ s r, ∃ s' r', ∀ z, F.completedProj a s' r' z = 0 → F.completedProj b s r (g z) = 0)
    (hk : ∀ s r, ∃ s' r', ∀ z, F.completedProj a s' r' z = 0 → F.completedProj b s r (k z) = 0) :
    g = k := by
  refine RingHom.ext fun z => F.completed_ext fun s r => ?_
  obtain ⟨s₁, r₁, h₁⟩ := hg s r
  obtain ⟨s₂, r₂, h₂⟩ := hk s r
  let t : Shape := (a, op (max s₁ s₂), op (max r₁ r₂))
  obtain ⟨w, hw, hgk⟩ : ∃ w, F.completedProj a (max s₁ s₂) (max r₁ r₂) w =
      F.completedProj a (max s₁ s₂) (max r₁ r₂) z ∧ g w = k w := by
    refine F.diagonalRing_induction t
      (p := fun y => ∃ w, F.completedProj a (max s₁ s₂) (max r₁ r₂) w = y ∧ g w = k w)
      (fun x b => ?_) ?_ (F.completedProj a (max s₁ s₂) (max r₁ r₂) z)
    · obtain ⟨c, rfl⟩ := polyResidue_surjective F.dim t b
      refine ⟨F.completedEndpoint a 0 x * F.completedPolynomial a c, ?_, ?_⟩
      · rw [map_mul, completedEndpoint_proj, completedPolynomial_proj, endpointLift_zero]
      · rw [map_mul, map_mul, hp, he]
    · rintro _ _ ⟨w, rfl, hw⟩ ⟨w', rfl, hw'⟩
      exact ⟨w + w', map_add _ _ _, by rw [map_add, map_add, hw, hw']⟩
  have h0 : F.completedProj a (max s₁ s₂) (max r₁ r₂) (z - w) = 0 := by
    rw [map_sub, hw, sub_self]
  have e₁ := h₁ _ (F.sw327_38_proj_mono a (le_max_left _ _) (le_max_left _ _) h0)
  have e₂ := h₂ _ (F.sw327_38_proj_mono a (le_max_right _ _) (le_max_right _ _) h0)
  rw [map_sub, map_sub, sub_eq_zero] at e₁ e₂
  rw [e₁, e₂, hgk]

private theorem sw327_38_map_continuous {a b : SimplexCategory} (θ : a ⟶ b) (s r : ℕ+) :
    ∃ s' r', ∀ z, F.completedProj a s' r' z = 0 →
      F.completedProj b s r (F.completedDiagonal.map θ z) = 0 :=
  ⟨s, r, fun z hz => by rw [completedDiagonal_map_proj, hz, map_zero]⟩

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Clause c1: "The maps on the polynomial simplices extend
uniquely to the indicated étale lifts of the endpoints." For every simplex operator `θ : [a] → [b]`
there is exactly one continuous ring map `D_xᵃ → D_xᵇ` which restricts to the simplex map `Bᵃ → Bᵇ`
and carries the étale lift of the endpoint at `j` to the étale lift at `θ j`. The last condition is
continuity for the two inverse limit topologies. By `completedDiagonal_map_spec` the map is the one
of the cosimplicial ring `D_x^•`, so that the maps satisfy the simplicial identities. -/
theorem existsUnique_completedSimplexMap {a b : SimplexCategory} (θ : a ⟶ b) :
    ∃! g : F.completedDiagonal.obj a →+* F.completedDiagonal.obj b,
      (∀ x, g (F.completedPolynomial a x) = F.completedPolynomial b (polySimplexMap F.dim θ x)) ∧
      (∀ j x, g (F.completedEndpoint a j x) = F.completedEndpoint b (θ.toOrderHom j) x) ∧
      ∀ s r, ∃ s' r', ∀ z, F.completedProj a s' r' z = 0 → F.completedProj b s r (g z) = 0 :=
  ⟨(F.completedDiagonal.map θ).hom, ⟨F.completedDiagonal_map_polynomial θ,
    F.completedDiagonal_map_endpoint θ, F.sw327_38_map_continuous θ⟩, fun _ hg =>
      F.sw327_38_completed_unique
        (fun x => (hg.1 x).trans (F.completedDiagonal_map_polynomial θ x).symm)
        (fun x => (hg.2.1 0 x).trans (F.completedDiagonal_map_endpoint θ 0 x).symm)
        hg.2.2 (F.sw327_38_map_continuous θ)⟩

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Clause c1: The map of the cosimplicial ring `D_x^•` is
the extension of `existsUnique_completedSimplexMap`. -/
theorem completedDiagonal_map_spec {a b : SimplexCategory} (θ : a ⟶ b) :
    (∀ x, F.completedDiagonal.map θ (F.completedPolynomial a x) =
      F.completedPolynomial b (polySimplexMap F.dim θ x)) ∧
    (∀ j x, F.completedDiagonal.map θ (F.completedEndpoint a j x) =
      F.completedEndpoint b (θ.toOrderHom j) x) ∧
    ∀ s r, ∃ s' r', ∀ z, F.completedProj a s' r' z = 0 →
      F.completedProj b s r (F.completedDiagonal.map θ z) = 0 :=
  ⟨F.completedDiagonal_map_polynomial θ, F.completedDiagonal_map_endpoint θ,
    F.sw327_38_map_continuous θ⟩

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Clause c1, proof: The extension is already unique among
the continuous ring maps over the polynomial simplex map which induce the identity on `R`. -/
theorem existsUnique_completedSimplexMap_augmentation {a b : SimplexCategory} (θ : a ⟶ b) :
    ∃! g : F.completedDiagonal.obj a →+* F.completedDiagonal.obj b,
      (∀ x, g (F.completedPolynomial a x) = F.completedPolynomial b (polySimplexMap F.dim θ x)) ∧
      (∀ z, F.completedAugmentation b (g z) = F.completedAugmentation a z) ∧
      ∀ s r, ∃ s' r', ∀ z, F.completedProj a s' r' z = 0 → F.completedProj b s r (g z) = 0 := by
  refine ⟨(F.completedDiagonal.map θ).hom, ⟨F.completedDiagonal_map_polynomial θ,
    F.completedDiagonal_map_augmentation θ, F.sw327_38_map_continuous θ⟩, fun g hg =>
      F.sw327_38_completed_unique
        (fun x => (hg.1 x).trans (F.completedDiagonal_map_polynomial θ x).symm) (fun x => ?_)
        hg.2.2 (F.sw327_38_map_continuous θ)⟩
  have h : g.comp (F.completedEndpoint a 0) = F.completedEndpoint b (θ.toOrderHom 0) := by
    refine (F.existsUnique_completedEndpoint b (θ.toOrderHom 0)).unique ⟨fun i => ?_, fun y => ?_⟩
      ⟨F.completedEndpoint_coordinate b _, F.completedEndpoint_augmentation b _⟩
    · rw [RingHom.comp_apply, completedEndpoint_coordinate, hg.1, polySimplexMap_point]
    · rw [RingHom.comp_apply, hg.2.1, completedEndpoint_augmentation]
  exact (RingHom.congr_fun h x).trans (F.completedDiagonal_map_endpoint θ 0 x).symm

end CompletedDiagonal

section PuncturedLine

/-- A principal localization of the affine line is smooth. -/
private theorem sw327_38_smooth_away {L : Type} [CommRing L] [Algebra (MvPolynomial (Fin 1) ℤ) L]
    (x : MvPolynomial (Fin 1) ℤ) [IsLocalization.Away x L] : smoothRings (CommRingCat.of L) := by
  have h₁ : Algebra.Smooth (MvPolynomial (Fin 1) ℤ) L := Algebra.Smooth.of_isLocalization_Away x
  have h₂ : Algebra.Smooth ℤ (MvPolynomial (Fin 1) ℤ) := inferInstance
  exact Algebra.Smooth.comp ℤ (MvPolynomial (Fin 1) ℤ) L

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Witness: The ring `ℤ[x, x⁻¹]` is smooth over `ℤ`. -/
theorem puncturedLine_smooth : smoothRings
    (CommRingCat.of (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ))) :=
  sw327_38_smooth_away (MvPolynomial.X 0)

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Witness: The punctured line `ℤ[x, x⁻¹]` with its étale
chart `x`. -/
@[expose] def puncturedLine : Frame where
  R := ⟨_, puncturedLine_smooth⟩
  dim := 1
  coord := algebraMap (MvPolynomial (Fin 1) ℤ)
    (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℤ))
  etale := RingHom.etale_algebraMap.mpr
    (Algebra.Etale.of_isLocalizationAway (MvPolynomial.X 0))

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Witness: The étale chart of the punctured line is not
surjective. The lifts of its endpoints are therefore not polynomial substitutions. -/
theorem puncturedLine_not_surjective : ¬ Function.Surjective puncturedLine.coord := by
  intro hs
  let x : MvPolynomial (Fin 1) ℤ := MvPolynomial.X 0
  let c := algebraMap (MvPolynomial (Fin 1) ℤ) (Localization.Away x)
  have hu : IsUnit (c x) := IsLocalization.Away.algebraMap_isUnit x
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  obtain ⟨p, hp⟩ : ∃ p : MvPolynomial (Fin 1) ℤ, c p = y := hs y
  have hinj : Function.Injective c :=
    IsLocalization.injective _
      (powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero 0))
  have h1 : x * p = 1 := hinj (by rw [map_mul, hp, map_one]; exact hy)
  have h2 := congrArg (MvPolynomial.eval (0 : Fin 1 → ℤ)) h1
  rw [map_mul, MvPolynomial.eval_X, map_one, Pi.zero_apply, zero_mul] at h2
  exact zero_ne_one h2

/-- A map of the coefficients to a rational algebra which kills the second power of `(h, J)` extends
over the fractions, through the Taylor map of order two. The extension kills `G₂`. -/
private theorem sw327_38_taylor_extend {Q A₀ D : Type} [CommRing Q] [Algebra S Q] [CommRing A₀]
    [Algebra S A₀] [CommRing D] [Algebra ℚ D] {U : Presentation Q A₀} {A : CommAlgCat.{0} Q}
    (X : OrderRing U A) (g₀ : Q →+* D) (hsq : U.a ^ 2 ≤ RingHom.ker g₀) :
    ∃ g : A →+* D, (∀ x, g (algebraMap Q A x) = g₀ x) ∧ ∀ x ∈ X.G 2, g x = 0 := by
  let g₁ : (Q ⧸ U.a ^ 2) →+* D := Ideal.Quotient.lift _ g₀ hsq
  let g₂ : U.T 2 →+* D := (Algebra.TensorProduct.lift (Algebra.ofId ℚ D) g₁.toIntAlgHom
    fun _ _ => Commute.all _ _ : ℚ ⊗[ℤ] (Q ⧸ U.a ^ 2) →ₐ[ℚ] D).toRingHom
  refine ⟨g₂.comp (X.tau 2), fun x => ?_, fun x hx => ?_⟩
  · refine (congrArg g₂ (X.tau_coeff 2 x)).trans ?_
    refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
    rw [map_one, one_mul]
    exact Ideal.Quotient.lift_mk _ _ _
  · obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    have h0 : X.tau 2 y = 0 := RingHom.mem_ker.mp hy
    have h1 : X.tau 2 (algebraMap Q A (algebraMap S Q (d (1 + 1))) • y) = 0 := by
      rw [smul_eq_mul, map_mul, h0, mul_zero]
    exact (congrArg g₂ h1).trans (map_zero g₂)

/-- The values `1` and `1 + ε` of the two positions of the coordinate. -/
private def sw327_38_value (j : Fin 2) : DualNumber ℚ := if j = 0 then 1 else 1 + DualNumber.eps

private theorem sw327_38_fst_value (j : Fin 2) : TrivSqZeroExt.fst (sw327_38_value j) = 1 := by
  rw [sw327_38_value]
  split
  · exact TrivSqZeroExt.fst_one
  · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, DualNumber.fst_eps, add_zero]

/-- The polynomial map with `q = 1` and the two values of the coordinate. -/
private def sw327_38_g : P(1, ⦋1⦌) →+* DualNumber ℚ :=
  MvPolynomial.eval₂Hom ((algebraMap ℤ (DualNumber ℚ)).comp (Polynomial.evalRingHom 1))
    fun k => sw327_38_value (finProdFinEquiv.symm k).1

private theorem sw327_38_g_scalar (p : S) :
    sw327_38_g (algebraMap S P(1, ⦋1⦌) p) = algebraMap ℤ (DualNumber ℚ) (p.eval 1) :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem sw327_38_g_X (k) :
    sw327_38_g (MvPolynomial.X k) = sw327_38_value (finProdFinEquiv.symm k).1 :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem sw327_38_g_h : sw327_38_g (algebraMap S P(1, ⦋1⦌) h) = 0 := by
  rw [sw327_38_g_scalar, h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self,
    map_zero]

/-- Evaluation of the constant lift at `q = 1` and `x = 1`. -/
private def sw327_38_k : S ⊗[ℤ] MvPolynomial (Fin 1) ℤ →+* ℚ :=
  (Algebra.TensorProduct.lift (((Int.castRingHom ℚ).comp (Polynomial.evalRingHom 1)).toIntAlgHom)
    ((MvPolynomial.eval₂Hom (Int.castRingHom ℚ) fun _ => 1).toIntAlgHom)
      fun _ _ => Commute.all _ _).toRingHom

private theorem sw327_38_k_tmul (p : S) (f : MvPolynomial (Fin 1) ℤ) :
    sw327_38_k (p ⊗ₜ f) =
      ((p.eval 1 : ℤ) : ℚ) * MvPolynomial.eval₂Hom (Int.castRingHom ℚ) (fun _ => 1) f :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

private theorem sw327_38_presentation_X (e : ℕ) (a : SimplexCategory) (k) :
    ∃ i : Fin e, (diagonalPresentation e a).ε (MvPolynomial.X k) =
      (1 : S) ⊗ₜ[ℤ] (MvPolynomial.X i : MvPolynomial (Fin e) ℤ) := by
  let l := (Finset.univ.image (MvPolynomial.X (R := ℤ) (σ := Fin e))).equivFin.symm
    (finProdFinEquiv.symm k).2
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp l.property
  refine ⟨i, (DFunLike.congr_fun (blocks_eval _ _) _).trans ((MvPolynomial.aeval_X _ _).trans ?_)⟩
  rw [hi]
  exact stage_eval _ _ _

private theorem sw327_38_g_fst (x) :
    TrivSqZeroExt.fst (sw327_38_g x) = sw327_38_k ((diagonalPresentation 1 ⦋1⦌).ε x) := by
  refine RingHom.congr_fun (f := (TrivSqZeroExt.fstHom ℤ ℚ ℚ).toRingHom.comp sw327_38_g)
    (g := sw327_38_k.comp (diagonalPresentation 1 ⦋1⦌).ε.toRingHom)
    (MvPolynomial.ringHom_ext (fun p => ?_) fun k => ?_) x
  · refine (congrArg TrivSqZeroExt.fst (sw327_38_g_scalar p)).trans (Eq.trans ?_
      (congrArg sw327_38_k ((diagonalPresentation 1 ⦋1⦌).ε.commutes p)).symm)
    refine Eq.trans ?_ (sw327_38_k_tmul p 1).symm
    rw [map_one, mul_one]
    exact TrivSqZeroExt.fst_intCast _
  · obtain ⟨i, hi⟩ := sw327_38_presentation_X 1 ⦋1⦌ k
    refine (congrArg TrivSqZeroExt.fst (sw327_38_g_X k)).trans ((sw327_38_fst_value _).trans ?_)
    refine Eq.trans ?_ (congrArg sw327_38_k hi).symm
    rw [sw327_38_k_tmul, MvPolynomial.eval₂Hom_X', Polynomial.eval_one, Int.cast_one, mul_one]

private theorem sw327_38_mem_eps (z : DualNumber ℚ) (hz : TrivSqZeroExt.fst z = 0) :
    z ∈ Ideal.span {(DualNumber.eps : DualNumber ℚ)} := by
  refine Ideal.mem_span_singleton.mpr ⟨TrivSqZeroExt.inl z.snd, TrivSqZeroExt.ext ?_ ?_⟩
  · rw [hz, TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul]
  · rw [TrivSqZeroExt.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps, zero_smul, zero_add,
      TrivSqZeroExt.fst_inl, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul]

private theorem sw327_38_g_square :
    (diagonalPresentation 1 ⦋1⦌).toPresentation.a ^ 2 ≤ RingHom.ker sw327_38_g := by
  have hJ : (diagonalPresentation 1 ⦋1⦌).toPresentation.a ≤
      (Ideal.span {(DualNumber.eps : DualNumber ℚ)}).comap sw327_38_g := by
    refine sup_le (fun x hx => sw327_38_mem_eps _ ?_) (Ideal.span_le.mpr ?_)
    · exact (sw327_38_g_fst x).trans
        ((congrArg sw327_38_k (RingHom.mem_ker.mp hx)).trans (map_zero sw327_38_k))
    · rintro _ rfl
      exact Ideal.mem_comap.mpr (sw327_38_g_h.symm ▸ zero_mem _)
  intro x hx
  have h1 := Ideal.le_comap_pow sw327_38_g 2 (Ideal.pow_right_mono hJ 2 hx)
  rw [Ideal.mem_comap, Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps,
    Ideal.span_singleton_zero, Ideal.mem_bot] at h1
  exact RingHom.mem_ker.mpr h1

private theorem sw327_38_separate : ∃ l : polyQuotient 1 (⦋1⦌, op 2, op 2) →+* DualNumber ℚ,
    ∀ j : Fin 2, l (polyResidue 1 (⦋1⦌, op 2, op 2) (polyPoint 1 ⦋1⦌ j 0)) = sw327_38_value j := by
  obtain ⟨g, hg, hG⟩ := sw327_38_taylor_extend (diagonalPresentation 1 ⦋1⦌).fractional sw327_38_g
    sw327_38_g_square
  let g' : polyEnvelope 1 ⦋1⦌ →+* DualNumber ℚ := g
  have hg' (x) : g' (polyCoeff 1 ⦋1⦌ x) = sw327_38_g x := hg x
  have hker : diagonalIdeal 1 ⦋1⦌ 2 2 ≤ RingHom.ker g' := by
    refine sup_le (fun x hx => RingHom.mem_ker.mpr (hG x hx)) ?_
    rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff]
    refine RingHom.mem_ker.mpr ((map_pow g' _ _).trans ?_)
    rw [hg', sw327_38_g_h]
    exact zero_pow two_ne_zero
  refine ⟨Ideal.Quotient.lift _ g' hker, fun j => ?_⟩
  refine (Ideal.Quotient.lift_mk _ _ _).trans ((hg' _).trans ((sw327_38_g_X _).trans ?_))
  rw [coordinateIndex, Equiv.symm_apply_apply]

private theorem sw327_38_separate_chart :
    ∃ k : puncturedLine.diagonalRing (⦋1⦌, op 2, op 2) →+* DualNumber ℚ, ∀ j : Fin 2,
      k (puncturedLine.endpointLift (⦋1⦌, op 2, op 2) j
        (puncturedLine.coord (MvPolynomial.X (0 : Fin 1)))) = sw327_38_value j := by
  obtain ⟨l, hl⟩ := sw327_38_separate
  let x : MvPolynomial (Fin 1) ℤ := MvPolynomial.X 0
  let e : MvPolynomial (Fin 1) ℤ →+* DualNumber ℚ :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) fun _ => 1
  have he : IsUnit (e x) := by
    rw [show e x = 1 from MvPolynomial.eval₂Hom_X' _ _ _]
    exact isUnit_one
  let f : Localization.Away x →+* DualNumber ℚ := IsLocalization.Away.lift x he
  have hf : f.comp (algebraMap (MvPolynomial (Fin 1) ℤ) (Localization.Away x)) =
      l.comp (position 1 (⦋1⦌, op 2, op 2) 0) := by
    refine (IsLocalization.Away.lift_comp x he).trans (sw327_38_mv_ext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [RingHom.comp_apply, position_X]
    exact (MvPolynomial.eval₂Hom_X' _ _ _).trans (hl 0).symm
  obtain ⟨k, -, hk⟩ := puncturedLine.sw327_38_exists_desc (⦋1⦌, op 2, op 2) f l hf
  refine ⟨k, fun j => ?_⟩
  exact (congrArg k (puncturedLine.endpointLift_coordinate (⦋1⦌, op 2, op 2) j (0 : Fin 1))).trans
    ((hk _).trans (hl j))

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Witness: On the double diagonal of the punctured line
the two endpoint lifts of the coordinate differ. -/
theorem puncturedLine_endpoint_ne :
    puncturedLine.completedEndpoint ⦋1⦌ 0 (puncturedLine.coord (MvPolynomial.X (0 : Fin 1))) ≠
      puncturedLine.completedEndpoint ⦋1⦌ 1
        (puncturedLine.coord (MvPolynomial.X (0 : Fin 1))) := by
  intro h
  obtain ⟨k, hk⟩ := sw327_38_separate_chart
  have h1 := congrArg (fun z => k (puncturedLine.completedProj ⦋1⦌ 2 2 z)) h
  simp only [completedEndpoint_proj] at h1
  have h2 : sw327_38_value 0 = sw327_38_value 1 := (hk 0).symm.trans (h1.trans (hk 1))
  have h3 := congrArg TrivSqZeroExt.snd h2
  rw [sw327_38_value, sw327_38_value, ite_eq_left rfl, ite_eq_right (by decide),
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, DualNumber.snd_eps, zero_add] at h3
  exact zero_ne_one h3

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Witness: The two coface maps `D_x⁰ → D_x¹` of the
punctured line are different extensions. -/
theorem puncturedLine_coface_ne :
    puncturedLine.completedDiagonal.map (SimplexCategory.δ (n := 0) 0) ≠
      puncturedLine.completedDiagonal.map (SimplexCategory.δ (n := 0) 1) := by
  intro h
  have h1 := CategoryTheory.congr_fun h (puncturedLine.completedEndpoint ⦋0⦌ 0
    (puncturedLine.coord (MvPolynomial.X (0 : Fin 1))))
  rw [completedDiagonal_map_endpoint, completedDiagonal_map_endpoint] at h1
  exact puncturedLine_endpoint_ne h1.symm

end PuncturedLine

end Masullo.ADII.Site.Frame
