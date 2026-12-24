module

public import Masullo.PartI.Chapter3.CompletedCrystals.NewtonDiagonalExact
public import Masullo.PartI.Chapter2.Crystals.Newton
import Masullo.PartI.Chapter3.CompletedCrystals.FramedNewtonPolynomial_Imports

/-! Integral Newton coordinates before either precision is imposed.
We write the polynomial at the first position in the variable h = q - 1. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Frame

open Masullo.ADII.Affine Masullo.Complete.Crystals
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ
local notation "Z(" e ")" => MvPolynomial (Fin e) ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "labels(" e ")" => Finset.univ.image (MvPolynomial.X (R := ℤ) (σ := Fin e))
local notation "N(" e ")" => Finset.card (labels(e))

/-- The enumeration of the chart variables used by the polynomial simplices. -/
@[expose] def variableIndex (e : ℕ) : Fin e ≃ Fin N(e) :=
  (Equiv.ofBijective (fun i : Fin e => (⟨MvPolynomial.X i,
    Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : labels(e)))
    ⟨fun _ _ he => MvPolynomial.X_injective (congrArg Subtype.val he), fun v => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp v.property
      exact ⟨i, Subtype.ext hi⟩⟩).trans (labels(e)).equivFin

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. A row of exponents in the order of the labels. -/
def row (e : ℕ) : (Fin e → ℕ) ≃ Exps N(e) :=
  ((variableIndex e).arrowCongr (Equiv.refl ℕ)).trans Finsupp.equivFunOnFinite.symm

theorem row_apply (e : ℕ) (v : Fin e → ℕ) (i : Fin e) :
    row e v (variableIndex e i) = v i :=
  congrArg v ((variableIndex e).symm_apply_apply i)

theorem row_deg (e : ℕ) (v : Fin e → ℕ) : (row e v).deg = ∑ i, v i :=
  (Fintype.sum_equiv (variableIndex e) _ _ fun i => (row_apply e v i).symm).symm

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Total order over all additional positions. -/
@[expose] def wt {n e : ℕ} (ν : Fin n → Fin e → ℕ) : ℕ := ∑ j, ∑ i, ν j i

/-- The chart underlying the diagonal presentation. -/
@[expose] def newtonChart (e : ℕ) :=
  stage ⟨_, (polynomial_labels e).1⟩ ⟨_, (polynomial_labels e).2⟩

local notation "U(" e ")" => newtonChart e

/-- Paper: Complete Equation (I.3.4.2.2), p. 93. Product of the integral Newton elements,
before dividing by the complementary factors. All differences start at position zero. -/
@[expose] def integralNewton (e n : ℕ) (ν : Fin n → Fin e → ℕ) : BV U(e) n :=
  ∏ j, newtonAt U(e) n 0 j.succ (row e (ν j))

/-- Constants from the polynomial chart at the first position. -/
def anchorVars (e n : ℕ) : Z(e) →+* BV U(e) n :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun i => varB U(e) n 0 (variableIndex e i)

theorem anchorVars_X (e n : ℕ) (i : Fin e) :
    anchorVars e n (MvPolynomial.X i) = polyPoint e ⦋n⦌ 0 i :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Polynomial coefficients in h at position zero. -/
def newtonAnchor (e n : ℕ) : Polynomial Z(e) →+* BV U(e) n :=
  Polynomial.eval₂RingHom (anchorVars e n) (scalarB U(e) n h)

theorem newtonAnchor_C (e n : ℕ) (p : Z(e)) :
    newtonAnchor e n (Polynomial.C p) = anchorVars e n p :=
  Polynomial.eval₂_C _ _

theorem newtonAnchor_X (e n : ℕ) :
    newtonAnchor e n Polynomial.X = scalarB U(e) n h :=
  Polynomial.eval₂_X _ _

section Vertex

open TauCeti

private theorem noFractions {Q : Type} [CommRing Q] [Algebra S Q] (L : Ambient Q) :
    Function.Bijective (algebraMap Q (L.Bf ⊥)) := by
  have he : (L.multiplication ⊥).range ≤ ⊥ := by
    rw [L.range_multiplication, L.primePowerAlgebra_def]
    apply Algebra.adjoin_le
    rintro _ ⟨p, x, hx, j, rfl⟩
    have hz : L.adamsIterate p x j = 0 := by
      apply L.adamsRationalize_injective
      rw [L.adamsRationalize_adamsIterate, Ideal.mem_bot.mp hx, Ambient.fractionIterate,
        Ambient.fraction, map_zero, Localization.mk_zero,
        Function.iterate_fixed (@DeltaRing.delta_zero _ _ _ (L.localizationDelta p)),
        map_zero, map_zero]
    rw [hz]
    exact zero_mem _
  constructor
  · intro x y hxy
    apply L.algebraMap_adams_injective
    simpa only [AlgHom.commutes] using congrArg (L.multiplication ⊥) hxy
  · intro y
    obtain ⟨x, hx⟩ := Algebra.mem_bot.mp (he (AlgHom.mem_range_self (L.multiplication ⊥) y))
    exact ⟨x, L.multiplication_injective ⊥ (by rw [AlgHom.commutes, hx])⟩

private theorem rationalZero {Q : Type} [CommRing Q] (I : Ideal Q) (x : Q) :
    Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (Ideal.Quotient.mk I x) = 0 ↔
      ∃ z : ℤ, 0 < z ∧ (z : Q) * x ∈ I := by
  let K := Q ⧸ I
  let : Algebra K (ℚ ⊗[ℤ] K) := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid K (Submonoid.pos ℤ)
  have : IsLocalization M (ℚ ⊗[ℤ] K) := IsLocalization.tensorRight _ _
  refine (IsLocalization.map_eq_zero_iff M (ℚ ⊗[ℤ] K) (Ideal.Quotient.mk I x)).trans ?_
  constructor
  · rintro ⟨⟨_, z, hz, rfl⟩, he⟩
    refine ⟨z, hz, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    rw [map_mul, map_intCast]
    exact he
  · rintro ⟨z, hz, he⟩
    refine ⟨⟨_, z, hz, rfl⟩, ?_⟩
    have hm := Ideal.Quotient.eq_zero_iff_mem.mpr he
    rw [map_mul, map_intCast] at hm
    exact hm

private theorem vertexOrder {m : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (V : ToricPresentation m R) (hV : V.J = ⊥) {Z : Type} [CommRing Z] [IsDomain Z] [CharZero Z]
    (p : Polynomial Z →+* P[m]) (hp : p Polynomial.X = algebraMap S P[m] h)
    (q : P[m] →+* Polynomial Z) (hq : Function.LeftInverse q p) (r : ℕ) (x : Polynomial Z) :
    algebraMap P[m] (V.toAmbient.Bf V.J) (p x) ∈ V.fractional.F r ↔ Polynomial.X ^ r ∣ x := by
  cases r with
  | zero => simp [OrderRing.F]
  | succ k =>
    rw [OrderRing.F, RingHom.mem_ker, V.fractional.tau_coeff ⟨k+1, Nat.succ_pos k⟩]
    refine (rationalZero (V.a ^ (k+1)) (p x)).trans ?_
    rw [Presentation.a, hV, bot_sup_eq, Ideal.span_singleton_pow, ← hp]
    constructor
    · rintro ⟨z, hz, hx⟩
      have hd := map_dvd q (Ideal.mem_span_singleton.mp hx)
      rw [map_pow, map_mul, map_intCast, hq _, hq _] at hd
      apply Polynomial.prime_X.pow_dvd_of_dvd_mul_left _ _ hd
      rw [Polynomial.X_dvd_iff, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_zero]
      exact Int.cast_ne_zero.mpr hz.ne'
    · intro hd
      refine ⟨1, one_pos, Ideal.mem_span_singleton.mpr ?_⟩
      rw [Int.cast_one, one_mul, ← map_pow]
      exact map_dvd p hd

local notation "V(" e ")" => diagonalPresentation e ⦋0⦌
local notation "Q(" e ")" => P[(0+1)*N(e)]

private def vertexPoly (e : ℕ) : Polynomial Z(e) →+* Q(e) :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (Int.castRingHom _)
    fun i => MvPolynomial.X (coordinateIndex e ⦋0⦌ 0 i)) (algebraMap S Q(e) h)

private def vertexEval (e : ℕ) : S ⊗[ℤ] Z(e) →+* Polynomial Z(e) :=
  (Algebra.TensorProduct.lift
    (Polynomial.eval₂RingHom (Int.castRingHom _) (Polynomial.X + 1)).toIntAlgHom
    Polynomial.C.toIntAlgHom fun _ _ => Commute.all _ _).toRingHom

private def vertexBack (e : ℕ) : Q(e) →+* Polynomial Z(e) :=
  (vertexEval e).comp (V(e)).ε.toRingHom

private theorem vertexBack_X (e : ℕ) (i : Fin e) :
    vertexBack e (MvPolynomial.X (coordinateIndex e ⦋0⦌ 0 i)) = Polynomial.C (MvPolynomial.X i) := by
  change vertexEval e ((V(e)).ε _) = _
  rw [diagonalPresentation_eval]
  exact (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans
    ((congrArg (· * Polynomial.C (MvPolynomial.X i)) (map_one _)).trans (one_mul _))

private theorem vertexBack_q (e : ℕ) :
    vertexBack e (algebraMap S Q(e) Polynomial.X) = Polynomial.X + 1 := by
  change vertexEval e ((V(e)).ε _) = _
  rw [AlgHom.commutes]
  change vertexEval e (Polynomial.X ⊗ₜ[ℤ] (1 : Z(e))) = _
  rw [vertexEval, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  exact Polynomial.eval₂_X _ _

private theorem vertexLeft (e : ℕ) : Function.LeftInverse (vertexBack e) (vertexPoly e) := by
  have he : (vertexBack e).comp (vertexPoly e) = RingHom.id _ := by
    refine Polynomial.ringHom_ext (fun x => ?_) ?_
    · suffices hC : ((vertexBack e).comp (vertexPoly e)).comp Polynomial.C =
          Polynomial.C by exact RingHom.congr_fun hC x
      refine MvPolynomial.ringHom_ext (fun n => by rw [← @Int.cast_id n]; simp only [map_intCast])
        fun i => ?_
      simp only [RingHom.comp_apply, vertexPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        MvPolynomial.eval₂Hom_X', vertexBack_X]
    · simp only [RingHom.comp_apply, vertexPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        h, map_sub, map_one, vertexBack_q, add_sub_cancel_right, RingHom.id_apply]
  exact fun x => RingHom.congr_fun he x

private theorem vertexRight (e : ℕ) : Function.RightInverse (vertexBack e) (vertexPoly e) := by
  have he : (vertexPoly e).comp (vertexBack e) = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun s => ?_) fun k => ?_
    · suffices hc : ((vertexPoly e).comp (vertexBack e)).comp (algebraMap S Q(e)) =
          algebraMap S Q(e) by exact RingHom.congr_fun hc s
      refine Polynomial.ringHom_ext (fun n => by rw [← @Int.cast_id n]; simp only [map_intCast]) ?_
      simp only [RingHom.comp_apply, vertexBack_q, map_add, map_one, vertexPoly,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, h, map_sub, sub_add_cancel]
    · obtain ⟨⟨j, v⟩, rfl⟩ := finProdFinEquiv.surjective k
      obtain ⟨i, rfl⟩ := (variableIndex e).surjective v
      rw [show j = 0 by omega]
      change vertexPoly e (vertexBack e (MvPolynomial.X (coordinateIndex e ⦋0⦌ 0 i))) = _
      rw [vertexBack_X, vertexPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        MvPolynomial.eval₂Hom_X']
      rfl
  exact fun x => RingHom.congr_fun he x

private theorem vertexAnchor (e : ℕ) :
    newtonAnchor e 0 = (algebraMap Q(e) (BV U(e) 0)).comp (vertexPoly e) := by
  refine Polynomial.ringHom_ext (fun p => ?_) ?_
  · rw [newtonAnchor_C]
    suffices he : anchorVars e 0 = ((algebraMap Q(e) (BV U(e) 0)).comp (vertexPoly e)).comp Polynomial.C by
      exact RingHom.congr_fun he p
    refine MvPolynomial.ringHom_ext (fun n => by rw [← @Int.cast_id n]; simp only [map_intCast])
      fun i => ?_
    rw [anchorVars, MvPolynomial.eval₂Hom_X', RingHom.comp_apply, RingHom.comp_apply, vertexPoly,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, MvPolynomial.eval₂Hom_X']
    rfl
  · rw [newtonAnchor_X, RingHom.comp_apply, vertexPoly, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X]
    rfl

private theorem vertexKernel (e : ℕ) : (V(e)).J = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => Ideal.mem_bot.mpr ((vertexRight e).injective ?_)
  have hx' : (V(e)).ε x = 0 := hx
  rw [vertexBack, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    hx', map_zero, map_zero]

private theorem vertexBij (e : ℕ) : Function.Bijective (newtonAnchor e 0) := by
  rw [vertexAnchor]
  have hB : Function.Bijective (algebraMap Q(e) ((V(e)).toAmbient.Bf (V(e)).J)) := by
    rw [vertexKernel]
    exact noFractions _
  exact hB.comp ⟨(vertexLeft e).injective, (vertexRight e).surjective⟩

private theorem vertexMem (e r : ℕ) (p : Polynomial Z(e)) :
    newtonAnchor e 0 p ∈ ((U(e)).blocks 0).fractional.F r ↔ Polynomial.X ^ r ∣ p := by
  rw [vertexAnchor]
  exact vertexOrder (V(e)) (vertexKernel e) (vertexPoly e) (Polynomial.eval₂_X _ _)
    (vertexBack e) (vertexLeft e) r p

end Vertex

section Iteration
open Masullo.Complete.Globalisation

private theorem initCoeff (e n : ℕ) (x : P[(n+1)*N(e)]) :
    initMap U(e) n (algebraMap _ (BV U(e) n) x) =
      algebraMap _ (BV U(e) (n+1)) (MvPolynomial.rename (initLabels n) x) := by
  let g := (exists_initMap U(e) n).choose
  have hg := (exists_initMap U(e) n).choose_spec
  rw [initMap, fractionalMap_eq_tensorMap]
  exact (g.tensorMap_algebraMap x).trans (congrArg _ (RingHom.congr_fun hg x))

private theorem initScalar (e n : ℕ) (x : S) :
    initMap U(e) n (scalarB U(e) n x) = scalarB U(e) (n+1) x := by
  rw [scalarB, RingHom.comp_apply, initCoeff, AlgHom.commutes]
  rfl

private theorem initVar (e n : ℕ) (j : Fin (n+1)) (i : Fin N(e)) :
    initMap U(e) n (varB U(e) n j i) = varB U(e) (n+1) j.castSucc i := by
  rw [varB, initCoeff, MvPolynomial.rename_X, initLabels, Equiv.symm_apply_apply]
  rfl

private theorem initAnchor (e n : ℕ) (p : Polynomial Z(e)) :
    initMap U(e) n (newtonAnchor e n p) = newtonAnchor e (n+1) p := by
  suffices he : (initMap U(e) n).comp (newtonAnchor e n) = newtonAnchor e (n+1) from
    RingHom.congr_fun he p
  refine Polynomial.ringHom_ext (fun x => ?_) ?_
  · rw [RingHom.comp_apply, newtonAnchor_C, newtonAnchor_C]
    suffices he : (initMap U(e) n).comp (anchorVars e n) = anchorVars e (n+1) from
      RingHom.congr_fun he x
    refine MvPolynomial.ringHom_ext (fun m => by rw [← @Int.cast_id m]; simp only [map_intCast])
      fun i => ?_
    change initMap U(e) n (anchorVars e n (MvPolynomial.X i)) = _
    rw [anchorVars, MvPolynomial.eval₂Hom_X', initVar, anchorVars, MvPolynomial.eval₂Hom_X']
    rfl
  · rw [RingHom.comp_apply, newtonAnchor_X, initScalar, newtonAnchor_X]

private theorem initNewton (e n : ℕ) (j : Fin n) (v : Exps N(e)) :
    initMap U(e) n (newtonAt U(e) n 0 j.succ v) =
      newtonAt U(e) (n+1) 0 j.castSucc.succ v := by
  have hj := (Fin.succ_ne_zero j.castSucc).symm
  refine (exists_unique_newtonAt U(e) (n+1) 0 _ hj v).unique ?_
    (newtonAt_spec _ _ _ _ hj v)
  rw [← initScalar, ← map_mul, newtonAt_spec _ _ _ _ (Fin.succ_ne_zero j).symm]
  simp only [newtonNumeratorAt, map_prod, map_sub, map_mul]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun k _ => ?_
  rw [initVar, initVar, initScalar]
  rfl

private def lastBasis (e n : ℕ) : (Exps N(e) →₀ BV U(e) n) ≃+ BV U(e) (n+1) :=
  let f : (Exps N(e) →₀ BV U(e) n) →+ BV U(e) (n+1) :=
    { toFun z := z.sum fun v x => initMap U(e) n x *
        newtonAt U(e) (n+1) 0 (Fin.last (n+1)) v
      map_zero' := Finsupp.sum_zero_index
      map_add' := fun _ _ => Finsupp.sum_add_index' (fun _ => by rw [map_zero, zero_mul])
        (fun _ _ _ => by rw [map_add, add_mul]) }
  AddEquiv.ofBijective f (newton_basis_last U(e) n 0)

private theorem lastTerm (e n : ℕ) (ν : Fin (n+1) → Fin e → ℕ) (p : Polynomial Z(e)) :
    newtonAnchor e (n+1) p * integralNewton e (n+1) ν =
      lastBasis e n (Finsupp.single (row e (ν (Fin.last n)))
        (newtonAnchor e n p * integralNewton e n (Fin.init ν))) := by
  change _ = Finsupp.sum _ (fun v x => initMap U(e) n x *
    newtonAt U(e) (n+1) 0 (Fin.last (n+1)) v)
  rw [Finsupp.sum_single_index (by rw [map_zero, zero_mul]), map_mul, initAnchor,
    integralNewton, Fin.prod_univ_castSucc, integralNewton, map_prod, mul_assoc]
  refine congrArg (_ * ·) (congrArg (· * _) (Finset.prod_congr rfl fun j _ => ?_))
  exact (initNewton e n j _).symm

private theorem weightLast {e n : ℕ} (ν : Fin (n+1) → Fin e → ℕ) :
    wt ν = (row e (ν (Fin.last n))).deg + wt (Fin.init ν) := by
  rw [wt, Fin.sum_univ_castSucc, row_deg, add_comm]
  rfl

private theorem lastMem (e n : ℕ) (z : BV U(e) (n+1)) (r : ℕ) :
    z ∈ ((U(e)).blocks (n+1)).fractional.F r ↔
      ∀ v, (lastBasis e n).symm z v ∈ ((U(e)).blocks n).fractional.F (r - v.deg) := by
  conv_lhs => rw [← (lastBasis e n).apply_symm_apply z]
  exact newton_filtration_last U(e) n 0 r _

end Iteration

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Integral Newton terms with polynomial
coefficients at position zero generate the full polynomial envelope additively. -/
theorem integralNewton_induction (e n : ℕ) {P : BV U(e) n → Prop} (zero : P 0)
    (term : ∀ p ν, P (newtonAnchor e n p * integralNewton e n ν))
    (add : ∀ x y, P x → P y → P (x + y)) (z : BV U(e) n) : P z := by
  induction n with
  | zero =>
    obtain ⟨p, rfl⟩ := (vertexBij e).surjective z
    simpa only [integralNewton, Finset.univ_eq_empty, Finset.prod_empty, mul_one] using
      term p (fun _ _ => 0)
  | succ n ih =>
    obtain ⟨f, rfl⟩ := (newton_basis_last U(e) n 0).surjective z
    refine Finset.sum_induction _ _ add zero fun v _ => ?_
    obtain ⟨u, rfl⟩ := (row e).surjective v
    refine ih (P := fun x => P (initMap U(e) n x *
      newtonAt U(e) (n+1) 0 (Fin.last (n+1)) (row e u))) ?_ ?_ ?_ (f (row e u))
    · rw [map_zero, zero_mul]
      exact zero
    · intro p ν
      have ht := term p (Fin.snoc ν u)
      rw [lastTerm, Fin.snoc_last, Fin.init_snoc] at ht
      change P (Finsupp.sum _ (fun w x => initMap U(e) n x *
        newtonAt U(e) (n+1) 0 (Fin.last (n+1)) w)) at ht
      rwa [Finsupp.sum_single_index (by rw [map_zero, zero_mul])] at ht
    · intro x y hx hy
      rw [map_add, add_mul]
      exact add _ _ hx hy

section Coordinates

private theorem integralCoefficients (e n : ℕ) :
    ∃ E : (Fin n → Fin e → ℕ) → BV U(e) n →+ Polynomial Z(e),
      (∀ μ ν p, E μ (newtonAnchor e n p * integralNewton e n ν) =
        if μ = ν then p else 0) ∧
      ∀ r (z : BV U(e) n), z ∈ ((U(e)).blocks n).fractional.F r ↔
        ∀ ν, Polynomial.X ^ (r - wt ν) ∣ E ν z := by
  induction n with
  | zero =>
    let E := RingEquiv.ofBijective (newtonAnchor e 0) (vertexBij e)
    refine ⟨fun _ => E.symm.toAddMonoidHom, ?_, ?_⟩
    · intro μ ν p
      rw [ite_eq_left (Subsingleton.elim μ ν)]
      simp only [integralNewton, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      exact E.symm_apply_apply p
    · intro r z
      obtain ⟨p, rfl⟩ := (vertexBij e).surjective z
      refine (vertexMem e r p).trans ?_
      have hE : E.symm.toAddMonoidHom (newtonAnchor e 0 p) = p := E.symm_apply_apply p
      simp only [wt, Finset.univ_eq_empty, Finset.sum_empty, Nat.sub_zero, hE, forall_const]
  | succ n ih =>
    obtain ⟨E, ht, hf⟩ := ih
    refine ⟨fun ν => (E (Fin.init ν)).comp
      ((Finsupp.applyAddHom (row e (ν (Fin.last n)))).comp (lastBasis e n).symm.toAddMonoidHom),
      ?_, ?_⟩
    · intro μ ν p
      classical
      change E (Fin.init μ) ((lastBasis e n).symm _ (row e (μ (Fin.last n)))) = _
      rw [lastTerm, AddEquiv.symm_apply_apply, Finsupp.single_apply]
      by_cases hlast : ν (Fin.last n) = μ (Fin.last n)
      · rw [ite_eq_left (congrArg (row e) hlast), ht]
        have hi : Fin.init μ = Fin.init ν ↔ μ = ν := by
          refine ⟨fun h' => ?_, fun h' => congrArg Fin.init h'⟩
          calc
            μ = Fin.snoc (Fin.init μ) (μ (Fin.last n)) := (Fin.snoc_init_self μ).symm
            _ = ν := by rw [h', ← hlast, Fin.snoc_init_self]
        simp only [hi]
      · rw [ite_eq_right ((row e).injective.ne hlast), map_zero, ite_eq_right (by
          intro he
          exact hlast (congrFun he.symm _))]
    · intro r z
      refine (lastMem e n z r).trans ?_
      constructor
      · intro hz ν
        rw [weightLast, ← Nat.sub_sub]
        exact (hf _ _).mp (hz _) (Fin.init ν)
      · intro hz v
        obtain ⟨u, rfl⟩ := (row e).surjective v
        refine (hf _ _).mpr fun ν => ?_
        have hv := hz (Fin.snoc ν u)
        dsimp only at hv
        rw [weightLast, Fin.snoc_last, Fin.init_snoc, ← Nat.sub_sub] at hv
        exact hv

end Coordinates

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The integral Newton coefficients over
ℤ[x][h] detect the order filtration in every simplex degree. -/
theorem integralNewton_coordinates (e n : ℕ) :
    ∃ E : (Fin n → Fin e → ℕ) → BV U(e) n →+ Polynomial Z(e),
      (∀ μ ν p, E μ (newtonAnchor e n p * integralNewton e n ν) =
        if μ = ν then p else 0) ∧
      (∀ μ p z, E μ (newtonAnchor e n p * z) = p * E μ z) ∧
      ∀ r (z : BV U(e) n), z ∈ ((U(e)).blocks n).fractional.F r ↔
        ∀ ν, Polynomial.X ^ (r - wt ν) ∣ E ν z := by
  obtain ⟨E, ht, hf⟩ := integralCoefficients e n
  refine ⟨E, ht, fun μ p z => ?_, hf⟩
  induction z using integralNewton_induction e n with
  | zero => rw [mul_zero, map_zero, mul_zero]
  | term q ν =>
    rw [← mul_assoc, ← map_mul, ht, ht, mul_ite, mul_zero]
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]

end Masullo.ADII.Site.Frame
