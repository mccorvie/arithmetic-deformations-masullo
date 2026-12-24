module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedNewtonPolynomial
public import Mathlib.Data.DFinsupp.Defs
import Masullo.PartI.Chapter3.CompletedCrystals.FramedNewtonLevels_Imports

/-! Finite Newton expansion on the exact framed diagonal (Complete, pp. 93–94).
All factorial multiples are taken in the algebraic envelope before reduction.
Only the complementary factors, which have value 1 at q = 1, are inverted. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Frame
open CategoryTheory Opposite Masullo.Complete.Crystals
open scoped Simplicial TensorProduct Pointwise

local notation "S" => Polynomial ℤ
local notation "Z(" e ")" => MvPolynomial (Fin e) ℤ
local notation "U(" e ")" => newtonChart e
local notation "D(" F "," a "," s "," r ")" => diagonalRing F (a, op s, op r)
local notation "Aₛ(" F "," s ")" => truncation F s
local notation "Iₐ(" F "," a ")" => Fin (SimplexCategory.len a) → Fin (Frame.dim F) → ℕ

section Descent

private theorem descendAdd {A B : Type} [CommRing A] [AddCommGroup B]
    (I : Ideal A) (f : A →+ B) (hf : ∀ x ∈ I, f x = 0) :
    ∃ g : A ⧸ I →+ B, ∀ x, g (Ideal.Quotient.mk I x) = f x :=
  ⟨QuotientAddGroup.lift I.toAddSubgroup f (fun x hx => hf x hx), fun _ => rfl⟩

private theorem tensorCoord {C R V W : Type} [CommRing C] [CommRing R] [CommRing V] [CommRing W]
    [Algebra C R] [Algebra C V] (g : R →+* W) (L : V →+ W)
    (bal : ∀ c x, L (algebraMap C V c * x) = g (algebraMap C R c) * L x) :
    ∃ f : R ⊗[C] V →+ W, ∀ y x, f (y ⊗ₜ x) = g y * L x := by
  let b : R →+ V →+ W :=
    { toFun y := (AddMonoidHom.mul (g y)).comp L
      map_zero' := by rw [map_zero, map_zero]; rfl
      map_add' := fun x y => by rw [map_add, map_add]; rfl }
  refine ⟨TensorProduct.liftAddHom (R := C) b ?_, fun _ _ => rfl⟩
  intro c y x
  change g (c • y) * L x = g y * L (c • x)
  rw [Algebra.smul_def, Algebra.smul_def, bal, map_mul, mul_assoc, mul_left_comm]

/-- A diagonal family of coefficient tests gives the direct sum once its terms span
and the stated ideals kill the corresponding terms. -/
private theorem sumEquiv {ι A B : Type} [DecidableEq ι] [CommRing A] [CommRing B]
    (p : A →+* B) (N : ι → B) (I : ι → Ideal A)
    (kill : ∀ i t, t ∈ I i → p t * N i = 0)
    (gen : ∀ P : B → Prop, P 0 → (∀ t i, P (p t * N i)) →
      (∀ x y, P x → P y → P (x + y)) → ∀ z, P z)
    (coord : ∀ i, ∃ L : B →+ A ⧸ I i, ∀ t j,
      L (p t * N j) = if i = j then Ideal.Quotient.mk _ t else 0) :
    ∃ E : B ≃+ (Π₀ i, A ⧸ I i), ∀ t i,
      E (p t * N i) = DFinsupp.single i (Ideal.Quotient.mk _ t) := by
  have existsTerm (i : ι) : ∃ g : (A ⧸ I i) →+ B,
      ∀ t, g (Ideal.Quotient.mk _ t) = p t * N i := by
    let f : A →+ B :=
      { toFun t := p t * N i
        map_zero' := by rw [map_zero, zero_mul]
        map_add' := fun x y => by rw [map_add, add_mul] }
    exact descendAdd _ f (kill i)
  choose g hg using existsTerm
  let G : (Π₀ i, A ⧸ I i) →+ B := DFinsupp.liftAddHom g
  have hG (i : ι) (t : A) : G (DFinsupp.single i (Ideal.Quotient.mk _ t)) = p t * N i :=
    (DFinsupp.liftAddHom_apply_single g _ _).trans (hg i t)
  choose L hL using coord
  have inv (i : ι) (v : Π₀ j, A ⧸ I j) : L i (G v) = v i := by
    induction v using DFinsupp.induction with
    | h0 => rw [map_zero, map_zero]; rfl
    | ha j b f _ _ ih =>
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [map_add, map_add, hG, hL, ih, DFinsupp.add_apply]
      by_cases h : i = j
      · subst j
        rw [ite_eq_left rfl, DFinsupp.single_eq_same]
      · rw [ite_eq_right h, DFinsupp.single_eq_of_ne h]
  have inj : Function.Injective G := fun x y he => DFinsupp.ext fun i =>
    (inv i x).symm.trans ((congrArg (L i) he).trans (inv i y))
  have surj : Function.Surjective G :=
    gen (fun z => ∃ v, G v = z) ⟨0, map_zero _⟩ (fun t i => ⟨_, hG i t⟩)
      (by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, map_add G x y⟩)
  let E := AddEquiv.ofBijective G ⟨inj, surj⟩
  exact ⟨E.symm, fun t i => E.symm_apply_eq.mpr (hG i t).symm⟩

end Descent

variable (F : Frame) (a : SimplexCategory) (s r : ℕ+)

/-- Polynomial representatives of Aₛ in the parameter h. -/
def truncPoly : Polynomial F.R.obj →+* Aₛ(F,s) :=
  (Ideal.Quotient.mk _).comp Polynomial.coeToPowerSeries.ringHom

theorem truncPoly_apply (p : Polynomial F.R.obj) :
    F.truncPoly s p = Ideal.Quotient.mk
      (Ideal.span {(PowerSeries.X : PowerSeries F.R.obj) ^ s.val}) (p : PowerSeries F.R.obj) := by
  rfl

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Every coefficient at precision s
has a polynomial representative, obtained by truncating its power series. -/
theorem truncPoly_surjective : Function.Surjective (F.truncPoly s) := by
  intro y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨PowerSeries.trunc s.val f, ?_⟩
  change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries F.R.obj) ^ s.val})
    ((PowerSeries.trunc s.val f : Polynomial F.R.obj) : PowerSeries F.R.obj) = _
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [map_sub, Polynomial.coeff_coe,
    PowerSeries.coeff_trunc, ite_eq_left hn, sub_self]

theorem truncPoly_zero_iff (p : Polynomial F.R.obj) :
    F.truncPoly s p = 0 ↔ Polynomial.X ^ s.val ∣ p := by
  change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries F.R.obj) ^ s.val})
    (p : PowerSeries F.R.obj) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
  simp only [Polynomial.coeff_coe]

/-- Constant coefficients in Aₛ. -/
def truncConst : F.R.obj →+* Aₛ(F,s) := (F.truncPoly s).comp Polynomial.C

/-- The image of h in Aₛ. -/
@[expose] def hₛ : Aₛ(F,s) := F.truncPoly s Polynomial.X

theorem hₛ_pow : F.hₛ s ^ s.val = 0 := by
  rw [hₛ, ← map_pow, truncPoly_zero_iff]

/-- Evaluation of ℤ[q] at 1 + h modulo hˢ. -/
def evalQ : S →+* Aₛ(F,s) := Polynomial.eval₂RingHom (Int.castRingHom _) (1 + F.hₛ s)

theorem evalQ_X : F.evalQ s Polynomial.X = 1 + F.hₛ s := Polynomial.eval₂_X _ _

theorem evalQ_h : F.evalQ s h = F.hₛ s := by
  rw [h, map_sub, map_one, evalQ_X, add_sub_cancel_left]

/-- The residue map from the algebraic envelope followed by extension to the frame. -/
def polyImage : BV U(F.dim) a.len →+* D(F,a,s,r) :=
  (F.fromPoly (a, op s, op r)).comp (polyResidue F.dim (a, op s, op r))

theorem polyImage_apply (x : BV U(F.dim) a.len) :
    F.polyImage a s r x = F.fromPoly (a, op s, op r) (polyResidue F.dim (a, op s, op r) x) :=
  by rfl

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. The base scalars at finite precision. -/
def levelScalar : S →+* D(F,a,s,r) := (F.polyImage a s r).comp (scalarB U(F.dim) a.len)

theorem levelScalar_apply (x : S) :
    F.levelScalar a s r x = F.polyImage a s r (scalarB U(F.dim) a.len x) := by rfl

theorem levelScalar_h_pow : F.levelScalar a s r h ^ s.val = 0 := by
  rw [levelScalar_apply, ← map_pow, polyImage_apply]
  refine (congrArg (F.fromPoly (a, op s, op r)) ?_).trans (map_zero _)
  apply (polyResidue_eq_zero_iff _ _ _).mpr
  rw [diagonalIdeal]
  apply Ideal.mem_sup_right
  rw [Ideal.span_singleton_pow]
  exact Ideal.subset_span (Set.mem_singleton _)

section Anchor

private theorem existsAnchor :
    ∃ f : Aₛ(F,s) →+* D(F,a,s,r), ∀ p,
      f (F.truncPoly s p) = Polynomial.eval₂RingHom
        (F.fromChart (a, op s, op r)) (F.levelScalar a s r h) p := by
  let g := Polynomial.eval₂RingHom (F.fromChart (a, op s, op r)) (F.levelScalar a s r h)
  have hk : RingHom.ker (F.truncPoly s) ≤ RingHom.ker g := by
    intro p hp
    obtain ⟨q, rfl⟩ := (F.truncPoly_zero_iff s p).mp hp
    rw [RingHom.mem_ker, map_mul, map_pow, show g Polynomial.X = _ from Polynomial.eval₂_X _ _,
      levelScalar_h_pow, zero_mul]
  obtain ⟨k, hk'⟩ := (F.truncPoly_surjective s).hasRightInverse
  exact ⟨RingHom.liftOfRightInverseAux _ k hk' g hk,
    RingHom.liftOfRightInverseAux_comp_apply _ k hk' g hk⟩

end Anchor

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. The first position Aₛ → R ⊗ Bᵃ/(Gᵣ,hˢ). -/
def p₀ : Aₛ(F,s) →+* D(F,a,s,r) := (F.existsAnchor a s r).choose

theorem p₀_truncPoly (p : Polynomial F.R.obj) :
    F.p₀ a s r (F.truncPoly s p) =
      Polynomial.eval₂RingHom (F.fromChart (a, op s, op r)) (F.levelScalar a s r h) p :=
  (F.existsAnchor a s r).choose_spec p

theorem p₀_const (x : F.R.obj) :
    F.p₀ a s r (F.truncConst s x) = F.fromChart (a, op s, op r) x := by
  rw [truncConst, RingHom.comp_apply, p₀_truncPoly]
  exact Polynomial.eval₂_C _ _

theorem p₀_h : F.p₀ a s r (F.hₛ s) = F.levelScalar a s r h := by
  rw [hₛ, p₀_truncPoly]
  exact Polynomial.eval₂_X _ _

theorem p₀_evalQ (x : S) : F.p₀ a s r (F.evalQ s x) = F.levelScalar a s r x := by
  suffices he : (F.p₀ a s r).comp (F.evalQ s) = F.levelScalar a s r from
    RingHom.congr_fun he x
  refine Polynomial.ringHom_ext (fun n => by rw [← @Int.cast_id n]; simp only [map_intCast]) ?_
  rw [RingHom.comp_apply, evalQ_X, map_add, map_one, p₀_h, h, map_sub, map_one, add_sub_cancel]

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The allowable coefficient at index ν
in the image of Gᵣ after reduction and scalar extension. -/
@[expose] def coeffIdeal (ν : Iₐ(F,a)) : Ideal Aₛ(F,s) :=
  Ideal.span {F.evalQ s (d r.val) * F.hₛ s ^ (r.val - wt ν)}

/-- The product of the complementary factors in all rows. -/
@[expose] def newtonComplement {n e : ℕ} (ν : Fin n → Fin e → ℕ) : S :=
  ∏ j, (row e (ν j)).b

theorem evalQ_newtonComplement (ν : Iₐ(F,a)) : IsUnit (F.evalQ s (newtonComplement ν)) := by
  have hp : (newtonComplement ν).eval 1 = 1 := by
    simp only [newtonComplement, Exps.b_def, Polynomial.eval_prod, bScalar_eval_one, Finset.prod_const_one]
  obtain ⟨v, hv⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := newtonComplement ν)
  rw [hp, Polynomial.C_1, ← h] at hv
  have he : newtonComplement ν = 1 + h * v := by rw [← hv, add_sub_cancel]
  have hn : IsNilpotent (F.hₛ s) := ⟨s.val, F.hₛ_pow s⟩
  rw [he, map_add, map_one, map_mul, evalQ_h]
  exact ((Commute.all _ _).isNilpotent_mul_right hn).isUnit_one_add

theorem levelScalar_newtonComplement (ν : Iₐ(F,a)) :
    IsUnit (F.levelScalar a s r (newtonComplement ν)) := by
  rw [← p₀_evalQ]
  exact (F.evalQ_newtonComplement a s ν).map _

/-- Paper: Complete Equation (I.3.4.2.2), p. 93. Divide the integral Newton
element by the unit product of the b factors. -/
def gammaLevel (ν : Iₐ(F,a)) : D(F,a,s,r) :=
  (F.levelScalar_newtonComplement a s r ν).exists_right_inv.choose *
    F.polyImage a s r (integralNewton F.dim a.len ν)

/-- Paper: Complete Equation (I.3.4.2.2), p. 93. The defining identity of Γ at a
finite level. Its multiplier is a unit even when the full factorial is a zero divisor. -/
theorem gammaLevel_spec (ν : Iₐ(F,a)) :
    F.levelScalar a s r (newtonComplement ν) * F.gammaLevel a s r ν =
      F.polyImage a s r (∏ j, newtonAt U(F.dim) a.len 0 j.succ (row F.dim (ν j))) := by
  rw [gammaLevel, ← mul_assoc, (F.levelScalar_newtonComplement a s r ν).exists_right_inv.choose_spec,
    one_mul]
  rfl

section Numerator

private theorem rowProduct {e : ℕ} (v : Fin e → ℕ) :
    (∏ i, d (v i)) = (row e v).c * (row e v).b := by
  rw [Exps.c_mul_b, Exps.d_def]
  exact Fintype.prod_equiv (variableIndex e) _ _ fun i => by rw [row_apply]; rfl

private theorem numeratorProduct (e n : ℕ) (ν : Fin n → Fin e → ℕ) :
    scalarB U(e) n (∏ j, (row e (ν j)).c) * integralNewton e n ν =
      ∏ j, ∏ i, ∏ k ∈ Finset.range (ν j i),
        (varB U(e) n j.succ (variableIndex e i) -
          scalarB U(e) n Polynomial.X ^ k * varB U(e) n 0 (variableIndex e i)) := by
  rw [map_prod, integralNewton, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [newtonAt_spec _ _ _ _ (Fin.succ_ne_zero j).symm, newtonNumeratorAt]
  exact (Fintype.prod_equiv (variableIndex e) _ _ fun i => by
    rw [row_apply]; simp only [map_pow]).symm

end Numerator

/-- Paper: Complete Equation (I.3.4.2.2), p. 93. Clearing the full q-factorial gives
the product of differences, with x at position zero and y at the additional position. -/
theorem gammaLevel_factorial (ν : Iₐ(F,a)) :
    F.levelScalar a s r (∏ j, ∏ i, d (ν j i)) * F.gammaLevel a s r ν =
      ∏ j, ∏ i, ∏ k ∈ Finset.range (ν j i),
        (F.fromPoly (a, op s, op r) (polyResidue F.dim (a, op s, op r)
          (polyPoint F.dim a j.succ i)) - F.levelScalar a s r Polynomial.X ^ k *
          F.fromPoly (a, op s, op r) (polyResidue F.dim (a, op s, op r)
            (polyPoint F.dim a 0 i))) := by
  have hd : (∏ j, ∏ i, d (ν j i)) = (∏ j, (row F.dim (ν j)).c) * newtonComplement ν := by
    rw [newtonComplement, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => rowProduct (ν j)
  rw [hd, map_mul, mul_assoc, gammaLevel_spec, levelScalar_apply, ← map_mul]
  change F.polyImage a s r (_ * integralNewton F.dim a.len ν) = _
  rw [numeratorProduct]
  simp only [map_prod, map_sub, map_mul, map_pow]
  rfl

/-- Paper: Complete Equation (I.3.4.2.2), p. 93. Γ₀ = 1, including the empty products. -/
theorem gammaLevel_zero : F.gammaLevel a s r (fun _ _ => 0) = 1 := by
  simpa only [d_zero, Finset.prod_const_one, map_one, one_mul, Finset.range_zero,
    Finset.prod_empty] using F.gammaLevel_factorial a s r (fun _ _ => 0)

section PolynomialReduction

local notation "Q(" e "," a "," s "," r ")" => polyQuotient e (a, op s, op r)

private def residueB (e : ℕ) : BV U(e) a.len →+* Q(e,a,s,r) :=
  polyResidue e (a, op s, op r)

private theorem residueB_surj (e : ℕ) : Function.Surjective (residueB a s r e) :=
  polyResidue_surjective e _

private theorem residueB_ker (e : ℕ) (z : BV U(e) a.len) :
    residueB a s r e z = 0 ↔
    (∃ y : BV U(e) a.len, y ∈ ((U(e)).blocks a.len).fractional.F r.val ∧
      ∃ w, z = scalarB U(e) a.len (d r.val) * y + scalarB U(e) a.len h ^ s.val * w) := by
  refine (polyResidue_eq_zero_iff e (a, op s, op r) z).trans ?_
  have hg : ((U(e)).blocks a.len).fractional.G r.val =
      scalarB U(e) a.len (d r.val) •
        (show Ideal (BV U(e) a.len) from ((U(e)).blocks a.len).fractional.F r.val) := by
    cases r with
    | mk r hr => cases r with
      | zero => exact (Nat.lt_irrefl 0 hr).elim
      | succ r => rfl
  change z ∈ (show Ideal (BV U(e) a.len) from ((U(e)).blocks a.len).fractional.G r.val) ⊔
    Ideal.span {scalarB U(e) a.len h} ^ s.val ↔ _
  rw [Ideal.span_singleton_pow, Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, u, hu, hxu⟩
    obtain ⟨y, hy, he⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hg ▸ hx)
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hu
    exact ⟨y, hy, w, hxu.symm.trans (congrArg₂ (· + ·) he.symm hw)⟩
  · rintro ⟨y, hy, w, rfl⟩
    refine ⟨_, ?_, _, Ideal.mem_span_singleton.mpr (dvd_mul_right _ w), rfl⟩
    exact hg.symm ▸ (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, hy, rfl⟩

private theorem residueB_constant (e : ℕ) (c : Z(e)) :
    residueB a s r e (anchorVars e a.len c) = position e (a, op s, op r) 0 c := by
  suffices he : (residueB a s r e).comp (anchorVars e a.len) = position e (a, op s, op r) 0
      from RingHom.congr_fun he c
  refine MvPolynomial.ringHom_ext (fun m => by rw [← @Int.cast_id m]; simp only [map_intCast])
    fun i => ?_
  rw [RingHom.comp_apply, anchorVars_X, position_X]
  rfl

private def shiftQ (e : ℕ) : S →+* Polynomial Z(e) :=
  Polynomial.eval₂RingHom (Int.castRingHom _) (1 + Polynomial.X)

private theorem anchorShift (e n : ℕ) (x : S) :
    newtonAnchor e n (shiftQ e x) = scalarB U(e) n x := by
  suffices he : (newtonAnchor e n).comp (shiftQ e) = scalarB U(e) n from RingHom.congr_fun he x
  refine Polynomial.ringHom_ext (fun m => by rw [← @Int.cast_id m]; simp only [map_intCast]) ?_
  rw [RingHom.comp_apply, show shiftQ e Polynomial.X = 1 + Polynomial.X from Polynomial.eval₂_X _ _,
    map_add, map_one, newtonAnchor_X, h, map_sub, map_one, add_sub_cancel]

private def toTrunc : Polynomial Z(F.dim) →+* Aₛ(F,s) :=
  Polynomial.eval₂RingHom ((F.truncConst s).comp F.coord) (F.hₛ s)

private theorem toTrunc_X : F.toTrunc s Polynomial.X = F.hₛ s := Polynomial.eval₂_X _ _

private theorem toTrunc_C (x : Z(F.dim)) :
    F.toTrunc s (Polynomial.C x) = F.truncConst s (F.coord x) := Polynomial.eval₂_C _ _

private theorem toTrunc_shift (x : S) :
    F.toTrunc s (shiftQ F.dim x) = F.evalQ s x := by
  suffices he : (F.toTrunc s).comp (shiftQ F.dim) = F.evalQ s from RingHom.congr_fun he x
  refine Polynomial.ringHom_ext (fun m => by rw [← @Int.cast_id m]; simp only [map_intCast]) ?_
  rw [RingHom.comp_apply, show shiftQ F.dim Polynomial.X = 1 + Polynomial.X from Polynomial.eval₂_X _ _,
    map_add, map_one, toTrunc_X, evalQ_X]

private theorem imageAnchor (p : Polynomial Z(F.dim)) :
    F.polyImage a s r (newtonAnchor F.dim a.len p) = F.p₀ a s r (F.toTrunc s p) := by
  suffices he : (F.polyImage a s r).comp (newtonAnchor F.dim a.len) =
      (F.p₀ a s r).comp (F.toTrunc s) from RingHom.congr_fun he p
  refine Polynomial.ringHom_ext (fun x => ?_) ?_
  · rw [RingHom.comp_apply, RingHom.comp_apply, toTrunc_C, p₀_const, newtonAnchor_C]
    have hc : F.fromChart (a, op s, op r) (F.coord x) =
        F.fromPoly (a, op s, op r) (position F.dim (a, op s, op r) 0 x) :=
      CategoryTheory.congr_fun (F.diagonalRing_isPushout _).w x
    rw [hc, ← residueB_constant]
    rfl
  · rw [RingHom.comp_apply, RingHom.comp_apply, newtonAnchor_X, toTrunc_X, p₀_h, levelScalar_apply]

private theorem imageResidue (z : BV U(F.dim) a.len) :
    F.fromPoly (a, op s, op r) (residueB a s r F.dim z) = F.polyImage a s r z := by rfl

private theorem scalarMem (ν : Iₐ(F,a)) :
    scalarB U(F.dim) a.len h ^ (r.val - wt ν) * integralNewton F.dim a.len ν ∈
      ((U(F.dim)).blocks a.len).fractional.F r.val := by
  obtain ⟨E, ht, _, hf⟩ := integralNewton_coordinates F.dim a.len
  refine (hf _ _).mpr fun μ => ?_
  rw [← newtonAnchor_X, ← map_pow, ht]
  split
  · subst μ
    exact dvd_refl _
  · exact dvd_zero _

private theorem killIntegral (ν : Iₐ(F,a)) (t : Aₛ(F,s)) (ht : t ∈ F.coeffIdeal a s r ν) :
    F.p₀ a s r t * F.polyImage a s r (integralNewton F.dim a.len ν) = 0 := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ht
  rw [← hc, map_mul, map_mul, map_pow, p₀_h, p₀_evalQ, levelScalar_apply, levelScalar_apply,
    mul_assoc, ← map_pow, ← map_mul, ← map_mul, mul_assoc, ← imageResidue]
  have hz := (residueB_ker a s r F.dim _).mpr
    ⟨_, F.scalarMem a r ν, 0, by rw [mul_zero, add_zero]⟩
  rw [hz, map_zero, mul_zero]

private theorem descendCoord (ν : Iₐ(F,a))
    (E : BV U(F.dim) a.len →+ Polynomial Z(F.dim))
    (linear : ∀ p z, E (newtonAnchor F.dim a.len p * z) = p * E z)
    (order : ∀ z : BV U(F.dim) a.len, z ∈ ((U(F.dim)).blocks a.len).fractional.F r.val →
      Polynomial.X ^ (r.val - wt ν) ∣ E z) :
    ∃ L : Q(F.dim,a,s,r) →+ Aₛ(F,s) ⧸ F.coeffIdeal a s r ν,
      ∀ z, L (residueB a s r F.dim z) = Ideal.Quotient.mk _ (F.toTrunc s (E z)) := by
  let π := (residueB a s r F.dim).toAddMonoidHom
  let f := ((Ideal.Quotient.mk (F.coeffIdeal a s r ν)).comp (F.toTrunc s)).toAddMonoidHom.comp E
  have hk : π.ker ≤ f.ker := by
    intro z hz
    obtain ⟨y, hy, w, rfl⟩ := (residueB_ker a s r F.dim z).mp hz
    obtain ⟨v, hv⟩ := order y hy
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change F.toTrunc s (E (_ + _)) ∈ F.coeffIdeal a s r ν
    rw [map_add, ← anchorShift, ← newtonAnchor_X, ← map_pow, linear, linear, hv,
      map_add, map_mul, map_mul, map_mul, map_pow, map_pow, toTrunc_X, toTrunc_shift, hₛ_pow,
      zero_mul, add_zero, ← mul_assoc]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  obtain ⟨g, hg⟩ := (residueB_surj a s r F.dim).hasRightInverse
  exact ⟨π.liftOfRightInverse g hg ⟨f, hk⟩, π.liftOfRightInverse_comp_apply g hg ⟨f, hk⟩⟩

private theorem tensorTest (ν : Iₐ(F,a))
    (E : BV U(F.dim) a.len →+ Polynomial Z(F.dim))
    (linear : ∀ p z, E (newtonAnchor F.dim a.len p * z) = p * E z)
    (order : ∀ z : BV U(F.dim) a.len, z ∈ ((U(F.dim)).blocks a.len).fractional.F r.val →
      Polynomial.X ^ (r.val - wt ν) ∣ E z) :
    ∃ L : D(F,a,s,r) →+ Aₛ(F,s) ⧸ F.coeffIdeal a s r ν,
      ∀ x z, L (F.fromChart (a, op s, op r) x * F.polyImage a s r z) =
        Ideal.Quotient.mk _ (F.truncConst s x * F.toTrunc s (E z)) := by
  obtain ⟨l, hl⟩ := F.descendCoord a s r ν E linear order
  let π := Ideal.Quotient.mk (F.coeffIdeal a s r ν)
  let g := π.comp (F.truncConst s)
  let _ : Algebra Z(F.dim) F.R.obj := F.coord.toAlgebra
  let _ : Algebra Z(F.dim) Q(F.dim,a,s,r) := (position F.dim (a, op s, op r) 0).toAlgebra
  have bal : ∀ c x, l (algebraMap Z(F.dim) Q(F.dim,a,s,r) c * x) =
      g (algebraMap Z(F.dim) F.R.obj c) * l x := by
    intro c x
    obtain ⟨z, rfl⟩ := residueB_surj a s r F.dim x
    change l (position F.dim (a, op s, op r) 0 c * _) = g (F.coord c) * _
    rw [← residueB_constant, ← map_mul, hl, hl, ← newtonAnchor_C, linear, map_mul, toTrunc_C,
      map_mul]
    rfl
  obtain ⟨L, hL⟩ := tensorCoord g l bal
  refine ⟨L, fun x z => ?_⟩
  rw [← imageResidue, F.fromChart_mul_fromPoly]
  exact (hL x _).trans (by rw [hl, map_mul]; rfl)

private theorem integralTest (μ : Iₐ(F,a)) :
    ∃ L : D(F,a,s,r) →+ Aₛ(F,s) ⧸ F.coeffIdeal a s r μ, ∀ t ν,
      L (F.p₀ a s r t * F.polyImage a s r (integralNewton F.dim a.len ν)) =
        if μ = ν then Ideal.Quotient.mk _ t else 0 := by
  obtain ⟨E, ht, hl, hf⟩ := integralNewton_coordinates F.dim a.len
  obtain ⟨L, hL⟩ := F.tensorTest a s r μ (E μ) (hl μ) fun z hz => (hf _ z).mp hz μ
  refine ⟨L, fun t ν => ?_⟩
  obtain ⟨p, rfl⟩ := F.truncPoly_surjective s t
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_mul, map_add, hp, hq, map_add]
    split <;> simp only [add_zero]
  | monomial k x =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul (F.truncPoly s), map_pow (F.truncPoly s)]
    change L (F.p₀ a s r (F.truncConst s x * F.hₛ s ^ k) * _) = _
    rw [map_mul (F.p₀ a s r), map_pow (F.p₀ a s r), p₀_const, p₀_h, levelScalar_apply, ← map_pow, mul_assoc,
      ← map_mul (F.polyImage a s r), hL, ← newtonAnchor_X, ← map_pow, ht]
    split
    · rw [map_pow, toTrunc_X]
      rfl
    · rw [map_zero, mul_zero, map_zero]

end PolynomialReduction

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Finite sums of terms t Γν span the
exact base-changed quotient. This includes both cases of an empty set of positions or variables. -/
theorem gammaLevel_induction {P : D(F,a,s,r) → Prop} (zero : P 0)
    (term : ∀ t ν, P (F.p₀ a s r t * F.gammaLevel a s r ν))
    (add : ∀ x y, P x → P y → P (x + y)) (z : D(F,a,s,r)) : P z := by
  refine F.diagonalRing_induction (a, op s, op r) (fun x b => ?_) add z
  obtain ⟨y, rfl⟩ := residueB_surj a s r F.dim b
  rw [imageResidue]
  induction y using integralNewton_induction F.dim a.len with
  | zero => rw [map_zero, mul_zero]; exact zero
  | term p ν =>
    have hn : F.polyImage a s r (integralNewton F.dim a.len ν) =
        F.p₀ a s r (F.evalQ s (newtonComplement ν)) * F.gammaLevel a s r ν := by
      rw [p₀_evalQ, gammaLevel_spec]
      rfl
    rw [map_mul, imageAnchor, hn, ← p₀_const, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul]
    exact term _ _
  | add u v hu hv => rw [map_add, mul_add]; exact add _ _ hu hv

section Expansion

private theorem gammaAsTerm (ν : Iₐ(F,a)) :
    ∃ u : Aₛ(F,s), F.gammaLevel a s r ν =
      F.p₀ a s r u * F.polyImage a s r (integralNewton F.dim a.len ν) := by
  obtain ⟨u, hu⟩ := (F.evalQ_newtonComplement a s ν).exists_right_inv
  refine ⟨u, (F.levelScalar_newtonComplement a s r ν).mul_right_inj.mp ?_⟩
  rw [gammaLevel_spec, ← mul_assoc, ← p₀_evalQ, ← map_mul, hu, map_one, one_mul]
  rfl

private theorem killGamma (ν : Iₐ(F,a)) (t : Aₛ(F,s)) (ht : t ∈ F.coeffIdeal a s r ν) :
    F.p₀ a s r t * F.gammaLevel a s r ν = 0 := by
  obtain ⟨u, hu⟩ := F.gammaAsTerm a s r ν
  rw [hu, ← mul_assoc, ← map_mul]
  exact F.killIntegral a s r ν _ (Ideal.mul_mem_right _ _ ht)

private theorem gammaTest (μ : Iₐ(F,a)) :
    ∃ L : D(F,a,s,r) →+ Aₛ(F,s) ⧸ F.coeffIdeal a s r μ, ∀ t ν,
      L (F.p₀ a s r t * F.gammaLevel a s r ν) =
        if μ = ν then Ideal.Quotient.mk _ t else 0 := by
  obtain ⟨L, hL⟩ := F.integralTest a s r μ
  refine ⟨L.comp (AddMonoidHom.mul (F.levelScalar a s r (newtonComplement μ))), fun t ν => ?_⟩
  change L (F.levelScalar a s r (newtonComplement μ) * (_ * _)) = _
  by_cases hμ : μ = ν
  · subst μ
    rw [mul_left_comm, gammaLevel_spec]
    exact hL t ν
  · obtain ⟨u, hu⟩ := F.gammaAsTerm a s r ν
    rw [hu, ← p₀_evalQ, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hL,
      ite_eq_right hμ, ite_eq_right hμ]

private theorem existsNewtonLevel :
    ∃ E : D(F,a,s,r) ≃+ (Π₀ ν : Iₐ(F,a), Aₛ(F,s) ⧸ F.coeffIdeal a s r ν),
      ∀ t ν, E (F.p₀ a s r t * F.gammaLevel a s r ν) =
        DFinsupp.single ν (Ideal.Quotient.mk _ t) :=
  sumEquiv _ _ _ (F.killGamma a s r)
    (fun _ => F.gammaLevel_induction a s r) (F.gammaTest a s r)

end Expansion

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Finite-level Newton expansion on
the tensor product in (I.3.4.2.3), with the coefficient ideal for each total order. -/
def newtonLevel : D(F,a,s,r) ≃+ (Π₀ ν : Iₐ(F,a), Aₛ(F,s) ⧸ F.coeffIdeal a s r ν) :=
  (F.existsNewtonLevel a s r).choose

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. A single Newton term has precisely the
given coefficient modulo its ideal, with all other coordinates zero. -/
theorem newtonLevel_term (t : Aₛ(F,s)) (ν : Iₐ(F,a)) :
    F.newtonLevel a s r (F.p₀ a s r t * F.gammaLevel a s r ν) =
      DFinsupp.single ν (Ideal.Quotient.mk _ t) :=
  (F.existsNewtonLevel a s r).choose_spec t ν

/-- The coefficients of a scalar from the first position are supported at zero. -/
theorem newtonLevel_p₀ (t : Aₛ(F,s)) :
    F.newtonLevel a s r (F.p₀ a s r t) =
      DFinsupp.single (fun _ _ => 0) (Ideal.Quotient.mk _ t) := by
  simpa only [gammaLevel_zero, mul_one] using F.newtonLevel_term a s r t (fun _ _ => 0)

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. A fixed coefficient stabilizes as soon as
the factorial precision exceeds its weight by at least s. -/
theorem coeffIdeal_eq_bot (ν : Iₐ(F,a)) (hr : wt ν + s.val ≤ r.val) :
    F.coeffIdeal a s r ν = ⊥ := by
  have hs : s.val ≤ r.val - wt ν := by omega
  have hz : F.hₛ s ^ (r.val - wt ν) = 0 := pow_eq_zero_of_le hs (F.hₛ_pow s)
  rw [coeffIdeal, hz, mul_zero, Ideal.span_singleton_eq_bot.mpr rfl]

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. From weight r onwards the ideal is dᵣ Aₛ. -/
theorem coeffIdeal_of_le_weight (ν : Iₐ(F,a)) (hr : r.val ≤ wt ν) :
    F.coeffIdeal a s r ν = Ideal.span {F.evalQ s (d r.val)} := by
  rw [coeffIdeal, Nat.sub_eq_zero_of_le hr, pow_zero, mul_one]

/-- With no coordinates or no additional positions the sole Newton element is 1. -/
theorem gammaLevel_empty (he : F.dim = 0 ∨ a = ⦋0⦌) (ν : Iₐ(F,a)) :
    F.gammaLevel a s r ν = 1 := by
  have hν : ν = fun _ _ => 0 := by
    funext j i
    rcases he with he | he
    · have hi := i.isLt
      omega
    · subst a
      exact Fin.elim0 j
  rw [hν, gammaLevel_zero]

section Transitions

variable {s r} {s' r' : ℕ+}

/-- Both precision reductions on the exact diagram, keeping all positions fixed. -/
@[expose] def levelTransition (hs : s' ≤ s) (hr : r' ≤ r) :
    D(F,a,s,r) →+* D(F,a,s',r') :=
  F.simplexMap (t := (a, op s, op r)) (u := (a, op s', op r'))
    (𝟙 a, (homOfLE hs).op, (homOfLE hr).op)

/-- Reduction of Aₛ in the h precision. -/
def truncTransition (hs : s' ≤ s) : Aₛ(F,s) →+* Aₛ(F,s') :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
    (pow_dvd_pow (PowerSeries.X : PowerSeries F.R.obj) (show s'.val ≤ s.val from hs)))

theorem truncTransition_mk (hs : s' ≤ s) (f : PowerSeries F.R.obj) :
    F.truncTransition hs (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ f := by rfl

theorem truncTransition_poly (hs : s' ≤ s) (p : Polynomial F.R.obj) :
    F.truncTransition hs (F.truncPoly s p) = F.truncPoly s' p := by rfl

theorem truncTransition_h (hs : s' ≤ s) :
    F.truncTransition hs (F.hₛ s) = F.hₛ s' := F.truncTransition_poly hs _

theorem truncTransition_evalQ (hs : s' ≤ s) (x : S) :
    F.truncTransition hs (F.evalQ s x) = F.evalQ s' x := by
  suffices he : (F.truncTransition hs).comp (F.evalQ s) = F.evalQ s' from RingHom.congr_fun he x
  refine Polynomial.ringHom_ext (fun n => by rw [← @Int.cast_id n]; simp only [map_intCast]) ?_
  rw [RingHom.comp_apply, evalQ_X, evalQ_X, map_add, map_one, truncTransition_h]

theorem levelTransition_polyImage (hs : s' ≤ s) (hr : r' ≤ r) (x : BV U(F.dim) a.len) :
    F.levelTransition a hs hr (F.polyImage a s r x) = F.polyImage a s' r' x := by
  rw [levelTransition, polyImage_apply, simplexMap_poly, polyImage_apply]
  refine congrArg (F.fromPoly (a, op s', op r')) ?_
  exact (polyQuotientMap_residue F.dim (t := (a, op s, op r)) (u := (a, op s', op r'))
    (𝟙 a, (homOfLE hs).op, (homOfLE hr).op) x).trans
      (congrArg (polyResidue F.dim (a, op s', op r')) (polySimplexMap_id F.dim a x))

theorem levelTransition_scalar (hs : s' ≤ s) (hr : r' ≤ r) (x : S) :
    F.levelTransition a hs hr (F.levelScalar a s r x) = F.levelScalar a s' r' x :=
  F.levelTransition_polyImage a hs hr _

private theorem transitionChart (hs : s' ≤ s) (hr : r' ≤ r) (x : F.R.obj) :
    F.levelTransition a hs hr (F.fromChart (a, op s, op r) x) =
      F.fromChart (a, op s', op r') x := by
  rw [levelTransition, ← endpointLift_zero, simplexMap_endpoint]
  exact DFunLike.congr_fun (F.endpointLift_zero _) x

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The first position is compatible with
reducing either precision. -/
theorem p₀_transition (hs : s' ≤ s) (hr : r' ≤ r) (t : Aₛ(F,s)) :
    F.levelTransition a hs hr (F.p₀ a s r t) = F.p₀ a s' r' (F.truncTransition hs t) := by
  obtain ⟨p, rfl⟩ := F.truncPoly_surjective s t
  rw [truncTransition_poly, p₀_truncPoly, p₀_truncPoly]
  suffices he : (F.levelTransition a hs hr).comp (Polynomial.eval₂RingHom
        (F.fromChart (a, op s, op r)) (F.levelScalar a s r h)) =
      Polynomial.eval₂RingHom (F.fromChart (a, op s', op r')) (F.levelScalar a s' r' h) from
    RingHom.congr_fun he p
  refine Polynomial.ringHom_ext (fun x => ?_) ?_
  · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact F.transitionChart a hs hr x
  · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact F.levelTransition_scalar a hs hr h

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The normalized Newton elements are
compatible in both precisions. Only the complementary unit is cancelled. -/
theorem gammaLevel_transition (hs : s' ≤ s) (hr : r' ≤ r) (ν : Iₐ(F,a)) :
    F.levelTransition a hs hr (F.gammaLevel a s r ν) = F.gammaLevel a s' r' ν := by
  apply (F.levelScalar_newtonComplement a s' r' ν).mul_right_inj.mp
  rw [gammaLevel_spec, ← levelTransition_scalar _ _ hs hr, ← map_mul, gammaLevel_spec,
    levelTransition_polyImage]

/-- The ideals are compatible with changing both precisions, including when the
total order exceeds one or both factorial precisions. -/
theorem coeffIdeal_transition (hs : s' ≤ s) (hr : r' ≤ r) (ν : Iₐ(F,a)) :
    F.coeffIdeal a s r ν ≤ (F.coeffIdeal a s' r' ν).comap (F.truncTransition hs) := by
  have hd : d r'.val ∣ d r.val := by
    rw [d_eq_prod, d_eq_prod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hr)
  rw [coeffIdeal, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_mul, map_pow,
    truncTransition_h, truncTransition_evalQ, coeffIdeal, Ideal.mem_span_singleton]
  exact mul_dvd_mul (map_dvd _ hd) (pow_dvd_pow _ (Nat.sub_le_sub_right hr _))

/-- The transition on a single coefficient quotient. -/
def coeffTransition (hs : s' ≤ s) (hr : r' ≤ r) (ν : Iₐ(F,a)) :
    (Aₛ(F,s) ⧸ F.coeffIdeal a s r ν) →+* Aₛ(F,s') ⧸ F.coeffIdeal a s' r' ν :=
  Ideal.quotientMap _ (F.truncTransition hs) (F.coeffIdeal_transition a hs hr ν)

theorem coeffTransition_mk (hs : s' ≤ s) (hr : r' ≤ r) (ν : Iₐ(F,a)) (t : Aₛ(F,s)) :
    F.coeffTransition a hs hr ν (Ideal.Quotient.mk _ t) =
      Ideal.Quotient.mk _ (F.truncTransition hs t) :=
  Ideal.quotientMap_mk

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Newton expansion commutes with transitions
of the finite rings, coefficient by coefficient. -/
theorem newtonLevel_transition (hs : s' ≤ s) (hr : r' ≤ r) (z : D(F,a,s,r)) (ν : Iₐ(F,a)) :
    F.newtonLevel a s' r' (F.levelTransition a hs hr z) ν =
      F.coeffTransition a hs hr ν (F.newtonLevel a s r z ν) := by
  induction z using F.gammaLevel_induction a s r with
  | zero => simp only [map_zero, DFinsupp.zero_apply]
  | term t μ =>
    rw [map_mul, p₀_transition, gammaLevel_transition, newtonLevel_term, newtonLevel_term]
    by_cases he : ν = μ
    · subst μ
      rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same, coeffTransition_mk]
    · rw [DFinsupp.single_eq_of_ne he, DFinsupp.single_eq_of_ne he, map_zero]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, DFinsupp.add_apply, DFinsupp.add_apply, map_add, hx, hy]

end Transitions

end Masullo.ADII.Site.Frame
