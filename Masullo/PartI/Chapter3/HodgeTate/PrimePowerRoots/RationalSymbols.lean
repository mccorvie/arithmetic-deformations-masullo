module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.IntegralSymbols
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.RationalSymbols_Imports

/-! Complete Theorem I.3.1.4.1, p. 80. The comparison over the fraction field
on symbols of the original envelope, before either enlargement. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.PrimePower.Symbols

open TaylorNerve
open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings Simplicial

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "upN" => ComplexShape.embeddingUpNat
local notation "t[" n "]" => algebraMap S Habiro (cycl n)
local notation "E[" A "]" => (HomologicalComplex.extend (totalComplex habiroData A) upN)
local notation "B[" A "]" => common habiroData A
local notation "J[" A "," m "]" => HomologicalComplex.extendXIso (totalComplex habiroData A)
  upN (i := m) (i' := (Int.ofNat m)) rfl
local notation "G[" f "]" => (Functor.mapHomologicalComplex
  (ModuleCat.extendScalars f) (ComplexShape.up ℤ))

local notation "W[" p "," A "]" => bockstein t[Subtype.val p] E[A]
  (habiro_nerve_regular A (Nat.Prime.one_lt (Subtype.property p))
    (isCyclOrQInt_cycl (Subtype.val p)))
local notation "F[" O "," A "," m "]" => HomologicalComplex.extendXIso (deRhamComplexOver O A)
  upN (i := m) (i' := (Int.ofNat m)) rfl

section GenericFibre

local notation "K[" p "]" => CyclotomicField (Subtype.val p) ℚ

private theorem all_labels (A : SmoothZ) (m : ℕ) (b : Fin (m+1) → A.obj) :
    ∃ (V : generatingSets A.obj) (j : Fin (m+1) → Fin V.val.card),
      (fun i => (V.val.equivFin.symm (j i)).val) = b := by
  classical
  obtain ⟨V⟩ := (generatingSets_filtered A).nonempty
  let W : generatingSets A.obj := ⟨Finset.univ.image b ∪ V.val,
    top_unique (V.property.symm.trans_le (Algebra.adjoin_mono Finset.subset_union_right))⟩
  let w (i : Fin (m+1)) : W.val :=
    ⟨b i, Finset.mem_union_left _ (Finset.mem_image_of_mem b (Finset.mem_univ i))⟩
  exact ⟨W, fun i => W.val.equivFin (w i), funext fun i =>
    congrArg Subtype.val (W.val.equivFin.symm_apply_apply (w i))⟩

private theorem scalar {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (ν : Enlargement) (c : S) :
    U.toEnlarged ν (U.scalar c) = algebraMap S (U.enlarged ν) c := by
  apply Subtype.ext
  rw [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply S (MvPolynomial (Fin e) S)
    (Localization (commonDenominators e))]
  exact U.toCommon.commutes _

private theorem on_stage (ν : Enlargement) (A : SmoothZ) (V : generatingSets A.obj)
    (m : ℕ) (x : ((stage A V).blocks m).habiroEnvelope) :
    ((Original.extended ν).app A).f m ((J[A,m]).inv
      (((colimit.ι (stages habiroData A) V).app ⦋m⦌).hom x)) =
        stageClass ν A V m (includeEnvelope ((stage A V).blocks m) ν x) := by
  rw [Original.extended, Functor.whiskerRight_app, Original.comparison_app]
  let u : totalComplex habiroData A ⟶ totalComplex (enlargedData ν) A :=
    (Original.comparison ν).app A
  have he (z : (totalComplex habiroData A).X m) :
      (extendMap u upN).f m ((J[A,m]).inv z) =
        ((totalComplex (enlargedData ν) A).extendXIso upN
          (i := m) (i' := (m : ℤ)) rfl).inv (u.f m z) := by
    rw [← ModuleCat.comp_apply, extendMap_f u upN (ComplexShape.embeddingUpNat_f m),
      Iso.inv_hom_id_assoc]
    rfl
  rw [← Original.comparison_app]
  refine (he _).trans ?_
  apply congrArg ((totalComplex (enlargedData ν) A).extendXIso upN
    (i := m) (i' := (m : ℤ)) rfl).inv
  dsimp only [u]
  rw [Original.comparison_app]
  have h := NatTrans.congr_app (ι_colimMap (Original.stagesArrow ν A) V) ⦋m⦌
  rw [NatTrans.comp_app, NatTrans.comp_app, Original.stagesArrow_app_app] at h
  exact ConcreteCategory.congr_hom h x

variable (p : Nat.Primes) [NeZero p.val] (A : SmoothZ)

private theorem fraction_value (ν : Enlargement) (V : generatingSets A.obj) (m : ℕ)
    (j : Fin (m+1) → Fin V.val.card) :
    let U := (stage A V).blocks m
    let a := fun i => (V.val.equivFin.symm (j i)).val
    let Y := labelPower ν A V m p.val
    ∀ (y : E[A].X m), (t[p.val] ^ m) • (J[A,m]).hom y =
        numerator p A m (a 0) (fun i => a i.succ) →
    ∀ u : Fin m → (U.GνSystem ν).limit,
      (∀ i, (U.GνSystem ν).of (algebraMap S _ (cycl p.val)) * u i =
        Y i.succ (j i.succ) - Y i.castSucc (j i.succ)) →
      stageClass ν A V m (Y 0 (j 0) * ∏ i, u i) = ((Original.extended ν).app A).f m y := by
  intro U a Y y hy u hu
  obtain ⟨v, hv, he⟩ := numerator_fraction p V m j
  let q := (U.GνSystem ν).of.comp (U.toEnlarged ν)
  have ht : IsLeftRegular ((U.GνSystem ν).of (algebraMap S _ (cycl p.val))) :=
    enlargedEnvelope_regular U ν p.property.one_lt (isCyclOrQInt_cycl p.val)
  have huv (i : Fin m) : q (v i) = u i := by
    apply ht
    refine Eq.trans ?_ (hu i).symm
    dsimp only
    rw [← scalar U ν]
    change q (U.scalar _) * q (v i) = _
    rw [← map_mul, hv, map_sub, map_sub]
    rfl
  have h := (J[A,m]).toLinearEquiv.eq_symm_apply.mpr (regular p A m (hy.trans he.symm))
  rw [h]
  let g := (includeEnvelope U ν).hom
  have hg (b : U.toAmbient.Bf U.J) : g (U.toHabiroEnvelope b) = q b := includeEnvelope_of U ν b
  let c := algebraMap (MvPolynomial (Fin ((m+1)*V.val.card)) S) (U.toAmbient.Bf U.J)
    (MvPolynomial.X (finProdFinEquiv ((0 : Fin (m+1)), j 0)) ^ p.val)
  have hc : g (U.toHabiroEnvelope c * ∏ i, U.toHabiroEnvelope (v i)) =
      Y 0 (j 0) * ∏ i, u i := by
    simp only [map_mul, map_prod, hg, huv]
    rfl
  exact (congrArg (stageClass ν A V m) hc.symm).trans
    (on_stage ν A V m (U.toHabiroEnvelope c * ∏ i, U.toHabiroEnvelope (v i))).symm

/-- Paper: Complete Theorem I.3.1.4.1, p. 80. At the generic point the
comparison on the original complex has the cleared symbol formula. -/
theorem rational :
    ∃ θ : (deRhamComplexOver K[p] A).extend upN ≅ G[zetaHom p.val].obj (W[p,A]),
      ∀ (m : ℕ) (a : A.obj) (x : Fin m → A.obj) (y : decalageCycles t[p.val] E[A] m),
        (t[p.val] ^ m) • (J[A,m]).hom y.val = numerator p A m a x →
        θ.hom.f m ((F[K[p],A,m]).inv (form K[p] A m a x)) =
          (1 : K[p]) ⊗ₜ[Habiro,zetaHom p.val]
            (Submodule.Quotient.mk (p := bocksteinRel t[p.val] E[A] m) y) := by
  have hp : IsPrimePow p.val := p.property.isPrimePow
  obtain ⟨θ, hθ⟩ := Original.prime_bockstein_eq_deRham_named .ad A hp
  refine ⟨θ, ?_⟩
  intro m a x y hy
  obtain ⟨V, j, e⟩ := all_labels A m (Fin.cons a x)
  have h₀ : (V.val.equivFin.symm (j 0)).val = a := congrFun e 0
  have h₁ : (fun i : Fin m => (V.val.equivFin.symm (j i.succ)).val) = x :=
    funext fun i => congrFun e i.succ
  obtain ⟨u, z, hu, hz, h⟩ := hθ V m j p.val (.inl ⟨rfl, .inl hp⟩)
  have he := fraction_value p A .ad V m j y.val (by dsimp only; rw [h₀, h₁]; exact hy) u hu
  let hi := (eval _ _ (m : ℤ)).mapIso (Original.primeBocksteinIso .ad A hp)
  apply hi.toLinearEquiv.injective
  rw [← h₀, ← h₁]
  exact h.trans (Original.primeBocksteinIso_hom_tmul .ad A hp m 1 y z (hz.trans he)).symm

end GenericFibre

section Coefficients

variable (p : Nat.Primes) [NeZero p.val] {O : Type} [CommRing O]

private theorem denominator (z : O) (hz : z ^ p.val = 1)
    (hu : ∀ n : ℕ, ¬p.val ∣ n → IsUnit (n : O)) (n : ℕ) (hn : n ≠ 0) :
    ∃ k : ℕ, (n : O) ∣ (z - 1) ^ k := by
  have hd : (p.val : O) ∣ (z - 1) ^ p.val := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq p.property (z - 1) 1
    rw [sub_add_cancel, hz, one_pow, mul_one, add_right_comm] at hr
    refine ⟨-((z-1)*r), ?_⟩
    rw [mul_neg, ← mul_assoc]
    exact eq_neg_of_add_eq_zero_left (add_right_cancel (hr.symm.trans (zero_add _).symm))
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p.val p.property.ne_one
  refine ⟨p.val * e, ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow, pow_mul]
  exact (mul_dvd_mul (pow_dvd_pow_of_dvd hd e) (show (m : O) ∣ 1 from (hu m hm).dvd)).trans
    (by rw [mul_one])

local notation "K" => CyclotomicField (Subtype.val p) ℚ

/-- Paper: Complete Theorem I.3.1.4.1, p. 80. Inverting the uniformizer in
the local cyclotomic ring gives the whole cyclotomic field. -/
theorem away (f : O →+* K) (hf : Function.Injective f) (z : O) (hz : f z = zeta p.val)
    (hu : ∀ n : ℕ, ¬p.val ∣ n → IsUnit (n : O)) :
    letI := f.toAlgebra
    IsLocalization.Away (z-1) K := by
  let := f.toAlgebra
  have hs : z ^ p.val = 1 := by
    apply hf
    rw [map_pow, hz, map_one, (zeta_isPrimitiveRoot p.val).pow_eq_one]
  refine IsLocalization.Away.mk _ ?_ ?_ (fun a b hab => ⟨0, by rw [hf hab]⟩)
  · change IsUnit (f (z - 1))
    rw [map_sub, map_one, hz, isUnit_iff_ne_zero, sub_ne_zero]
    exact (zeta_isPrimitiveRoot p.val).ne_one p.property.one_lt
  intro x
  change ∃ n : ℕ, ∃ a, x * f (z - 1) ^ n = f a
  have := cyclotomicField_isCyclotomicExtension p.val
  have hx : x ∈ Algebra.adjoin ℚ ({zeta p.val} : Set K) := by
    rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top (zeta_isPrimitiveRoot p.val)]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨0, z, by rw [pow_zero, mul_one, hz]⟩
  | algebraMap c =>
    obtain ⟨k, a, ha⟩ := denominator p z hs hu c.den c.den_ne_zero
    refine ⟨k, c.num * a, ?_⟩
    rw [← map_pow, ha, map_mul, map_natCast, ← mul_assoc, map_mul, map_intCast, eq_ratCast,
      Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr c.den_ne_zero)]
  | mul x y _ _ hx hy =>
    obtain ⟨n, a, ha⟩ := hx
    obtain ⟨m, b, hb⟩ := hy
    exact ⟨n+m, a*b, by rw [pow_add, mul_mul_mul_comm, ha, hb, map_mul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, a, ha⟩ := hx
    obtain ⟨m, b, hb⟩ := hy
    refine ⟨n+m, a*(z-1)^m + b*(z-1)^n, ?_⟩
    rw [add_mul, pow_add, ← mul_assoc, ha, mul_comm (f (z-1) ^ n), ← mul_assoc, hb,
      map_add, map_mul, map_mul, map_pow, map_pow]

end Coefficients

end Masullo.ADII.Hab.PrimePower.Symbols
