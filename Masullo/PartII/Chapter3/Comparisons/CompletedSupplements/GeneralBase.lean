module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.MainTheorem
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements
public import Masullo.PartI.Chapter3.EtaleFrames.Comparison
import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.GeneralBase_Imports

/-!
# Orders on a base which need not be complete

Paper: Complete Definitions II.1.2.1.1 and II.1.2.1.2, p. 140, with Theorem II.3.7.1.4, p. 205.
The input is the normalized all-orders prism `AllOrders.Normalized G` of Part II, Chapter 1, which
does not assume completeness; its weight before completion is `AllOrders.factorialIdeal G`. This
file adds the jointly completed input from which the complexes and comparisons are built.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSupplements

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PrimeComparison TauCeti
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section CsBridge

private theorem csBridge_mem_pow {A : Type*} [CommRing A] {I : Ideal A} [IsAddTorsionFree A]
    (htf : IsAddTorsionFree (A ⧸ I))
    (hp : I = ⊥ ∨ ∃ h : A, IsLeftRegular h ∧ I = Ideal.span {h}) (k : ℕ) {n : ℕ} (hn : n ≠ 0)
    {a : A} (ha : (n : A) * a ∈ I ^ k) : a ∈ I ^ k := by
  have h1 (b : A) (hb : (n : A) * b ∈ I) : b ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hb ⊢
    rw [map_mul, map_natCast, ← nsmul_eq_mul] at hb
    exact (nsmul_eq_zero_iff_right hn).mp hb
  rcases hp with rfl | ⟨h, hh, rfl⟩
  · rcases k with _ | k
    · rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    · rw [Ideal.bot_pow k.succ_ne_zero, Ideal.mem_bot] at ha ⊢
      rw [← nsmul_eq_mul] at ha
      exact (nsmul_eq_zero_iff_right hn).mp ha
  · induction k with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k ih =>
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp
        (Ideal.span_singleton_pow h k ▸ ih (Ideal.pow_le_pow_right k.le_succ ha))
      rw [Ideal.span_singleton_pow] at ha
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ha
      have h2 : (n : A) * b = h * c := (hh.pow k) (by
        show h ^ k * ((n : A) * b) = h ^ k * (h * c)
        rw [← mul_assoc (h ^ k) h, ← pow_succ, ← hc]; ring)
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp
        (h1 b (Ideal.mem_span_singleton.mpr ⟨c, h2⟩))
      rw [Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton.mpr ⟨d, by ring⟩

private theorem csBridge_isLambdaIdeal {A : Type*} [CommRing A] (Λ : PreLambdaStructure A)
    (hΛ : Λ.IsSpecial) {I : Ideal A} [IsAddTorsionFree A] (htf : IsAddTorsionFree (A ⧸ I))
    (hp : I = ⊥ ∨ ∃ h : A, IsLeftRegular h ∧ I = Ideal.span {h})
    (hψ : ∀ (n : ℕ) (hn : n ≠ 0), I.map (hΛ.adamsRingHom hn) ≤ I) (k : ℕ) :
    Λ.IsLambdaIdeal (I ^ k) := by
  rw [PreLambdaStructure.isLambdaIdeal_iff]
  intro n hn x hx
  refine csBridge_mem_pow htf hp k hn ?_
  have hs := Λ.sum_antidiagonal_lambda_mul_adams n x
  have hm : ∀ j, Λ.adams j x ∈ I ^ k := fun j => by
    rcases eq_or_ne j 0 with rfl | hj
    · rw [PreLambdaStructure.adams_zero]; exact zero_mem _
    · rw [← hΛ.coe_adamsRingHom hj]
      have := Ideal.mem_map_of_mem (hΛ.adamsRingHom hj) hx
      rw [Ideal.map_pow] at this
      exact Ideal.pow_right_mono (hψ j hj) k this
  have h3 : (-1) ^ (n + 1) * (n : A) * Λ.lambda n x ∈ I ^ k := by
    rw [← hs]
    exact Ideal.sum_mem _ fun p _ => Ideal.mul_mem_left _ _ (hm _)
  have h4 := Ideal.mul_mem_left _ ((-1) ^ (n + 1) : A) h3
  rwa [← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul] at h4

variable {A : Type*} [CommRing A] (Λ : PreLambdaStructure A) (I : Ideal A)

private def csBridge_eval : AdicCompletion I A →+* ∀ k, A ⧸ I ^ k :=
  RingHom.pi fun k => (AdicCompletion.evalₐ I k).toRingHom

private theorem csBridge_eval_injective : Function.Injective (csBridge_eval I) := fun _ _ h =>
  AdicCompletion.ext_evalₐ fun k => congrFun h k

private theorem csBridge_factor_evalₐ {m n : ℕ} (h : m ≤ n) (x : AdicCompletion I A) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective I A x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factor_mk]
  exact (AdicCompletion.Ideal.mk_eq_mk I h x)

private theorem csBridge_mem_range (y : ∀ k, A ⧸ I ^ k) :
    y ∈ (csBridge_eval I).range ↔
      ∀ m n (h : m ≤ n), Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (y n) = y m := by
  constructor
  · rintro ⟨x, rfl⟩ m n h
    exact csBridge_factor_evalₐ I h x
  · intro h
    choose a ha using fun k => Ideal.Quotient.mk_surjective (y k)
    have hc : ∀ n, a n ≡ a (n + 1) [SMOD (I ^ n • ⊤ : Submodule A A)] := fun n => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, ha,
        ← h n (n + 1) n.le_succ, ← ha, Ideal.Quotient.factor_mk]
    refine ⟨AdicCompletion.mk I A (AdicCompletion.AdicCauchySequence.mk I A a hc), ?_⟩
    funext k
    exact (AdicCompletion.evalₐ_mk I k _).trans (ha k)

private theorem csBridge_isLambdaSubring (hI : ∀ k, Λ.IsLambdaIdeal (I ^ k)) :
    (PreLambdaStructure.pi fun k => Λ.quotient (I ^ k) (hI k)).IsLambdaSubring
      (csBridge_eval I).range := by
  rw [PreLambdaStructure.isLambdaSubring_iff]
  intro n y hy
  rw [csBridge_mem_range] at hy ⊢
  intro i j h
  rw [PreLambdaStructure.pi_lambda_apply, PreLambdaStructure.pi_lambda_apply, ← hy i j h]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (y j)
  rw [← ha, Ideal.Quotient.factor_mk, PreLambdaStructure.quotient_lambda_mk,
    PreLambdaStructure.quotient_lambda_mk, Ideal.Quotient.factor_mk]

private theorem csBridge_exists_lambda (hI : ∀ k, Λ.IsLambdaIdeal (I ^ k)) (hΛ : Λ.IsSpecial) :
    ∃ L : PreLambdaStructure (AdicCompletion I A), L.IsSpecial ∧
      ∀ n a, L.lambda n (algebraMap A (AdicCompletion I A) a) =
        algebraMap A (AdicCompletion I A) (Λ.lambda n a) := by
  let M := (PreLambdaStructure.pi fun k => Λ.quotient (I ^ k) (hI k)).restrict _
    (csBridge_isLambdaSubring Λ I hI)
  have hM : M.IsSpecial := PreLambdaStructure.IsSpecial.restrict
    ((PreLambdaStructure.isSpecial_pi_iff _).mpr fun k => hΛ.quotient (hI k)) _
  let e : AdicCompletion I A ≃+* (csBridge_eval I).range :=
    RingEquiv.ofBijective (csBridge_eval I).rangeRestrict
      ⟨fun x y h => csBridge_eval_injective I (congrArg Subtype.val h),
        (csBridge_eval I).rangeRestrict_surjective⟩
  let L : PreLambdaStructure (AdicCompletion I A) :=
    { lambda := fun n x => e.symm (M.lambda n (e x))
      lambda_zero := fun x => by rw [M.lambda_zero, map_one]
      lambda_one := fun x => by rw [M.lambda_one, e.symm_apply_apply]
      lambda_add := fun n x y => by simp only [map_add, M.lambda_add, map_sum, map_mul] }
  let f : PreLambdaHom L M :=
    { toRingHom := e.toRingHom
      map_lambda' := fun n x => e.apply_symm_apply _ }
  refine ⟨L, hM.of_injective f e.injective, fun n a => ?_⟩
  refine e.symm_apply_eq.mpr (Subtype.ext (funext fun k => ?_))
  refine (congrFun (PreLambdaStructure.coe_restrict_lambda _ _ _ n _) k).trans ?_
  refine (PreLambdaStructure.pi_lambda_apply _ n _ k).trans ?_
  exact PreLambdaStructure.quotient_lambda_mk Λ (I ^ k) (hI k) n a

private theorem csBridge_residue (hfg : I.FG) :
    Function.Bijective (Ideal.quotientMap (I.map (algebraMap A (AdicCompletion I A)))
      (algebraMap A (AdicCompletion I A)) Ideal.le_comap_map) := by
  have hk := AdicCompletion.ker_evalOneₐ_eq_map I hfg
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem, ← hk, RingHom.mem_ker] at hx
    exact hx
  · intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ I y)
    refine ⟨Ideal.Quotient.mk I a, ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, ← hk, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact ha

private theorem csBridge_bounded {B : Type*} [CommRing B] [IsNoetherianRing B] (K : Ideal B)
    (p : Nat.Primes) : ∃ c, TorsionBound p c (B ⧸ K) := by
  let f : Module.End B (B ⧸ K) := algebraMap B _ (p.val : B)
  have hf (n : ℕ) (x : B ⧸ K) : (f ^ n) x = p.val ^ n • x := by
    rw [← map_pow, ← Nat.cast_pow, Module.algebraMap_end_apply, Nat.cast_smul_eq_nsmul]
  obtain ⟨c, hc⟩ := Filter.eventually_atTop.mp f.eventually_iSup_ker_pow_eq
  refine ⟨c, fun x ⟨n, _, hx⟩ => (hf c x).symm.trans (LinearMap.mem_ker.mp ?_)⟩
  exact (hc c le_rfl).le (Submodule.mem_iSup_of_mem n (LinearMap.mem_ker.mpr ((hf n x).trans hx)))

private theorem csBridge_invertible {B : Type*} [CommRing B] {d : B} (hd : IsLeftRegular d) :
    Module.Invertible B (Ideal.span {d}) := by
  let f : B →ₗ[B] B := LinearMap.mulLeft B d
  have hr : LinearMap.range f = Ideal.span {d} := by
    ext x
    rw [LinearMap.mem_range, Ideal.mem_span_singleton]
    exact exists_congr fun a => eq_comm
  exact Module.Invertible.congr (LinearEquiv.ofInjective f hd ≪≫ₗ LinearEquiv.ofEq _ _ hr)

private theorem csBridge_regular [IsNoetherianRing A] {d : A} (hd : IsLeftRegular d) :
    IsLeftRegular (algebraMap A (AdicCompletion I A) d) := by
  have h : IsSMulRegular A d := hd
  have := h.of_flat (S := AdicCompletion I A)
  exact this

private theorem csBridge_map_eq {B C : Type*} [CommRing B] [CommRing C] (i : B →+* C)
    {f : B →+* B} {g : C →+* C} (h : ∀ x, g (i x) = i (f x)) (K : Ideal B) :
    (K.map f).map i = (K.map i).map g := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext fun x => (h x).symm

end CsBridge

section GeneralBase

open ADII

universe u

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The jointly completed input attached to
a normalized all-orders prism `N` on a base A which need not be complete: the I-adic completion Â
of A with its global prism structure, whose ideal, Adams operations and prime orders are the images
of those of A, and a normalization. The complex C_A^fac and the comparison of the theorem are built from this completed
input, since after completion at (p,I) the factorial completions of the original and of the
completed input agree.
The complex C_A^fac over the incomplete base itself, with fractions and weights before completion
(`AllOrders.factorialIdeal`), is built from `AllOrders.Normalized` in `OriginalChart`, and compared
with the chain of this joint completion in `OriginalComparison.jointComparison_exists`. The declarations of
`MainTheorem` and `Multiplicative` use this jointly completed input. -/
structure JointCompletion {A : Type u} [CommRing A] {G : AllOrders.Prism A}
    (N : AllOrders.Normalized G) where
  prism : GlobalPrism (AdicCompletion G.I A)
  normalization : Normalization prism
  ideal_eq : prism.I = G.I.map (algebraMap A (AdicCompletion G.I A))
  adams (n : ℕ) (hn : n ≠ 0) (a : A) :
    prism.lambda.adams n (algebraMap A (AdicCompletion G.I A) a) =
      algebraMap A (AdicCompletion G.I A) (G.lambda.adams n a)
  orders (p : Nat.Primes) :
    normalization.d p = algebraMap A (AdicCompletion G.I A) (N.d p.val)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). A normalized all-orders prism on a Noetherian base has a joint
completion. -/
theorem exists_jointCompletion {A : Type u} [CommRing A] {G : AllOrders.Prism A}
    (N : AllOrders.Normalized G) : Nonempty (JointCompletion N) := by
  have := N.noetherian
  have := N.torsionFree
  have htf : IsAddTorsionFree (A ⧸ G.I) := by
    have := N.flat
    have : HasUniqueDiv (A ⧸ G.I) := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
    exact inferInstanceAs (IsAddTorsionFree (A ⧸ G.I))
  have hfg : G.I.FG := IsNoetherian.noetherian _
  let i := algebraMap A (AdicCompletion G.I A)
  have : IsNoetherianRing (AdicCompletion G.I A) := inferInstance
  have hc : IsAdicComplete (G.I.map i) (AdicCompletion G.I A) :=
    AdicCompletion.isAdicComplete_self G.I hfg
  obtain ⟨L, hL, hLi⟩ := csBridge_exists_lambda G.lambda G.I
    (csBridge_isLambdaIdeal G.lambda G.special htf N.principal N.psi_I) G.special
  let f : PreLambdaHom G.lambda L := { toRingHom := i, map_lambda' := fun n a => (hLi n a).symm }
  have hψ (n : ℕ) (hn : n ≠ 0) (a : A) : hL.adamsRingHom hn (i a) = i (G.psi n hn a) := by
    rw [hL.coe_adamsRingHom, G.psi_apply]
    exact (f.map_adams n a).symm
  have hJ (p : Nat.Primes) : (G.J p.val).map i = Ideal.span {i (N.d p.val)} := by
    rw [← N.generates p.val p.property.one_lt, Ideal.map_span, Set.image_singleton]
  have hspan (p : Nat.Primes) (K : Ideal A) : (Ideal.span {(p.val : A)} ⊔ K).map i =
      Ideal.span {(p.val : AdicCompletion G.I A)} ⊔ K.map i := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
  have hprin : G.I.map i = ⊥ ∨
      ∃ h : AdicCompletion G.I A, IsLeftRegular h ∧ G.I.map i = Ideal.span {h} := by
    rcases N.principal with h | ⟨h, hh, hI⟩
    · exact Or.inl ((congrArg (Ideal.map i) h).trans Ideal.map_bot)
    · exact Or.inr ⟨i h, csBridge_regular G.I hh, (congrArg (Ideal.map i) hI).trans
        (by rw [Ideal.map_span, Set.image_singleton])⟩
  let P : GlobalPrism (AdicCompletion G.I A) :=
    { lambda := L
      special := hL
      I := G.I.map i
      J := fun p => (G.J p.val).map i
      locallyPrincipal := by
        refine ⟨{1}, by rw [Finset.coe_singleton, Ideal.span_singleton_one], fun f _ => ?_⟩
        rcases hprin with h | ⟨h, -, hI⟩
        · rw [h, Ideal.map_bot]; exact ⟨⟨0, by simp⟩⟩
        · rw [hI, Ideal.map_span, Set.image_singleton]; exact ⟨⟨_, rfl⟩⟩
      complete := ((isAdicComplete_iff_isDerivedCompleteModule_and_iInf_pow_smul_top_eq_bot
        _ _ (hfg.map i) _).mp hc).1
      cartier := fun p => by
        rw [hJ]
        exact csBridge_invertible (csBridge_regular G.I (N.regular _ p.property.one_lt))
      map_I_le := fun p => by
        rw [← csBridge_map_eq i (hψ p.val p.property.ne_zero)]
        exact Ideal.map_mono (G.map_I_le p.val p.property.one_lt)
      le_radical := fun p => by
        refine (Ideal.map_mono (G.le_radical p)).trans ?_
        rw [← hspan]
        exact Ideal.map_radical_le i
      prime_mem := fun p => by
        rw [← csBridge_map_eq i (hψ p.val p.property.ne_zero), ← Ideal.map_sup,
          ← map_natCast i]
        exact Ideal.mem_map_of_mem i (G.prime_mem p) }
  have hres (a b : A) (h : Ideal.Quotient.mk G.I a = Ideal.Quotient.mk G.I b) :
      Ideal.Quotient.mk (G.I.map i) (i a) = Ideal.Quotient.mk (G.I.map i) (i b) := by
    rw [Ideal.Quotient.eq, ← map_sub]
    exact Ideal.mem_map_of_mem i (Ideal.Quotient.eq.mp h)
  refine ⟨⟨P, ⟨fun p => csBridge_bounded _ p, inferInstance, hc, hprin, ?_, fun n hn => ?_,
    fun p => i (N.d p.val), fun p => (hJ p).symm, fun p => ?_⟩, rfl, fun n hn a => ?_,
    fun p => rfl⟩⟩
  · let e := RingEquiv.ofBijective _ (csBridge_residue G.I hfg)
    exact e.symm.injective.isAddTorsionFree e.symm.toAddMonoidHom
  · rw [← csBridge_map_eq i (hψ n hn)]
    exact Ideal.map_mono (N.psi_I n hn)
  · have h := N.residue_primePow p 0
    rw [zero_add, pow_one, ← map_natCast (Ideal.Quotient.mk G.I)] at h
    refine (hres _ _ h).trans ?_
    rw [map_natCast, map_natCast]
  · exact (f.map_adams n a).symm

namespace JointCompletion

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {N : AllOrders.Normalized G}
  (J : JointCompletion N)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The map of special fibres A/I → Â/Î. -/
@[expose] def residueMap : A ⧸ G.I →+* AdicCompletion G.I A ⧸ J.prism.I :=
  Ideal.quotientMap J.prism.I (algebraMap A (AdicCompletion G.I A))
    (by rw [J.ideal_eq]; exact Ideal.le_comap_map)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (helper). The value of `residueMap`. -/
theorem residueMap_mk (a : A) :
    J.residueMap (Ideal.Quotient.mk G.I a) =
      Ideal.Quotient.mk J.prism.I (algebraMap A (AdicCompletion G.I A) a) := by
  rfl

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The completion does not change the special
fibre A₀ = A/I, so smooth A₀-schemes are the same on both sides. -/
theorem residueMap_bijective : Function.Bijective J.residueMap := by
  have h := csBridge_residue G.I G.locallyPrincipal.fg
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [residueMap_mk, Ideal.Quotient.eq_zero_iff_mem, J.ideal_eq] at hx
    refine (injective_iff_map_eq_zero _).mp h.1 _ ?_
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  · intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, hx⟩ := h.2 (Ideal.Quotient.mk _ y)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hx
    refine ⟨Ideal.Quotient.mk G.I a, ?_⟩
    rw [residueMap_mk, Ideal.Quotient.eq, J.ideal_eq]
    exact hx

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The structure map of a scheme over A₀ =
A/I, read over the special fibre Â/Î of the joint completion through the inverse of the isomorphism
`residueMap`. -/
@[expose] def structureMap {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) :
    X ⟶ Spec (CommRingCat.of (AdicCompletion G.I A ⧸ J.prism.I)) :=
  f ≫ Spec.map (CommRingCat.ofHom
    (RingEquiv.ofBijective _ J.residueMap_bijective).symm.toRingHom)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The scheme X is smooth over A₀ if and only
if it is smooth over the special fibre of the completion. -/
theorem smooth_structureMap_iff {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) :
    Smooth (J.structureMap f) ↔ Smooth f := by
  have : IsIso (CommRingCat.ofHom
      (RingEquiv.ofBijective _ J.residueMap_bijective).symm.toRingHom) :=
    (RingEquiv.ofBijective _ J.residueMap_bijective).symm.toCommRingCatIso.isIso_hom
  have : MorphismProperty.RespectsIso @Smooth.{u} :=
    MorphismProperty.respectsIso_of_isStableUnderComposition (P := @Smooth.{u})
      fun _ _ g (_ : IsIso g) => inferInstance
  exact MorphismProperty.cancel_right_of_respectsIso @Smooth.{u} f _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The all-order weight before completion
becomes, after completion, the prime-power factorial ideal of the completed global prism: the mixed
orders become units, and the prime-power orbit is d_(p^(j+1)) = φ_p^j(d_p). -/
theorem weight_map (r : ℕ) :
    (AllOrders.factorialIdeal G r).map (algebraMap A (AdicCompletion G.I A)) =
      factorialIdeal J.prism r := by
  have hmem (x : Nat.Primes × ℕ) : x ∈ factorialIndices r ↔
      x.1.val < r + 1 ∧ x.2 < r ∧ x.1.val ^ (x.2 + 1) ≤ r := by
    let S : Finset Nat.Primes := Finset.subtype Nat.Prime (Finset.range (r + 1))
    have hfi : factorialIndices r =
        (S ×ˢ Finset.range r).filter (fun i : Nat.Primes × ℕ => i.1.val ^ (i.2 + 1) ≤ r) := rfl
    have hS : x.1 ∈ S ↔ x.1.val < r + 1 :=
      (Finset.mem_subtype (p := Nat.Prime) (s := Finset.range (r + 1))
        (a := (⟨x.1.val, x.1.property⟩ : Subtype Nat.Prime))).trans Finset.mem_range
    rw [hfi, Finset.mem_filter, Finset.mem_product, Finset.mem_range, hS, and_assoc]
  have hψ (n : ℕ) (hn : n ≠ 0) (a : A) : J.prism.special.adamsRingHom hn
      (algebraMap A (AdicCompletion G.I A) a) =
        algebraMap A (AdicCompletion G.I A) (G.special.adamsRingHom hn a) := by
    rw [J.prism.special.coe_adamsRingHom, G.special.coe_adamsRingHom, J.adams n hn]
  rw [AllOrders.factorialIdeal, factorialIdeal, ← Ideal.mapHom_apply, map_prod]
  symm
  refine Finset.prod_of_injOn (fun x => x.1.val ^ (x.2 + 1)) ?_ ?_ ?_ ?_
  · rintro ⟨p, j⟩ - ⟨q, k⟩ - h
    dsimp only at h
    have hpq : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp
      (p.property.dvd_of_dvd_pow (h ▸ dvd_pow_self p.val j.succ_ne_zero)))
    subst hpq
    have := Nat.pow_right_injective p.property.two_le h
    rw [Nat.succ_injective this]
  · intro x hx
    rw [Finset.mem_coe, hmem] at hx
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
      ⟨Nat.one_lt_pow x.2.succ_ne_zero x.1.property.one_lt, hx.2.2⟩)
  · intro n hn hx
    rw [Finset.mem_Icc] at hn
    have hm : MixedOrders.IsMixed n := by
      refine ⟨hn.1, fun h => hx ?_⟩
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp h
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      refine ⟨(⟨p, hp⟩, k), ?_, rfl⟩
      rw [Finset.mem_coe, hmem]
      have h1 : k.succ < p ^ k.succ := Nat.lt_pow_self hp.one_lt
      have h2 : p ≤ p ^ k.succ := Nat.le_self_pow k.succ_ne_zero p
      exact ⟨by dsimp only; omega, by dsimp only; omega, hn.2⟩
    have hu : IsUnit (algebraMap A (AdicCompletion G.I A) (N.d n)) := by
      have hI := J.normalization.complete
      have h1 : N.d n - 1 ∈ G.I := by
        rw [← Ideal.Quotient.eq, N.residue_mixed n hm, map_one]
      have h2 : algebraMap A (AdicCompletion G.I A) (N.d n - 1) ∈ J.prism.I := by
        rw [J.ideal_eq]; exact Ideal.mem_map_of_mem _ h1
      have h3 := Ring.mem_jacobson_iff.mp (IsAdicComplete.le_jacobson J.prism.I h2) 1
      rwa [mul_one, map_sub, map_one, sub_add_cancel] at h3
    rw [Ideal.mapHom_apply, Ideal.map_pow, ← N.generates n hn.1, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_eq_top.mpr hu, ← Ideal.one_eq_top, one_pow]
  · rintro ⟨p, j⟩ -
    dsimp only
    rw [Ideal.mapHom_apply, Ideal.map_pow, G.orbit p j, csBridge_map_eq _ (hψ (p.val ^ j) _),
      ← N.generates p.val p.property.one_lt, Ideal.map_span, Set.image_singleton,
      ← J.orders p, J.normalization.generates p]

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The chain (II.3.7.1.10) of the theorem for an
incomplete base is the chain for its joint completion. Here the first equivalence is the one with
(p,I) for every prime p. -/
theorem factorialToEtale_exists {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    [Smooth (J.structureMap f)] :
    ∃ θ : factorialSections (J.structureMap f) J.normalization ⟶
        etaleSections (J.structureMap f) J.normalization,
      IsFactorialToEtale (J.structureMap f) J.normalization θ ∧
        ∀ p : Nat.Primes, IsIso (Functor.whiskerRight θ (primeCompletion J.prism p)) :=
  CompletedSupplements.factorialToEtale_exists (J.structureMap f) J.normalization

end JointCompletion

end GeneralBase

end Masullo.ADIV.CompletedSupplements
