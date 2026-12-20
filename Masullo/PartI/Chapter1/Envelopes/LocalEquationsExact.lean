module

public import Masullo.PartI.Chapter1.Envelopes.PrimePowerTensor
import Mathlib.RingTheory.Smooth.Flat

/-! Complete, Part I, Chapter 1, Proposition I.1.2.4.3, p. 35.

Two clauses of the proposition on local equations and functoriality, stated for the uncompleted
tensor product `B = ⨂_{P,p} E_p^f` of (I.1.2.1.2), which is `Ambient.Bf`.

* The maps `B → B'` induced by maps of presentations (`PresentationMap.tensorMap`) are compatible
  with identities and compositions.
* For a finite polynomial `P` the augmentation `B → R₀` is the composite `B → C → R₀`. Here the
  augmentation is characterized without reference to `C`, as the only ring homomorphism
  `B → R₀ = R/hR` extending `P → R → R₀`, and `B → C` is reduction modulo `h` followed by the
  identification `B/hB = C`. -/

public section
noncomputable section
namespace Masullo.ADII

open TauCeti
open scoped TensorProduct
local notation "S" => Polynomial ℤ
universe u v

/-! ### Compatibility with identities and compositions -/

section Functoriality

variable {P : Type u} [CommRing P] [Algebra S P]
variable {P' : Type u} [CommRing P'] [Algebra S P']
variable {P'' : Type u} [CommRing P''] [Algebra S P'']
variable {L : Ambient P} {J : Ideal P} {L' : Ambient P'} {J' : Ideal P'}
variable {L'' : Ambient P''} {J'' : Ideal P''}

private theorem sw326_24_localized_coeff (f : PresentationMap L J L' J') (p : Nat.Primes) (x : P) :
    f.localized p (algebraMap P (Localization (L.denoms p)) x) =
      algebraMap P' (Localization (L'.denoms p)) (f.toRingHom x) :=
  IsLocalization.map_eq (M := L.denoms p) (T := L'.denoms p) (f.maps_denoms p) x

private theorem sw326_24_id_apply (L : Ambient P) (J : Ideal P) (a : P) :
    (PresentationMap.id L J).toRingHom a = a := by
  change (PreLambdaHom.id L.lambda).toRingHom a = a
  simp only [PreLambdaHom.coe_toRingHom, PreLambdaHom.coe_id, id_eq]

private theorem sw326_24_comp_apply (g : PresentationMap L' J' L'' J'')
    (f : PresentationMap L J L' J') (a : P) :
    (g.comp f).toRingHom a = g.toRingHom (f.toRingHom a) := by
  change (g.toPreLambdaHom.comp f.toPreLambdaHom).toRingHom a = _
  simp only [PreLambdaHom.coe_toRingHom, PreLambdaHom.comp_apply]

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. On each prime-wise envelope `E_p^f` the identity
of a presentation induces the identity. -/
theorem PresentationMap.factorMap_id (L : Ambient P) (J : Ideal P) (p : Nat.Primes) :
    (PresentationMap.id L J).factorMap p = RingHom.id (L.Ef J p) := by
  have hloc : (PresentationMap.id L J).localized p = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (L.denoms p)
    apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, RingHom.id_apply, sw326_24_localized_coeff, sw326_24_id_apply]
  exact RingHom.ext fun x => Subtype.ext (RingHom.congr_fun hloc x.val)

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. On each prime-wise envelope `E_p^f` a composite
of maps of presentations induces the composite of the induced maps. -/
theorem PresentationMap.factorMap_comp (g : PresentationMap L' J' L'' J'')
    (f : PresentationMap L J L' J') (p : Nat.Primes) :
    (g.comp f).factorMap p = (g.factorMap p).comp (f.factorMap p) := by
  have hloc : (g.comp f).localized p = (g.localized p).comp (f.localized p) := by
    apply IsLocalization.ringHom_ext (L.denoms p)
    apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, sw326_24_localized_coeff, sw326_24_comp_apply]
  exact RingHom.ext fun x => Subtype.ext (RingHom.congr_fun hloc x.val)

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Clause on functoriality, identities: the
identity of `(P, J)` induces the identity of the uncompleted tensor product `B`. -/
theorem PresentationMap.tensorMap_id (L : Ambient P) (J : Ideal P) :
    (PresentationMap.id L J).tensorMap = RingHom.id (L.Bf J) :=
  (PresentationMap.id L J).exists_tensorMap.unique
    (PresentationMap.id L J).tensorMap_includeFraction fun p x =>
      congrArg (L.includeFraction J p)
        (RingHom.congr_fun (PresentationMap.factorMap_id L J p) x).symm

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Clause on functoriality, compositions: for
`Λ`-maps of ambient `S`-algebras `P → P' → P''` carrying `(h, J)` into `(h, J')` and `(h, J')` into
`(h, J'')`, the map `B → B''` induced by the composite is the composite of `B → B'` and
`B' → B''`. These are the maps of the uncompleted tensor products. -/
theorem PresentationMap.tensorMap_comp (g : PresentationMap L' J' L'' J'')
    (f : PresentationMap L J L' J') :
    (g.comp f).tensorMap = g.tensorMap.comp f.tensorMap := by
  refine (g.comp f).exists_tensorMap.unique (g.comp f).tensorMap_includeFraction fun p x => ?_
  rw [RingHom.comp_apply, f.tensorMap_includeFraction, g.tensorMap_includeFraction,
    PresentationMap.factorMap_comp, RingHom.comp_apply]

end Functoriality

/-! ### The augmentation in the local case -/

section Augmentation

variable {P : Type u} [CommRing P] [Algebra S P]
variable {R : Type v} [CommRing R] [Algebra S R]

private theorem sw326_24_iterate_qInt (L : Ambient P) (p : Nat.Primes) {A : Type*} [CommRing A]
    (c : P →+* A) (hc : c (algebraMap S P h) = 0) (j : ℕ) :
    c ((L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val))) = (p.val : A) := by
  let φ := L.special.adamsRingHom p.property.ne_zero
  have hφ : (φ : P → P) = L.lambda.adams p.val := L.special.coe_adamsRingHom p.property.ne_zero
  have hq : c (algebraMap S P Polynomial.X) = 1 := by
    rw [h, map_sub, map_one, map_sub, map_one] at hc
    exact sub_eq_zero.mp hc
  have hφq (i : ℕ) : φ^[i] (algebraMap S P Polynomial.X) =
      algebraMap S P Polynomial.X ^ p.val ^ i := by
    induction i with
    | zero => rw [Function.iterate_zero_apply, pow_zero, pow_one]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, map_pow, congrFun hφ,
        L.adams_q _ p.property.ne_zero, ← pow_mul, pow_succ']
  rw [← hφ, qInt_eq_sum, map_sum, ← RingHom.coe_pow, map_sum, map_sum]
  have hone : ∀ i ∈ Finset.range p.val,
      c ((φ ^ j) (algebraMap S P (Polynomial.X ^ i))) = 1 := fun i _ => by
    rw [map_pow, map_pow, map_pow, RingHom.coe_pow, hφq, map_pow, hq, one_pow, one_pow]
  rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_range, nsmul_one]

private theorem sw326_24_natCast_regular {A : Type*} [CommRing A] [HasUniqueDiv A] {n : ℕ}
    (hn : n ≠ 0) : (n : A) ∈ nonZeroDivisors A := by
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx => ?_
  refine HasUniqueDiv.nsmul_right_injective hn ?_
  simp only [nsmul_eq_mul, mul_zero, mul_comm _ x, hx]

private theorem sw326_24_intCast_regular {A : Type*} [CommRing A] [HasUniqueDiv A] {z : ℤ}
    (hz : z ≠ 0) : (z : A) ∈ nonZeroDivisors A := by
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx => ?_
  have hn : (z : A) * (z.sign : A) = (z.natAbs : A) :=
    (Int.cast_mul z z.sign).symm.trans
      ((congrArg (Int.cast : ℤ → A) (Int.mul_sign_self z)).trans (Int.cast_natCast z.natAbs))
  have hreg : (z.natAbs : A) ∈ nonZeroDivisors A :=
    sw326_24_natCast_regular (n := z.natAbs) (Int.natAbs_ne_zero.mpr hz)
  have hzero : x * (z.natAbs : A) = 0 := by
    rw [← hn, ← mul_assoc, hx, zero_mul]
  exact (mem_nonZeroDivisors_iff_right.mp hreg) x hzero

private theorem sw326_24_denoms_regular (L : Ambient P) (p : Nat.Primes) {A : Type*} [CommRing A]
    [HasUniqueDiv A] (c : P →+* A) (hc : c (algebraMap S P h) = 0) :
    ∀ s ∈ L.denoms p, c s ∈ nonZeroDivisors A := by
  have hle : L.denoms p ≤ (nonZeroDivisors A).comap c.toMonoidHom := by
    rw [Ambient.denoms, sup_le_iff, Submonoid.closure_le]
    constructor
    · rintro _ ⟨z, hz, rfl⟩
      change c (z : P) ∈ nonZeroDivisors A
      rw [map_intCast]
      exact sw326_24_intCast_regular (nonZeroDivisors.ne_zero hz)
    · rintro _ ⟨j, rfl⟩
      change c _ ∈ nonZeroDivisors A
      rw [sw326_24_iterate_qInt L p c hc]
      exact sw326_24_natCast_regular p.property.ne_zero
  exact fun s hs => hle hs

open CategoryTheory CategoryTheory.Limits in
private theorem sw326_24_factors_generate (L : Ambient P) (J : Ideal P)
    (A : Subalgebra P (L.Bf J))
    (hA : ∀ (p : Nat.Primes) (x : L.Ef J p), L.includeFraction J p x ∈ A) (b : L.Bf J) :
    b ∈ A := by
  let F (p : Nat.Primes) := CommAlgCat.of P (L.Ef J p)
  let ι (p : Nat.Primes) : F p ⟶ CommAlgCat.of P A :=
    CommAlgCat.ofHom ((L.includeFraction J p).codRestrict A (hA p))
  let k : (∐ F) ⟶ CommAlgCat.of P A := Sigma.desc ι
  have hk : k ≫ CommAlgCat.ofHom A.val = 𝟙 (∐ F) := by
    refine Sigma.hom_ext _ _ fun p => CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    have he := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (Sigma.ι_comp_desc ι p)) x
    exact congrArg Subtype.val he
  have hb : (k.hom b : L.Bf J) = b := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hk) b
  exact hb ▸ (k.hom b).property

/-- Two ring homomorphisms from `B` to a ring without integer torsion in which `h` vanishes agree as
soon as they agree on `P`. Each element of a factor becomes an element of `P` on multiplication
by a denominator, and the denominators map to nonzero integers. -/
private theorem sw326_24_hom_ext {L : Ambient P} {J : Ideal P} {A : Type*} [CommRing A]
    [HasUniqueDiv A] {f g : L.Bf J →+* A}
    (hP : f.comp (algebraMap P (L.Bf J)) = g.comp (algebraMap P (L.Bf J)))
    (hh : f (algebraMap P (L.Bf J) (algebraMap S P h)) = 0) : f = g := by
  have hc (a : P) : f (algebraMap P (L.Bf J) a) = g (algebraMap P (L.Bf J) a) :=
    RingHom.congr_fun hP a
  refine RingHom.ext fun b => ?_
  refine sw326_24_factors_generate L J
    { RingHom.eqLocus f g with algebraMap_mem' := hc } (fun p x => ?_) b
  change f (L.includeFraction J p x) = g (L.includeFraction J p x)
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (L.denoms p) x.val
  have hx : x * algebraMap P (L.Ef J p) s = algebraMap P (L.Ef J p) a := Subtype.ext hs
  have hmul : L.includeFraction J p x * algebraMap P (L.Bf J) s = algebraMap P (L.Bf J) a := by
    rw [← (L.includeFraction J p).commutes, ← (L.includeFraction J p).commutes, ← map_mul, hx]
  have hreg := sw326_24_denoms_regular L p (f.comp (algebraMap P (L.Bf J))) hh s s.property
  refine (mul_cancel_right_mem_nonZeroDivisors hreg).mp ?_
  change _ * f (algebraMap P (L.Bf J) s) = _ * f (algebraMap P (L.Bf J) s)
  rw [← map_mul, hmul, hc, hc, ← map_mul, hmul]

private theorem sw326_24_hasUniqueDiv_target (U : Presentation P R) :
    HasUniqueDiv (R ⧸ level (algebraMap S R h) 1) := by
  have : Algebra.Smooth S R := U.smooth
  let I : Ideal S := Ideal.span {h}
  have he : I = Ideal.span {Polynomial.X - Polynomial.C (1 : ℤ)} := by
    simp only [I, h, map_one]
  let e := (Ideal.quotEquivOfEq he).trans
    (Polynomial.quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv
  have : Module.Flat ℤ (S ⧸ I) := Module.Flat.of_linearEquiv e.toIntAlgEquiv.toLinearEquiv
  have : Module.Flat (S ⧸ I) ((S ⧸ I) ⊗[S] R) := Module.Flat.baseChange S _ R
  have : Module.Flat ℤ ((S ⧸ I) ⊗[S] R) := Module.Flat.trans ℤ (S ⧸ I) _
  have he' : level (algebraMap S R h) 1 = I.map (algebraMap S R) := by
    simp only [level, pow_one, I, Ideal.map_span, Set.image_singleton]
  let e' := (Ideal.quotEquivOfEq he').trans
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor R I).toRingEquiv
  have : Module.Flat ℤ (R ⧸ level (algebraMap S R h) 1) :=
    Module.Flat.of_linearEquiv e'.toIntAlgEquiv.toLinearEquiv
  exact Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance

private theorem sw326_24_hasUniqueDiv_C (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) : HasUniqueDiv U.C := by
  obtain ⟨f, hf, _⟩ := local_integral_fiber_embedding U poly
  refine ⟨fun n hn x y hxy => hf ?_⟩
  have hu : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
  have hu' : IsUnit (n : ℚ ⊗[ℤ] trunc (CommAlgCat.of P P) 1) := by
    simpa only [map_natCast] using hu.map (algebraMap ℚ _)
  refine hu'.mul_left_cancel ?_
  have hxy' : n • x = n • y := hxy
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← map_nsmul, ← map_nsmul, hxy']

private theorem sw326_24_reduction_h (T : CommAlgCat.{u} P) :
    reduction T 1 (algebraMap P T (algebraMap S P h)) = 0 := by
  refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
  rw [level, pow_one]
  exact Ideal.mem_span_singleton_self _

private theorem sw326_24_h_target :
    Ideal.Quotient.mk (level (algebraMap S R h) 1) (algebraMap S R h) = 0 := by
  refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
  rw [level, pow_one]
  exact Ideal.mem_span_singleton_self _

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Reduction modulo `h` on the uncompleted tensor
product in the local case, `ρ : B → B/hB = C`. The identification of `B/hB` with the ordinary
divided power envelope `C` is that of `local_integral_fiber`. By `Presentation.localRhoB_eq` the map
does not depend on how it is chosen. -/
def Presentation.localRhoB (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
    U.toAmbient.Bf U.J →+* U.C :=
  (Classical.choice (local_integral_fiber U poly)).toRingHom.comp
    (reduction (U.toAmbient.Bf U.J) 1)

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The reduction `B → C` extends the structure map
`P → C`. -/
theorem Presentation.localRhoB_algebraMap (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) (x : P) :
    U.localRhoB poly (algebraMap P (U.toAmbient.Bf U.J) x) = algebraMap P U.C x :=
  (Classical.choice (local_integral_fiber U poly)).commutes x

private theorem sw326_24_C_h (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
    algebraMap P U.C (algebraMap S P h) = 0 := by
  let e := Classical.choice (local_integral_fiber U poly)
  rw [← U.localRhoB_algebraMap poly]
  exact (congrArg e (sw326_24_reduction_h (U.toAmbient.Bf U.J))).trans (map_zero e)

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. There is only one ring homomorphism `B → C` over
`P`, since `C` has no integer torsion and `h` vanishes in it. -/
theorem Presentation.localRhoB_unique (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P))
    (ρ : U.toAmbient.Bf U.J →+* U.C)
    (hρ : ρ.comp (algebraMap P (U.toAmbient.Bf U.J)) = algebraMap P U.C) :
    ρ = U.localRhoB poly := by
  have := sw326_24_hasUniqueDiv_C U poly
  refine sw326_24_hom_ext (hρ.trans (RingHom.ext fun x => (U.localRhoB_algebraMap poly x).symm)) ?_
  exact (RingHom.congr_fun hρ _).trans (sw326_24_C_h U poly)

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The map `B → C` is reduction modulo `h` followed
by any isomorphism of `P`-algebras `B/hB ≅ C`. -/
theorem Presentation.localRhoB_eq (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P))
    (e : trunc (U.toAmbient.Bf U.J) 1 ≃ₐ[P] U.C) :
    U.localRhoB poly = e.toRingHom.comp (reduction (U.toAmbient.Bf U.J) 1) :=
  (U.localRhoB_unique poly _ (RingHom.ext fun x => e.commutes x)).symm

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The kernel of `B → C` is `hB`. -/
theorem Presentation.ker_localRhoB (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
    RingHom.ker (U.localRhoB poly) =
      Ideal.span {algebraMap P (U.toAmbient.Bf U.J) (algebraMap S P h)} := by
  let e := Classical.choice (local_integral_fiber U poly)
  rw [U.localRhoB_eq poly e, RingHom.ker_comp_of_injective _ (f := e.toRingHom) e.injective]
  exact Ideal.mk_ker.trans (by rw [level, pow_one])

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The map `B → C` is surjective. -/
theorem Presentation.localRhoB_surjective (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
    Function.Surjective (U.localRhoB poly) :=
  (Classical.choice (local_integral_fiber U poly)).surjective.comp Ideal.Quotient.mk_surjective

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The reduction of the `h`-adic completion
restricts to the reduction `B → C` of the uncompleted tensor product. -/
theorem Presentation.localRho_toCompletion (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
    (U.localRho poly).comp (toCompletion (U.toAmbient.Bf U.J)).toRingHom = U.localRhoB poly := by
  obtain ⟨e, he⟩ := U.localRho_factors poly
  refine U.localRhoB_unique poly _ (RingHom.ext fun x => ?_)
  change U.localRho poly (toCompletion (U.toAmbient.Bf U.J) (algebraMap P _ x)) = _
  rw [AlgHom.commutes, he]
  exact e.commutes x

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. A ring homomorphism `B → R₀ = R/hR` is determined
by its restriction to `P`, for any presentation of a smooth `S`-algebra: `R₀` has no integer
torsion and the denominators of the fractions reduce to nonzero integers. -/
theorem Presentation.augmentationB_unique (U : Presentation P R)
    {α β : U.toAmbient.Bf U.J →+* R ⧸ level (algebraMap S R h) 1}
    (hα : α.comp (algebraMap P (U.toAmbient.Bf U.J)) =
      (Ideal.Quotient.mk _).comp U.ε.toRingHom)
    (hβ : β.comp (algebraMap P (U.toAmbient.Bf U.J)) =
      (Ideal.Quotient.mk _).comp U.ε.toRingHom) : α = β := by
  have := sw326_24_hasUniqueDiv_target U
  refine sw326_24_hom_ext (hα.trans hβ.symm) ((RingHom.congr_fun hα _).trans ?_)
  change Ideal.Quotient.mk _ (U.ε (algebraMap S P h)) = 0
  rw [U.ε.commutes, sw326_24_h_target]

private theorem sw326_24_composite_coeff (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
    (U.specialAug.comp (U.localRhoB poly)).comp (algebraMap P (U.toAmbient.Bf U.J)) =
      (Ideal.Quotient.mk _).comp U.ε.toRingHom := by
  rw [← U.specialAug_spec.1]
  exact RingHom.ext fun x => congrArg U.specialAug (U.localRhoB_algebraMap poly x)

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. In the local case there is exactly one ring
homomorphism `B → R₀` on the uncompleted tensor product that extends `P → R → R₀ = R/hR`. -/
theorem Presentation.exists_localAugmentationB (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
    ∃! α : U.toAmbient.Bf U.J →+* R ⧸ level (algebraMap S R h) 1,
      α.comp (algebraMap P (U.toAmbient.Bf U.J)) = (Ideal.Quotient.mk _).comp U.ε.toRingHom :=
  ⟨_, sw326_24_composite_coeff U poly,
    fun _ hα => U.augmentationB_unique hα (sw326_24_composite_coeff U poly)⟩

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The augmentation `B → R₀` of the uncompleted
tensor product in the local case: the ring homomorphism extending `P → R → R₀`. -/
def Presentation.localAugmentationB (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
    U.toAmbient.Bf U.J →+* R ⧸ level (algebraMap S R h) 1 :=
  (U.exists_localAugmentationB poly).exists.choose

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The augmentation of `B` extends the presentation
map `P → R` reduced modulo `h`. Together with `Presentation.augmentationB_unique` this
characterizes it. -/
theorem Presentation.localAugmentationB_spec (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
    (U.localAugmentationB poly).comp (algebraMap P (U.toAmbient.Bf U.J)) =
      (Ideal.Quotient.mk _).comp U.ε.toRingHom :=
  (U.exists_localAugmentationB poly).exists.choose_spec

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Clause on the augmentation: for a finite
polynomial `P` surjecting onto a smooth `S`-algebra `R`, the augmentation of the uncompleted tensor
product `B` is `B → C → R₀`. The first map is reduction modulo `h` (`Presentation.localRhoB`), the
second is the augmentation of the ordinary divided power envelope, which kills the divided power
ideal. -/
theorem Presentation.localAugmentationB_eq (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
    U.localAugmentationB poly = U.specialAug.comp (U.localRhoB poly) :=
  U.augmentationB_unique (U.localAugmentationB_spec poly) (sw326_24_composite_coeff U poly)

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The augmentation of the `h`-adic completion
restricts to the augmentation of `B`. -/
theorem Presentation.localAugmentation_toCompletion (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) :
    (U.localAugmentation poly).comp (toCompletion (U.toAmbient.Bf U.J)).toRingHom =
      U.localAugmentationB poly := by
  rw [U.localAugmentationB_eq poly, ← U.localRho_toCompletion poly]
  rfl

private theorem sw326_24_qInt_mul_generator (L : Ambient P) (J : Ideal P) (p : Nat.Primes) (x : P)
    (hx : x ∈ J) :
    algebraMap P (L.Bf J) (algebraMap S P (qInt p.val)) *
        L.includeFraction J p (L.fractionGenerator J p x hx 0) =
      algebraMap P (L.Bf J) (L.lambda.adams p.val x) := by
  have hE : algebraMap P (L.Ef J p) (algebraMap S P (qInt p.val)) *
      L.fractionGenerator J p x hx 0 = algebraMap P (L.Ef J p) (L.lambda.adams p.val x) := by
    apply Subtype.ext
    change algebraMap P (Localization (L.denoms p)) (algebraMap S P (qInt p.val)) *
      L.fraction p x = algebraMap P (Localization (L.denoms p)) (L.lambda.adams p.val x)
    rw [Ambient.fraction, Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec' (Localization (L.denoms p)) (L.lambda.adams p.val x) _
  rw [← (L.includeFraction J p).commutes, ← (L.includeFraction J p).commutes, ← map_mul, hE]

private theorem sw326_24_prime_mul_augmentation (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) (p : Nat.Primes) (x : P)
    (hx : x ∈ U.J) :
    (p.val : R ⧸ level (algebraMap S R h) 1) * U.localAugmentationB poly
        (U.toAmbient.includeFraction U.J p (U.toAmbient.fractionGenerator U.J p x hx 0)) =
      Ideal.Quotient.mk _ (U.ε (U.lambda.adams p.val x)) := by
  let c := (U.localAugmentationB poly).comp (algebraMap P (U.toAmbient.Bf U.J))
  have hc (a : P) : c a = Ideal.Quotient.mk _ (U.ε a) :=
    RingHom.congr_fun (U.localAugmentationB_spec poly) a
  have hh : c (algebraMap S P h) = 0 := by rw [hc, U.ε.commutes, sw326_24_h_target]
  have hq : c (algebraMap S P (qInt p.val)) = p.val := sw326_24_iterate_qInt U.toAmbient p c hh 0
  rw [← hq, ← hc]
  exact (map_mul (U.localAugmentationB poly) _ _).symm.trans
    (congrArg (U.localAugmentationB poly) (sw326_24_qInt_mul_generator U.toAmbient U.J p x hx))

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. The value of the augmentation on the fraction
`u_{p,x} = φ_p(x)/[p]_q` for `x ∈ J`. It is the class of `ε(δ_p(x))`, since
`φ_p(x) = x^p + p δ_p(x)` and `[p]_q` reduces to `p`. -/
theorem Presentation.localAugmentationB_fraction (U : Presentation P R)
    (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] P)) (p : Nat.Primes) (x : P)
    (hx : x ∈ U.J) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI := U.toAmbient.deltaRing p
    U.localAugmentationB poly
        (U.toAmbient.includeFraction U.J p (U.toAmbient.fractionGenerator U.J p x hx 0)) =
      Ideal.Quotient.mk _ (U.ε (DeltaRing.delta p.val x)) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let _ := U.toAmbient.deltaRing p
  have := sw326_24_hasUniqueDiv_target U
  have hx0 : U.ε x = 0 := RingHom.mem_ker.mp hx
  refine HasUniqueDiv.nsmul_right_injective p.property.ne_zero ?_
  simp only [nsmul_eq_mul]
  rw [sw326_24_prime_mul_augmentation U poly p x hx, ← U.toAmbient.frobenius_deltaRing p x,
    DeltaRing.frobenius_apply, map_add, map_pow, hx0, zero_pow p.property.ne_zero, zero_add,
    map_mul, map_natCast, map_mul, map_natCast]

end Augmentation

/-! ### Witnesses in the toric example -/

section Witnesses

-- A ring homomorphism commuting with the Adams operations commutes with the λ-operations, by
-- Newton's recurrence.
private theorem sw326_24_lambda_of_adams {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (Λ : PreLambdaStructure A) (f : A →+* A)
    (hf : ∀ n a, f (Λ.adams n a) = Λ.adams n (f a)) (n : ℕ) (a : A) :
    f (Λ.lambda n a) = Λ.lambda n (f a) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simp only [Λ.lambda_zero, map_one]
    · have hs : f (∑ l ∈ Finset.Ico 1 n,
          (-1 : A) ^ (l + 1) * Λ.lambda l a * Λ.adams (n - l) a) =
          ∑ l ∈ Finset.Ico 1 n, (-1 : A) ^ (l + 1) * Λ.lambda l (f a) * Λ.adams (n - l) (f a) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro l hl
        simp only [map_mul, map_pow, map_neg, map_one, hf, ih l (Finset.mem_Ico.mp hl).2]
      have hm := hf n a
      rw [Λ.adams_eq_sum, Λ.adams_eq_sum, map_add, hs, add_right_inj] at hm
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast] at hm
      exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (Nat.cast_ne_zero.mpr hn)) hm

-- The S-algebra map T ↦ T³.
private def sw326_24_cube : Polynomial S →ₐ[S] Polynomial S :=
  Polynomial.aeval ((Polynomial.X : Polynomial S) ^ 3)

private theorem sw326_24_cube_X : sw326_24_cube Polynomial.X = Polynomial.X ^ 3 :=
  Polynomial.aeval_X _

private theorem sw326_24_cube_adams (L : Ambient (Polynomial S))
    (ht : ∀ n : ℕ, n ≠ 0 → L.lambda.adams n Polynomial.X = Polynomial.X ^ n) (n : ℕ)
    (x : Polynomial S) :
    sw326_24_cube (L.lambda.adams n x) = L.lambda.adams n (sw326_24_cube x) := by
  by_cases hn : n = 0
  · subst n
    simp only [L.lambda.adams_zero, AddMonoidHom.zero_apply, map_zero]
  let φ := L.special.adamsRingHom hn
  have hφ : (φ : Polynomial S → Polynomial S) = L.lambda.adams n := L.special.coe_adamsRingHom hn
  have hq : φ (Polynomial.C Polynomial.X) = Polynomial.C Polynomial.X ^ n :=
    (congrFun hφ _).trans (L.adams_q n hn)
  have hX : φ Polynomial.X = Polynomial.X ^ n := (congrFun hφ _).trans (ht n hn)
  have hC : sw326_24_cube (Polynomial.C Polynomial.X) = Polynomial.C Polynomial.X :=
    sw326_24_cube.commutes Polynomial.X
  have he : sw326_24_cube.toRingHom.comp φ = φ.comp sw326_24_cube.toRingHom := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_) ?_
    · change sw326_24_cube (φ (Polynomial.C Polynomial.X)) =
        φ (sw326_24_cube (Polynomial.C Polynomial.X))
      rw [hC, hq, map_pow, hC]
    · change sw326_24_cube (φ Polynomial.X) = φ (sw326_24_cube Polynomial.X)
      rw [hX, map_pow, sw326_24_cube_X, map_pow, hX, ← pow_mul, ← pow_mul, mul_comm]
  rw [← hφ]
  exact RingHom.congr_fun he x

private theorem sw326_24_mem_sup {a b x : Polynomial S} (u v : Polynomial S)
    (hx : x = u * a + v * b) : x ∈ Ideal.span {a} ⊔ Ideal.span {b} :=
  hx ▸ add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self a)))
    (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self b)))

-- The Λ-map T ↦ T³ between presentations with principal kernels.
private theorem sw326_24_cube_map (L : Ambient (Polynomial S))
    (ht : ∀ n : ℕ, n ≠ 0 → L.lambda.adams n Polynomial.X = Polynomial.X ^ n) (a b : Polynomial S)
    (u v : Polynomial S)
    (hab : sw326_24_cube a = u * b + v * algebraMap S (Polynomial S) h) :
    ∃ f : PresentationMap L (Ideal.span {a}) L (Ideal.span {b}),
      f.toRingHom = sw326_24_cube.toRingHom := by
  refine ⟨{ toRingHom := sw326_24_cube.toRingHom
            map_lambda' := sw326_24_lambda_of_adams L.lambda sw326_24_cube.toRingHom
              (sw326_24_cube_adams L ht)
            over := sw326_24_cube.commutes
            carries := ?_ }, rfl⟩
  have hle : Ideal.span {a} ⊔ Ideal.span {algebraMap S (Polynomial S) h} ≤
      (Ideal.span {b} ⊔ Ideal.span {algebraMap S (Polynomial S) h}).comap
        sw326_24_cube.toRingHom := by
    refine sup_le ?_ ?_
    · exact (Ideal.span_singleton_le_iff_mem _).mpr (sw326_24_mem_sup u v hab)
    · refine (Ideal.span_singleton_le_iff_mem _).mpr (sw326_24_mem_sup 0 1 ?_)
      exact (sw326_24_cube.commutes h).trans (by rw [zero_mul, zero_add, one_mul])
  exact fun x hx => hle hx

/-- Paper: Complete Proposition I.1.2.4.3, p. 35. Witness for the composition law with maps that are
not identities and with ideals that agree only after adding `h`. For the toric structure on
`P = S[T]` the `Λ`-map `T ↦ T³` carries `(h, T + 1)` into `(h, T + q)` and conversely, although
`T + 1 ∉ (T + q)`. The composite of the two induced maps sends `T` to `T⁹`, and it is not the
identity of `B`. -/
theorem tensorMap_comp_witness :
    ∃ (L : Ambient (Polynomial S)) (J J' : Ideal (Polynomial S))
      (f : PresentationMap L J L J') (g : PresentationMap L J' L J),
      J = Ideal.span {Polynomial.X + 1} ∧
      J' = Ideal.span {Polynomial.X + Polynomial.C Polynomial.X} ∧ ¬ J ≤ J' ∧
      f.toRingHom Polynomial.X = Polynomial.X ^ 3 ∧ g.toRingHom Polynomial.X = Polynomial.X ^ 3 ∧
      (g.tensorMap.comp f.tensorMap) (algebraMap (Polynomial S) (L.Bf J) Polynomial.X) =
        algebraMap (Polynomial S) (L.Bf J) (Polynomial.X ^ 9) ∧
      (g.comp f).tensorMap = g.tensorMap.comp f.tensorMap ∧
      (g.comp f).tensorMap ≠ RingHom.id (L.Bf J) := by
  obtain ⟨U, _, _, _, ht⟩ := toric_minus_setup
  let L := U.toAmbient
  have hh : algebraMap S (Polynomial S) h = Polynomial.C Polynomial.X - 1 := by
    change Polynomial.C (Polynomial.X - 1 : S) = _
    rw [map_sub, map_one]
  have hC : sw326_24_cube (Polynomial.C Polynomial.X) = Polynomial.C Polynomial.X :=
    sw326_24_cube.commutes Polynomial.X
  obtain ⟨f, hf⟩ := sw326_24_cube_map L ht (Polynomial.X + 1)
    (Polynomial.X + Polynomial.C Polynomial.X) (Polynomial.X ^ 2 - Polynomial.X + 1)
    (-(Polynomial.X ^ 2 - Polynomial.X + 1)) (by
      rw [map_add, map_one, sw326_24_cube_X, hh]; ring)
  obtain ⟨g, hg⟩ := sw326_24_cube_map L ht (Polynomial.X + Polynomial.C Polynomial.X)
    (Polynomial.X + 1) (Polynomial.X ^ 2 - Polynomial.X + 1) 1 (by
      rw [map_add, sw326_24_cube_X, hC, hh]; ring)
  have hfX : f.toRingHom Polynomial.X = Polynomial.X ^ 3 :=
    (RingHom.congr_fun hf _).trans sw326_24_cube_X
  have hgX : g.toRingHom Polynomial.X = Polynomial.X ^ 3 :=
    (RingHom.congr_fun hg _).trans sw326_24_cube_X
  have hval : (g.tensorMap.comp f.tensorMap)
      (algebraMap (Polynomial S) (L.Bf (Ideal.span {Polynomial.X + 1})) Polynomial.X) =
        algebraMap (Polynomial S) (L.Bf (Ideal.span {Polynomial.X + 1})) (Polynomial.X ^ 9) := by
    rw [RingHom.comp_apply, f.tensorMap_algebraMap, g.tensorMap_algebraMap, hfX, map_pow, hgX,
      ← pow_mul]
  refine ⟨L, _, _, f, g, rfl, rfl, ?_, hfX, hgX, hval, g.tensorMap_comp f, fun hid => ?_⟩
  · intro hle
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hle (Ideal.mem_span_singleton_self _))
    have he := congrArg (Polynomial.evalRingHom (-Polynomial.X : S)) hc
    simp only [map_add, map_mul, map_one, Polynomial.coe_evalRingHom, Polynomial.eval_X,
      Polynomial.eval_C, neg_add_cancel, zero_mul] at he
    have he' := congrArg (Polynomial.eval (0 : ℤ)) he
    simp only [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_zero, neg_zero, zero_add, one_ne_zero] at he'
  · rw [g.tensorMap_comp f] at hid
    have hX := hval.symm.trans (RingHom.congr_fun hid _)
    have hloc := congrArg (L.multiplication (Ideal.span {Polynomial.X + 1})) hX
    rw [RingHom.id_apply, AlgHom.commutes, AlgHom.commutes] at hloc
    have hdeg := congrArg Polynomial.natDegree (L.algebraMap_adams_injective hloc)
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hdeg
    exact absurd hdeg (by decide)

/-- Paper: Complete Example I.1.2.4.2 and Proposition I.1.2.4.3, pp. 34, 35. Witness for the
factorization of the augmentation. In the toric presentation `P = S[T]`, `T ↦ -1`, of `R = S` the
element `T + 1` lies in `J`, and the augmentation `B → C → R₀` of the uncompleted tensor product
sends the fraction `u = (T² + 1)/[2]_q` to `1`, which is nonzero in `R₀`, and `T` to `-1`. -/
theorem localAugmentationB_witness :
    ∃ (U : Presentation (Polynomial S) S)
      (poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] Polynomial S))
      (hx : Polynomial.X + 1 ∈ U.J),
      let p : Nat.Primes := ⟨2, Nat.prime_two⟩
      let u := U.toAmbient.includeFraction U.J p
        (U.toAmbient.fractionGenerator U.J p (Polynomial.X + 1) hx 0)
      U.ε Polynomial.X = -1 ∧
      algebraMap (Polynomial S) (U.toAmbient.Bf U.J) (Polynomial.C (qInt 2)) * u =
        algebraMap (Polynomial S) (U.toAmbient.Bf U.J) (Polynomial.X ^ 2 + 1) ∧
      U.localAugmentationB poly (algebraMap (Polynomial S) (U.toAmbient.Bf U.J) Polynomial.X) =
        -1 ∧
      U.localAugmentationB poly u = 1 ∧ U.specialAug (U.localRhoB poly u) = 1 ∧
      (1 : S ⧸ level (algebraMap S S h) 1) ≠ 0 := by
  obtain ⟨V, _, hε, _, ht⟩ := toric_minus_setup
  let U := V.toPresentation
  let poly : ∃ n : ℕ, Nonempty (MvPolynomial (Fin n) S ≃ₐ[S] Polynomial S) :=
    ⟨1, ⟨MvPolynomial.uniqueAlgEquiv S (Fin 1)⟩⟩
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hx : Polynomial.X + 1 ∈ U.J := by
    change U.ε (Polynomial.X + 1) = 0
    rw [map_add, map_one, hε, neg_add_cancel]
  have hψ : U.lambda.adams p.val (Polynomial.X + 1) = Polynomial.X ^ 2 + 1 := by
    rw [map_add, ht 2 two_ne_zero, U.special.adams_apply_one two_ne_zero]
  have hu : U.localAugmentationB poly (U.toAmbient.includeFraction U.J p
      (U.toAmbient.fractionGenerator U.J p (Polynomial.X + 1) hx 0)) = 1 := by
    have := sw326_24_hasUniqueDiv_target U
    refine HasUniqueDiv.nsmul_right_injective p.property.ne_zero ?_
    simp only [nsmul_eq_mul]
    rw [sw326_24_prime_mul_augmentation U poly p _ hx, hψ, map_add, map_pow, map_one, hε,
      neg_one_sq, one_add_one_eq_two, mul_one, map_ofNat]
    rfl
  refine ⟨U, poly, hx, hε, ?_, ?_, hu, ?_, ?_⟩
  · exact (sw326_24_qInt_mul_generator U.toAmbient U.J p _ hx).trans (congrArg _ hψ)
  · refine (RingHom.congr_fun (U.localAugmentationB_spec poly) Polynomial.X).trans ?_
    change Ideal.Quotient.mk _ (U.ε Polynomial.X) = -1
    rw [hε, map_neg, map_one]
  · rw [U.localAugmentationB_eq poly] at hu
    exact hu
  · intro h1
    have hm := Ideal.Quotient.eq_zero_iff_mem.mp h1
    rw [level, pow_one] at hm
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hm
    have he := congrArg (Polynomial.eval (1 : ℤ)) hb
    simp only [Algebra.algebraMap_self_apply, h, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_mul, one_ne_zero] at he

end Witnesses

end Masullo.ADII
