module

public import Masullo.PartIV.Chapter2.CrystalCohomologyCriterion
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Masullo.PartIV.Chapter2.FixedVectorRank_Imports

/-! Complete §IV.2.5.3, pp. 425–427. The two degrees and the fixed point calculation. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "bc" => derivedBaseChangeFunctor

open CategoryTheory.Pretriangulated Opposite

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "D[" x "]" => PowerSeries (HeightOneSpectrum.adicCompletionIntegers H (PlaceIndex.w x))
local notation "φ[" x "]" => IntegralModel.localFrobenius G (canonicalLocalGround g (PlaceIndex.liesOver x))
local notation "π[" x "]" => LocalGround.intMap (canonicalLocalGround g (PlaceIndex.liesOver x))
  (canonicalLocalUniformizer (PlaceIndex.v x))

/-- Paper: Complete Theorem IV.2.5.3.1, p. 425. Finiteness through i+2,
without any hypothesis on the higher degrees. -/
@[expose] def finiteThrough {A : Type} [CommRing A] (K : DerivedCategory (ModuleCat.{0} A))
    (i : ℕ) : Prop := ∀ a : ℤ, a ≤ (i : ℤ) + 2 → Module.Finite A (coh K a)

/-- Paper: Complete (IV.2.5.3.4), p. 425. Strict ramified Witt ring W_L(k),
specified by the complete DVR lifting property with algebraically closed
residue field and a lift of Q-Frobenius fixing the coefficients. -/
structure WittDVR (v : HeightOneSpectrum (𝓞 F)) where
  W : Type
  [comm : CommRing W]
  [domain : IsDomain W]
  [dvr : IsDiscreteValuationRing W]
  coeff : v.adicCompletionIntegers F →+* W
  faithful : Function.Injective coeff
  uniformizer : Ideal.span {coeff (canonicalLocalUniformizer v)} = IsLocalRing.maximalIdeal W
  complete : IsAdicComplete (IsLocalRing.maximalIdeal W) W
  closed : IsAlgClosed (IsLocalRing.ResidueField W)
  varphi : W ≃+* W
  fixes (a) : varphi (coeff a) = coeff a
  liftQ (z) : IsLocalRing.residue W (varphi z) = IsLocalRing.residue W z ^ v.asIdeal.absNorm

attribute [instance] WittDVR.comm WittDVR.domain WittDVR.dvr

section Periods
variable (x : PlaceIndex F H)

/-- Paper: Complete (IV.2.5.3.4), p. 425. A presentation of the geometric
period rings. P is a strict π-adic lift of the tilt integers, with Fontaine
quotient, and W lifts their fraction field. At the origin θη is the given
embedding. At the first division point θu acts by σ⁻¹ on coefficients. -/
structure WittPeriod extends WittDVR x.v where
  P : Type
  [ringP : CommRing P]
  [domainP : IsDomain P]
  inc : P →+* W
  inj : Function.Injective inc
  base : x.v.adicCompletionIntegers F →+* P
  extendsBase : inc.comp base = coeff
  frob : P ≃+* P
  commute (z) : inc (frob z) = varphi (inc z)
  completeP : IsAdicComplete (Ideal.span {base (canonicalLocalUniformizer x.v)}) P
  C : Type
  [normed : NontriviallyNormedField C]
  [completeC : CompleteSpace C]
  [algClosedC : IsAlgClosed C]
  embed : AlgebraicClosure (x.w.adicCompletion H) →+* C
  dense : DenseRange embed
  topology : Topology.IsEmbedding (embed.comp (algebraMap (x.w.adicCompletion H) _))
  OC : Type
  [ringC : CommRing OC]
  [domC : IsDomain OC]
  integers : OC →+* C
  faithfulOC : Function.Injective integers
  unitBall : Set.range integers = {z | norm z ≤ 1}
  theta : P →+* OC
  surj : Function.Surjective theta
  xi : P
  kernel : RingHom.ker theta = Ideal.span {xi}
  u : D[x] →+* P
  eta : D[x] →+* P
  untwist : u = frob.symm.toRingHom.comp eta
  equivariant : u.comp φ[x] = frob.toRingHom.comp u
  coefficients (a) : u (PowerSeries.C ((canonicalLocalGround g x.liesOver).intMap a)) = base a
  specializes (a : x.w.adicCompletionIntegers H) :
    integers (theta (eta (PowerSeries.C a))) = embed (algebraMap (x.w.adicCompletion H) _ a)
  origin : theta (eta PowerSeries.X) = 0
  primitive : theta (u PowerSeries.X) ≠ 0
  tilt :
    let I := Ideal.span {theta (base (canonicalLocalUniformizer x.v))}
    let q := Ideal.Quotient.mk I
    let seq (z : P) (n : ℕ) := q (theta ((frob.symm ^ n) z))
    (∀ z, (∀ n, seq z n = 0) ↔ z ∈ Ideal.span {base (canonicalLocalUniformizer x.v)}) ∧
    ∀ a : ℕ → OC ⧸ I, (∀ n, a (n+1) ^ x.v.asIdeal.absNorm = a n) ↔ ∃ z, seq z = a
  division : Ideal.span {u (G.localDivisionFactor x.v x.w 1)} = Ideal.span {xi}
  integralTilt : RingHom.ker ((IsLocalRing.residue W).comp inc) =
    Ideal.span {base (canonicalLocalUniformizer x.v)}
  tiltValuation (z : IsLocalRing.ResidueField W) :
    z ∈ Set.range ((IsLocalRing.residue W).comp inc) ∨
    z⁻¹ ∈ Set.range ((IsLocalRing.residue W).comp inc)
  positive : IsLocalRing.residue W (inc xi) ≠ 0 ∧
    (IsLocalRing.residue W (inc xi))⁻¹ ∉ Set.range ((IsLocalRing.residue W).comp inc)
  invert (z : IsLocalRing.ResidueField W) :
    ∃ n : ℕ, z * IsLocalRing.residue W (inc xi) ^ n ∈ Set.range ((IsLocalRing.residue W).comp inc)
  modPi : RingHom.ker (((IsLocalRing.residue W).comp inc).comp u) =
    Ideal.span {(PowerSeries.C π[x] : D[x])}

attribute [instance] WittPeriod.ringP WittPeriod.domainP WittPeriod.ringC WittPeriod.domC

variable (A : WittPeriod G x)

section

private theorem principalQuotientMap_bijective {R B : Type*} [CommRing R] [CommRing B]
    [IsDomain B] (f : R →+* B) (p : R) (hp : f p ≠ 0)
    (hker : ∀ a, f p ∣ f a → p ∣ a) (hdense : ∀ b, ∃ a, f p ∣ f a - b)
    (n : ℕ) (hf : Ideal.span {p} ^ n ≤ (Ideal.span {f p} ^ n).comap f) :
    Function.Bijective (Ideal.quotientMap (Ideal.span {f p} ^ n) f hf) := by
  let I : Ideal R := Ideal.span {p}
  let J : Ideal B := Ideal.span {f p}
  let q := Ideal.quotientMap (J ^ n) f hf
  have hdiv (m : ℕ) (a : R) : (f p) ^ m ∣ f a ↔ p ^ m ∣ a := by
    refine ⟨?_, fun h => by simpa only [map_pow] using map_dvd f h⟩
    induction m generalizing a with
    | zero => simp only [pow_zero, one_dvd, implies_true]
    | succ m ih =>
      intro h
      obtain ⟨b, rfl⟩ := hker a ((dvd_pow_self _ (Nat.succ_ne_zero m)).trans h)
      obtain ⟨z, hz⟩ := h
      rw [map_mul, pow_succ', mul_assoc] at hz
      obtain ⟨d, hd⟩ := ih b ⟨z, mul_left_cancel₀ hp hz⟩
      exact ⟨d, by rw [hd, pow_succ', mul_assoc]⟩
  have hd (m : ℕ) (b : B) : ∃ a, (f p) ^ m ∣ f a - b := by
    induction m generalizing b with
    | zero => exact ⟨0, by simp only [pow_zero, one_dvd]⟩
    | succ m ih =>
      obtain ⟨a, d, h⟩ := hdense b
      obtain ⟨t, z, hz⟩ := ih (-d)
      refine ⟨a + p * t, z, ?_⟩
      rw [map_add, map_mul, add_comm (f a), add_sub_assoc, h, ← mul_add,
        ← sub_neg_eq_add, hz, pow_succ', mul_assoc]
  constructor
  · intro x y h
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [show q _ = Ideal.Quotient.mk (J ^ n) (f a) from rfl,
      show q _ = Ideal.Quotient.mk (J ^ n) (f b) from rfl,
      Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← map_sub] at h
    rw [Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact (hdiv n (a - b)).mp h
  · intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := hd n b
    refine ⟨Ideal.Quotient.mk (I ^ n) a, ?_⟩
    change Ideal.Quotient.mk (J ^ n) (f a) = _
    rwa [Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

private theorem principalCompletionEquiv {R B : Type*} [CommRing R] [CommRing B] [IsDomain B]
    (f : R →+* B) (p : R) (hp : f p ≠ 0)
    [IsAdicComplete (Ideal.span {f p}) B]
    (hker : ∀ a, f p ∣ f a → p ∣ a)
    (hdense : ∀ b, ∃ a, f p ∣ f a - b) :
    ∃ e : AdicCompletion (Ideal.span {p}) R ≃+* B,
      ∀ a, e (AdicCompletion.of (Ideal.span {p}) R a) = f a := by
  let I : Ideal R := Ideal.span {p}
  let J : Ideal B := Ideal.span {f p}
  have hm (n : ℕ) : I ^ n ≤ (J ^ n).comap f := by
    apply Ideal.map_le_iff_le_comap.mp
    simp only [Ideal.map_pow, I, J, Ideal.map_span, Set.image_singleton, le_refl]
  let q (n : ℕ) := Ideal.quotientMap (J ^ n) f (hm n)
  have hb (n : ℕ) : Function.Bijective (q n) :=
    principalQuotientMap_bijective f p hp hker hdense n (hm n)
  let e (n : ℕ) := RingEquiv.ofBijective (q n) (hb n)
  let r (n : ℕ) := (e n).symm.toRingHom.comp (Ideal.Quotient.mk (J ^ n))
  have hr {m n : ℕ} (h : m ≤ n) : (Ideal.Quotient.factorPow I h).comp (r n) = r m := by
    ext b
    obtain ⟨a, ha⟩ := (hb n).2 (Ideal.Quotient.mk (J ^ n) b)
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
    have ht : Ideal.Quotient.mk (J ^ n) (f t) = Ideal.Quotient.mk (J ^ n) b := ha
    have ht' := congrArg (Ideal.Quotient.factorPow J h) ht
    change Ideal.Quotient.mk (J ^ m) (f t) = Ideal.Quotient.mk (J ^ m) b at ht'
    have hrn : r n b = Ideal.Quotient.mk (I ^ n) t := (e n).symm_apply_eq.mpr ht.symm
    have hrm : r m b = Ideal.Quotient.mk (I ^ m) t := (e m).symm_apply_eq.mpr ht'.symm
    rw [RingHom.comp_apply, hrn, hrm]
    rfl
  let L := AdicCompletion.liftRingHom I r (fun h => hr h)
  have hL (n : ℕ) (b : B) : AdicCompletion.evalₐ I n (L b) = r n b :=
    AdicCompletion.evalₐ_liftRingHom _ _ _ _ _
  have hLf (a : R) : L (f a) = AdicCompletion.of I R a := by
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [hL, AdicCompletion.evalₐ_of]
    exact (e n).symm_apply_apply (Ideal.Quotient.mk (I ^ n) a)
  have hcomp {m n : ℕ} (h : m ≤ n) (x : AdicCompletion I R) :
      Ideal.Quotient.factorPow I h (AdicCompletion.evalₐ I n x) =
        AdicCompletion.evalₐ I m x := by
    obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I R x
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
    exact AdicCompletion.Ideal.mk_eq_mk I h a
  let s (n : ℕ) := (e n).toRingHom.comp (AdicCompletion.evalₐ I n).toRingHom
  have hs {m n : ℕ} (h : m ≤ n) : (Ideal.Quotient.factorPow J h).comp (s n) = s m := by
    ext x
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
    have ha' := hcomp h x
    rw [← ha] at ha'
    change Ideal.Quotient.mk (I ^ m) a = _ at ha'
    change Ideal.Quotient.factorPow J h (e n (AdicCompletion.evalₐ I n x)) =
      e m (AdicCompletion.evalₐ I m x)
    rw [← ha, ← ha']
    rfl
  let M := AdicCompletion.liftRingHom J s (fun h => hs h)
  have hM (n : ℕ) (x : AdicCompletion I R) : AdicCompletion.evalₐ J n (M x) = s n x :=
    AdicCompletion.evalₐ_liftRingHom _ _ _ _ _
  have hbij : Function.Bijective L := by
    constructor
    · intro b d h
      apply (AdicCompletion.ofAlgEquiv J).injective
      apply AdicCompletion.ext_evalₐ
      intro n
      simp only [AdicCompletion.ofAlgEquiv_apply, AdicCompletion.evalₐ_of]
      exact (e n).symm.injective ((hL n b).symm.trans ((congrArg _ h).trans (hL n d)))
    · intro x
      refine ⟨(AdicCompletion.ofAlgEquiv J).symm (M x), ?_⟩
      apply AdicCompletion.ext_evalₐ
      intro n
      rw [hL]
      change (e n).symm (Ideal.Quotient.mk (J ^ n) ((AdicCompletion.ofAlgEquiv J).symm (M x))) = _
      rw [AdicCompletion.mk_ofAlgEquiv_symm, hM]
      exact (e n).symm_apply_apply _
  exact ⟨(RingEquiv.ofBijective L hbij).symm, fun a =>
    (RingEquiv.ofBijective L hbij).symm_apply_eq.mpr (hLf a).symm⟩

end

/-- Paper: Complete (IV.2.5.3.4), p. 425. W is the completed localization,
with the isomorphism compatible with the original P-map. -/
theorem witt_completion :
    let f := algebraMap A.P (Localization.Away A.xi)
    let I := Ideal.span {f (A.base (canonicalLocalUniformizer x.v))}
    ∃ e : AdicCompletion I (Localization.Away A.xi) ≃+* A.W,
      ∀ a, e (AdicCompletion.of I _ (f a)) = A.inc a := by
  dsimp only
  let R := Localization.Away A.xi
  let p := A.base (canonicalLocalUniformizer x.v)
  let t := A.coeff (canonicalLocalUniformizer x.v)
  let f := algebraMap A.P R
  let q := IsLocalRing.residue A.W
  have ht : A.inc p = t := DFunLike.congr_fun A.extendsBase _
  let j : R →+* A.W := IsLocalization.Away.lift A.xi
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp A.positive.1)
  have hj (a : A.P) : j (f a) = A.inc a := IsLocalization.Away.lift_eq _ _ _
  have hpt : j (f p) = t := (hj p).trans ht
  have hq (a : A.P) : q (A.inc a) = 0 ↔ p ∣ a := by
    change a ∈ RingHom.ker (q.comp A.inc) ↔ p ∣ a
    rw [A.integralTilt, Ideal.mem_span_singleton]
  have hqt (a : A.W) : q a = 0 ↔ t ∣ a := by
    change a ∈ RingHom.ker q ↔ t ∣ a
    rw [IsLocalRing.ker_residue, ← A.uniformizer, Ideal.mem_span_singleton]
  have hcomplete : IsAdicComplete (Ideal.span {j (f p)}) A.W := by
    rw [hpt, A.uniformizer]
    exact A.complete
  have hn : j (f p) ≠ 0 := by
    rw [hpt]
    exact fun h => (canonicalLocalUniformizer_irreducible x.v).ne_zero (A.faithful (h.trans (map_zero _).symm))
  have hu (n : ℕ) : IsUnit (f A.xi ^ n) := IsLocalization.Away.algebraMap_pow_isUnit A.xi n
  refine (principalCompletionEquiv j (f p) hn (fun b hb => ?_) (fun b => ?_)).imp ?_
  · obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj A.xi b
    have hzero : q (j b) = 0 := (hqt _).mpr (hpt ▸ hb)
    have he := congrArg (q.comp j) ha
    change q (j (b * f A.xi ^ n)) = q (j (f a)) at he
    simp only [map_mul, map_pow, hj, hzero, zero_mul] at he
    obtain ⟨d, rfl⟩ := (hq a).mp he.symm
    change b * f A.xi ^ n = f (p * d) at ha
    rw [map_mul] at ha
    exact (hu n).dvd_mul_right.mp (ha.symm ▸ dvd_mul_right (f p) (f d))
  · obtain ⟨n, a, ha⟩ := A.invert (q b)
    let u := (hu n).unit
    refine ⟨f a * ↑u⁻¹, ?_⟩
    rw [hpt, ← hqt, map_sub, sub_eq_zero]
    apply mul_right_cancel₀ (pow_ne_zero n A.positive.1)
    have hunit : q (j (u : R)) = q (A.inc A.xi) ^ n := by
      rw [IsUnit.unit_spec, map_pow, map_pow, hj]
    calc
      q (j (f a * ↑u⁻¹)) * q (A.inc A.xi) ^ n
          = q (j (f a)) := by
              rw [← hunit, ← map_mul, ← map_mul, mul_assoc, Units.inv_mul, mul_one]
      _ = q b * q (A.inc A.xi) ^ n := (congrArg q (hj a)).trans ha
  · rintro e he
    exact fun a => (he (f a)).trans (hj a)

section

private theorem flat_of_principal_residue_kernel {R B : Type*}
    [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing B] [IsDomain B] [IsLocalRing B] (f : R →+* B) (p : R)
    (hp : f p ≠ 0)
    (hk : RingHom.ker ((IsLocalRing.residue B).comp f) = Ideal.span {p}) :
    f.Flat := by
  let P : Ideal R := Ideal.span {p}
  have hk' : RingHom.ker ((IsLocalRing.residue B).comp f) = P := hk
  have hprime : P.IsPrime := hk' ▸ RingHom.ker_isPrime _
  let L := Localization.AtPrime P
  let j : L →+* B := IsLocalization.lift (g := f) (fun a : P.primeCompl => by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    intro ha
    have hmem : (a : R) ∈ RingHom.ker ((IsLocalRing.residue B).comp f) := ha
    rw [hk'] at hmem
    exact a.property hmem)
  have hj : j.comp (algebraMap R L) = f := IsLocalization.lift_comp _
  have hpi : j (algebraMap R L p) = f p := DFunLike.congr_fun hj p
  have hm : IsLocalRing.maximalIdeal L = Ideal.span {algebraMap R L p} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P]
    simp only [P, Ideal.map_span, Set.image_singleton]
  have hne : IsLocalRing.maximalIdeal L ≠ ⊥ := by
    intro h
    have hmem : algebraMap R L p ∈ IsLocalRing.maximalIdeal L :=
      hm.symm ▸ Ideal.subset_span (Set.mem_singleton _)
    rw [h, Ideal.mem_bot] at hmem
    exact hp (hpi.symm.trans ((congrArg j hmem).trans (map_zero j)))
  have hfield : ¬IsField L := IsLocalRing.isField_iff_maximalIdeal_eq.not.mpr hne
  have hdvr : IsDiscreteValuationRing L := ((IsDiscreteValuationRing.TFAE L hfield).out 5 1).mp
    (hm.symm ▸ (inferInstance : (Ideal.span {algebraMap R L p}).IsPrincipal))
  have hir := (IsDiscreteValuationRing.irreducible_iff_uniformizer (algebraMap R L p)).mpr hm
  have hinj : Function.Injective j := by
    rw [RingHom.injective_iff_ker_eq_bot]
    apply le_antisymm ?_ bot_le
    intro a ha
    rw [RingHom.mem_ker] at ha
    change a = 0
    by_contra h
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h hir
    rw [hu, map_mul, map_pow, hpi] at ha
    exact (mul_ne_zero ((Units.isUnit u).map j).ne_zero (pow_ne_zero n hp)) ha
  have hjflat : j.Flat := by
    let : Algebra L B := j.toAlgebra
    have : Module.IsTorsionFree L B := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
    exact RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat L B)
  rw [← hj]
  exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat L P.primeCompl)) hjflat

end

/-- Paper: Complete Lemma IV.2.5.3.2, p. 426. The extension D → W is flat. -/
theorem witt_flat : (A.inc.comp A.u).Flat := by
  refine flat_of_principal_residue_kernel (A.inc.comp A.u) (PowerSeries.C π[x]) ?_ ?_
  · rw [RingHom.comp_apply, A.coefficients]
    have h := DFunLike.congr_fun A.extendsBase (canonicalLocalUniformizer x.v)
    change A.inc (A.base (canonicalLocalUniformizer x.v)) =
      A.coeff (canonicalLocalUniformizer x.v) at h
    rw [h]
    exact fun h0 => (canonicalLocalUniformizer_irreducible x.v).ne_zero
      (A.faithful (h0.trans (map_zero _).symm))
  · rw [← RingHom.comp_assoc]
    exact A.modPi

/-- Paper: Complete (IV.2.5.3.4), p. 425. K_C, completed at (ϖ,ξ) after
base change along u = φ⁻¹η. -/
@[expose] def geometricComplex (K : DerivedCategory (ModuleCat.{0} S)) :
    DerivedCategory (ModuleCat.{0} A.P) :=
  DerivedCategory.Q.obj (derivedPairCompletion (A.base (canonicalLocalUniformizer x.v)) A.xi
    (DerivedCategory.Q.objPreimage ((bc (A.u.comp (localDiscMap x.w))).obj K)))

/-- Paper: Complete (IV.2.5.3.4), p. 425. W-linear model of J_C. Passing
to W before the final completion has the same quotients modulo every ϖⁿ. -/
@[expose] def geometricLaurent (K : DerivedCategory (ModuleCat.{0} S)) :
    DerivedCategory (ModuleCat.{0} A.W) :=
  DerivedCategory.Q.obj (derivedElemCompletion (A.coeff (canonicalLocalUniformizer x.v))
    (DerivedCategory.Q.objPreimage ((bc A.inc).obj (geometricComplex G x A K))))

/-- Paper: Complete (IV.2.5.3.4), p. 425. Comparison with the literal order
of operations, first invert ξ, then complete at π. -/
theorem geometricLaurent_eq (K : DerivedCategory (ModuleCat.{0} S)) :
    Nonempty ((ModuleCat.restrictScalars A.inc).mapDerivedCategory.obj
      (geometricLaurent G x A K) ≅ laurentComplex (A.base (canonicalLocalUniformizer x.v))
        A.xi (geometricComplex G x A K)) := by sorry

end Periods

section Extensions

/-- Paper: Complete (IV.2.5.3.5), p. 426. Linearization along the indicated
ring map, with the tensor factor on the left. -/
def linearizeCoh {A B M N : Type} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module B N] {f : A →+* B} (u : M →ₛₗ[f] N) :
    PullbackModule f M →ₗ[B] N :=
  PullbackModule.liftSemi f (RingHom.id B) u

/-- The linearization of a semilinear map agrees with it on the base change generators. -/
theorem linearizeCoh_one {A B M N : Type} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module B N] {f : A →+* B} (u : M →ₛₗ[f] N) (m : M) :
    linearizeCoh u (PullbackModule.tmul f 1 m) = u m := by
  rw [linearizeCoh, PullbackModule.liftSemi_tmul, map_one, one_smul]

variable (x : PlaceIndex F H) (A : WittPeriod G x)

section

open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.DerivedExtensionScalars StacksDraft.TorAmplitude

private theorem discGlobalDimension : ringGlobalDimension S ≤ 2 := by
  have h₁ : ringKrullDim (𝓞 H) = 1 := by
    refine le_antisymm ?_ (le_of_not_gt fun h => ?_)
    · exact Ring.krullDimLE_iff.mp (Ring.krullDimLE_one_iff_of_noZeroDivisors.mpr
        fun _ hI hp => Ring.DimensionLEOne.maximalOfPrime hI hp)
    · have hlt : ringKrullDim (𝓞 H) < (0 : ℕ) + 1 := by simpa only [Nat.cast_zero, zero_add] using h
      have hdim : Ring.KrullDimLE 0 (𝓞 H) :=
        Ring.krullDimLE_iff.mpr (ENat.WithBot.lt_add_one_iff.mp hlt)
      exact NumberField.RingOfIntegers.not_isField H Ring.KrullDimLE.isField_of_isDomain
  have h₂ : ringKrullDim S = (2 : ℕ) := by
    rw [PowerSeries.ringKrullDim_of_isNoetherianRing, h₁]
    norm_num
  have hreg : IsRegularRing S ∧ ringKrullDim S = (2 : ℕ) := ⟨inferInstance, h₂⟩
  have hglobal : ringGlobalDimension S = (2 : ℕ) :=
    ((Stacks.RegularRing.GlobalDimension.solution (R := S) 2).out 1 2).mpr hreg
  exact hglobal.le

private theorem tensor_isStrictlyGE_add {R : Type} [CommRing R]
    (K L : CochainComplex (ModuleCat.{0} R) ℤ) (m n : ℤ)
    [K.IsStrictlyGE m] [L.IsStrictlyGE n] : (K ⊗ L).IsStrictlyGE (m + n) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  apply (IsZero.iff_id_eq_zero _).mpr
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro a b hab
  have hab' : a + b = i := hab
  have hz : IsZero ((tensorLeft (K.X a)).obj (L.X b)) := by
    by_cases ha : a < m
    · exact (tensorRight (L.X b)).map_isZero (K.isZero_of_isStrictlyGE m a ha)
    · exact (tensorLeft (K.X a)).map_isZero (L.isZero_of_isStrictlyGE n b (by omega))
  exact hz.eq_of_src _ _

private theorem baseChange_isGE_sub_two {R B : Type} [CommRing R] [CommRing B]
    (hR : ringGlobalDimension R ≤ 2) (f : R →+* B)
    (X : DerivedCategory (ModuleCat.{0} R)) (n : ℤ) (hX : X.IsGE n) :
    ((bc f).obj X).IsGE (n - 2) := by
  obtain ⟨P, hP, ⟨eP⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative X
  have hPge : P.IsGE n := (DerivedCategory.isGE_Q_obj_iff P n).mp
    (DerivedCategory.TStructure.t.isGE_of_iso eP.symm n)
  let N := (ModuleCat.restrictScalars f).obj (ModuleCat.of B B)
  obtain ⟨F, hFge, hFle, hFproj, ⟨eF⟩⟩ := exists_projResComplex_isStrictlyGE R 2 hR N
  have hFflat (i : ℤ) : Module.Flat R (F.X i) := by
    have := hFproj i
    have := ModuleCat.projective_of_module_projective (F.X i)
    exact Module.Flat.of_projective
  have hFK : F.KFlat := CochainComplex.KFlat.kFlat_of_flat F 0
  let L := (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj N
  let eF' : HomotopyEquiv F (ProjectiveResolution.of N).cochainComplex := eF
  let ε : F ⟶ L := eF'.hom ≫ (ProjectiveResolution.of N).π'
  have hπ : QuasiIso (ProjectiveResolution.of N).π' := inferInstance
  have hε : QuasiIso ε :=
    quasiIso_comp (hφ := eF'.quasiIso_hom) (hφ' := hπ) _ _
  let u := (tensorLeft P).map ε
  let t := (tensorRight F).map (P.πTruncGE n)
  have hu : QuasiIso u := quasiIso_tensorLeft_map P hP ε
  have ht : QuasiIso t := quasiIso_tensorRight_map hFK (P.πTruncGE n)
  have hGF : (P.truncGE n ⊗ F).IsStrictlyGE (n - 2) :=
    tensor_isStrictlyGE_add (P.truncGE n) F n (-2)
  let α : tensorLeft N ≅ ModuleCat.extendScalars f ⋙ ModuleCat.restrictScalars f :=
    NatIso.ofComponents (fun M => Iso.refl _) fun _ => rfl
  let E := ((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  let eE : ((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj E ≅ P ⊗ L :=
    (NatIso.mapHomologicalComplex α (ComplexShape.up ℤ)).symm.app P ≪≫
      (NatIso.mapHomologicalComplex (BraidedCategory.tensorLeftIsoTensorRight N)
        (ComplexShape.up ℤ)).app P ≪≫ (termwiseTensorSingleIso N).app P
  have hqGF : (DerivedCategory.Q.obj ((tensorRight F).obj (P.truncGE n))).IsGE (n - 2) := by
    change (DerivedCategory.Q.obj (P.truncGE n ⊗ F)).IsGE (n - 2)
    infer_instance
  have hrest : ((ModuleCat.restrictScalars f).mapDerivedCategory.obj
      (DerivedCategory.Q.obj E)).IsGE (n - 2) :=
    DerivedCategory.TStructure.t.isGE_of_iso
      ((asIso (DerivedCategory.Q.map t)).symm ≪≫ asIso (DerivedCategory.Q.map u) ≪≫
        DerivedCategory.Q.mapIso eE.symm ≪≫
        ((ModuleCat.restrictScalars f).mapDerivedCategoryFactors.app E).symm) (n - 2)
  have hE : (DerivedCategory.Q.obj E).IsGE (n - 2) := by
    rw [DerivedCategory.isGE_iff] at hrest ⊢
    intro j hj
    let U := ModuleCat.restrictScalars f
    have hz := ((U.mapDerivedCategoryHomologyIso j).app (DerivedCategory.Q.obj E)).isZero_iff.mp
      (hrest j hj)
    apply (IsZero.iff_id_eq_zero _).mpr
    apply U.map_injective
    rw [U.map_id, U.map_zero]
    exact (IsZero.iff_id_eq_zero _).mp hz
  let D := derivedExtensionScalarsGeneral.{0, 0, 0} f
  have hcomparison : IsIso (D.comparison.app P) := D.comparison_isIso_of_kFlat P hP
  have hE' : ((extensionOfScalarsComplexGeneral.{0, 0, 0} f).obj P).IsGE (n - 2) := hE
  exact DerivedCategory.TStructure.t.isGE_of_iso
    ((asIso (D.comparison.app P)).symm ≪≫ D.functor.mapIso eP) (n - 2)

end

/-- Paper: Complete Lemma IV.2.5.3.2, p. 426. The perfect truncation and
the lower bound on the tail after any derived tensor with an S-algebra. -/
theorem perfect_truncation (K : DerivedCategory (ModuleCat.{0} S))
    (i : ℕ) (hb : ∃ b, (DerivedCategory.TStructure.t (C := ModuleCat.{0} S)).IsGE K b)
    (hf : finiteThrough (A := S) K i) :
    let t := DerivedCategory.TStructure.t (C := ModuleCat.{0} S)
    StacksDraft.Perfect.IsPerfect ((t.truncLT ((i : ℤ) + 3)).obj K) ∧
      ∀ (B : Type) [CommRing B] (f : S →+* B),
        (DerivedCategory.TStructure.t (C := ModuleCat.{0} B)).IsGE
          ((bc f).obj ((t.truncGE ((i : ℤ) + 3)).obj K)) ((i : ℤ) + 1) := by
  let t := DerivedCategory.TStructure.t (C := ModuleCat.{0} S)
  let j : ℤ := (i : ℤ) + 3
  let L := (t.truncLT j).obj K
  have hLE : L.IsLE (j - 1) := inferInstance
  refine ⟨?_, ?_⟩
  · refine ((StacksDraft.Perfect.isPerfectModule_iff_finite_and_isPerfect_iff_bounded_finiteCohomology
      (R := S)).2 L).mpr ⟨?_, ⟨j - 1, hLE⟩, ?_⟩
    · obtain ⟨b, hb⟩ := hb
      refine ⟨b, (DerivedCategory.isGE_iff _ _).mpr fun a ha => ?_⟩
      by_cases haj : a < j
      · exact ((DerivedCategory.truncLTCompHomologyFunctorIso j a haj).app K).isZero_iff.mpr
          ((DerivedCategory.isGE_iff _ _).mp hb a ha)
      · exact DerivedCategory.isZero_of_isLE L (j - 1) a (by omega)
    · intro a
      by_cases haj : a < j
      · have hfin : Module.Finite S ((DerivedCategory.homologyFunctor (ModuleCat.{0} S) a).obj K) :=
          hf a (by dsimp only [j] at haj; omega)
        exact Module.Finite.equiv
          ((DerivedCategory.truncLTCompHomologyFunctorIso j a haj).app K).symm.toLinearEquiv
      · have := ModuleCat.isZero_iff_subsingleton.mp
          (DerivedCategory.isZero_of_isLE L (j - 1) a (by omega))
        exact Module.Finite.of_finite
  · intro B _ f
    have hT : ((t.truncGE j).obj K).IsGE j := inferInstance
    have h := baseChange_isGE_sub_two (discGlobalDimension (H := H)) f _ j hT
    have hj : j - 2 = (i : ℤ) + 1 := by dsimp only [j]; omega
    exact hj ▸ h

/-- Paper: Complete (IV.2.5.3.6), p. 426. The tail tower. At n fix the
reduction modulo ϖ^(n+1), take the derived limit over powers of ξ and
localize. Only then take the outer derived limit, by its Milnor fibre. -/
@[expose] def periodTail (T : DerivedCategory (ModuleCat.{0} S)) :
    DerivedCategory (ModuleCat.{0} A.P) :=
  let π := A.base (canonicalLocalUniformizer x.v)
  let U := DerivedCategory.Q.objPreimage ((bc (A.u.comp (localDiscMap x.w))).obj T)
  let r := algebraMap A.P (Localization.Away A.xi)
  let L := (ModuleCat.extendScalars r ⋙ ModuleCat.restrictScalars r).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let Y (n : ℕ) := L.obj (derivedElemCompletion A.xi (derivedElemStage π U n))
  let d (n : ℕ) : Y (n+1) ⟶ Y n :=
    L.map (derivedElemCompletionMapF A.xi (derivedElemStep π U n))
  DerivedCategory.Q.obj (CochainComplex.mappingCocone
    (Limits.Pi.lift fun n => Limits.Pi.π Y n - Limits.Pi.π Y (n+1) ≫ d n))

/-- Paper: Complete (IV.2.5.3.6), p. 426. The contribution of τ≥i+3 to J_C
is the iterated limit and has no cohomology below i+1. -/
theorem periodTail_bound (K : DerivedCategory (ModuleCat.{0} S))
    (i : ℕ) :
    let T := ((DerivedCategory.TStructure.t (C := ModuleCat.{0} S)).truncGE ((i : ℤ)+3)).obj K
    Nonempty ((ModuleCat.restrictScalars A.inc).mapDerivedCategory.obj
      (geometricLaurent G x A T) ≅ periodTail G x A T) ∧
      (DerivedCategory.TStructure.t (C := ModuleCat.{0} A.P)).IsGE
        (periodTail G x A T) ((i : ℤ)+1) := by sorry

/-- Paper: Complete (IV.2.5.3.5), p. 426. Natural map D ⊗ Hᵃ(K) → Hᵃ(K_w). -/
def localScalarMap (U₀ : DerivedCategory (ModuleCat.{0} S)) (a : ℤ) :
    PullbackModule (localDiscMap x.w) (coh (A := S) U₀ a) →ₗ[D[x]]
      coh (A := D[x]) (localCompletion (g := g) x U₀) a :=
  linearizeCoh (cohomologyUnit (K := U₀) (J := localCompletion (g := g) x U₀)
    (localDiscMap x.w) (toLocalCompletion (g := g) x U₀) a)

section LocalCompletionRange

open CategoryTheory.Limits CountableMilnorTower CochainComplex

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

variable {A : Type} [CommRing A]

private theorem rangeIso_of_ge (T : Triangle (DerivedCategory (ModuleCat.{0} A)))
    (h : T ∈ distTriang _) (b i : ℤ) (hi : i < b) (hz : T.obj₃.IsGE b) :
    IsIso ((DerivedCategory.homologyFunctor _ i).map T.mor₁) := by
  have : Epi ((DerivedCategory.homologyFunctor _ i).map T.mor₁) := by
    rw [DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ h i]
    exact (DerivedCategory.isZero_of_isGE T.obj₃ b i hi).eq_of_tgt _ _
  have : Mono ((DerivedCategory.homologyFunctor _ i).map T.mor₁) := by
    rw [DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ h (i - 1) i (by omega)]
    exact (DerivedCategory.isZero_of_isGE T.obj₃ b (i - 1) (by omega)).eq_of_src _ _
  exact isIso_of_mono_of_epi _

private theorem rangeIso_iff {K L : CochainComplex (ModuleCat.{0} A) ℤ}
    (f : K ⟶ L) (i : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor _ i).map (DerivedCategory.Q.map f)) ↔
      QuasiIsoAt f i := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors _ i) f

-- As in LubinTateCohomology, the quotient of the cone tower by the target
-- tower is the shifted source tower. A lower bound on its Milnor fibre
-- suffices to control the inclusion in the degrees of interest.
private theorem coneTower_exact
    {X Y : ℕ → CochainComplex (ModuleCat.{0} A) ℤ}
    (dx : ∀ n, X (n + 1) ⟶ X n) (dy : ∀ n, Y (n + 1) ⟶ Y n)
    (u : ∀ n, X n ⟶ Y n) (hu : ∀ n, u (n + 1) ≫ dy n = dx n ≫ u n)
    (dz : ∀ n, mappingCone (u (n + 1)) ⟶ mappingCone (u n))
    (b : ℤ) (hdz : ∀ n, dz n = mappingCone.map _ _ (dx n) (dy n) (hu n)) :
    let T := Functor.ofOpSequence (X := fun n => mappingCone (u n)) dz
    (DerivedCategory.Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (X := fun n => (X n)⟦(1 : ℤ)⟧) (fun n => (dx n)⟦(1 : ℤ)⟧')))).IsGE b →
    ∃ i : Functor.ofOpSequence dy ⟶ T,
      (∀ n : ℕ, i.app (op n) = mappingCone.inr (u n)) ∧
      ∀ j : ℤ, j < b → QuasiIsoAt (countableMilnorFunctor.map i) j := by
  dsimp only
  intro hz
  let i := NatTrans.ofOpSequence (F := Functor.ofOpSequence dy)
    (G := Functor.ofOpSequence (X := fun n => mappingCone (u n)) dz)
    (fun n => mappingCone.inr (u n)) (fun n => by
      rw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ, hdz n]
      exact ((mappingCone.triangleMap _ _ _ _ (hu n)).comm₂).symm)
  let p := NatTrans.ofOpSequence
    (F := Functor.ofOpSequence (X := fun n => mappingCone (u n)) dz)
    (G := Functor.ofOpSequence (X := fun n => (X n)⟦(1 : ℤ)⟧) (fun n => (dx n)⟦(1 : ℤ)⟧'))
    (fun n => (mappingCone.triangle (u n)).mor₃) (fun n => by
      simp only [Functor.ofOpSequence_map_homOfLE_succ, hdz n]
      exact ((mappingCone.triangleMap _ _ _ _ (hu n)).comm₃).symm)
  let seq := ShortComplex.mk i p (by
    apply NatTrans.ext
    funext n
    exact (mappingCone.triangleRotateShortComplex (u n.unop)).zero)
  have h (n : ℕᵒᵖ) : (seq.map ((evaluation _ _).obj n)).ShortExact :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mpr fun j =>
      (mappingCone.triangleRotateShortComplexSplitting (u n.unop) j).shortExact)
  have hmono (n : ℕᵒᵖ) : Mono (seq.f.app n) := (h n).mono_f
  have hepi (n : ℕᵒᵖ) : Epi (seq.g.app n) := (h n).epi_g
  let : Mono seq.f := NatTrans.mono_of_mono_app seq.f
  let : Epi seq.g := NatTrans.epi_of_epi_app seq.g
  have hS : seq.ShortExact := by
    refine { exact := ?_ }
    rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
    apply NatTrans.ext
    funext n
    exact (IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).mp (h n).exact)
      (seq.mapHomologyIso ((evaluation _ _).obj n)).symm).eq_of_src _ _
  let hT := countableMilnorFunctor_map_shortExact seq hS
  refine ⟨i, fun _ => rfl, fun j hj => (rangeIso_iff _ j).mp ?_⟩
  exact rangeIso_of_ge _ (DerivedCategory.triangleOfSES_distinguished hT) b j hj hz

private theorem coneMap_smul {X Y X' Y' : CochainComplex (ModuleCat.{0} A) ℤ}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (h : f ≫ b = a ≫ f') (t : A) :
    t • mappingCone.map f f' a b h =
      mappingCone.map f f' (t • a) (t • b) (by rw [Linear.comp_smul, Linear.smul_comp, h]) := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.smul_f_apply, mappingCone.map,
    mappingCone.desc_f _ _ _ _ n (n + 1) rfl, HomComplex.Cochain.zero_cochain_comp_v,
    HomComplex.Cochain.ofHom_v, HomologicalComplex.comp_f, Linear.smul_comp, Linear.comp_smul, smul_add]

private theorem milnorIso_map {C : Type*} [Category* C] [Preadditive C]
    [HasProductsOfShape ℕ C] (F : C ⥤ C) [F.Additive] [F.IsEquivalence]
    (X Y : ℕ → C) (d : ∀ n, X (n + 1) ⟶ X n) (t : ∀ n, Y (n + 1) ⟶ Y n)
    (e : ∀ n, F.obj (X n) ≅ Y n)
    (he : ∀ n, F.map (d n) ≫ (e n).hom = (e (n + 1)).hom ≫ t n) :
    ∃ E : F.obj (∏ᶜ X) ≅ ∏ᶜ Y, F.map (milnorMap X d) ≫ E.hom = E.hom ≫ milnorMap Y t := by
  let E := PreservesProduct.iso F X ≪≫ Pi.mapIso e
  have hp (n : ℕ) : E.hom ≫ Pi.π Y n = F.map (Pi.π X n) ≫ (e n).hom := by
    dsimp only [E, Iso.trans_hom]
    rw [Category.assoc, Pi.mapIso_hom_π, PreservesProduct.iso_hom, piComparison_comp_π_assoc]
  have hE : F.map (milnorMap X d) ≫ E.hom = E.hom ≫ milnorMap Y t := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, hp, ← F.map_comp_assoc, milnorMap_π, F.map_sub, F.map_comp,
      Preadditive.sub_comp, Category.assoc, he, Category.assoc E.hom, milnorMap_π,
      Preadditive.comp_sub, hp, ← Category.assoc E.hom, hp, Category.assoc]
  exact ⟨E, hE⟩

private theorem fibreIso {T U : Triangle (DerivedCategory (ModuleCat.{0} A))}
    (hT : T ∈ distTriang _) (hU : U ∈ distTriang _) (e : T.obj₂ ≅ U.obj₂)
    (f : T.obj₃ ≅ U.obj₃) (h : T.mor₂ ≫ f.hom = e.hom ≫ U.mor₂) :
    Nonempty (T.obj₁ ≅ U.obj₁) := by
  obtain ⟨a, ha, ha'⟩ := complete_distinguished_triangle_morphism₁ _ _ hT hU e.hom f.hom h
  let φ : T ⟶ U := ⟨a, e.hom, f.hom, ha, h, ha'⟩
  have : IsIso a := isIso₁_of_isIso₂₃ φ hT hU (by dsimp [φ]; infer_instance)
    (by dsimp [φ]; infer_instance)
  exact ⟨asIso a⟩

private theorem tower_shift_ge {X : ℕ → CochainComplex (ModuleCat.{0} A) ℤ}
    (d : ∀ n, X (n + 1) ⟶ X n)
    (b : ℤ)
    (h : (DerivedCategory.Q.obj (countableMilnorFunctor.obj (Functor.ofOpSequence d))).IsGE (b + 1)) :
    (DerivedCategory.Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (X := fun n => (X n)⟦(1 : ℤ)⟧) (fun n => (d n)⟦(1 : ℤ)⟧')))).IsGE b := by
  let Q := DerivedCategory.Q (C := ModuleCat.{0} A)
  let F := CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{0} A)) (1 : ℤ)
  obtain ⟨δ, hδ⟩ := map_quasiIso_and_milnor_triangle.2 (Functor.ofOpSequence d)
  obtain ⟨ε, hε⟩ := map_quasiIso_and_milnor_triangle.2
    (Functor.ofOpSequence (X := fun n => (X n)⟦(1 : ℤ)⟧) (fun n => (d n)⟦(1 : ℤ)⟧'))
  simp only [Functor.ofOpSequence_map_homOfLE_succ] at hδ hε
  obtain ⟨E, he⟩ := milnorIso_map F (fun n => Q.obj (X n)) (fun n => Q.obj ((X n)⟦(1 : ℤ)⟧))
    (fun n => Q.map (d n)) (fun n => Q.map ((d n)⟦(1 : ℤ)⟧'))
    (fun n => (Q.commShiftIso (1 : ℤ)).symm.app (X n))
    (fun n => (Q.commShiftIso (1 : ℤ)).inv.naturality (d n))
  have hr := rot_of_distTriang _ (rot_of_distTriang _ (rot_of_distTriang _ hδ))
  -- Rotating three times introduces a minus sign on the shifted Milnor map.
  let E' : F.obj (∏ᶜ fun n => Q.obj (X n)) ≅ ∏ᶜ fun n => Q.obj ((X n)⟦(1 : ℤ)⟧) :=
    ⟨-E.hom, -E.inv, by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, E.hom_inv_id],
      by rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, E.inv_hom_id]⟩
  obtain ⟨e⟩ := fibreIso hr hε E' E (by
    exact (Preadditive.neg_comp _ _).trans ((congrArg Neg.neg he).trans
      (Preadditive.neg_comp _ _).symm))
  have hs := DerivedCategory.TStructure.t.isGE_shift
    (Q.obj (countableMilnorFunctor.obj (Functor.ofOpSequence d))) (b + 1) 1 b (by omega)
  exact DerivedCategory.TStructure.t.isGE_of_iso
    (X := (Q.obj (countableMilnorFunctor.obj (Functor.ofOpSequence d)))⟦(1 : ℤ)⟧) e b

private theorem fibre_ge (T : Triangle (DerivedCategory (ModuleCat.{0} A)))
    (h : T ∈ distTriang _) (b : ℤ)
    (hiso : ∀ j, j < b → IsIso ((DerivedCategory.homologyFunctor _ j).map T.mor₂)) :
    T.obj₁.IsGE b := by
  rw [DerivedCategory.isGE_iff]
  intro j hj
  have := hiso j hj
  have := hiso (j - 1) (by omega)
  apply (DerivedCategory.HomologySequence.exact₁ _ h (j - 1) j (by omega)).isZero_X₂
  · exact (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ h (j - 1) j
      (by omega)).mp inferInstance
  · exact (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff _ h j).mp inferInstance

variable [IsNoetherianRing A]

-- Finite cohomology over the complete noetherian ring makes the difference
-- operator on the scalar tower invertible on cohomology below c.
private theorem scalarTower_ge (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (I : Ideal A) [IsAdicComplete I A] (a : A) (ha : a ∈ I) (c : ℤ)
    (hf : ∀ j, j < c → Module.Finite A (coh (DerivedCategory.Q.obj K) j)) :
    (DerivedCategory.Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (X := fun _ => K) (fun _ => a • 𝟙 K)))).IsGE c := by
  obtain ⟨δ, hδ⟩ := map_quasiIso_and_milnor_triangle.2
      (Functor.ofOpSequence (X := fun _ => K) (fun _ => a • 𝟙 K))
  simp only [Functor.ofOpSequence_map_homOfLE_succ] at hδ
  apply fibre_ge _ hδ
  intro j hj
  have hm : DerivedCategory.Q.map (a • 𝟙 K) = a • 𝟙 (DerivedCategory.Q.obj K) :=
    (Functor.map_smul DerivedCategory.Q a (𝟙 K)).trans
      (congrArg (a • ·) (DerivedCategory.Q.map_id K))
  change IsIso ((DerivedCategory.homologyFunctor _ j).map
    (milnorMap (fun _ : ℕ => DerivedCategory.Q.obj K) (fun _ => DerivedCategory.Q.map (a • 𝟙 K))))
  rw [hm]
  let M := coh (DerivedCategory.Q.obj K) j
  have : Module.Finite A M := hf j hj
  have hc : IsDerivedCompleteModule I M :=
    (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective A I M).1
      (AdicCompletion.isAdicComplete_of_finite_of_isNoetherianRing I M)
  exact (isIso_homology_map_oneSubSmulShift_iff A _ a j).mpr
    ((isDerivedCompleteAt_single_iff_isIso_oneSubSmulShift M a).mp (hc a ha))

-- The outer cone gives weights b and b * a on the inner tower.
private theorem weightedElemTower_ge (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (I : Ideal A) [IsAdicComplete I A] (a b : A) (hb : b ∈ I) (c : ℤ)
    (hf : ∀ j, j < c + 1 → Module.Finite A (coh (DerivedCategory.Q.obj K) j)) :
    (DerivedCategory.Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (fun n => b • derivedElemStep a K n)))).IsGE c := by
  let u := fun n : ℕ => (a ^ (n + 1)) • 𝟙 K
  have hu (n : ℕ) : u (n + 1) ≫ (b • 𝟙 K) = ((b * a) • 𝟙 K) ≫ u n := by
    simp only [u, Linear.comp_smul, Category.comp_id, smul_smul]
    congr 1
    ring
  have ht (n : ℕ) : b • derivedElemStep a K n =
      mappingCone.map (u (n + 1)) (u n) ((b * a) • 𝟙 K) (b • 𝟙 K) (hu n) := by
    rw [derivedElemStep_def]
    simpa only [smul_smul] using! coneMap_smul
      (f := u (n + 1)) (f' := u n) (a := a • 𝟙 K) (b := 𝟙 K) (by
        simp only [u, Linear.comp_smul, Category.comp_id, smul_smul]
        rw [pow_succ a (n + 1), mul_comm (a ^ (n + 1)) a]) b
  have hz := scalarTower_ge K I (b * a) (I.mul_mem_right a hb) _ hf
  have hz' := tower_shift_ge (X := fun _ => K) (fun _ => (b * a) • 𝟙 K) c hz
  obtain ⟨i, _, hi⟩ := coneTower_exact (X := fun _ => K) (Y := fun _ => K)
    (fun _ => (b * a) • 𝟙 K) (fun _ => b • 𝟙 K) u hu
    (fun n => b • derivedElemStep a K n) c ht hz'
  have h := scalarTower_ge K I b hb _ hf
  rw [DerivedCategory.isGE_iff] at h ⊢
  intro j hj
  have := (rangeIso_iff _ j).mpr (hi j hj)
  exact (h j (by omega)).of_iso (asIso
    ((DerivedCategory.homologyFunctor _ j).map (DerivedCategory.Q.map
      (countableMilnorFunctor.map i)))).symm

-- Each cone shifts the source tower once. Finiteness through j+2
-- therefore controls the composite of the two inclusions in degree j.
private theorem pairTowerAugmentation (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (I : Ideal A) [IsAdicComplete I A] (a b : A) (ha : a ∈ I) (hb : b ∈ I) (j : ℤ)
    (hf : ∀ n, n < j + 1 + 1 + 1 → Module.Finite A (coh (DerivedCategory.Q.obj K) n)) :
    let T := Functor.ofOpSequence (X := derivedPairStage a b K) (derivedPairStep a b K)
    ∃ p : (Functor.const ℕᵒᵖ).obj K ⟶ T,
      (∀ n : ℕ, p.app (op n) = mappingCone.inr ((a ^ (n + 1)) • 𝟙 K) ≫
        mappingCone.inr ((b ^ (n + 1)) • 𝟙 (derivedElemStage a K n))) ∧
      QuasiIsoAt (countableMilnorFunctor.map p) j := by
  dsimp only
  let u := fun n : ℕ => (a ^ (n + 1)) • 𝟙 K
  have hu (n : ℕ) : u (n + 1) ≫ 𝟙 K = (a • 𝟙 K) ≫ u n := by
    simp only [u, Linear.comp_smul, Category.comp_id, smul_smul]
    rw [pow_succ _ (n + 1), mul_comm (_ ^ (n + 1)) _]
  have ha' := tower_shift_ge (X := fun _ => K) (fun _ => a • 𝟙 K) (j + 1 + 1)
    (scalarTower_ge K I a ha _ hf)
  obtain ⟨i, hi, qi⟩ := coneTower_exact (X := fun _ => K) (Y := fun _ => K)
    (fun _ => a • 𝟙 K) (fun _ => 𝟙 K) u hu (derivedElemStep a K)
    (j + 1 + 1) (derivedElemStep_def a K) ha'
  let v := fun n : ℕ => (b ^ (n + 1)) • 𝟙 (derivedElemStage a K n)
  have hv (n : ℕ) : v (n + 1) ≫ derivedElemStep a K n =
      (b • derivedElemStep a K n) ≫ v n := by
    simp only [v, Linear.smul_comp, Linear.comp_smul, Category.comp_id, Category.id_comp, smul_smul]
    rw [pow_succ _ (n + 1), mul_comm (_ ^ (n + 1)) _]
  have hb' := tower_shift_ge (X := derivedElemStage a K) (fun n => b • derivedElemStep a K n)
    (j + 1) (weightedElemTower_ge K I a b hb _ hf)
  obtain ⟨k, hj, qj⟩ := coneTower_exact (X := derivedElemStage a K) (Y := derivedElemStage a K)
    (fun n => b • derivedElemStep a K n) (derivedElemStep a K) v hv
    (derivedPairStep a b K) (j + 1) (derivedPairStep_def a b K) hb'
  let F := Functor.ofOpSequence (X := fun _ => K) (fun _ => 𝟙 K)
  let z : (Functor.const ℕᵒᵖ).obj K ⟶ F :=
    NatTrans.ofOpSequence (fun _ => 𝟙 K) (fun n => by
      rw [Functor.ofOpSequence_map_homOfLE_succ]
      rfl)
  have qz : QuasiIso (countableMilnorFunctor.map z) :=
    map_quasiIso_and_milnor_triangle.1 z (fun _ => inferInstanceAs (QuasiIso (𝟙 K)))
  refine ⟨z ≫ i ≫ k, fun n => ?_, ?_⟩
  · exact (Category.id_comp (i.app (op n) ≫ k.app (op n))).trans
      (congrArg₂ (· ≫ ·) (hi n) (hj n))
  · have comp {U V W : Tower.{0, 0} (A := A)} (l : U ⟶ V) (r : V ⟶ W)
        (hl : QuasiIsoAt (countableMilnorFunctor.map l) j)
        (hr : QuasiIsoAt (countableMilnorFunctor.map r) j) :
        QuasiIsoAt (countableMilnorFunctor.map (l ≫ r)) j := by
      rw [Functor.map_comp]
      exact quasiIsoAt_comp _ _ j (hφ := hl) (hφ' := hr)
    exact comp z _ (qz.quasiIsoAt j) (comp i k (qi j (by omega)) (qj j (by omega)))

private theorem quasiIso_lift_congr (j : ℤ) {K P : CochainComplex (ModuleCat.{0} A) ℤ}
    {d d' : P ⟶ P} (hd : d = d') {i i' : K ⟶ P} (hi : i = i')
    (h : HomComplex.δ (-1) 0 0 + HomComplex.Cochain.ofHom (i ≫ d) = 0)
    (h' : HomComplex.δ (-1) 0 0 + HomComplex.Cochain.ofHom (i' ≫ d') = 0) :
    QuasiIsoAt (mappingCocone.lift d i 0 h) j ↔ QuasiIsoAt (mappingCocone.lift d' i' 0 h') j := by
  subst d' i'
  rfl

-- Compare the given lift to the augmentation of the constant tower by naturality.
private theorem tower_lift_quasiIso (j : ℤ) (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (X : ℕ → CochainComplex (ModuleCat.{0} A) ℤ) (d : ∀ n, X (n + 1) ⟶ X n)
    (p : (Functor.const ℕᵒᵖ).obj K ⟶ Functor.ofOpSequence d)
    (hp : QuasiIsoAt (countableMilnorFunctor.map p) j)
    (D : (∏ᶜ X) ⟶ (∏ᶜ X)) (hD : ∀ n, D ≫ Pi.π X n = Pi.π X n - Pi.π X (n + 1) ≫ d n)
    (u : ∀ n, K ⟶ X n) (hu : ∀ n, p.app (op n) = u n)
    (h : HomComplex.δ (-1) 0 0 + HomComplex.Cochain.ofHom (Pi.lift u ≫ D) = 0) :
    QuasiIsoAt (mappingCocone.lift D (Pi.lift u) 0 h) j := by
  let C := TowerAugmentation.ofCone (constCone ℕᵒᵖ K)
  let B := TowerAugmentation.ofCone (⟨K, p⟩ : Cone (Functor.ofOpSequence d))
  let : ∀ n : ℕ, Epi (((Functor.const ℕᵒᵖ).obj K).map (homOfLE (Nat.le_succ n)).op) :=
    fun _ => inferInstanceAs (Epi (𝟙 K))
  have hC : QuasiIso C.augmentationMap :=
    quasiIso_augmentationMap_ofCone _ (isLimitConstCone ℕᵒᵖ K)
  have hB : QuasiIsoAt B.augmentationMap j := by
    have eqB : B.augmentationMap = C.augmentationMap ≫ countableMilnorFunctor.map p :=
      (Category.id_comp _).symm.trans
        (C.augmentationMap_naturality B (𝟙 K) p (fun _ => rfl))
    rw [eqB]
    exact quasiIsoAt_comp _ _ j (hφ := hC.quasiIsoAt j) (hφ' := hp)
  have hd : D = oneMinusShift (Functor.ofOpSequence d) := by
    apply Pi.hom_ext
    intro n
    exact (hD n).trans (by
      simpa only [Functor.ofOpSequence_map_homOfLE_succ] using!
        (oneMinusShift_π (Functor.ofOpSequence d) n).symm)
  have hi : Pi.lift u = B.productLift := by
    have he : u = fun n => p.app (op n) := funext fun n => (hu n).symm
    rw [he]
    rfl
  have h' : HomComplex.δ (-1) 0 0 + HomComplex.Cochain.ofHom
      (B.productLift ≫ oneMinusShift (Functor.ofOpSequence d)) = 0 := by
    simp only [TowerAugmentation.productLift_oneMinusShift, HomComplex.δ_zero,
      HomComplex.Cochain.ofHom_zero, add_zero]
  exact (quasiIso_lift_congr j hd hi h h').mpr hB

private theorem pairCompletion_isoAt (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (I : Ideal A) [IsAdicComplete I A] (a b : A) (ha : a ∈ I) (hb : b ∈ I) (j : ℤ)
    (hf : ∀ n, n < j + 1 + 1 + 1 → Module.Finite A (coh (DerivedCategory.Q.obj K) n)) :
    IsIso ((DerivedCategory.homologyFunctor _ j).map
      (DerivedCategory.Q.map (derivedPairCompletionMap a b K))) := by
  obtain ⟨p, hp, hq⟩ := pairTowerAugmentation K I a b ha hb j hf
  obtain ⟨h, he⟩ := derivedPairCompletionMap_lift a b K
  apply (rangeIso_iff _ j).mpr
  rw [he]
  exact tower_lift_quasiIso j K _ (derivedPairStep a b K) p hq _
    (derivedPairOneMinusShift_π a b K) _ hp h

end LocalCompletionRange

section

open RingTheory.TorIndependence CochainComplex.DerivedExtensionScalars

-- Adapted from the flatness argument in DeformedDeRhamFiltration.FormalSite.
open scoped Pointwise in
private theorem flatReduction {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (x : R) [Module.Flat (R ⧸ Ideal.span {x}) (T ⧸ (Ideal.span {x}).map (algebraMap R T))] :
    Module.Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x T) := by
  apply Module.Flat.of_linearEquiv (M := T ⧸ (Ideal.span {x}).map (algebraMap R T))
  apply LinearEquiv.extendScalarsOfSurjective (R := R) («S» := R ⧸ Ideal.span {x})
    Ideal.Quotient.mk_surjective
  let J := (Ideal.span {x}).map (algebraMap R T)
  have he : x • (⊤ : Submodule R T) = J.restrictScalars R :=
    (Submodule.ideal_span_singleton_smul x ⊤).symm.trans (Ideal.smul_top_eq_map _)
  exact (Submodule.quotEquivOfEq _ _ he).trans (Submodule.Quotient.restrictScalarsEquiv R J)

private theorem powerSeriesMap_flat {R T : Type} [CommRing R] [CommRing T]
    [IsNoetherianRing R] {f : R →+* T} (hf : f.Flat) : (PowerSeries.map f).Flat := by
  let A := PowerSeries R
  let B := PowerSeries T
  let I : Ideal A := Ideal.span {PowerSeries.X}
  let := (PowerSeries.map f).toAlgebra
  have hX : algebraMap A B PowerSeries.X = PowerSeries.X := PowerSeries.map_X f
  have hI : I.map (algebraMap A B) = Ideal.span {PowerSeries.X} := by
    rw [Ideal.map_span, Set.image_singleton, hX]
  have hc : IsAdicComplete I B := by
    apply (IsAdicComplete.map_algebraMap_iff («S» := B) I B).mp
    rw [hI, ← PowerSeries.ker_constantCoeff, RingHom.ker_eq_comap_bot]
    exact PowerSeries.isAdicComplete_comap_constantCoeff _
  have hr : IsSMulRegular B (PowerSeries.X : A) := by
    rw [← isSMulRegular_algebraMap_iff B, hX]
    exact PowerSeries.X_mul_injective
  -- Modulo X the map of power series rings is the original coefficient map.
  let J := I.map (algebraMap A B)
  let e := (PowerSeries.quotientSpanXAlgEquiv R R).toRingEquiv
  let e' := (Ideal.quotEquivOfEq hI).trans (PowerSeries.quotientSpanXAlgEquiv T T).toRingEquiv
  have he : e'.toRingHom.comp (algebraMap (A ⧸ I) (B ⧸ J)) = f.comp e.toRingHom := by
    apply RingHom.ext
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.comp_apply, Ideal.Quotient.algebraMap_quotient_map_quotient]
    exact (PowerSeries.quotientSpanXAlgEquiv_mk (A := T) (PowerSeries.map f p)).trans
      ((PowerSeries.constantCoeff_map f p).trans
        (congrArg f (PowerSeries.quotientSpanXAlgEquiv_mk (A := R) p)).symm)
  have hflat : Module.Flat (A ⧸ I) (B ⧸ J) := by
    rw [← RingHom.flat_algebraMap_iff, ← RingHom.Flat.comp_iff_of_bijective_left
      (g := e'.toRingHom) e'.bijective, he]
    exact (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective).comp hf
  have := flatReduction (T := B) (PowerSeries.X : A)
  exact Module.Flat.of_flat_quotSMulTop_of_isAdicComplete hr

private theorem localDiscFlat {H : Type} [Field H] [NumberField H]
    (w : HeightOneSpectrum (𝓞 H)) : (localDiscMap w).Flat :=
  powerSeriesMap_flat (RingHom.flat_algebraMap_iff.mpr inferInstance)

-- Identify the given linearization with the flat comparison followed
-- by the map on cohomology, by checking their values on 1 ⊗ m.
private theorem flatScalar_bijective {R B : Type} [CommRing R] [CommRing B] (f : R →+* B)
    (hf : f.Flat) (K : DerivedCategory (ModuleCat.{0} R)) (J : DerivedCategory (ModuleCat.{0} B))
    (u : (bc f).obj K ⟶ J) (j : ℤ)
    (hu : IsIso ((DerivedCategory.homologyFunctor _ j).map u)) :
    Function.Bijective (linearizeCoh (cohomologyUnit f u j)) := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} B) j
  let e := (flatDerivedHomologyIso f hf j).app K
  let v : PullbackModule f (coh K j) →ₗ[B] coh J j := (e.inv ≫ H.map u).hom
  have hv : Function.Bijective v :=
    (ConcreteCategory.isIso_iff_bijective (e.inv ≫ H.map u)).mp
      (IsIso.comp_isIso' (Iso.isIso_inv e) hu)
  have h1 (m : coh K j) : v (PullbackModule.tmul f 1 m) = cohomologyUnit f u j m := by
    let F := ModuleCat.restrictScalars f
    let D := derivedExtensionScalarsGeneral.{0,0,0} f
    let H' := DerivedCategory.homologyFunctor (ModuleCat.{0} R) j
    let η := D.adjunction.unit.app K
    let E := F.mapDerivedCategoryHomologyIso j
    have he : e.inv (PullbackModule.tmul f 1 m) =
        E.hom.app ((bc f).obj K) (H'.map η m) :=
      flatDerivedHomologyIso_inv_app_one_tmul f hf j K m
    rw [cohomologyUnit_eq]
    change H.map u (e.inv (PullbackModule.tmul f 1 m)) =
      (H'.map (D.adjunction.homEquiv _ _ u) ≫ E.hom.app J) m
    have sq : H'.map (D.adjunction.homEquiv K J u) ≫ E.hom.app J =
        H'.map η ≫ E.hom.app ((bc f).obj K) ≫ F.map (H.map u) := by
      exact (congrArg (fun v => H'.map v ≫ E.hom.app J)
        (D.adjunction.homEquiv_unit K J u)).trans
          ((congrArg (· ≫ E.hom.app J) (H'.map_comp η (F.mapDerivedCategory.map u))).trans
            ((Category.assoc _ _ _).trans (congrArg (H'.map η ≫ ·) (E.hom.naturality u))))
    rw [he]
    exact ConcreteCategory.congr_hom sq.symm m
  suffices linearizeCoh (cohomologyUnit f u j) = v by rwa [this]
  apply LinearMap.ext
  intro z
  induction z using PullbackModule.inductionOn with
  | tmul b m =>
    rw [← mul_one b, ← PullbackModule.smul_tmul, map_smul, map_smul, linearizeCoh_one, h1]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

private theorem localCompletion_isoAt (K : DerivedCategory (ModuleCat.{0} S)) (i : ℕ)
    (hf : finiteThrough K i) (j : ℤ) (hj : j ≤ i) :
    IsIso ((DerivedCategory.homologyFunctor _ j).map (toLocalCompletion (g := g) x K)) := by
  let V := x.w.adicCompletionIntegers H
  let D := PowerSeries V
  let I := (IsLocalRing.maximalIdeal V).comap (PowerSeries.constantCoeff (R := V))
  let a : D := PowerSeries.C π[x]
  let b : D := PowerSeries.X
  let f := localDiscMap x.w
  let N := (bc f).obj K
  let P := DerivedCategory.Q.objPreimage N
  have : IsAdicComplete I D := PowerSeries.isAdicComplete_comap_constantCoeff _
  have ha : a ∈ I := by
    show PowerSeries.constantCoeff a ∈ IsLocalRing.maximalIdeal V
    rw [show PowerSeries.constantCoeff a = _ from PowerSeries.constantCoeff_C _,
      ← localUniformizer_span_eq_maximalIdeal (canonicalLocalGround g x.liesOver)
        _ (canonicalLocalUniformizer_irreducible x.v)]
    exact Ideal.mem_span_singleton_self _
  have hb : b ∈ I := by
    show PowerSeries.constantCoeff b ∈ IsLocalRing.maximalIdeal V
    rw [PowerSeries.constantCoeff_X]
    exact Ideal.zero_mem _
  have hfin (n : ℤ) (hn : n < j + 1 + 1 + 1) :
      Module.Finite D (coh (DerivedCategory.Q.obj P) n) := by
    have : Module.Finite S (coh K n) := hf n (by omega)
    have he : Module.Finite D (PullbackModule f (coh K n)) :=
      Module.Finite.base_change S (ScalarTarget f) (coh K n)
    let e := (DerivedCategory.homologyFunctor (ModuleCat.{0} D) n).mapIso
      (DerivedCategory.Q.objObjPreimageIso N) ≪≫ (flatDerivedHomologyIso f (localDiscFlat x.w) n).app K
    exact (Module.Finite.equiv_iff e.symm.toLinearEquiv).mp he
  let H' := DerivedCategory.homologyFunctor (ModuleCat.{0} D) j
  let e := DerivedCategory.Q.objObjPreimageIso N
  have h : IsIso (H'.map (e.inv ≫ DerivedCategory.Q.map (derivedPairCompletionMap a b P))) := by
    rw [H'.map_comp]
    exact IsIso.comp_isIso' (H'.mapIso e).isIso_inv (pairCompletion_isoAt P I a b ha hb j hfin)
  exact h

end

/-- Paper: Complete Lemma IV.2.5.3.2, p. 426. The local scalar map is
invertible in the two degrees. No projectivity in degree i is needed. -/
theorem localScalar_bijective (K : DerivedCategory (ModuleCat.{0} S))
    (i : ℕ)
    (hb : ∃ b : ℤ, (DerivedCategory.TStructure.t (C := ModuleCat.{0} S)).IsGE K b)
    (hf : finiteThrough (A := S) K i)
    (a : ℤ) (ha : a = i - (1 : ℤ) ∨ a = i) :
    Function.Bijective (localScalarMap (g := g) x K a) := by
  -- Degreewise completeness already suffices, independently of the lower bound.
  exact flatScalar_bijective _ (localDiscFlat x.w) K _ (toLocalCompletion (g := g) x K) a
    (localCompletion_isoAt (g := g) x K i hf a (by omega))

/-- Paper: Complete (IV.2.5.3.4), p. 425. Natural scalar map from global
cohomology to J_C, through the two completion units. -/
def toGeometric
    (K : DerivedCategory (ModuleCat.{0} S)) (a : ℤ) :
    coh (A := S) K a →ₛₗ[A.inc.comp (A.u.comp (localDiscMap x.w))]
      coh (A := A.W) (geometricLaurent G x A K) a :=
  let f := A.u.comp (localDiscMap x.w)
  let c : (bc f).obj K ⟶ geometricComplex G x A K :=
    (DerivedCategory.Q.objObjPreimageIso _).inv ≫ DerivedCategory.Q.map
      (derivedPairCompletionMap (A.base (canonicalLocalUniformizer x.v)) A.xi _)
  let d : (bc A.inc).obj (geometricComplex G x A K) ⟶ geometricLaurent G x A K :=
    (DerivedCategory.Q.objObjPreimageIso _).inv ≫ DerivedCategory.Q.map
      (derivedElemCompletionMap (A.coeff (canonicalLocalUniformizer x.v)) _)
  haveI : RingHomCompTriple f A.inc (A.inc.comp (A.u.comp (localDiscMap x.w))) := ⟨rfl⟩
  (cohomologyUnit A.inc d a).comp (cohomologyUnit f c a)

local notation "Sm" => ObjectProperty.FullSubcategory (smoothBSchemes H)

/-- Paper: Complete Lemma IV.2.5.3.2, p. 426. One term of the Laurent
base change. First complete P ⊗_D R at (ϖ,ξ). The Frobenius there acts
on both tensor factors. Invert ξ modulo every ϖ^(n+1), with the quotient
maps induced by one map into the complete separated W-algebra T. -/
@[expose] def IsLaurentPrism (R : CommAlgCat.{0} D[x]) (T : CommAlgCat.{0} A.W)
    (σ : R →+* R) (τ : T →+* T) (j : R →+* T) : Prop :=
  letI : Algebra D[x] A.P := A.u.toAlgebra
  let π := A.base (canonicalLocalUniformizer x.v)
  let B := A.P ⊗[D[x]] (↑R)
  let I := (Ideal.span {π, A.xi}).map (algebraMap A.P B)
  let C := AdicCompletion I B
  let t := algebraMap A.W T (A.inc π)
  IsAdicComplete (Ideal.span {t}) T ∧ IsSMulRegular T t ∧
    ∃ (F : C →+* C) (ι : C →+* T),
      (∀ (p : A.P) (z : R), F (AdicCompletion.of I B (p ⊗ₜ[D[x]] z)) =
        AdicCompletion.of I B (A.frob p ⊗ₜ[D[x]] σ z)) ∧
      (∀ (p : A.P) (z : R), ι (AdicCompletion.of I B (p ⊗ₜ[D[x]] z)) =
        algebraMap A.W T (A.inc p) * j z) ∧
      (∀ z, τ (ι z) = ι (F z)) ∧
      ∀ n : ℕ,
        let q := Ideal.Quotient.mk (Ideal.span {algebraMap A.P C π ^ (n+1)})
        let ξ := q (algebraMap A.P C A.xi)
        let b := Ideal.Quotient.mk (Ideal.span {t ^ (n+1)})
        ∃ e : Localization.Away ξ ≃+* (T ⧸ Ideal.span {t ^ (n+1)}),
          ∀ z, e (algebraMap _ (Localization.Away ξ) (q z)) = b (ι z)

/-- Paper: Complete Lemma IV.2.5.3.2, p. 426. The geometric complex is
computed from the same resolution extended along u. Both maps on cochains
are induced termwise. The comparison carries the global scalar map to the
one obtained through the original prismatic comparison. -/
structure LaurentResolution {X : Sm} (K : DerivedCategory (ModuleCat.{0} S))
    (L : PrismaticComparison G X x K) where
  rings : SimplexCategory ⥤ CommAlgCat.{0} A.W
  extend (a) : L.resolution.rings.obj a →+* rings.obj a
  frob (a) : rings.obj a →+* rings.obj a
  term (a) : IsLaurentPrism G x A (L.resolution.rings.obj a) (rings.obj a)
    (L.resolution.frob a) (frob a) (extend a)
  overBase (a) (d : D[x]) : extend a (algebraMap D[x] _ d) = algebraMap A.W _ (A.inc (A.u d))
  onW (a) (r : A.W) : frob a (algebraMap A.W _ r) = algebraMap A.W _ (A.varphi r)
  natural {a b} (f : a ⟶ b) (z : L.resolution.rings.obj a) :
    rings.map f (extend a z) = extend b (L.resolution.rings.map f z)
  frob_natural {a b} (f : a ⟶ b) (z : rings.obj a) :
    rings.map f (frob a z) = frob b (rings.map f z)
  scalar : NormalizedMap (A.inc.comp A.u) L.resolution.rings rings extend
  action : NormalizedMap A.varphi.toRingHom rings rings frob
  compare : geometricLaurent G x A K ≅ DerivedCategory.Q.obj (prismCochains rings)
  fromGlobal (a : ℤ) (m : coh (A := S) K a) :
    let H := DerivedCategory.homologyFunctor (ModuleCat.{0} D[x]) a
    let W := DerivedCategory.homologyFunctor (ModuleCat.{0} A.W) a
    let z := localScalarMap (g := g) x K a (PullbackModule.tmul _ 1 m)
    (W.map compare.hom) (toGeometric G x A K a m) =
      cohomologyUnit (A.inc.comp A.u) scalar.derived a ((H.map (L.compare.hom ≫ L.total.hom)) z)

/-- Paper: Complete Lemma IV.2.5.3.2, p. 426. The given action on Hᵃ(J_C)
is induced by the Frobenius on the localized completed cosimplicial terms. -/
@[expose] def InducesGeometricFrobenius {X : Sm} (K : DerivedCategory (ModuleCat.{0} S))
    (L : PrismaticComparison G X x K) {a : ℤ}
    (Φ : coh (A := A.W) (geometricLaurent G x A K) a →ₛₗ[A.varphi.toRingHom]
      coh (A := A.W) (geometricLaurent G x A K) a) : Prop :=
  ∃ T : LaurentResolution G x A K L,
    let u := (DerivedCategory.homologyFunctor (ModuleCat.{0} A.W) a).map T.compare.hom
    ∀ z, u (Φ z) = cohomologyUnit A.varphi.toRingHom T.action.derived a (u z)

section WittScalar

open CochainComplex.DerivedExtensionScalars RingTheory.TorIndependence
open CategoryTheory.Limits DerivedCompleteRecurrence FixedVectorCompletion
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

private theorem inc_flat : A.inc.Flat := by
  apply principalLocalFlat A.inc A.inj (A.base (canonicalLocalUniformizer x.v))
  · rw [show A.inc (A.base (canonicalLocalUniformizer x.v)) =
      A.coeff (canonicalLocalUniformizer x.v) from DFunLike.congr_fun A.extendsBase _]
    exact A.uniformizer
  · exact A.integralTilt

private theorem u_flat : A.u.Flat := by
  let V := x.w.adicCompletionIntegers H
  let D := D[x]
  let p : D := PowerSeries.C π[x]
  let t := A.base (canonicalLocalUniformizer x.v)
  let : Algebra D A.P := A.u.toAlgebra
  let I : Ideal D := Ideal.span {p}
  let J := I.map (algebraMap D A.P)
  have ht : algebraMap D A.P p = t := A.coefficients _
  have hJ : J = Ideal.span {t} := by
    change (Ideal.span {p}).map (algebraMap D A.P) = _
    rw [Ideal.map_span, Set.image_singleton, ht]
  have hcomplete : IsAdicComplete I A.P :=
    (IsAdicComplete.map_algebraMap_iff («S» := A.P) I A.P).mp
      (show IsAdicComplete J A.P by rw [hJ]; exact A.completeP)
  have hreg : IsSMulRegular A.P p := by
    rw [← isSMulRegular_algebraMap_iff A.P, ht]
    refine mul_right_injective₀ ?_
    intro h
    have e : A.inc t = A.coeff (canonicalLocalUniformizer x.v) :=
      DFunLike.congr_fun A.extendsBase _
    exact (canonicalLocalUniformizer_irreducible x.v).ne_zero
      (A.faithful (e.symm.trans ((congrArg A.inc h).trans ((map_zero A.inc).trans (map_zero A.coeff).symm))))
  have hI : I = (Ideal.span {π[x]} : Ideal V).map PowerSeries.C := by
    rw [Ideal.map_span, Set.image_singleton]
  let e := (Ideal.quotEquivOfEq hI).trans
    (PowerSeries.quotientMapCEquiv (Ideal.span {π[x]} : Ideal V) (Submodule.fg_span_singleton _))
  have hmax : (Ideal.span {π[x]} : Ideal V).IsMaximal :=
    (localUniformizer_span_eq_maximalIdeal (canonicalLocalGround g x.liesOver)
      _ (canonicalLocalUniformizer_irreducible x.v)) ▸ inferInstance
  let : Field (V ⧸ Ideal.span {π[x]}) := Ideal.Quotient.field _
  have hD : IsDomain (D ⧸ I) := e.toMulEquiv.isDomain
  have hP : IsPrincipalIdealRing (D ⧸ I) :=
    .of_surjective e.symm.toRingHom e.symm.surjective
  have hJker : J = RingHom.ker ((IsLocalRing.residue A.W).comp A.inc) :=
    hJ.trans A.integralTilt.symm
  have hJprime : J.IsPrime := hJker ▸ RingHom.ker_isPrime _
  have : IsDomain (A.P ⧸ J) := Ideal.Quotient.isDomain J
  have hinj : Function.Injective (algebraMap (D ⧸ I) (A.P ⧸ J)) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    apply le_antisymm ?_ bot_le
    intro a ha
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [RingHom.mem_ker, Ideal.Quotient.algebraMap_quotient_map_quotient,
      Ideal.Quotient.eq_zero_iff_mem] at ha
    change algebraMap D A.P s ∈ J at ha
    rw [hJker] at ha
    have hs : s ∈ RingHom.ker (((IsLocalRing.residue A.W).comp A.inc).comp A.u) := ha
    rw [A.modPi] at hs
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hs
  have : Module.IsTorsionFree (D ⧸ I) (A.P ⧸ J) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have : Module.Flat (D ⧸ I) (A.P ⧸ J) := inferInstance
  have := flatReduction (T := A.P) p
  exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_flat_quotSMulTop_of_isAdicComplete hreg)


-- Modulo the uniformizer, the tilt coordinates make every element of the
-- pair ideal nilpotent at each finite coordinate. Lift the resulting
-- compatible solutions of the scalar recurrence using uniformizer-adic
-- completeness.
private theorem period_complete : IsDerivedCompleteModule
    (Ideal.span {A.base (canonicalLocalUniformizer x.v), A.xi}) (ModuleCat.of A.P A.P) := by
  classical
  let p := A.base (canonicalLocalUniformizer x.v)
  let I := Ideal.span {A.theta p}
  let B := A.OC ⧸ I
  let r (k : ℕ) : A.P →+* B :=
    (Ideal.Quotient.mk I).comp (A.theta.comp ((A.frob.symm ^ k).toRingHom))
  let Q := x.v.asIdeal.absNorm
  have htilt := A.tilt
  change (∀ z, (∀ n, r n z = 0) ↔ z ∈ Ideal.span {p}) ∧
    ∀ a : ℕ → B, (∀ n, a (n+1) ^ Q = a n) ↔ ∃ z, (fun n => r n z) = a at htilt
  have hpow (z : A.P) (n : ℕ) : r (n+1) z ^ Q = r n z :=
    ((htilt.2 (fun k => r k z)).mpr ⟨z, rfl⟩) n
  have hr0 : r 0 = (Ideal.Quotient.mk I).comp A.theta := by
    ext z
    simp only [r, pow_zero]
    rfl
  have hr1 : Function.Surjective (r 1) :=
    Ideal.Quotient.mk_surjective.comp (A.surj.comp ((A.frob.symm ^ 1).surjective))
  have hsub (a b : B) : (a - b) ^ Q = a ^ Q - b ^ Q := by
    obtain ⟨a, rfl⟩ := hr1 a
    obtain ⟨b, rfl⟩ := hr1 b
    rw [← map_sub, hpow, hpow, hpow, map_sub]
  have hzeroP (z : A.P) : (∀ n, r n z = 0) ↔ p ∣ z :=
    (htilt.1 z).trans Ideal.mem_span_singleton
  have hp : p ≠ 0 := by
    intro h
    have e : A.inc p = A.coeff (canonicalLocalUniformizer x.v) :=
      DFunLike.congr_fun A.extendsBase _
    exact (canonicalLocalUniformizer_irreducible x.v).ne_zero
      (A.faithful (e.symm.trans ((congrArg A.inc h).trans ((map_zero A.inc).trans (map_zero A.coeff).symm))))
  rw [isDerivedCompleteModule_iff_forall_bijective_recurrence]
  intro t ht
  have ht0 : r 0 t = 0 := by
    apply (show Ideal.span {p, A.xi} ≤ RingHom.ker (r 0) from ?_) ht
    rw [Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    obtain rfl | rfl := hz
    · change r 0 p = 0
      rw [hr0, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    · have hxi : A.theta A.xi = 0 := by
        change A.xi ∈ RingHom.ker A.theta
        rw [A.kernel]
        exact Ideal.mem_span_singleton_self _
      change r 0 A.xi = 0
      rw [hr0, RingHom.comp_apply, hxi, map_zero]
  have htq (k : ℕ) : (r k t) ^ (Q ^ k) = 0 := by
    induction k with
    | zero => simpa only [pow_zero, pow_one] using ht0
    | succ k ih => rw [pow_succ', pow_mul, hpow, ih]
  have hc (k : ℕ) := recurrence_nilpotent (r k t) (Q ^ k) (htq k)
  have : IsAdicComplete (Ideal.span {p}) A.P := A.completeP
  apply recurrence_lift p t hp
  · intro b hb n
    apply (hzeroP _).mp
    intro k
    have he : recurrence (r k t) (fun m => r k (b m)) = 0 := by
      funext m
      have hz := (hzeroP _).mpr (hb m) k
      rw [recurrence_apply, map_sub, smul_eq_mul, map_mul] at hz
      exact hz
    have hz := (hc k).1 (he.trans (map_zero _).symm)
    exact congrFun hz n
  · intro b
    choose a ha using fun k => (hc k).2 (fun m => r k (b m))
    have hcompat (n k : ℕ) : (a (k+1) n) ^ Q = a k n := by
      have he : recurrence (r k t) (fun m => a (k+1) m ^ Q) = recurrence (r k t) (a k) := by
        rw [ha k]
        funext m
        have hh := congrArg (fun z : B => z ^ Q) (congrFun (ha (k+1)) m)
        simp only [recurrence_apply, smul_eq_mul, hsub, mul_pow, hpow] at hh
        exact hh
      exact congrFun ((hc k).1 he) n
    choose z hz using fun n => (htilt.2 (fun k => a k n)).mp (hcompat n)
    refine ⟨z, fun n => (hzeroP _).mp (fun k => ?_)⟩
    simp only [recurrence_apply, smul_eq_mul, map_sub, map_mul, congrFun (hz n) k,
      congrFun (hz (n+1)) k]
    exact sub_eq_zero.mpr (congrFun (ha k) n)

private theorem linearize_comp_bijective {R P W : Type} [CommRing R] [CommRing P] [CommRing W]
    {M N L : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module P N]
    [AddCommGroup L] [Module W L] (f : R →+* P) (g : P →+* W)
    (u : M →ₛₗ[f] N) (v : N →ₛₗ[g] L)
    (hu : Function.Bijective (linearizeCoh u)) (hv : Function.Bijective (linearizeCoh v)) :
    letI : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
    Function.Bijective (linearizeCoh (v.comp u : M →ₛₗ[g.comp f] L)) := by
  let : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  let eu := LinearEquiv.ofBijective (linearizeCoh u) hu
  let ev := LinearEquiv.ofBijective (linearizeCoh v) hv
  let e := ((PullbackModule.compEquiv f g M).symm.trans (PullbackModule.mapEquiv g eu)).trans ev
  have he : linearizeCoh (v.comp u : M →ₛₗ[g.comp f] L) = e.toLinearMap := by
    apply PullbackModule.semilinear_ext
    intro m
    simp only [linearizeCoh_one, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, e,
      PullbackModule.compEquiv_symm_tmul, PullbackModule.mapEquiv_tmul, eu, ev,
      LinearEquiv.ofBijective_apply]
    rfl
  rw [he]
  exact e.bijective

-- Apply the two completion bounds to the actual maps used by toGeometric.
-- Flatness over P lets us use the first bound before the W-linear base change.
private theorem geometricScalar_bijective (K : DerivedCategory (ModuleCat.{0} S))
    (i : ℕ) (hf : finiteThrough (A := S) K i) (j : ℤ) (hj : j ≤ i) :
    Function.Bijective (linearizeCoh (toGeometric G x A K j)) := by
  let f := A.u.comp (localDiscMap x.w)
  let p := A.base (canonicalLocalUniformizer x.v)
  let t := A.coeff (canonicalLocalUniformizer x.v)
  let I := Ideal.span {p, A.xi}
  let J := Ideal.span {t}
  let N := (bc f).obj K
  let U := DerivedCategory.Q.objPreimage N
  let L := geometricComplex G x A K
  let B := (bc A.inc).obj L
  let V := DerivedCategory.Q.objPreimage B
  let HP := DerivedCategory.homologyFunctor (ModuleCat.{0} A.P)
  let HW := DerivedCategory.homologyFunctor (ModuleCat.{0} A.W)
  have hflat : f.Flat := (localDiscFlat x.w).comp (u_flat G x A)
  have hflat' : A.inc.Flat := inc_flat G x A
  have hP := period_complete G x A
  have hp : p ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hxi : A.xi ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have ht : t ∈ J := Ideal.mem_span_singleton_self _
  have hpt : A.inc p = t := DFunLike.congr_fun A.extendsBase _
  let eP (n : ℤ) : coh (DerivedCategory.Q.obj U) n ≅
      ModuleCat.of A.P (PullbackModule f (coh K n)) :=
    (HP n).mapIso (DerivedCategory.Q.objObjPreimageIso N) ≪≫ (flatDerivedHomologyIso f hflat n).app K
  have hPfin (n : ℤ) (hn : n ≤ (i : ℤ)+2) :
      Module.Finite A.P (coh (DerivedCategory.Q.obj U) n) := by
    have : Module.Finite S (coh K n) := hf n hn
    have h := Module.Finite.base_change S (ScalarTarget f) (coh K n)
    exact (Module.Finite.equiv_iff (eP n).symm.toLinearEquiv).mp h
  have hPcomplete (n : ℤ) (hn : n ≤ (i : ℤ)+2) :
      IsDerivedCompleteModule I (coh (DerivedCategory.Q.obj U) n) := by
    have : Module.Finite S (coh K n) := hf n hn
    exact (pullback_complete f I hP (coh K n)).of_iso (eP n).symm
  have hRange (n : ℤ) (hn : n ≤ i) :=
    pairCompletion_range U I p A.xi hp hxi n (fun m hm => hPcomplete m (by omega))
  let eW (n : ℤ) : coh (DerivedCategory.Q.obj V) n ≅
      ModuleCat.of A.W (PullbackModule A.inc (coh L n)) :=
    (HW n).mapIso (DerivedCategory.Q.objObjPreimageIso B) ≪≫
      (flatDerivedHomologyIso A.inc hflat' n).app L
  have hWfin (n : ℤ) (hn : n ≤ j) : Module.Finite A.W (coh (DerivedCategory.Q.obj V) n) := by
    have : Module.Finite A.P (coh (DerivedCategory.Q.obj U) n) := hPfin n (by omega)
    have hci : IsIso ((HP n).map (DerivedCategory.Q.map (derivedPairCompletionMap p A.xi U))) :=
      (hRange n (by omega)).1
    let e : coh (DerivedCategory.Q.obj U) n ≅ coh L n :=
      @asIso _ _ _ _ ((HP n).map (DerivedCategory.Q.map (derivedPairCompletionMap p A.xi U))) hci
    have : Module.Finite A.P (coh L n) := Module.Finite.equiv e.toLinearEquiv
    have h := Module.Finite.base_change A.P (ScalarTarget A.inc) (coh L n)
    exact (Module.Finite.equiv_iff (eW n).symm.toLinearEquiv).mp h
  have hWcomplete (n : ℤ) (hn : n < j+1) :
      IsDerivedCompleteModule J (coh (DerivedCategory.Q.obj V) n) := by
    have : IsAdicComplete J A.W := by rw [show J = IsLocalRing.maximalIdeal A.W from A.uniformizer]; exact A.complete
    have : Module.Finite A.W (coh (DerivedCategory.Q.obj V) n) := hWfin n (by omega)
    exact (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective
      A.W J (coh (DerivedCategory.Q.obj V) n)).1
        (AdicCompletion.isAdicComplete_of_finite_of_isNoetherianRing J (coh (DerivedCategory.Q.obj V) n))
  have hWbound : ∃ r : ℕ, ∀ (m : coh (DerivedCategory.Q.obj V) (j+1)) (n : ℕ),
      t ^ (r+n) • m = 0 → t ^ r • m = 0 := by
    obtain ⟨M, Q, u, v, ⟨eM⟩, hex, hreg⟩ := (hRange j hj).2
    have : Module.Finite A.P (coh (DerivedCategory.Q.obj U) (j+1)) :=
      hPfin (j+1) (by omega)
    have : Module.Finite A.P M := Module.Finite.equiv eM.symm.toLinearEquiv
    have : Module.Finite A.W (PullbackModule A.inc M) :=
      Module.Finite.base_change A.P (ScalarTarget A.inc) M
    obtain ⟨r, hr⟩ := pullback_torsion_bound A.inc hflat' p u v hex hreg
    refine ⟨r, fun m n hm => ?_⟩
    let E : coh (DerivedCategory.Q.obj V) (j+1) ≃ₗ[A.W]
        PullbackModule A.inc (coh L (j+1)) := (eW (j+1)).toLinearEquiv
    apply E.injective
    have hz : t ^ (r+n) • E m = 0 := by rw [← map_smul, hm, map_zero]
    let z : ScalarTarget A.inc ⊗[A.P] (coh L (j+1)) := E m
    have hz' : (algebraMap A.P (ScalarTarget A.inc) p) ^ (r+n) • z = 0 := by
      have h : algebraMap A.P (ScalarTarget A.inc) p = t := hpt
      rw [h]
      exact hz
    have hw : (A.inc p) ^ r • E m = 0 := hr z n hz'
    rw [hpt] at hw
    rw [map_smul, map_zero]
    exact hw
  let c : N ⟶ L := (DerivedCategory.Q.objObjPreimageIso N).inv ≫
    DerivedCategory.Q.map (derivedPairCompletionMap p A.xi U)
  let d : B ⟶ geometricLaurent G x A K :=
    (DerivedCategory.Q.objObjPreimageIso B).inv ≫
      DerivedCategory.Q.map (derivedElemCompletionMap t V)
  have hc : IsIso ((HP j).map c) := by
    change IsIso ((HP j).map ((DerivedCategory.Q.objObjPreimageIso N).inv ≫
      DerivedCategory.Q.map (derivedPairCompletionMap p A.xi U)))
    rw [(HP j).map_comp]
    exact IsIso.comp_isIso' ((HP j).mapIso (DerivedCategory.Q.objObjPreimageIso N)).isIso_inv
      (hRange j hj).1
  have hd : IsIso ((HW j).map d) := by
    change IsIso ((HW j).map ((DerivedCategory.Q.objObjPreimageIso B).inv ≫
      DerivedCategory.Q.map (derivedElemCompletionMap t V)))
    rw [(HW j).map_comp]
    exact IsIso.comp_isIso' ((HW j).mapIso (DerivedCategory.Q.objObjPreimageIso B)).isIso_inv
      (elemCompletion_isoAt_bounded V J t ht j hWcomplete hWbound)
  exact linearize_comp_bijective f A.inc (cohomologyUnit f c j) (cohomologyUnit A.inc d j)
    (flatScalar_bijective f hflat K L c j hc) (flatScalar_bijective A.inc hflat' L _ d j hd)

end WittScalar

/-- Paper: Complete Lemma IV.2.5.3.2, (IV.2.5.3.5), p. 426. The natural scalar-extension map
`𝒲 ⊗_{D, u} Hᵃ(K_w) → Hᵃ(J_C)` (characterized via `toGeometric` and `localScalarMap`) is bijective. -/
theorem wittScalar_bijective (K : DerivedCategory (ModuleCat.{0} S))
    (i : ℕ) (hb : ∃ b, (DerivedCategory.TStructure.t (C := ModuleCat.{0} S)).IsGE K b)
    (hf : finiteThrough (A := S) K i)
    (a : ℤ) (ha : a = i - (1 : ℤ) ∨ a = i) :
    let f := A.inc.comp A.u
    let H := coh (A := D[x]) (localCompletion (g := g) x K) a
    let J := coh (A := A.W) (geometricLaurent G x A K) a
    ∃ e : PullbackModule f H ≃ₗ[A.W] J,
      ∀ m : coh (A := S) K a,
        e (PullbackModule.tmul f 1 (localScalarMap (g := g) x K a (PullbackModule.tmul _ 1 m))) =
          toGeometric G x A K a m := by
  let h := geometricScalar_bijective G x A K i hf a (by omega)
  let l := LinearEquiv.ofBijective _ (localScalar_bijective (g := g) x K i hb hf a ha)
  let f := A.inc.comp A.u
  let r := PullbackModule.compEquiv (localDiscMap x.w) f (coh K a)
  let w := LinearEquiv.ofBijective _ h
  refine ⟨((PullbackModule.mapEquiv f l.symm).trans r).trans w, ?_⟩
  intro m
  have hl (y) : l.symm (localScalarMap (g := g) x K a y) = y := l.symm_apply_apply y
  simp only [LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul, hl, r, f,
    PullbackModule.compEquiv_tmul, map_one, one_mul]
  exact linearizeCoh_one (toGeometric G x A K a) m

section Equivariance

open CochainComplex.DerivedExtensionScalars Masullo.ADII.Scholze
open scoped Simplicial

private theorem cohomologyUnit_apply {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {K : DerivedCategory (ModuleCat.{0} A)} {J : DerivedCategory (ModuleCat.{0} B)}
    (m : (bc f).obj K ⟶ J) (a : ℤ) (z : coh K a) :
    cohomologyUnit f m a z =
      ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) a).map
        ((derivedExtensionScalarsGeneral.{0,0,0} f).adjunction.homEquiv K J m) ≫
        ((ModuleCat.restrictScalars f).mapDerivedCategoryHomologyIso a).hom.app J) z := by
  rw [cohomologyUnit_eq]
  rfl

private theorem unitSquare {R B : Type} [CommRing R] [CommRing B] (f : R →+* B)
    {K L : DerivedCategory (ModuleCat.{0} R)} {J U : DerivedCategory (ModuleCat.{0} B)}
    (p : K ⟶ L) (u : (bc f).obj L ⟶ U) (v : (bc f).obj K ⟶ J) (q : J ⟶ U)
    (h : (bc f).map p ≫ u = v ≫ q) (a : ℤ) (z : coh K a) :
    cohomologyUnit f u a ((DerivedCategory.homologyFunctor _ a).map p z) =
      (DerivedCategory.homologyFunctor _ a).map q (cohomologyUnit f v a z) := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} R) a
  let F := ModuleCat.restrictScalars f
  let e := F.mapDerivedCategoryHomologyIso a
  let adj := (derivedExtensionScalarsGeneral.{0,0,0} f).adjunction
  have he : H.map p ≫ H.map (adj.homEquiv _ _ u) ≫ e.hom.app U =
      (H.map (adj.homEquiv _ _ v) ≫ e.hom.app J) ≫ F.map
        ((DerivedCategory.homologyFunctor _ a).map q) := by
    rw [← Category.assoc, ← H.map_comp, adj.homEquiv_naturality_left_square p u v q h,
      H.map_comp, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (e.hom.naturality q)
  exact (cohomologyUnit_apply f u a (H.map p z)).trans
    ((ConcreteCategory.congr_hom he z).trans
      (congrArg ((DerivedCategory.homologyFunctor (ModuleCat.{0} B) a).map q)
        (cohomologyUnit_apply f v a z).symm))

section
-- The argument of DerivedProductAgreement.homologyπ_mapHomologyIso_hom.
private theorem cyclesCompare {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (P : ShortComplex C) (F : C ⥤ D) [F.Additive] [F.PreservesLeftHomologyOf P] :
    (P.map F).homologyπ ≫ (P.mapHomologyIso F).hom =
      (P.mapCyclesIso F).hom ≫ F.map P.homologyπ := by
  let h := P.homologyData.left
  rw [h.mapCyclesIso_eq F, h.mapHomologyIso_eq F]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% (h.map F).homologyπ_comp_homologyIso_hom]
  congr 1
  change F.map h.π ≫ F.map h.homologyIso.inv =
    F.map h.cyclesIso.inv ≫ F.map P.homologyπ
  rw [← F.map_comp, ← F.map_comp]
  congr 1
  symm
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h.homologyπ_comp_homologyIso_hom]
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {R B : Type} [CommRing R] [CommRing B]
open DerivedCategory (Q)

private def cycleClass (K : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ) :
    K.cycles a ⟶ coh (Q.obj K) a :=
  K.homologyπ a ≫ (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) a).inv.app K

private theorem classSurj (K : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ) :
    Function.Surjective (cycleClass K a) := by
  intro z
  let e := (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) a).app K
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ a)).mp inferInstance (e.hom z)
  exact ⟨y, (congrArg e.inv hy).trans (ModuleCat.inv_hom_apply e z)⟩

-- Read the derived semilinear action on a representative cycle via the
-- adjoint cochain map and exact restriction of scalars.
private theorem cycleAction (f : R →+* B)
    (K : CochainComplex (ModuleCat.{0} R) ℤ) (J : CochainComplex (ModuleCat.{0} B) ℤ)
    (p : K ⟶ ((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj J)
    (u : (bc f).obj (Q.obj K) ⟶ Q.obj J)
    (hu : (derivedExtensionScalarsGeneral.{0,0,0} f).adjunction.homEquiv _ _ u ≫
      (ModuleCat.restrictScalars f).mapDerivedCategoryFactors.hom.app _ = Q.map p)
    (a : ℤ) (z : K.cycles a) :
    ∃ w : J.cycles a, J.iCycles a w = p.f a (K.iCycles a z) ∧
      cohomologyUnit f u a (cycleClass K a z) = cycleClass J a w := by
  let F := ModuleCat.restrictScalars f
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} R) a
  let adj := (derivedExtensionScalarsGeneral.{0,0,0} f).adjunction
  let c := HomologicalComplex.cyclesMap p a ≫ ((J.sc a).mapCyclesIso F).hom
  have hi : c ≫ F.map (J.iCycles a) = K.iCycles a ≫ p.f a := by
    dsimp only [c]
    rw [Category.assoc]
    exact (congrArg (HomologicalComplex.cyclesMap p a ≫ ·)
      (ShortComplex.mapCyclesIso_hom_iCycles (J.sc a) F)).trans (HomologicalComplex.cyclesMap_i p a)
  refine ⟨c z, ConcreteCategory.congr_hom hi z, ?_⟩
  have hv : H.map (adj.homEquiv _ _ u) ≫ (F.mapDerivedCategoryHomologyIso a).hom.app (Q.obj J) =
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) a).hom.app K ≫
        HomologicalComplex.homologyMap p a ≫ ((J.sc a).mapHomologyIso F).hom ≫
          F.map ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} B) a).inv.app J) := by
    rw [Functor.mapDerivedCategoryHomologyIso_hom_app_Q, ← Category.assoc, ← Functor.map_comp, hu,
      DerivedCategory.homologyFunctorFactors_hom_naturality_assoc]
    rfl
  have hπ : (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homologyπ a) ≫
      ((J.sc a).mapHomologyIso F).hom =
      ((J.sc a).mapCyclesIso F).hom ≫ F.map (J.homologyπ a) :=
    cyclesCompare (J.sc a) F
  let E := (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) a).app K
  let D := (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} B) a).app J
  let m := ((J.sc a).mapHomologyIso F).hom
  let r := HomologicalComplex.cyclesMap p a
  let P := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J
  have hz : E.hom (cycleClass K a z) = K.homologyπ a z :=
    ModuleCat.hom_inv_apply E (K.homologyπ a z)
  have hr : HomologicalComplex.homologyMap p a (E.hom (cycleClass K a z)) =
      P.homologyπ a (r z) :=
    (congrArg (HomologicalComplex.homologyMap p a) hz).trans
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality p a) z)
  have hw : m (P.homologyπ a (r z)) = F.map (J.homologyπ a) (c z) :=
    ConcreteCategory.congr_hom hπ (r z)
  exact (cohomologyUnit_apply f u a (cycleClass K a z)).trans
    ((ConcreteCategory.congr_hom hv (cycleClass K a z)).trans
      (congrArg (F.map D.inv) ((congrArg m hr).trans hw)))

end

section
variable {R B : Type} [CommRing R] [CommRing B]
variable {X : SimplexCategory ⥤ CommAlgCat.{0} R} {Y : SimplexCategory ⥤ CommAlgCat.{0} B}
variable {f : R →+* B} {σ : R →+* R} {τ : B →+* B}
variable {u : ∀ a, X.obj a →+* Y.obj a} {s : ∀ a, X.obj a →+* X.obj a}
variable {t : ∀ a, Y.obj a →+* Y.obj a}

private def readTerm (X : SimplexCategory ⥤ CommAlgCat.{0} R) (n : ℕ)
    (z : (prismCochains X).X (n : ℤ)) : X.obj ⦋n⦌ :=
  let e := ((RelativeAlgebra.cochains R).obj X).extendXIso
    ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
  let i := ((RelativeTotal.inclusion R).app ((RelativeAlgebra.modules R).obj X)).f n
  i (e.hom z)

private theorem readTerm_inj (n : ℕ) : Function.Injective (readTerm X n) := by
  let e := ((RelativeAlgebra.cochains R).obj X).extendXIso
    ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
  intro z w h
  apply e.toLinearEquiv.injective
  apply Subtype.ext
  exact (RelativeTotal.inclusion_val _ n (e.hom z)).symm.trans
    (h.trans (RelativeTotal.inclusion_val _ n (e.hom w)))

private theorem readTerm_map (U : NormalizedMap f X Y u) (n : ℕ)
    (z : (prismCochains X).X (n : ℤ)) :
    readTerm Y n (U.chain.f n z) = u ⦋n⦌ (readTerm X n z) := by
  let e := ((RelativeAlgebra.cochains R).obj X).extendXIso
    ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
  have h := U.onTerms n (e.hom z)
  exact (congrArg (fun w => readTerm Y n (U.chain.f n w))
    (ModuleCat.inv_hom_apply e z).symm).trans h

private theorem chainSquare (U : NormalizedMap f X Y u) (V : NormalizedMap σ X X s)
    (W : NormalizedMap τ Y Y t) (h : ∀ a z, t a (u a z) = u a (s a z))
    (a : ℤ) (z : (prismCochains X).X a) :
    W.chain.f a (U.chain.f a z) = U.chain.f a (V.chain.f a z) := by
  by_cases ha : 0 ≤ a
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    apply readTerm_inj (X := Y) n
    exact (readTerm_map W _ _).trans ((congrArg (t ⦋n⦌) (readTerm_map U n z)).trans
      ((h _ _).trans ((congrArg (u ⦋n⦌) (readTerm_map V n z)).symm.trans
        (readTerm_map U _ _).symm)))
  · have hz : Limits.IsZero ((prismCochains Y).X a) :=
      HomologicalComplex.isZero_extend_X _ _ _ (fun n => by
        rw [ComplexShape.embeddingUpNat_f]; omega)
    exact (ModuleCat.isZero_iff_subsingleton.mp hz).elim _ _

private theorem normalizedSquare (U : NormalizedMap f X Y u) (V : NormalizedMap σ X X s)
    (W : NormalizedMap τ Y Y t) (h : ∀ a z, t a (u a z) = u a (s a z))
    (a : ℤ) (z : coh (DerivedCategory.Q.obj (prismCochains X)) a) :
    cohomologyUnit τ W.derived a (cohomologyUnit f U.derived a z) =
      cohomologyUnit f U.derived a (cohomologyUnit σ V.derived a z) := by
  obtain ⟨x, rfl⟩ := classSurj (prismCochains X) a z
  obtain ⟨y, hy, ey⟩ := cycleAction f _ _ U.chain U.derived U.adjoint a x
  obtain ⟨v, hv, ev⟩ := cycleAction σ _ _ V.chain V.derived V.adjoint a x
  obtain ⟨w, hw, ew⟩ := cycleAction τ _ _ W.chain W.derived W.adjoint a y
  obtain ⟨p, hp, ep⟩ := cycleAction f _ _ U.chain U.derived U.adjoint a v
  rw [ey, ev, ew, ep]
  apply congrArg (cycleClass (prismCochains Y) a)
  apply (ModuleCat.mono_iff_injective ((prismCochains Y).iCycles a)).mp inferInstance
  rw [hw, hp, hy, hv]
  exact chainSquare U V W h _ _
end

section
private theorem onGenerators {R B C M N J : Type} [CommRing R] [CommRing B] [CommRing C]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module B N]
    [AddCommGroup J] [Module C J] (l : R →+* B) (f : B →+* C)
    (p : PullbackModule l M →ₗ[B] N) (hp : Function.Surjective p)
    (u v : N →ₛₗ[f] J) (h : ∀ m, u (p (PullbackModule.tmul l 1 m)) =
      v (p (PullbackModule.tmul l 1 m))) (n : N) : u n = v n := by
  obtain ⟨x, rfl⟩ := hp n
  induction x using PullbackModule.inductionOn with
  | tmul b m =>
    have he : PullbackModule.tmul l b m = b • PullbackModule.tmul l 1 m := by
      rw [PullbackModule.smul_tmul, mul_one]
    rw [he, map_smul, map_smulₛₗ, map_smulₛₗ, h]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
end

-- Specializing the prism comparison to 1 ⊗ z gives the square before
-- passing to the normalized complex.
private theorem termSquare {X : Sm} {K : DerivedCategory (ModuleCat.{0} S)}
    {L : PrismaticComparison G X x K} (T : LaurentResolution G x A K L)
    (a) (z : L.resolution.rings.obj a) :
    T.frob a (T.extend a z) = T.extend a (L.resolution.frob a z) := by
  let : Algebra D[x] A.P := A.u.toAlgebra
  obtain ⟨_, _, F', j, hF, hj, hc, _⟩ := T.term a
  have he := hc (AdicCompletion.of _ _ ((1 : A.P) ⊗ₜ[D[x]] z))
  simp only [hF, hj, map_one, one_mul] at he
  exact he

private theorem localSquare {X : Sm} {K : DerivedCategory (ModuleCat.{0} S)}
    (L : PrismaticComparison G X x K) (a : ℤ)
    (m : coh (localCompletion (g := g) x K) a) :
    let H := DerivedCategory.homologyFunctor (ModuleCat.{0} D[x]) a
    let p := L.compare.hom ≫ L.total.hom
    cohomologyUnit φ[x] L.chainAction.derived a (H.map p m) =
      H.map p (cohomologyUnit φ[x] (L.linear G) a m) := by
  refine unitSquare φ[x] (L.compare.hom ≫ L.total.hom) L.chainAction.derived (L.linear G)
    (L.compare.hom ≫ L.total.hom) ?_ a m
  simp only [LocalComparison.linear, Functor.map_comp, Category.assoc,
    Iso.inv_hom_id_assoc, L.induces]

private theorem comparisonSquare {X : Sm} {K : DerivedCategory (ModuleCat.{0} S)}
    {L : PrismaticComparison G X x K} (i : ℕ) (hb : ∃ b, (DerivedCategory.TStructure.t
    (C := ModuleCat.{0} S)).IsGE K b) (hf : finiteThrough K i) (a : ℤ)
    (ha : a = i - (1 : ℤ) ∨ a = i) (T : LaurentResolution G x A K L)
    (m : coh (localCompletion (g := g) x K) a) :
    let e := (wittScalar_bijective G x A K i hb hf a ha).choose
    let H := DerivedCategory.homologyFunctor (ModuleCat.{0} D[x]) a
    let W := DerivedCategory.homologyFunctor (ModuleCat.{0} A.W) a
    W.map T.compare.hom (e (PullbackModule.tmul (A.inc.comp A.u) 1 m)) =
      cohomologyUnit (A.inc.comp A.u) T.scalar.derived a (H.map (L.compare.hom ≫ L.total.hom) m) := by
  let f := A.inc.comp A.u
  let e := (wittScalar_bijective G x A K i hb hf a ha).choose
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} D[x]) a
  let W := DerivedCategory.homologyFunctor (ModuleCat.{0} A.W) a
  let v := cohomologyUnit f T.scalar.derived a
  let N := coh (localCompletion (g := g) x K) a
  let l := ((W.map T.compare.hom).hom.comp e.toLinearMap).comp (PullbackModule.toBase f N)
  let r := v.comp (H.map (L.compare.hom ≫ L.total.hom)).hom
  have hl (y : N) : l y = W.map T.compare.hom (e (PullbackModule.tmul f 1 y)) :=
    congrArg (fun t => W.map T.compare.hom (e t)) (PullbackModule.toBase_apply f y)
  refine (hl m).symm.trans ?_
  refine onGenerators (localDiscMap x.w) f (localScalarMap (g := g) x K a)
    (localScalar_bijective (g := g) x K i hb hf a ha).2 l r ?_ m
  intro z
  rw [hl]
  exact (congrArg (W.map T.compare.hom)
    ((wittScalar_bijective G x A K i hb hf a ha).choose_spec z)).trans (T.fromGlobal a z)

end Equivariance

/-- Paper: Complete Lemma IV.2.5.3.2, p. 426. When `J_C` carries the Frobenius `Φ` induced from
a cosimplicial prism resolution extended along `u` (with `u ∘ φ_w = φ ∘ u`), the natural map
intertwines `ψ` and `Φ`. -/
theorem wittScalar_equivariant {X : Sm} (K : DerivedCategory (ModuleCat.{0} S))
    (i : ℕ) (hb : ∃ b, (DerivedCategory.TStructure.t (C := ModuleCat.{0} S)).IsGE K b)
    (hf : finiteThrough (A := S) K i)
    (a : ℤ) (ha : a = i - (1 : ℤ) ∨ a = i)
    (L : PrismaticComparison G X x K)
    (Φ : coh (A := A.W) (geometricLaurent G x A K) a →ₛₗ[A.varphi.toRingHom]
         coh (A := A.W) (geometricLaurent G x A K) a)
    (hΦ : InducesGeometricFrobenius G x A K L Φ) :
    let f := A.inc.comp A.u
    let e := (wittScalar_bijective G x A K i hb hf a ha).choose
    let ψ := cohomologyUnit (K := localCompletion (g := g) x K) φ[x] (L.linear G) a
    ∀ (r : A.W) (m : coh (A := D[x]) (localCompletion (g := g) x K) a),
      Φ (e (PullbackModule.tmul f r m)) = e (PullbackModule.tmul f (A.varphi r) (ψ m)) := by
  obtain ⟨T, hT⟩ := hΦ
  intro f e ψ r m
  have hone : Φ (e (PullbackModule.tmul f 1 m)) = e (PullbackModule.tmul f 1 (ψ m)) := by
    let W := DerivedCategory.homologyFunctor (ModuleCat.{0} A.W) a
    apply (W.mapIso T.compare).toLinearEquiv.injective
    exact (hT (e (PullbackModule.tmul f 1 m))).trans
      ((congrArg (cohomologyUnit A.varphi.toRingHom T.action.derived a)
        (comparisonSquare G x A i hb hf a ha T m)).trans
      ((normalizedSquare T.scalar L.chainAction T.action (termSquare G x A T) a _).trans
      ((congrArg (cohomologyUnit f T.scalar.derived a) (localSquare G x L a m)).trans
      (comparisonSquare G x A i hb hf a ha T (ψ m)).symm)))
  have he (s : A.W) (n : coh (localCompletion (g := g) x K) a) :
      e (PullbackModule.tmul f s n) = s • e (PullbackModule.tmul f 1 n) := by
    rw [← map_smul, PullbackModule.smul_tmul, mul_one]
  rw [he r, he (A.varphi r), map_smulₛₗ, hone]
  rfl

/-- Unfold the scalar map before applying the tensor-product adjunction. -/
theorem localScalarMap_eq (K : DerivedCategory (ModuleCat.{0} S)) (a : ℤ) :
    localScalarMap (g := g) x K a =
      linearizeCoh (cohomologyUnit (K := K) (J := localCompletion (g := g) x K)
        (localDiscMap x.w) (toLocalCompletion (g := g) x K) a) := by rfl

/-- The image of a class under the two specified completion units. -/
theorem toGeometric_apply (K : DerivedCategory (ModuleCat.{0} S)) (a : ℤ) (m : coh K a) :
    let f := A.u.comp (localDiscMap x.w)
    let c : (bc f).obj K ⟶ geometricComplex G x A K :=
      (DerivedCategory.Q.objObjPreimageIso _).inv ≫ DerivedCategory.Q.map
        (derivedPairCompletionMap (A.base (canonicalLocalUniformizer x.v)) A.xi _)
    let d : (bc A.inc).obj (geometricComplex G x A K) ⟶ geometricLaurent G x A K :=
      (DerivedCategory.Q.objObjPreimageIso _).inv ≫ DerivedCategory.Q.map
        (derivedElemCompletionMap (A.coeff (canonicalLocalUniformizer x.v)) _)
    toGeometric G x A K a m = cohomologyUnit A.inc d a (cohomologyUnit f c a m) := by rfl

end Extensions

section Counting
variable {v : HeightOneSpectrum (𝓞 F)} (A : WittDVR v)
variable {N : Type} [AddCommGroup N] [Module A.W N] (Ψ : N →ₛₗ[A.varphi.toRingHom] N)

/-- Paper: Complete (IV.2.5.3.7), p. 426. Fixed vectors as an O_L-submodule. -/
@[expose] def fixedVectors :
    letI : Module (v.adicCompletionIntegers F) N := Module.compHom N A.coeff
    Submodule (v.adicCompletionIntegers F) N :=
  letI : Module (v.adicCompletionIntegers F) N := Module.compHom N A.coeff
  { carrier := {m | Ψ m = m}
    zero_mem' := map_zero Ψ
    add_mem' := fun {m n} hm hn => (map_add Ψ m n).trans (congrArg₂ (· + ·) hm hn)
    smul_mem' := fun r m hm => by
      change Ψ (A.coeff r • m) = A.coeff r • m
      rw [map_smulₛₗ]
      change A.varphi (A.coeff r) • Ψ m = _
      rw [A.fixes, show Ψ m = m from hm] }

/-- Paper: Complete (IV.2.5.3.7), p. 426. Dimension after inverting π
in the fixed module, over L. -/
@[expose] def fixedRank : ℕ :=
  letI : Module (v.adicCompletionIntegers F) N := Module.compHom N A.coeff
  Module.finrank (v.adicCompletion F) (PullbackModule
    (v.adicCompletionIntegers F).subtype (fixedVectors A Ψ))

/-- Paper: Complete (IV.2.5.3.7), p. 426. Rank of the image of the
linearized map after reduction, without assuming it is invertible. -/
@[expose] def reducedRank : ℕ :=
  let k := IsLocalRing.ResidueField A.W
  Module.finrank k (LinearMap.range
    (PullbackModule.map (IsLocalRing.residue A.W) (linearizeCoh Ψ)))

/-- Paper: Complete Lemma IV.2.5.3.3, p. 427. Independence over the
fixed field implies independence over the residue field. Apply this with
σ the Q-power map, whose fixed field is 𝔽_Q. -/
theorem fixed_independent {k k₀ V ι : Type} [Field k] [Field k₀] [Algebra k₀ k]
    [AddCommGroup V] [Module k V] [Module k₀ V] [IsScalarTower k₀ k V]
    (σ : k →+* k) (fixed : ∀ z, σ z = z → ∃ c, algebraMap k₀ k c = z)
    (u : V →ₛₗ[σ] V) (v : ι → V) (hv : ∀ j, u (v j) = v j)
    (indep : LinearIndependent k₀ v) : LinearIndependent k v := by
  classical
  apply linearIndependent_iff'.mpr
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro a ha i hi
    by_contra hn
    let b := fun j => (a i)⁻¹ * a j
    have bi : b i = 1 := inv_mul_cancel₀ hn
    have hb : ∑ j ∈ s, b j • v j = 0 := by
      simp only [b, mul_smul, ← Finset.smul_sum, ha, smul_zero]
    have hu := congrArg u hb
    simp only [map_sum, map_smulₛₗ, hv, map_zero] at hu
    have hsub : ∑ j ∈ s.erase i, (σ (b j) - b j) • v j = 0 := by
      have e := Finset.sum_erase_add s (fun j => (σ (b j) - b j) • v j) hi
      simp only [bi, map_one, sub_self, zero_smul, add_zero] at e
      rw [e]
      simp only [sub_smul, Finset.sum_sub_distrib, hu, hb, sub_self]
    have he : ∀ j ∈ s, ∃ c, algebraMap k₀ k c = b j := by
      intro j hj
      apply fixed
      by_cases h : j = i
      · rw [h, bi, map_one]
      exact sub_eq_zero.mp (ih _ (Finset.erase_ssubset hi) _ hsub j
        (Finset.mem_erase.mpr ⟨h, hj⟩))
    let c (j : ι) := if h : j ∈ s then (he j h).choose else 0
    have hc (j) (hj : j ∈ s) : algebraMap k₀ k (c j) = b j := by
      rw [show c j = (he j hj).choose from dite_eq_left hj]
      exact (he j hj).choose_spec
    have sum : ∑ j ∈ s, c j • v j = 0 := by
      refine Eq.trans (Finset.sum_congr rfl ?_) hb
      intro j hj
      rw [← hc j hj, IsScalarTower.algebraMap_smul]
    have h := hc i hi
    rw [linearIndependent_iff'.mp indep s c sum i hi, map_zero, bi] at h
    exact zero_ne_one h

section

local notation "O" => v.adicCompletionIntegers F
local notation "k" => IsLocalRing.ResidueField A.W
local notation "q" => IsLocalRing.residue A.W

private theorem coeff_maximalIdeal_map :
    (IsLocalRing.maximalIdeal O).map A.coeff = IsLocalRing.maximalIdeal A.W := by
  rw [(canonicalLocalUniformizer_irreducible v).maximalIdeal_eq, Ideal.map_span,
    Set.image_singleton, A.uniformizer]

private theorem wittCoeff_local : IsLocalHom A.coeff where
  map_nonunit a hu := by
    by_contra ha
    have hm : a ∈ IsLocalRing.maximalIdeal O := ha
    have hw := Ideal.mem_map_of_mem A.coeff hm
    rw [coeff_maximalIdeal_map A] at hw
    exact hw hu

private theorem residuePow_gt_one : 1 < v.asIdeal.absNorm := by
  have hpos : 0 < v.asIdeal.absNorm := Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v)
  have hne : v.asIdeal.absNorm ≠ 1 := fun h =>
    v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

private theorem residueInertia_pos : 0 < v.asIdeal.inertiaDeg ℤ := by
  by_contra h
  have hf : v.asIdeal.inertiaDeg ℤ = 0 := by omega
  have hQ := residuePow_gt_one (v := v)
  rw [absNorm_eq_residueChar_pow_inertiaDeg, hf, pow_zero] at hQ
  exact (lt_irrefl _) hQ

private theorem witt_residue_char : CharP k (residueChar v) := by
  have hc : IsLocalHom A.coeff := wittCoeff_local A
  let j := IsLocalRing.ResidueField.map A.coeff
  let e := v.residueFieldEquivAdicCompletionIntegers (K := F)
  exact (RingHom.charP_iff (j.comp e.toRingHom) (j.injective.comp e.injective)
    (residueChar v)).mp (ringChar.charP _)

private theorem wittResidueFrob_eq (z : k) :
    IsLocalRing.ResidueField.mapEquiv A.varphi z = z ^ v.asIdeal.absNorm := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
  exact A.liftQ a

private def wittResidueFrob :
    PullbackModule q N →ₛₗ[(IsLocalRing.ResidueField.mapEquiv A.varphi).toRingHom]
      PullbackModule q N :=
  let σ := (IsLocalRing.ResidueField.mapEquiv A.varphi).toRingHom
  let u : N →ₛₗ[σ.comp q] PullbackModule q N :=
    { toFun z := PullbackModule.toBase q N (Ψ z)
      map_add' y z := by rw [map_add, map_add]
      map_smul' r z := by
        rw [map_smulₛₗ, map_smulₛₗ]
        congr 1 }
  PullbackModule.liftSemi q σ u

private theorem wittResidueFrob_tmul (z : N) :
    wittResidueFrob A Ψ (PullbackModule.tmul q 1 z) = PullbackModule.tmul q 1 (Ψ z) := by
  unfold wittResidueFrob
  rw [PullbackModule.liftSemi_tmul, map_one, one_smul]
  exact PullbackModule.toBase_apply _ _

end

section

private theorem residue_tmul_eq_imp {R V : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup V] [Module R V] {x y : V}
    (h : PullbackModule.tmul (IsLocalRing.residue R) 1 x =
      PullbackModule.tmul (IsLocalRing.residue R) 1 y) :
    x - y ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R V) := by
  let I := IsLocalRing.maximalIdeal R
  let e := TensorProduct.quotTensorEquivQuotSMul V I
  have he (z : V) : e (PullbackModule.tmul (IsLocalRing.residue R) 1 z) =
      Submodule.Quotient.mk (p := I • ⊤) z := by
    have hq := TensorProduct.quotTensorEquivQuotSMul_mk_tmul I 1 z
    rw [one_smul, map_one] at hq
    exact hq
  apply (Submodule.Quotient.eq (I • ⊤)).mp
  rw [← he, ← he, h]

end

section

private theorem frobenius_sub_surjective {k : Type} [Field k] [IsAlgClosed k]
    (p f : ℕ) [Fact p.Prime] [CharP k p] (hf : 0 < f)
    {V : Type} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (T : V →ₛₗ[iterateFrobenius k p f] V) :
    Function.Surjective (fun x => x - T x) := by
  classical
  induction n : Module.finrank k V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hT : Function.Injective T
    · obtain ⟨b, hb⟩ := Stacks.Lang.exists_basis_fixed p f hf T hT
      intro y
      choose a ha using fun j => Stacks.Lang.exists_artinSchreier p f hf (b.repr y j)
      refine ⟨∑ j, a j • b j, ?_⟩
      have hcoef (j) : a j - a j ^ p ^ f = b.repr y j :=
        sub_eq_iff_eq_add.mpr ((ha j).symm.trans (add_comm _ _))
      simp only [map_sum, map_smulₛₗ, iterateFrobenius_def, hb, ← Finset.sum_sub_distrib,
        ← sub_smul, hcoef, Module.Basis.sum_repr]
    · have hk : T.ker ≠ ⊥ := fun h => hT (LinearMap.ker_eq_bot.mp h)
      obtain ⟨w, hw, hw0⟩ := T.ker.ne_bot_iff.mp hk
      let L : Submodule k V := k ∙ w
      have hz : ∀ z ∈ L, T z = 0 := by
        intro z hz
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [map_smulₛₗ, LinearMap.mem_ker.mp hw, smul_zero]
      have hstable : L ≤ L.comap T := fun z hz₁ => by
        rw [Submodule.mem_comap, hz z hz₁]
        exact L.zero_mem
      let U := L.mapQ L T hstable
      have hdim := L.finrank_quotient_add_finrank
      have hline : Module.finrank k L = 1 := finrank_span_singleton hw0
      intro y
      obtain ⟨xq, hxq⟩ := ih (Module.finrank k (V ⧸ L)) (by omega) U rfl (L.mkQ y)
      obtain ⟨x, rfl⟩ := L.mkQ_surjective xq
      have hU : U (L.mkQ x) = L.mkQ (T x) := Submodule.mapQ_apply L L T x
      change L.mkQ x - U (L.mkQ x) = L.mkQ y at hxq
      rw [hU, ← map_sub] at hxq
      have hd : y - (x - T x) ∈ L := (Submodule.Quotient.eq L).mp hxq.symm
      refine ⟨x + (y - (x - T x)), ?_⟩
      change x + (y - (x - T x)) - T (x + (y - (x - T x))) = y
      rw [map_add, hz _ hd, add_zero]
      abel

end

section

private theorem semilinear_transport_apply {R B M P : Type*} [Semiring R] [Semiring B]
    [AddCommMonoid M] [Module R M] [AddCommMonoid P] [Module B P] {f g : R →+* B}
    (h : f = g) (u : M →ₛₗ[f] P) (m : M) : (h ▸ u : M →ₛₗ[g] P) m = u m := by
  subst g
  rfl

private theorem toBase_surjective_of_surjective {R B V : Type*} [CommRing R] [CommRing B]
    [AddCommGroup V] [Module R V] (f : R →+* B) (hf : Function.Surjective f) :
    Function.Surjective (PullbackModule.toBase f V) := by
  intro y
  induction y using PullbackModule.inductionOn with
  | tmul b z =>
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨a • z, by rw [PullbackModule.toBase_apply, PullbackModule.tmul_smul, one_mul]⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩

end

section

private theorem wittResidue_sub_surjective [Module.Finite A.W N] :
    Function.Surjective (fun z : PullbackModule (IsLocalRing.residue A.W) N =>
      z - wittResidueFrob A Ψ z) := by
  let k := IsLocalRing.ResidueField A.W
  let q := IsLocalRing.residue A.W
  let V := PullbackModule q N
  have hfV : Module.Finite k V := Module.Finite.base_change A.W (ScalarTarget q) N
  have hclosed : IsAlgClosed k := A.closed
  let p := residueChar v
  let f := v.asIdeal.inertiaDeg ℤ
  have hp : Fact p.Prime := ⟨residueChar_prime v⟩
  have hchar : CharP k p := witt_residue_char A
  have hQ : v.asIdeal.absNorm = p ^ f := absNorm_eq_residueChar_pow_inertiaDeg v
  have hf : 0 < f := residueInertia_pos (v := v)
  have hσ : (IsLocalRing.ResidueField.mapEquiv A.varphi).toRingHom =
      iterateFrobenius k p f := by
    ext z
    exact (wittResidueFrob_eq A z).trans (hQ ▸ (iterateFrobenius_def p f z).symm)
  let T : V →ₛₗ[iterateFrobenius k p f] V := hσ ▸ wittResidueFrob A Ψ
  have hT (z : V) : T z = wittResidueFrob A Ψ z :=
    semilinear_transport_apply hσ _ z
  simpa only [hT] using frobenius_sub_surjective p f hf T

end

/-- Paper: Complete Lemma IV.2.5.3.3, p. 426. Surjectivity holds also
for finite modules with π-torsion. -/
theorem one_sub_surjective [Module.Finite A.W N] :
    Function.Surjective (fun m => m - Ψ m) := by
  let O := v.adicCompletionIntegers F
  let q := IsLocalRing.residue A.W
  have hres := wittResidue_sub_surjective A Ψ
  let : Algebra O A.W := A.coeff.toAlgebra
  let : Module O N := Module.compHom N A.coeff
  have hTower : IsScalarTower O A.W N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let I := IsLocalRing.maximalIdeal O
  let J := IsLocalRing.maximalIdeal A.W
  have hIJ : I.map (algebraMap O A.W) = J := coeff_maximalIdeal_map A
  have hW : IsAdicComplete J A.W := A.complete
  have hN : IsAdicComplete J N := AdicCompletion.isAdicComplete_of_finite_of_isNoetherianRing J N
  have hNO : IsAdicComplete I N := (IsAdicComplete.map_algebraMap_iff I N).mp (hIJ.symm ▸ hN)
  let u : N →ₗ[O] N :=
    { toFun := fun m => m - Ψ m
      map_add' := fun m n => by rw [map_add, add_sub_add_comm]
      map_smul' := fun r m => by
        change A.coeff r • m - Ψ (A.coeff r • m) = A.coeff r • (m - Ψ m)
        rw [map_smulₛₗ]
        change A.coeff r • m - A.varphi (A.coeff r) • Ψ m = _
        rw [A.fixes, smul_sub] }
  apply surjective_of_mkQ_comp_surjective (I := I) (f := u)
  intro y
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨x, hx⟩ := hres (PullbackModule.tmul q 1 m)
  obtain ⟨z, rfl⟩ := toBase_surjective_of_surjective q (IsLocalRing.residue_surjective (R := A.W)) x
  change PullbackModule.toBase q N z - wittResidueFrob A Ψ (PullbackModule.toBase q N z) =
    PullbackModule.tmul q 1 m at hx
  rw [PullbackModule.toBase_apply, wittResidueFrob_tmul] at hx
  have ht := (PullbackModule.toBase q N).map_sub z (Ψ z)
  simp only [PullbackModule.toBase_apply] at ht
  have hz := residue_tmul_eq_imp (ht.trans hx)
  refine ⟨z, (Submodule.Quotient.eq (I • ⊤)).mpr ?_⟩
  have hmap := Submodule.restrictScalars_map_smul_eq I (⊤ : Submodule A.W N)
  rw [hIJ, Submodule.restrictScalars_top] at hmap
  change u z - m ∈ I • (⊤ : Submodule O N)
  rw [← hmap]
  exact hz

section

open scoped Pointwise

local notation "O" => v.adicCompletionIntegers F
local notation "k" => IsLocalRing.ResidueField A.W
local notation "q" => IsLocalRing.residue A.W
local notation "σ" => RingEquiv.toRingHom (IsLocalRing.ResidueField.mapEquiv (WittDVR.varphi A))

private theorem fixedResidue_coeff (z : k) (hz : σ z = z) :
    ∃ a : O, q (A.coeff a) = z := by
  classical
  have hc : IsLocalHom A.coeff := wittCoeff_local A
  let k₀ := IsLocalRing.ResidueField O
  let j : k₀ →+* k := IsLocalRing.ResidueField.map A.coeff
  let Q := v.asIdeal.absNorm
  let p := residueChar v
  let f := v.asIdeal.inertiaDeg ℤ
  have hp : Fact p.Prime := ⟨residueChar_prime v⟩
  have hchar : CharP k p := witt_residue_char A
  have hclosed : IsAlgClosed k := A.closed
  have hQ : Q = p ^ f := absNorm_eq_residueChar_pow_inertiaDeg v
  have hlt : 1 < Q := residuePow_gt_one (v := v)
  have hf : 0 < f := residueInertia_pos (v := v)
  let E := {t : k // t ^ Q = t}
  have hE : Nat.card E = Q := by
    change Nat.card {t : k // t ^ Q = t} = Q
    rw [hQ]
    exact Stacks.Lang.natCard_pow_eq_self p f hf
  have hk₀ : Nat.card k₀ = Q := v.natCard_residueField_adicCompletionIntegers_eq_absNorm (K := F)
  let j' (s : k₀) : E := ⟨j s, by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective s
    rw [IsLocalRing.ResidueField.map_residue, ← A.liftQ, A.fixes]⟩
  have hj' : Function.Injective j' := fun a b h => j.injective (congrArg Subtype.val h)
  have : Finite E := Nat.finite_of_card_ne_zero (hE.trans_ne (Nat.ne_zero_of_lt (Nat.zero_lt_one.trans hlt)))
  have : Finite k₀ := Finite.of_injective j' hj'
  let : Fintype E := Fintype.ofFinite E
  let : Fintype k₀ := Fintype.ofFinite k₀
  have hsurj : Function.Surjective j' := ((Fintype.bijective_iff_injective_and_card j').mpr
    ⟨hj', by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hk₀, hE]⟩).2
  obtain ⟨s, hs⟩ := hsurj ⟨z, (wittResidueFrob_eq A z).symm.trans hz⟩
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective s
  exact ⟨a, (IsLocalRing.ResidueField.map_residue A.coeff a).symm.trans (congrArg Subtype.val hs)⟩

private theorem fixed_mem_uniformizer [Module.Free A.W N] :
    letI : Module O N := Module.compHom N A.coeff
    ∀ z : fixedVectors A Ψ, (z : N) ∈ IsLocalRing.maximalIdeal A.W • (⊤ : Submodule A.W N) →
      z ∈ IsLocalRing.maximalIdeal O • (⊤ : Submodule O (fixedVectors A Ψ)) := by
  let : Module O N := Module.compHom N A.coeff
  intro z hz
  let π := canonicalLocalUniformizer v
  have ht : A.coeff π ≠ 0 := fun h =>
    (canonicalLocalUniformizer_irreducible v).ne_zero (A.faithful (h.trans (map_zero _).symm))
  rw [← A.uniformizer, Submodule.ideal_span_singleton_smul] at hz
  obtain ⟨y, _, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
  have hfix : Ψ y = y := by
    apply smul_right_injective N ht
    have hfz : Ψ (z : N) = z := z.property
    rw [← hy, map_smulₛₗ] at hfz
    change A.varphi (A.coeff π) • Ψ y = A.coeff π • y at hfz
    rwa [A.fixes] at hfz
  rw [(canonicalLocalUniformizer_irreducible v).maximalIdeal_eq, Submodule.ideal_span_singleton_smul]
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨⟨y, hfix⟩, Submodule.mem_top, Subtype.ext hy⟩

private theorem fixed_residue_in_range (z : N) (hz : Ψ z = z) :
    PullbackModule.tmul q 1 z ∈ LinearMap.range
      (PullbackModule.map q (linearizeCoh Ψ)) := by
  refine ⟨PullbackModule.tmul q 1 (PullbackModule.tmul A.varphi.toRingHom 1 z), ?_⟩
  rw [PullbackModule.map_tmul, linearizeCoh, PullbackModule.liftSemi_tmul,
    RingHom.id_apply, one_smul, hz]

private theorem fixed_isHausdorff [Module.Finite A.W N] :
    letI : Module O N := Module.compHom N A.coeff
    IsHausdorff (IsLocalRing.maximalIdeal O) (fixedVectors A Ψ) := by
  let : Module O N := Module.compHom N A.coeff
  let I := IsLocalRing.maximalIdeal O
  let M := fixedVectors A Ψ
  let : Algebra O A.W := A.coeff.toAlgebra
  have hTower : IsScalarTower O A.W N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let J := IsLocalRing.maximalIdeal A.W
  have hIJ : I.map (algebraMap O A.W) = J := coeff_maximalIdeal_map A
  have hN : IsHausdorff J N := inferInstance
  constructor
  intro z hz
  apply Subtype.ext
  apply hN.haus
  intro m
  have hm := (Submodule.mem_smul_top_iff (I ^ m) M z).mp (SModEq.zero.mp (hz m))
  have hm' : (z : N) ∈ I ^ m • (⊤ : Submodule O N) :=
    (Submodule.smul_mono (le_refl (I ^ m)) (show M ≤ ⊤ from le_top)) hm
  have he := Submodule.restrictScalars_map_smul_eq (I ^ m) (⊤ : Submodule A.W N)
  rw [Ideal.map_pow, hIJ, Submodule.restrictScalars_top] at he
  rw [← he] at hm'
  exact SModEq.zero.mpr hm'

private theorem fixed_finite_generators [Module.Finite A.W N] [Module.Free A.W N] :
    letI : Module O N := Module.compHom N A.coeff
    ∃ n : ℕ, n ≤ reducedRank A Ψ ∧
      ∃ u : (Fin n → O) →ₗ[O] fixedVectors A Ψ, Function.Surjective u := by
  classical
  let : Module O N := Module.compHom N A.coeff
  let M := fixedVectors A Ψ
  let V := PullbackModule q N
  have hV : Module.Finite k V := Module.Finite.base_change A.W (ScalarTarget q) N
  let red (z : M) : V := (PullbackModule.toBase q N) (z : N)
  obtain ⟨b, hbs, hbspan, hbi⟩ := exists_linearIndependent k (Set.range red)
  have : Finite b := hbi.finite
  let : Fintype b := Fintype.ofFinite b
  let n := Fintype.card b
  let e : Fin n ≃ b := (Fintype.equivFin b).symm
  let w (i : Fin n) : V := (e i).val
  have hwi : LinearIndependent k w := hbi.comp e e.injective
  have hwr : Set.range w = b := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).property, fun h => ⟨e.symm ⟨x, h⟩, by
      change (e (e.symm ⟨x, h⟩)).val = x
      rw [e.apply_symm_apply]⟩⟩
  choose l hl using fun i : Fin n => hbs (e i).property
  have hw (i : Fin n) : red (l i) = w i := hl i
  have hfixed (i : Fin n) : wittResidueFrob A Ψ (w i) = w i := by
    rw [← hw, show red (l i) = PullbackModule.tmul q 1 ((l i : M) : N) from PullbackModule.toBase_apply _ _,
      wittResidueFrob_tmul, show Ψ ((l i : M) : N) = l i from (l i).property]
  refine ⟨n, ?_, ?_⟩
  · let R := LinearMap.range (PullbackModule.map q (linearizeCoh Ψ))
    let w' (i : Fin n) : R :=
      ⟨w i, hw i ▸ (by
        simpa only [red, PullbackModule.toBase_apply] using fixed_residue_in_range A Ψ (l i) (l i).property)⟩
    have hl' : LinearIndependent k w' := LinearIndependent.of_comp R.subtype hwi
    change n ≤ Module.finrank k R
    simpa only [Fintype.card_fin] using hl'.fintype_card_le_finrank
  · let u : (Fin n → O) →ₗ[O] M := ∑ i, (LinearMap.proj i).smulRight (l i)
    let I := IsLocalRing.maximalIdeal O
    have hcomplete : IsAdicComplete I (Fin n → O) :=
      AdicCompletion.isAdicComplete_of_finite_of_isNoetherianRing I _
    have hHaus : IsHausdorff I M := fixed_isHausdorff A Ψ
    refine ⟨u, surjective_of_mkQ_comp_surjective (I := I) (f := u) ?_⟩
    intro y
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
    have hzspan : red z ∈ Submodule.span k (Set.range w) := by
      rw [hwr, hbspan]
      exact Submodule.subset_span (Set.mem_range_self z)
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hzspan
    have hdz : wittResidueFrob A Ψ (red z) = red z := by
      dsimp only [red]
      rw [PullbackModule.toBase_apply, wittResidueFrob_tmul,
        show Ψ (z : N) = z from z.property]
    have hsum : ∑ i, (σ (d i) - d i) • w i = 0 := by
      have he := congrArg (wittResidueFrob A Ψ) hd
      simp only [map_sum, map_smulₛₗ, hfixed, hdz] at he
      rw [Finset.sum_congr rfl (fun i _ => sub_smul (σ (d i)) (d i) (w i)),
        Finset.sum_sub_distrib, he, hd, sub_self]
    have hd' (i : Fin n) : σ (d i) = d i :=
      sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hwi) _ hsum i)
    choose a ha using fun i => fixedResidue_coeff A (d i) (hd' i)
    have hu : red (u a) = red z := by
      rw [← hd]
      change (PullbackModule.toBase q N) ((u a : M) : N) = _
      have hsum' : u a = ∑ i, a i • l i := by
        simp only [u, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
      rw [hsum']
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (PullbackModule.toBase q N) (A.coeff (a i) • ((l i : M) : N)) = _
      rw [map_smulₛₗ, ha, ← hw]
    refine ⟨a, (Submodule.Quotient.eq (I • ⊤)).mpr ?_⟩
    apply fixed_mem_uniformizer A Ψ
    change ((u a : M) : N) - (z : N) ∈ _
    exact residue_tmul_eq_imp (by simpa only [red, PullbackModule.toBase_apply] using hu)

end

/-- Paper: Complete Lemma IV.2.5.3.3, p. 427. Fixed vectors form a finite
O_L-module in the free case. This rules out a spurious zero from finrank. -/
theorem fixedVectors_finite [Module.Finite A.W N] [Module.Free A.W N] :
    letI : Module (v.adicCompletionIntegers F) N := Module.compHom N A.coeff
    Module.Finite (v.adicCompletionIntegers F) (fixedVectors A Ψ) := by
  let : Module (v.adicCompletionIntegers F) N := Module.compHom N A.coeff
  obtain ⟨_, _, u, hu⟩ := fixed_finite_generators A Ψ
  exact Module.Finite.of_surjective u hu

/-- Paper: Complete (IV.2.5.3.7), p. 426. Fixed rank is bounded by the
residual rank of the linearization. -/
theorem fixedRank_le [Module.Finite A.W N] [Module.Free A.W N] :
    fixedRank A Ψ ≤ reducedRank A Ψ := by
  let : Module (v.adicCompletionIntegers F) N := Module.compHom N A.coeff
  obtain ⟨n, hn, u, hu⟩ := fixed_finite_generators A Ψ
  let f := (v.adicCompletionIntegers F).subtype
  let e := PullbackModule.piEquiv f n
  have hfinite := Module.Finite.equiv e.symm
  have hsurj : Function.Surjective (PullbackModule.map f u) := by
    intro y
    induction y using PullbackModule.inductionOn with
    | tmul r z =>
      obtain ⟨a, rfl⟩ := hu z
      exact ⟨PullbackModule.tmul f r a, PullbackModule.map_tmul f u r a⟩
    | add y z hy hz =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a + b, map_add _ _ _⟩
  calc
    fixedRank A Ψ ≤ Module.finrank (v.adicCompletion F) (PullbackModule f (Fin n → v.adicCompletionIntegers F)) :=
      LinearMap.finrank_le_finrank_of_surjective hsurj
    _ = n := by rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
    _ ≤ reducedRank A Ψ := hn

/-- Paper: Complete (IV.2.5.3.7), p. 426. Residual image rank is bounded
by free rank. -/
theorem reducedRank_le [Module.Finite A.W N] [Module.Free A.W N] :
    reducedRank A Ψ ≤ Module.finrank A.W N := by
  let r := IsLocalRing.residue A.W
  let b := (PullbackModule.mapEquiv r (Module.finBasis A.W N).equivFun).trans
    (PullbackModule.piEquiv r _)
  have := Module.Finite.equiv b.symm
  refine (Submodule.finrank_le (LinearMap.range
    (PullbackModule.map r (linearizeCoh Ψ)))).trans ?_
  rw [b.finrank_eq, Module.finrank_pi, Fintype.card_fin]

end Counting

section Point

open FixedVectorLine Limits Masullo.ADII.Scholze
open scoped Simplicial

-- In degree zero there are no boundaries. If cohomology is nonzero,
-- the unit of the cosimplicial algebra gives a nonzero fixed class.
private theorem normalized_fixed_unit {B : Type} [CommRing B]
    {Y : SimplexCategory ⥤ CommAlgCat.{0} B} {τ : B →+* B}
    {t : ∀ a, Y.obj a →+* Y.obj a} (U : NormalizedMap τ Y Y t)
    [Nontrivial (coh (DerivedCategory.Q.obj (prismCochains Y)) 0)] :
    ∃ z, z ≠ 0 ∧ cohomologyUnit τ U.derived 0 z = z := by
  let P := prismCochains Y
  have hi : Function.Injective (P.iCycles 0) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have h0 : readTerm Y 0 0 = 0 := by
    dsimp only [readTerm]
    erw [map_zero, map_zero]
    rfl
  obtain ⟨c, hc⟩ := unit_cycle Y
  have hu : readTerm Y 0 (P.iCycles 0 c) = 1 := hc
  have hn : c ≠ 0 := by
    intro h
    have he : (0 : Y.obj ⦋0⦌) = 1 := h0.symm.trans (by rw [← hu, h, map_zero])
    have : Subsingleton (Y.obj ⦋0⦌) := subsingleton_of_zero_eq_one he
    obtain ⟨z, hz⟩ := exists_ne (0 : coh (DerivedCategory.Q.obj P) 0)
    obtain ⟨w, rfl⟩ := classSurj P 0 z
    have hw : w = 0 := hi (readTerm_inj (X := Y) 0 (Subsingleton.elim _ _))
    exact hz (hw ▸ map_zero (cycleClass P 0).hom)
  have hx : IsZero (P.X (-1)) :=
    HomologicalComplex.isZero_extend_X _ _ _ (fun n => by rw [ComplexShape.embeddingUpNat_f]; omega)
  have := P.isIso_homologyπ (-1) 0 (by simp) (hx.eq_of_src _ _)
  have hj : Function.Injective (cycleClass P 0) :=
    ((DerivedCategory.homologyFunctorFactors _ 0).symm.app P).toLinearEquiv.injective.comp
      (asIso (P.homologyπ 0)).toLinearEquiv.injective
  refine ⟨cycleClass P 0 c, fun h => hn (hj (h.trans (map_zero (cycleClass P 0).hom).symm)), ?_⟩
  obtain ⟨w, hw, he⟩ := cycleAction τ P P U.chain U.derived U.adjoint 0 c
  refine he.trans (congrArg (cycleClass P 0) (hi (readTerm_inj (X := Y) 0 ?_)))
  rw [hw]
  exact (readTerm_map U 0 _).trans ((congrArg (t ⦋0⦌) hu).trans ((map_one _).trans hu.symm))

private theorem geometric_point {X : ObjectProperty.FullSubcategory (smoothBSchemes H)}
    (x : PlaceIndex F H) (A : WittPeriod G x) (K : DerivedCategory (ModuleCat.{0} S))
    (hf : finiteThrough K 0) (L : PrismaticComparison G X x K)
    (T : LaurentResolution G x A K L)
    [Nontrivial (coh (geometricLaurent G x A K) 0)] :
    ∃ Φ : coh (geometricLaurent G x A K) 0 →ₛₗ[A.varphi.toRingHom]
        coh (geometricLaurent G x A K) 0,
      InducesGeometricFrobenius G x A K L Φ ∧
        ∃ m, toGeometric G x A K 0 m ≠ 0 ∧ Φ (toGeometric G x A K 0 m) ≠ 0 := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} A.W) 0
  let e : coh (geometricLaurent G x A K) 0 ≃ₗ[A.W]
      coh (DerivedCategory.Q.obj (prismCochains T.rings)) 0 := (H.mapIso T.compare).toLinearEquiv
  have : Nontrivial (coh (DerivedCategory.Q.obj (prismCochains T.rings)) 0) :=
    e.injective.nontrivial
  let q := cohomologyUnit A.varphi.toRingHom T.action.derived 0
  let Φ := e.symm.toLinearMap.comp (q.comp e.toLinearMap)
  refine ⟨Φ, ⟨T, fun z => e.apply_symm_apply (q (e z))⟩, ?_⟩
  obtain ⟨z, hz, hfix⟩ := normalized_fixed_unit T.action
  have he : Φ (e.symm z) = e.symm z := by
    change e.symm (q (e (e.symm z))) = _
    rw [e.apply_symm_apply, show q z = z from hfix]
  let u := toGeometric G x A K 0
  by_contra! h
  have hzero (m) : Φ (u m) = 0 := by
    by_cases hm : u m = 0
    · rw [hm, map_zero]
    · exact h m hm
  have hall (y) : Φ (linearizeCoh u y) = 0 := by
    induction y using PullbackModule.inductionOn with
    | tmul b m =>
      rw [← mul_one b, ← PullbackModule.smul_tmul, map_smul, linearizeCoh_one, map_smulₛₗ,
        hzero, smul_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  obtain ⟨y, hy⟩ := (geometricScalar_bijective G x A K 0 hf 0 le_rfl).2 (e.symm z)
  have h' := hall y
  rw [show linearizeCoh u y = e.symm z from hy, he] at h'
  exact hz (e.symm.injective (h'.trans (map_zero e.symm).symm))

private theorem tail_of_zero (x : PlaceIndex F H) (A : WittPeriod G x)
    (K : DerivedCategory (ModuleCat.{0} S)) (h : IsZero K) :
    IsZero (coh (periodTail G x A K) 0) := by
  let f := A.u.comp (localDiscMap x.w)
  let U := DerivedCategory.Q.objPreimage ((bc f).obj K)
  have : (bc f).IsLeftAdjoint :=
    (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0} f).adjunction.isLeftAdjoint
  have hu : IsZero (DerivedCategory.Q.obj U) :=
    ((bc f).map_isZero h).of_iso
      (DerivedCategory.Q.objObjPreimageIso _)
  exact (DerivedCategory.homologyFunctor _ 0).map_isZero
    (zero_tail (A.base (canonicalLocalUniformizer x.v)) A.xi U hu)

private theorem pullback_rank_of_injective {R T M : Type} [CommRing R] [CommRing T] [IsDomain T]
    [AddCommGroup M] [Module R M] (f : R →+* T) (hf : Function.Injective f) :
    Module.finrank T (PullbackModule f M) = Module.finrank R M := by
  let : Algebra R T := f.toAlgebra
  have : FaithfulSMul R T := (faithfulSMul_iff_algebraMap_injective R T).mpr hf
  have hb : IsBaseChange T (TensorProduct.mk R T M 1) :=
    IsBaseChange.of_equiv (LinearEquiv.refl T _) fun _ => rfl
  exact hb.finrank_eq

private theorem fixedRank_eq_finrank {v : HeightOneSpectrum (𝓞 F)} (A : WittDVR v)
    {N : Type} [AddCommGroup N] [Module A.W N] (ψ : N →ₛₗ[A.varphi.toRingHom] N) :
    letI : Module (v.adicCompletionIntegers F) N := Module.compHom N A.coeff
    fixedRank A ψ = Module.finrank (v.adicCompletionIntegers F) (fixedVectors A ψ) :=
  letI : Module (v.adicCompletionIntegers F) N := Module.compHom N A.coeff
  pullback_rank_of_injective (M := fixedVectors A ψ) (v.adicCompletionIntegers F).subtype
    Subtype.val_injective

private theorem lineRanks {v : HeightOneSpectrum (𝓞 F)} (A : WittDVR v) :
    ∃ ψ : A.W →ₛₗ[A.varphi.toRingHom] A.W, ψ 1 = 1 ∧ ψ 0 ≠ ψ 1 ∧
      fixedRank A ψ = 1 ∧ reducedRank A ψ = 1 := by
  let ψ : A.W →ₛₗ[A.varphi.toRingHom] A.W :=
    { toFun := A.varphi
      map_add' := map_add A.varphi
      map_smul' := map_mul A.varphi }
  have h1 : ψ 1 = 1 := map_one A.varphi
  refine ⟨ψ, h1, by rw [map_zero, h1]; exact zero_ne_one, ?_⟩
  have hle := fixedRank_le A ψ
  have hup := reducedRank_le A ψ
  rw [Module.finrank_self] at hup
  have hlo : 1 ≤ fixedRank A ψ := by
    let O := v.adicCompletionIntegers F
    let : Module O A.W := Module.compHom A.W A.coeff
    let M := fixedVectors A ψ
    have : Module.Finite O M := fixedVectors_finite A ψ
    let j := LinearMap.toSpanSingleton O M (⟨1, h1⟩ : M)
    have hj : Function.Injective j := by
      intro a b h
      have hab : A.coeff a * 1 = A.coeff b * 1 := congrArg Subtype.val h
      rw [mul_one, mul_one] at hab
      exact A.faithful hab
    have hdim := LinearMap.finrank_le_finrank_of_injective hj
    rw [Module.finrank_self] at hdim
    rw [fixedRank_eq_finrank]
    exact hdim
  omega

/-- Paper: Complete (IV.2.5.3.4), p. 425. The integral and Laurent
ramified Witt rings with the first-division-point map for the specified place. -/
private theorem point_witt_period (x : PlaceIndex F H) : Nonempty (WittPeriod G x) := by
  let p := residueChar x.v
  have : Fact p.Prime := ⟨residueChar_prime x.v⟩
  obtain ⟨R, _⟩ := deRhamPeriods_exist p
  obtain ⟨U⟩ := divisionTower_exists G x.liesOver (p := p) rfl
  obtain ⟨J⟩ := periodEvaluation_exists R U
  obtain ⟨W, comm, dom, dvr, j, φ, hj, hu, hc, hclosed, hf, hq, hk, hv, hpos, hi, hmod⟩ :=
    FixedVectorPeriod.laurent_ring J
  obtain ⟨e, hd, ht, he⟩ := FixedVectorPeriod.embedding U
  let b := LocalDisc.fromBase F H x.w (𝓞 F)
  have hX : b PowerSeries.X = familyDivisionFactor G x.v x.w (𝓞 F) 0 :=
    congrArg b (show G.localDivisionFactor x.v x.w 0 = PowerSeries.X from PowerSeries.map_X _).symm
  refine ⟨{
    W := W
    coeff := j.comp J.W.ol
    faithful := hj.comp J.W.faithful
    uniformizer := hu
    complete := hc
    closed := hclosed
    varphi := φ
    fixes := fun z => (hf (J.W.ol z)).symm.trans (congrArg j (J.W.phi_ol z))
    liftQ := hq
    P := J.W.P
    inc := j
    inj := hj
    base := J.W.ol
    extendsBase := rfl
    frob := J.W.φ
    commute := hf
    completeP := J.W.complete
    C := ℂ_[p]
    embed := e
    dense := hd
    topology := ht
    OC := 𝓞_ℂ_[p]
    integers := algebraMap 𝓞_ℂ_[p] ℂ_[p]
    faithfulOC := Subtype.val_injective
    unitBall := ?_
    theta := J.W.θL
    surj := FixedVectorPeriod.theta_surjective J
    xi := J.i 1 (familyDivisionFactor G x.v x.w (𝓞 F) 1)
    kernel := J.first_parameter.symm
    u := (J.i 1).comp b
    eta := (J.i 0).comp b
    untwist := ?_
    equivariant := FixedVectorPeriod.untwisted_frob J
    coefficients := FixedVectorPeriod.untwisted_coeff J
    specializes := ?_
    origin := ?_
    primitive := ?_
    tilt := FixedVectorPeriod.tilt_coordinates J.W
    division := rfl
    integralTilt := hk
    tiltValuation := hv
    positive := hpos
    invert := hi
    modPi := hmod
  }⟩
  · exact Set.ext fun z => ⟨fun ⟨a, ha⟩ => ha ▸ (FixedVectorPeriod.complex_integer _).mp a.property,
      fun hz => ⟨⟨z, (FixedVectorPeriod.complex_integer z).mpr hz⟩, rfl⟩⟩
  · rw [PeriodEvaluation.i, pow_one]
    rfl
  · intro a
    rw [RingHom.comp_apply, ← RingHom.comp_apply J.W.θL (J.i 0), J.theta_i, U.constants, he]
    rfl
  · rw [RingHom.comp_apply, hX, ← RingHom.comp_apply J.W.θL (J.i 0), J.theta_i]
    exact U.point_zero
  · rw [RingHom.comp_apply, hX, ← RingHom.comp_apply J.W.θL (J.i 1), J.theta_i]
    exact U.point_one_ne_zero

private theorem complete_finite (x : PlaceIndex F H) (K : DerivedCategory (ModuleCat.{0} S))
    (hf : ∀ a, Module.Finite S (coh K a)) :
    IsIso (toLocalCompletion (g := g) x K) := by
  refine (DerivedCategory.isIso_iff _ _).mpr fun j => ?_
  exact localCompletion_isoAt (g := g) x K j.toNat (fun a _ => hf a) j (by omega)

/-- Paper: Complete IV.2.5.2 (2), p. 424. Use the point comparison of
the structure crystal on the free line itself. -/
private theorem point_comparison (x : PlaceIndex F H) :
    let K := (DerivedCategory.singleFunctor (ModuleCat.{0} S) 0).obj (ModuleCat.of S S)
    ∃ X : ObjectProperty.FullSubcategory (smoothBSchemes H),
      IsIso X.obj.hom ∧ Nonempty (PrismaticComparison G X x K) := by
  intro K
  obtain ⟨X, C, _, L, hX, _, _, ⟨e⟩, _⟩ := crystal_criterion_witness G
  have : IsIso (toLocalCompletion (g := g) x K) :=
    complete_finite x K FixedVectorLine.finite_line
  have : IsIso (toLocalCompletion (g := g) x C.M) := by
    refine complete_finite x C.M fun a => ?_
    let u := (DerivedCategory.homologyFunctor (ModuleCat.{0} S) a).mapIso e
    exact (Module.Finite.equiv_iff u.toLinearEquiv).mpr (FixedVectorLine.finite_line a)
  let j := (asIso (toLocalCompletion (g := g) x K)).symm ≪≫
    (bc (localDiscMap x.w)).mapIso e.symm ≪≫ asIso (toLocalCompletion (g := g) x C.M)
  exact ⟨X, hX, FixedVectorLine.transport_comparison G (L x) j⟩

/-- Paper: Complete Lemma IV.2.5.3.2, p. 426. The base point case of
Laurent extension of a given prismatic resolution, including compatibility
of the comparison with global sections in each degree. -/
private theorem point_extension (x : PlaceIndex F H) (A : WittPeriod G x)
    {X : ObjectProperty.FullSubcategory (smoothBSchemes H)} (hX : IsIso X.obj.hom) :
    let K := (DerivedCategory.singleFunctor (ModuleCat.{0} S) 0).obj (ModuleCat.of S S)
    ∀ L : PrismaticComparison G X x K, Nonempty (LaurentResolution G x A K L) := by
  sorry

end Point

/-- Paper: Complete IV.2.5.3, p. 427. Joint witness with a nonconstant
semilinear endomorphism on the Witt line, and i=0 on the free S-line. -/
theorem fixedRank_witness (x : PlaceIndex F H) :
    ∃ (A : WittPeriod G x) (ψ : A.W →ₛₗ[A.varphi.toRingHom] A.W),
      ψ 1 = 1 ∧ ψ 0 ≠ ψ 1 ∧ fixedRank A.toWittDVR ψ = 1 ∧ reducedRank A.toWittDVR ψ = 1 ∧
      let K := (DerivedCategory.singleFunctor (ModuleCat.{0} S) 0).obj (ModuleCat.of S S)
      finiteThrough K 0 ∧
      (∃ (X : ObjectProperty.FullSubcategory (smoothBSchemes H))
          (L : PrismaticComparison G X x K)
          (Φ : coh (A := A.W) (geometricLaurent G x A K) 0 →ₛₗ[A.varphi.toRingHom]
            coh (A := A.W) (geometricLaurent G x A K) 0),
        IsIso X.obj.hom ∧ InducesGeometricFrobenius G x A K L Φ ∧
          ∃ m, toGeometric G x A K 0 m ≠ 0 ∧ Φ (toGeometric G x A K 0 m) ≠ 0) ∧
      Nontrivial (coh (A := A.W) (geometricLaurent G x A K) 0) ∧ Limits.IsZero (coh (periodTail G x A
        (((DerivedCategory.TStructure.t (C := ModuleCat.{0} S)).truncGE 3).obj K)) 0) := by
  obtain ⟨A⟩ := point_witt_period G x
  obtain ⟨ψ, h1, hne, hr, hred⟩ := lineRanks A.toWittDVR
  let K := (DerivedCategory.singleFunctor (ModuleCat.{0} S) 0).obj (ModuleCat.of S S)
  have hf : finiteThrough K 0 := fun a _ => FixedVectorLine.finite_line a
  have := FixedVectorLine.nontrivial_line (A.inc.comp (A.u.comp (localDiscMap x.w)))
  have hn : Nontrivial (coh (geometricLaurent G x A K) 0) :=
    (geometricScalar_bijective G x A K 0 hf 0 le_rfl).1.nontrivial
  obtain ⟨X, hX, ⟨L⟩⟩ := point_comparison G x
  obtain ⟨T⟩ := point_extension G x A hX L
  obtain ⟨Φ, hΦ⟩ := geometric_point G x A K hf L T
  exact ⟨A, ψ, h1, hne, hr, hred, hf, ⟨X, L, Φ, hX, hΦ⟩, hn,
    tail_of_zero G x A _ FixedVectorLine.trunc_line⟩

end Masullo.PartIV.Shtukas
