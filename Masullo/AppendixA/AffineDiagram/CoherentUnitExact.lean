module

public import Masullo.AppendixA.AffineDiagram.CoherentUnit

/-! Complete, Appendix A, Lemma A.4.2.16, p. 520 (TeX 44932–44955).
The comparison on étale neighbourhoods uses the additional polynomial factor of
(A.4.2.25). We use strict diagrams of cochain complexes and objectwise quasi-isomorphisms,
as in (A.4.2.15). -/

public section
noncomputable section

namespace Masullo.ADI.AffineDiagram

open CategoryTheory Limits Masullo.ADI.Primewise
open scoped TensorProduct Classical

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "CZ[" m "]" => CochainComplex (ModuleCat (Sm m)) ℤ
attribute [local instance] HasDerivedCategory.standard

section EnlargedGraph

variable (Ch : Choices) {d : ℕ} {σ : Str}

local notation "nStar[" hs "]" => vars Ch σ hs + d
local notation "Iord[" hs ", " nb "]" =>
  RingHom.ker (AlgHom.toRingHom (augStar Ch σ hs nb)) ⊔ hIdeal P[nStar[hs]]
local notation "Hord[" hs ", " nb "]" => AdicCompletion Iord[hs, nb] P[nStar[hs]]
local notation "Rhat" => AdicCompletion (hIdeal (AffObj.ring (Functor.obj last σ)))
  (AffObj.ring (Functor.obj last σ))
local notation "chart[" nb "]" => Nbhd.chart nb (Fin.last (Str.len σ))

/-- Paper: Complete Lemma A.4.2.16, p. 520. The unique section into the ordinary
completion of the enlarged graph, fixing the extra coordinates and reducing to the
identity on the common quotient by the graph ideal and `h`. -/
theorem existsUnique_starSection
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) :
    ∃! s : Rhat →ₐ[S] Hord[hσ, nb],
      (∀ j : Fin d, s ((chart[nb]).coord j) = algebraMap P[nStar[hσ]] Hord[hσ, nb]
        (MvPolynomial.X (Fin.natAdd (vars Ch σ hσ) j))) ∧
      ∀ b : P[nStar[hσ]], AdicCompletion.evalOneₐ Iord[hσ, nb]
        (s (algebraMap (last.obj σ).ring Rhat (augStar Ch σ hσ nb b))) =
          Ideal.Quotient.mk Iord[hσ, nb] b := by
  sorry

/-- Paper: Complete Lemma A.4.2.16, p. 520. The coefficient section determined by the
inherited coordinates. -/
def starSection
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) : Rhat →ₐ[S] Hord[hσ, nb] :=
  (existsUnique_starSection Ch hσ nb).exists.choose

/-- The section is the unique lift specified by the extra coordinates and the graph quotient. -/
theorem starSection_def
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) :
    starSection Ch hσ nb = (existsUnique_starSection Ch hσ nb).exists.choose := by rfl

local notation "Istar[" hs ", " nb ", " p "]" => idealStarAt Ch p σ hs nb
local notation "Estar[" hs ", " nb ", " p ", " m "]" => hPrecComplex p Istar[hs, nb, p] m
local notation "Pp[" hs ", " p "]" => MvPolynomial (Fin nStar[hs]) (Sp p)

section

open Masullo.ADII (h qInt)
open TauCeti

variable (p : Nat.Primes)

private theorem cue342_h_dvd_qInt_sub : h ∣ qInt p.val - (p.val : S) := by
  rw [ADII.qInt_eq_sum]
  have : (p.val : S) = ∑ _i ∈ Finset.range p.val, (1 : S) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [this, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_
  have := sub_dvd_pow_sub_pow (Polynomial.X : S) 1 i
  rwa [one_pow] at this

variable {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p)))

private theorem cue342_fraction_mem (x : MvPolynomial (Fin e) (Sp p)) (hx : x ∈ I) :
    (toricAmbient p e).fraction p x ∈ envelopeAlg p I :=
  Algebra.subset_adjoin ⟨x, hx, 0, rfl⟩

private theorem cue342_mul_fraction (x : MvPolynomial (Fin e) (Sp p)) :
    algebraMap _ (Localization ((toricAmbient p e).denoms p))
        (algebraMap S (MvPolynomial (Fin e) (Sp p)) (qInt p.val)) *
        (toricAmbient p e).fraction p x =
      algebraMap _ (Localization ((toricAmbient p e).denoms p))
        ((toricAmbient p e).lambda.adams p.val x) := by
  let d : (toricAmbient p e).denoms p := ⟨algebraMap S (MvPolynomial (Fin e) (Sp p)) (qInt p.val),
    (le_sup_right : Submonoid.closure _ ≤ (toricAmbient p e).denoms p)
      (Submonoid.subset_closure ⟨0, rfl⟩)⟩
  exact (congrArg (algebraMap _ (Localization ((toricAmbient p e).denoms p)) d.val * ·)
    (Localization.mk_eq_mk'_apply _ d)).trans (IsLocalization.mk'_spec' _ _ d)

private theorem cue342_pow_mem_ph (x : MvPolynomial (Fin e) (Sp p)) (hx : x ∈ I) :
    algebraMap _ (envelopeAlg p I) x ^ p.val ∈ phIdeal p (envelopeAlg p I) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let := (toricAmbient p e).deltaRing p
  obtain ⟨c, hc⟩ := cue342_h_dvd_qInt_sub p
  let fr : envelopeAlg p I := ⟨_, cue342_fraction_mem p I x hx⟩
  let δx : envelopeAlg p I := algebraMap _ _ (DeltaRing.delta p.val x)
  have key : algebraMap _ (envelopeAlg p I) x ^ p.val =
      algebraMap S (envelopeAlg p I) h * (algebraMap S (envelopeAlg p I) c * fr) +
        (p.val : envelopeAlg p I) * (fr - δx) := by
    apply Subtype.ext
    have hfr := cue342_mul_fraction p x
    rw [← ADII.Ambient.frobenius_deltaRing, DeltaRing.frobenius_apply, map_add, map_pow, map_mul,
      map_natCast] at hfr
    have hd := congrArg (fun s : S ↦ algebraMap _ (Localization ((toricAmbient p e).denoms p))
      (algebraMap S (MvPolynomial (Fin e) (Sp p)) s)) hc
    simp only [map_sub, map_natCast, map_mul] at hd
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_sub,
      SubringClass.coe_natCast, Subalgebra.coe_algebraMap, δx, fr,
      IsScalarTower.algebraMap_apply S (MvPolynomial (Fin e) (Sp p))
        (Localization ((toricAmbient p e).denoms p))]
    linear_combination (-1 : Localization ((toricAmbient p e).denoms p)) * hfr +
      (toricAmbient p e).fraction p x * hd
  rw [key, phIdeal]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))

private theorem cue342_pow_le_rectA (A : Type*) [CommRing A] [Algebra S A] (n : ℕ) :
    phIdeal p A ^ (2 * n) ≤ rectIdeal p A n n := by
  have hJ : phIdeal p A = Ideal.span {(p.val : A)} ⊔ Ideal.span {algebraMap S A h} := by
    rw [phIdeal, Ideal.span_insert]
  have hR : rectIdeal p A n n =
      Ideal.span {(p.val : A)} ^ n ⊔ Ideal.span {algebraMap S A h} ^ n := by
    rw [rectIdeal, Ideal.span_insert, Ideal.span_singleton_pow, Ideal.span_singleton_pow]
  rw [hJ, hR, two_mul]
  exact Ideal.sup_pow_add_le_pow_sup_pow

private def cue342_powerSystem {A : Type} [CommRing A] (I : Ideal A) : System A :=
  ⟨(I ^ ·), fun _ _ hmn ↦ Ideal.pow_le_pow_right hmn⟩

private def cue342_toPowerSystem {A : Type} [CommRing A] (I : Ideal A) :
    AdicCompletion I A →+* (cue342_powerSystem I).limit where
  toFun x := ⟨fun n ↦ AdicCompletion.evalₐ I n x, by
    refine TauCeti.mem_ringTowerLimit.mpr fun n ↦ ?_
    obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I A x
    change Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n))
      (AdicCompletion.evalₐ I (n + 1) (AdicCompletion.mk I A a)) =
        AdicCompletion.evalₐ I n (AdicCompletion.mk I A a)
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factor_mk]
    exact AdicCompletion.Ideal.mk_eq_mk I (Nat.le_succ n) a⟩
  map_one' := Subtype.ext (funext fun n ↦ map_one (AdicCompletion.evalₐ I n))
  map_zero' := Subtype.ext (funext fun n ↦ map_zero (AdicCompletion.evalₐ I n))
  map_add' x y := Subtype.ext (funext fun n ↦ map_add (AdicCompletion.evalₐ I n) x y)
  map_mul' x y := Subtype.ext (funext fun n ↦ map_mul (AdicCompletion.evalₐ I n) x y)

private theorem cue342_extension_unique {A B : Type} [CommRing A] [CommRing B]
    (O : Ideal A) (T : System B) (f g : AdicCompletion O A →+* T.limit)
    (hfg : ∀ b : A, f (algebraMap A (AdicCompletion O A) b) = g (algebraMap A (AdicCompletion O A) b))
    (hf : ∀ n, ∃ k, ∀ x, x.val k = 0 → (f x).val n = 0)
    (hg : ∀ n, ∃ k, ∀ x, x.val k = 0 → (g x).val n = 0) :
    f = g := by
  refine RingHom.ext fun x ↦ Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨k, hk⟩ := hf n
  obtain ⟨l, hl⟩ := hg n
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective O A x
  let b := c.val (max k l)
  let x := AdicCompletion.mk O A c
  have hd : (x - algebraMap A (AdicCompletion O A) b).val (max k l) = 0 := by
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply]
    change x.val (max k l) - (AdicCompletion.of O A b).val (max k l) = 0
    rw [AdicCompletion.of_apply, sub_eq_zero]
    rfl
  have hz (i : ℕ) (hi : i ≤ max k l) :
      (x - algebraMap A (AdicCompletion O A) b).val i = 0 := by
    rw [← (x - algebraMap A (AdicCompletion O A) b).prop hi, hd, map_zero]
  have h1 := hk _ (hz k (le_max_left _ _))
  have h2 := hl _ (hz l (le_max_right _ _))
  rw [map_sub, AddSubgroupClass.coe_sub, Pi.sub_apply, sub_eq_zero] at h1 h2
  exact h1.trans ((congrArg (fun z : T.limit ↦ z.val n) (hfg b)).trans h2.symm)

private theorem cue342_exists_coeff {n : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (ε : P[n] →ₐ[S] R) (m : ℕ) :
    let I := RingHom.ker (MvPolynomial.aeval fun j : Fin n ↦ (1 : Sp p) ⊗ₜ[S] ε (MvPolynomial.X j) :
      MvPolynomial (Fin n) (Sp p) →ₐ[Sp p] Sp p ⊗[S] R).toRingHom
    let O := RingHom.ker ε.toRingHom ⊔ hIdeal P[n]
    ∃! κ : AdicCompletion O P[n] →+* envelopeHPrec p I m,
      (∀ b : P[n], κ (algebraMap P[n] (AdicCompletion O P[n]) b) =
        (rectSystem p (envelopeAlg p I) m).of
          (algebraMap (MvPolynomial (Fin n) (Sp p)) (envelopeAlg p I) (toSp p n b))) ∧
      ∀ a : ℕ, ∃ k : ℕ, ∀ x, x.val k = 0 → hPrecToRect p I m a (κ x) = 0 := by
  dsimp only
  let eAt : MvPolynomial (Fin n) (Sp p) →ₐ[Sp p] Sp p ⊗[S] R :=
    MvPolynomial.aeval fun j ↦ (1 : Sp p) ⊗ₜ[S] ε (MvPolynomial.X j)
  let I := RingHom.ker eAt.toRingHom
  let O := RingHom.ker ε.toRingHom ⊔ hIdeal P[n]
  let E := envelopeAlg p I
  let T := rectSystem p E m
  let ψ := (algebraMap (MvPolynomial (Fin n) (Sp p)) E).comp (toSp p n).toRingHom
  have he : (eAt.restrictScalars S).comp (toSp p n) =
      (Algebra.TensorProduct.includeRight (R := S) (A := Sp p) (B := R)).comp ε := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, toSp, MvPolynomial.mapAlgHom_apply,
      MvPolynomial.map_X, AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply]
    exact MvPolynomial.aeval_X _ _
  have hh : ψ (algebraMap S P[n] h) = algebraMap S E h := by
    change algebraMap (MvPolynomial (Fin n) (Sp p)) E (toSp p n (algebraMap S P[n] h)) = _
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply S (MvPolynomial (Fin n) (Sp p)) E]
  have hrad : Ideal.map ψ O ≤ (phIdeal p E).radical := by
    rw [Ideal.map_le_iff_le_comap, sup_le_iff]
    constructor
    · intro b hb
      refine ⟨p.val, cue342_pow_mem_ph p I _ ?_⟩
      have hb0 : ε b = 0 := RingHom.mem_ker.mp hb
      exact RingHom.mem_ker.mpr ((AlgHom.congr_fun he b).trans (by
        rw [AlgHom.comp_apply, hb0, map_zero]))
    · rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, hh]
      exact Ideal.le_radical (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
    (Ideal.FG.map (IsNoetherian.noetherian O) ψ)
  let index (a : ℕ) := k * (2 * (a + m))
  have hindex : Monotone index := fun a b hab ↦
    Nat.mul_le_mul_left k (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hab m))
  have hlevel (a : ℕ) : O ^ index a ≤ (T.level a).comap ψ := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, pow_mul]
    exact (Ideal.pow_right_mono hk _).trans ((cue342_pow_le_rectA p E (a + m)).trans
      (rectIdeal_anti p E (Nat.le_add_right a m) (Nat.le_add_left m a)))
  let κ := ((cue342_powerSystem O).map T ψ index hindex hlevel).comp (cue342_toPowerSystem O)
  have hκ (x : AdicCompletion O P[n]) (a : ℕ) :
      (κ x).val a = Ideal.quotientMap (T.level a) ψ (hlevel a) (AdicCompletion.evalₐ O (index a) x) :=
    rfl
  have hpoly (b : P[n]) : κ (algebraMap P[n] (AdicCompletion O P[n]) b) = T.of (ψ b) := by
    apply Subtype.ext
    funext a
    rw [hκ, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
      AdicCompletion.evalₐ_of, Ideal.quotientMap_mk]
    rfl
  have hc (a : ℕ) : ∃ k, ∀ x : AdicCompletion O P[n], x.val k = 0 → (κ x).val a = 0 := by
    refine ⟨index a, fun x hx ↦ ?_⟩
    rw [hκ, ← AdicCompletion.factor_eval_eq_evalₐ _ _ (le_of_eq (Ideal.mul_top _)),
      AdicCompletion.eval_apply, hx, map_zero, map_zero]
  exact ⟨κ, ⟨hpoly, hc⟩, fun κ' hκ' ↦
    cue342_extension_unique O T κ' κ (fun b ↦ (hκ'.1 b).trans (hpoly b).symm) hκ'.2 hc⟩

end

/-- Paper: Complete Lemma A.4.2.16, p. 520. The continuous coefficient map from the
ordinary completion of the enlarged graph into its primewise envelope at precision `m`. -/
theorem existsUnique_starCoeff
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (p : Nat.Primes) (m : ℕ) :
    ∃! κ : Hord[hσ, nb] →+* envelopeHPrec p Istar[hσ, nb, p] m,
      (∀ b : P[nStar[hσ]], κ (algebraMap P[nStar[hσ]] Hord[hσ, nb] b) =
        (rectSystem p (envelopeAlg p Istar[hσ, nb, p]) m).of
          (algebraMap Pp[hσ, p] (envelopeAlg p Istar[hσ, nb, p]) (toSp p nStar[hσ] b))) ∧
      ∀ a : ℕ, ∃ k : ℕ, ∀ x : Hord[hσ, nb], x.val k = 0 →
        hPrecToRect p Istar[hσ, nb, p] m a (κ x) = 0 := by
  exact cue342_exists_coeff p (augStar Ch σ hσ nb) m

/-- Paper: Complete Lemma A.4.2.16, p. 520. The coefficient map into the
primewise envelope is the continuous extension of the polynomial map. -/
def starCoeff
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (p : Nat.Primes) (m : ℕ) :
    Hord[hσ, nb] →+* envelopeHPrec p Istar[hσ, nb, p] m :=
  (existsUnique_starCoeff Ch hσ nb p m).exists.choose

/-- The map into the primewise envelope is determined by its values on polynomials and continuity. -/
theorem starCoeff_def
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (p : Nat.Primes) (m : ℕ) :
    starCoeff Ch hσ nb p m = (existsUnique_starCoeff Ch hσ nb p m).exists.choose := by rfl

/-- Paper: Complete Lemma A.4.2.16, p. 520. The primewise map from the inherited
coordinate complex is given by the étale section on the additional exterior symbols. -/
theorem existsUnique_inheritedStarPrime
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (p : Nat.Primes) (m : ℕ) :
    ∃! j : (chart[nb]).complex ⟶ Estar[hσ, nb, p, m],
      (∀ r x (J : Fin r ↪o Fin d),
        j.f r x (J.trans (Fin.natAddOrderEmb (vars Ch σ hσ))) =
          starCoeff Ch hσ nb p m (starSection Ch hσ nb (x J))) ∧
      ∀ r x (K : Fin r ↪o Fin nStar[hσ]),
        (∀ J : Fin r ↪o Fin d, K ≠ J.trans (Fin.natAddOrderEmb (vars Ch σ hσ))) →
        j.f r x K = 0 := by
  sorry

/-- Paper: Complete Lemma A.4.2.16, p. 520. The inherited section on the `p`-entry of
the enlarged arithmetic square. -/
def inheritedStarPrime
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (p : Nat.Primes) (m : ℕ) :
    (chart[nb]).complex ⟶ Estar[hσ, nb, p, m] :=
  (existsUnique_inheritedStarPrime Ch hσ nb p m).exists.choose

/-- The primewise map is determined by its coefficients on and off the additional wedges. -/
theorem inheritedStarPrime_def
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (p : Nat.Primes) (m : ℕ) :
    inheritedStarPrime Ch hσ nb p m =
      (existsUnique_inheritedStarPrime Ch hσ nb p m).exists.choose := by rfl

/-- Paper: Complete Lemma A.4.2.16, p. 520. The enlarged graph's primewise evaluation
is inverse Taylor followed by the enlarged augmentation on polynomial forms, extended
continuously after clearing a power of `p`. -/
theorem existsUnique_evalStarPrime
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (p : Nat.Primes) (m : ℕ) :
    ∃! e : (toSmC m).obj Estar[hσ, nb, p, m] ⟶ (ratCC m).obj ((dpFunctor m p).obj (last.obj σ)),
      (∀ (r : ℕ) (b : P[nStar[hσ]]) (J : Fin r ↪o Fin nStar[hσ]) (y : Rm P[nStar[hσ]] m),
        rmLocOf _ m y = (taylorDenom m : RmLoc P[nStar[hσ]] m) *
          taylorSetInv (Graph.identityChart nStar[hσ]) m J (rmLocOf _ m (rmMk _ m b)) →
        (toSmUnitC m Estar[hσ, nb, p, m] ≫ (resC m).map e).f r
            (fun K ↦ if K = J then
              (rectSystem p (envelopeAlg p Istar[hσ, nb, p]) m).of
                (algebraMap Pp[hσ, p] (envelopeAlg p Istar[hσ, nb, p]) (toSp p nStar[hσ] b)) else 0) =
          (ratC m).map ((pUnitC m p ((dFunctor m).obj (last.obj σ))).f r)
            ((rmMap (augStar Ch σ hσ nb) m y • exteriorPower.ιMulti (Rm (last.obj σ).ring m) r
                (fun k ↦ KaehlerDifferential.D (Sm m) (Rm (last.obj σ).ring m)
                  (rmMk _ m (augStar Ch σ hσ nb (MvPolynomial.X (J k))))) :
                    ((dFunctor m).obj (last.obj σ)).X r) ⊗ₜ[ℤ] ((taylorDenom m : ℚ)⁻¹))) ∧
      ∃ k : ℕ, (m < p.val → k = 0) ∧
        ∃ e₀ : Estar[hσ, nb, p, m] ⟶ (resC m).obj ((dpFunctor m p).obj (last.obj σ)),
          (((p.val ^ k : ℕ) : ℤ) • (toSmUnitC m Estar[hσ, nb, p, m] ≫ (resC m).map e) =
            e₀ ≫ (resC m).map (ratUnitC m _)) ∧
          ∀ a : ℕ, ∃ b : ℕ, ∀ (r : ℕ) (x : (Estar[hσ, nb, p, m]).X r),
            (∀ J, hPrecToRect p Istar[hσ, nb, p] m b (x J) = 0) →
            (e₀.f r x : AdicCompletion (Ideal.span {((p.val : ℕ) : Sm m)})
              (⋀[Rm (last.obj σ).ring m]^r (Ω[Rm (last.obj σ).ring m⁄Sm m]))).val a = 0 := by
  sorry

/-- Paper: Complete Lemma A.4.2.16, p. 520. Ordinary evaluation on a primewise entry of
the enlarged graph. -/
def evalStarPrime
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (p : Nat.Primes) (m : ℕ) :
    (toSmC m).obj Estar[hσ, nb, p, m] ⟶ (ratCC m).obj ((dpFunctor m p).obj (last.obj σ)) :=
  (existsUnique_evalStarPrime Ch hσ nb p m).exists.choose

/-- The primewise evaluation is the map characterized on polynomial forms and by continuity. -/
theorem evalStarPrime_def
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (p : Nat.Primes) (m : ℕ) :
    evalStarPrime Ch hσ nb p m = (existsUnique_evalStarPrime Ch hσ nb p m).exists.choose := by rfl

local notation "prodStar[" hs ", " nb ", " m "]" =>
  (∏ᶜ fun p : Nat.Primes ↦ Functor.obj (toSmC m) Estar[hs, nb, p, m])

/-- Paper: Complete Lemma A.4.2.16, p. 520. The enlarged evaluation into the rationalization
of the product has the primewise evaluations as its components. -/
theorem existsUnique_evalStar
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (m : ℕ) :
    ∃! e : prodStar[hσ, nb, m] ⟶ wComplex m (last.obj σ),
      e ≫ piComparison (ratCC m) (fun p ↦ (dpFunctor m p).obj (last.obj σ)) =
        Limits.Pi.map (fun p ↦ evalStarPrime Ch hσ nb p m) := by
  sorry

/-- Paper: Complete Lemma A.4.2.16, p. 520. The difference of the diagonal and the
enlarged graph evaluation, whose shifted cone is the enlarged arithmetic fibre. -/
@[expose] def starFiberMap
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (m : ℕ) :
    (ratCC m).obj ((dFunctor m).obj (last.obj σ)) ⊞ prodStar[hσ, nb, m] ⟶ wComplex m (last.obj σ) :=
  biprod.desc (diagW m (last.obj σ)) (-(existsUnique_evalStar Ch hσ nb m).exists.choose)

/-- Paper: Complete Lemma A.4.2.16, p. 520. The arithmetic fibre of the enlarged graph
of (A.4.2.25), with the two ordinary entries at the same last algebra. -/
@[expose] def starFiber
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (m : ℕ) : CZ[m] :=
  CochainComplex.mappingCocone ((extZ m).map (starFiberMap Ch hσ nb m))

local notation "factorSource[" hs ", " nb ", " m "]" =>
  biprod.map (𝟙 (Functor.obj (ratCC m) (Functor.obj (dFunctor m) (Functor.obj last σ))))
    (Limits.Pi.map (fun p : Nat.Primes ↦ CategoryTheory.Functor.map (toSmC m)
      (faceHPrec p (idealAt Ch p σ hs) (Fin.castAddOrderEmb d)
        Istar[hs, nb, p] m (idealAt_le_star Ch p σ hs nb))))
local notation "inheritedSource[" hs ", " nb ", " m "]" => biprod.lift (taylorEvalQ m chart[nb])
  (Pi.lift (fun p : Nat.Primes ↦ CategoryTheory.Functor.map (toSmC m)
    (inheritedStarPrime Ch hs nb p m)))

section

private theorem cue342_taylorInv_rename {n n' r : ℕ} (κ : Fin n ↪o Fin n') (m : ℕ)
    (J : Fin r ↪o Fin n) (b : RmLoc P[n] m) :
    taylorSetInv (Graph.identityChart n') m (J.trans κ) (rmLocMap (MvPolynomial.rename κ) m b) =
      rmLocMap (MvPolynomial.rename κ) m (taylorSetInv (Graph.identityChart n) m J b) := by
  let F := rmLocMap (MvPolynomial.rename (R := S) κ) m
  let T := taylorChart (Graph.identityChart n) m
  let T' := taylorChart (Graph.identityChart n') m
  let U := taylorChartInv (Graph.identityChart n) m
  let U' := taylorChartInv (Graph.identityChart n') m
  have hInv (i : Fin n) (z : RmLoc P[n] m) : U' (κ i) (F z) = F (U i z) := by
    have h1 : T i (U i z) = z :=
      LinearMap.congr_fun (taylorChart_inv (Graph.identityChart n) m i).1 z
    have h2 : ∀ w, U' (κ i) (T' (κ i) w) = w := fun w ↦
      LinearMap.congr_fun (taylorChart_inv (Graph.identityChart n') m (κ i)).2 w
    have h3 : T' (κ i) (F (U i z)) = F z :=
      (taylorChart_rename m κ.toEmbedding i (U i z)).trans (congrArg F h1)
    rw [← h3, h2]
  have hList (L : List (Fin n)) :
      ∀ a, (L.map (fun i ↦ U' (κ i))).prod (F a) = F ((L.map U).prod a) := by
    induction L with
    | nil => intro a; rfl
    | cons i L ih =>
      intro a
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih]
      exact hInv i _
  change (List.ofFn fun k ↦ U' (κ (J k))).prod (F b) =
    F ((List.ofFn fun k ↦ U (J k)).prod b)
  rw [List.ofFn_comp' J U, List.ofFn_comp' J (fun i ↦ U' (κ i))]
  exact hList (List.ofFn J) b

private theorem cue342_face_poly {n n' r : ℕ} (p : Nat.Primes) (m : ℕ)
    (I : Ideal (MvPolynomial (Fin n) (Sp p))) (ι : Fin n ↪o Fin n')
    (I' : Ideal (MvPolynomial (Fin n') (Sp p)))
    (hi : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin n) (Sp p) →ₐ[Sp p] _))
    (J : Fin r ↪o Fin n) (b : P[n]) :
    (faceHPrec p I ι I' m hi).f r (fun K ↦ if K = J then
      (rectSystem p (envelopeAlg p I) m).of (algebraMap _ (envelopeAlg p I) (toSp p n b)) else 0) =
      (fun K ↦ if K = J.trans ι then
        (rectSystem p (envelopeAlg p I') m).of
          (algebraMap _ (envelopeAlg p I') (toSp p n' (MvPolynomial.rename ι b))) else 0) := by
  let pol : envelopeHPrec p I m := (rectSystem p (envelopeAlg p I) m).of
    (algebraMap (MvPolynomial (Fin n) (Sp p)) (envelopeAlg p I) (toSp p n b))
  have hcoeff : envelopeHPrecMap p I ι.toEmbedding I' hi m pol =
      (rectSystem p (envelopeAlg p I') m).of
        (algebraMap _ (envelopeAlg p I') (toSp p n' (MvPolynomial.rename ι b))) := by
    apply Subtype.ext
    funext a
    change hPrecToRect p I' m a (envelopeHPrecMap p I ι.toEmbedding I' hi m pol) = _
    rw [envelopeHPrecMap_proj p I ι.toEmbedding I' hi m a pol]
    change envelopeRectMap p I ι.toEmbedding I' hi a m (toEnvelopeRect p I a m _) = _
    rw [envelopeRectMap_reduce, envelopeAlgMap_algebraMap]
    change toEnvelopeRect p I' a m (algebraMap _ (envelopeAlg p I')
      (MvPolynomial.rename ι (toSp p n b))) = toEnvelopeRect p I' a m
        (algebraMap _ (envelopeAlg p I') (toSp p n' (MvPolynomial.rename ι b)))
    rw [toSp, toSp, MvPolynomial.mapAlgHom_apply, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_rename]
  let x : (hPrecComplex p I m).X r := fun K ↦ if K = J then pol else 0
  funext K
  change (faceHPrec p I ι I' m hi).f r x K = _
  by_cases hK : ∃ L : Fin r ↪o Fin n, K = L.trans ι
  · obtain ⟨L, rfl⟩ := hK
    rw [(faceHPrec_spec p I ι I' m hi).1 r x L]
    change envelopeHPrecMap p I ι.toEmbedding I' hi m (if L = J then pol else 0) = _
    have hL : L.trans ι = J.trans ι ↔ L = J := by
      constructor
      · intro h
        exact RelEmbedding.ext fun k ↦ ι.injective (congrArg (fun K : Fin r ↪o Fin n' ↦ K k) h)
      · rintro rfl
        rfl
    by_cases he : L = J
    · rw [ite_eq_left he, ite_eq_left (hL.mpr he)]
      exact hcoeff
    · rw [ite_eq_right he, ite_eq_right (hL.not.mpr he), map_zero]
      rfl
  · have hz (L : Fin r ↪o Fin n) : K ≠ L.trans ι := fun h ↦ hK ⟨L, h⟩
    rw [(faceHPrec_spec p I ι I' m hi).2 r x K hz, ite_eq_right (hz J)]
    rfl

private theorem cue342_face_rect_zero {n n' : ℕ} (p : Nat.Primes) (m a r : ℕ)
    (I : Ideal (MvPolynomial (Fin n) (Sp p))) (ι : Fin n ↪o Fin n')
    (I' : Ideal (MvPolynomial (Fin n') (Sp p)))
    (hi : I ≤ I'.comap (MvPolynomial.rename ι : MvPolynomial (Fin n) (Sp p) →ₐ[Sp p] _))
    (x : (hPrecComplex p I m).X r) (hx : ∀ J, hPrecToRect p I m a (x J) = 0)
    (K : Fin r ↪o Fin n') :
    hPrecToRect p I' m a ((faceHPrec p I ι I' m hi).f r x K) = 0 := by
  by_cases hK : ∃ J : Fin r ↪o Fin n, K = J.trans ι
  · obtain ⟨J, rfl⟩ := hK
    rw [(faceHPrec_spec p I ι I' m hi).1, envelopeHPrecMap_proj, hx, map_zero]
  · rw [(faceHPrec_spec p I ι I' m hi).2 _ _ _ (fun J h ↦ hK ⟨J, h⟩), map_zero]

local notation "factorPrime[" hs ", " nb ", " p ", " m "]" =>
  faceHPrec p (idealAt Ch p σ hs) (Fin.castAddOrderEmb d)
    Istar[hs, nb, p] m (idealAt_le_star Ch p σ hs nb)

private theorem cue342_factor_prime_eval
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (p : Nat.Primes) (m : ℕ) :
    factorPrime[hσ, nb, p, m] ≫ (toSmUnitC m Estar[hσ, nb, p, m] ≫ (resC m).map (evalStarPrime Ch hσ nb p m)) =
      evalP Ch p m σ hσ := by
  let ι := Fin.castAddOrderEmb (n := vars Ch σ hσ) d
  let ρ : P[vars Ch σ hσ] →ₐ[S] P[nStar[hσ]] := MvPolynomial.rename ι
  let F : primeComplex Ch p m σ hσ ⟶ Estar[hσ, nb, p, m] := factorPrime[hσ, nb, p, m]
  let e := toSmUnitC m Estar[hσ, nb, p, m] ≫ (resC m).map (evalStarPrime Ch hσ nb p m)
  have hs := (existsUnique_evalStarPrime Ch hσ nb p m).exists.choose_spec
  have haug (b : P[vars Ch σ hσ]) : augStar Ch σ hσ nb (ρ b) = aug Ch σ hσ b := by
    change augStar Ch σ hσ nb (MvPolynomial.rename (Fin.castAdd d) b) = aug Ch σ hσ b
    simpa only [map_one, mul_one] using augStar_tensor Ch σ hσ nb b 1
  have hred (y : Rm P[vars Ch σ hσ] m) :
      rmMap (augStar Ch σ hσ nb) m (rmMap ρ m y) = rmMap (aug Ch σ hσ) m y := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change rmMap (augStar Ch σ hσ nb) m (rmMap ρ m (rmMk _ m b)) =
      rmMap (aug Ch σ hσ) m (rmMk _ m b)
    rw [rmMap_mk, rmMap_mk, rmMap_mk, haug]
  refine (exists_evalP Ch p m σ hσ).unique (y₁ := F ≫ e) ⟨?_, ?_⟩
    (evalP_spec Ch p m σ hσ)
  · intro r b J y hy
    have hy' : rmLocOf _ m (rmMap ρ m y) = (taylorDenom m : RmLoc P[nStar[hσ]] m) *
        taylorSetInv (Graph.identityChart nStar[hσ]) m (J.trans ι)
          (rmLocOf _ m (rmMk _ m (ρ b))) := by
      have he := congrArg (rmLocMap ρ m) hy
      rw [rmLocMap_of, map_mul, map_natCast, ← cue342_taylorInv_rename ι,
        rmLocMap_of, rmMap_mk] at he
      exact he
    have hb := hs.1 r (ρ b) (J.trans ι) (rmMap ρ m y) hy'
    have hF := cue342_face_poly p m (idealAt Ch p σ hσ) ι Istar[hσ, nb, p]
      (idealAt_le_star Ch p σ hσ nb) J b
    change (F ≫ e).f r _ = _
    rw [HomologicalComplex.comp_f, ModuleCat.comp_apply]
    rw [show F.f r (polyForm Ch p m σ hσ b J) = _ from hF]
    change ((toSmUnitC m _ ≫ (resC m).map (evalStarPrime Ch hσ nb p m)).f r _) = _
    refine hb.trans ?_
    have hcoord (k : Fin r) :
        rmMk _ m (augStar Ch σ hσ nb (MvPolynomial.X ((J.trans ι) k))) =
          rmMap (aug Ch σ hσ) m (rmMk _ m (MvPolynomial.X (J k))) := by
      rw [rmMap_mk]
      have h := haug (MvPolynomial.X (J k))
      change augStar Ch σ hσ nb (MvPolynomial.rename ι (MvPolynomial.X (J k))) = _ at h
      rw [MvPolynomial.rename_X] at h
      exact congrArg (rmMk _ m) h
    have hd : (fun k : Fin r ↦ KaehlerDifferential.D (Sm m) (Rm (last.obj σ).ring m)
        (rmMk _ m (augStar Ch σ hσ nb (MvPolynomial.X ((J.trans ι) k))))) =
        fun k : Fin r ↦ KaehlerDifferential.D (Sm m) (Rm (last.obj σ).ring m)
          (rmMap (aug Ch σ hσ) m (rmMk _ m (MvPolynomial.X (J k)))) :=
      funext fun k ↦ congrArg (KaehlerDifferential.D (Sm m) (Rm (last.obj σ).ring m)) (hcoord k)
    rw [hred, hd]
    rfl
  · obtain ⟨k, hk, e₀, he₀, hc⟩ := hs.2
    refine ⟨k, hk, F ≫ e₀, ?_, ?_⟩
    · rw [← Preadditive.comp_zsmul, show ((p.val ^ k : ℕ) : ℤ) • e =
        e₀ ≫ (resC m).map (ratUnitC m _) from he₀, Category.assoc]
    · intro a
      obtain ⟨b, hb⟩ := hc a
      refine ⟨b, fun r x hx ↦ ?_⟩
      rw [HomologicalComplex.comp_f, ModuleCat.comp_apply]
      exact hb r (F.f r x) (cue342_face_rect_zero p m b r (idealAt Ch p σ hσ) ι
        Istar[hσ, nb, p] (idealAt_le_star Ch p σ hσ nb) x hx)

private theorem cue342_factor_prime_evalSm
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (p : Nat.Primes) (m : ℕ) :
    (toSmC m).map factorPrime[hσ, nb, p, m] ≫ evalStarPrime Ch hσ nb p m = evalSm m Ch p σ hσ := by
  let F : primeComplex Ch p m σ hσ ⟶ Estar[hσ, nb, p, m] := factorPrime[hσ, nb, p, m]
  have hnat : toSmUnitC m _ ≫ (resC m).map ((toSmC m).map F) =
      F ≫ toSmUnitC m _ := by
    ext r : 1
    exact ((ModuleCat.extendRestrictScalarsAdj (algebraMap S (Sm m))).unit.naturality (F.f r)).symm
  refine (exists_evalSm m Ch p σ hσ).unique ?_ (evalSm_spec m Ch p σ hσ)
  change toSmUnitC m _ ≫ (resC m).map ((toSmC m).map F ≫ evalStarPrime Ch hσ nb p m) = _
  rw [(resC m).map_comp ((toSmC m).map F), ← Category.assoc, hnat, Category.assoc]
  exact cue342_factor_prime_eval Ch hσ nb p m

private theorem cue342_biprod_factor {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] {A E E' W : C}
    (d : A ⟶ W) (e : E ⟶ W) (e' : E' ⟶ W) (f : E ⟶ E') (hf : f ≫ e' = e) :
    biprod.desc d (-e) = biprod.map (𝟙 A) f ≫ biprod.desc d (-e') := by
  apply biprod.hom_ext' <;>
    simp only [biprod.inl_desc, biprod.inr_desc, biprod.inl_map_assoc,
      biprod.inr_map_assoc, Category.id_comp, Preadditive.comp_neg, hf]

/-- The factor inclusion induces a square on the two arithmetic difference maps. -/
private theorem sw330_85_factorSquare
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (m : ℕ) :
    (extZ m).map (fiberMap m Ch σ hσ) ≫ 𝟙 _ =
      (extZ m).map factorSource[hσ, nb, m] ≫ (extZ m).map (starFiberMap Ch hσ nb m) := by
  let X := fun p : Nat.Primes ↦ (toSmC m).obj (primeComplex Ch p m σ hσ)
  let Y := fun p : Nat.Primes ↦ (toSmC m).obj Estar[hσ, nb, p, m]
  let D := fun p : Nat.Primes ↦ (dpFunctor m p).obj (last.obj σ)
  let f (p : Nat.Primes) : X p ⟶ Y p := (toSmC m).map factorPrime[hσ, nb, p, m]
  let ev : ∏ᶜ Y ⟶ (ratCC m).obj (∏ᶜ D) := (existsUnique_evalStar Ch hσ nb m).exists.choose
  have hspec : ev ≫ piComparison (ratCC m) D = Limits.Pi.map (fun p ↦ evalStarPrime Ch hσ nb p m) :=
    (existsUnique_evalStar Ch hσ nb m).exists.choose_spec
  have he : Limits.Pi.map f ≫ ev = evalProd m Ch σ hσ := by
    refine (exists_evalProd m Ch σ hσ).unique ?_ (evalProd_spec m Ch σ hσ)
    change (Limits.Pi.map f ≫ ev) ≫ piComparison (ratCC m) D =
      Limits.Pi.map (fun p ↦ evalSm m Ch p σ hσ)
    rw [Category.assoc, hspec, Limits.Pi.map_comp_map]
    exact congrArg (fun f ↦ Limits.Pi.map f) (funext fun p ↦ cue342_factor_prime_evalSm Ch hσ nb p m)
  rw [Category.comp_id, ← Functor.map_comp]
  exact congrArg (fun g ↦ (extZ m).map g)
    (cue342_biprod_factor (diagW m (last.obj σ)) _ _ _ he)

/-- The inverse Taylor map and the primewise étale sections have the same evaluation. -/
private theorem sw330_85_inheritedSquare
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (m : ℕ) :
    inheritedSource[hσ, nb, m] ≫ starFiberMap Ch hσ nb m = 0 := by
  sorry

end

/-- Paper: Complete Lemma A.4.2.16, p. 520. The comparison from the original
arithmetic fibre is the shifted cone map induced by the polynomial factor inclusion,
with identity on the two ordinary entries. -/
@[expose] def factorStarMap
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (m : ℕ) :
    fiber m Ch σ hσ ⟶ starFiber Ch hσ nb m :=
  (shiftFunctor _ (-1 : ℤ)).map (CochainComplex.mappingCone.map _ _
    ((extZ m).map factorSource[hσ, nb, m]) (𝟙 _) (by exact sw330_85_factorSquare Ch hσ nb m))

/-- Paper: Complete Lemma A.4.2.16, p. 520. The comparison from inherited forms to
the enlarged arithmetic fibre uses inverse Taylor and the primewise étale sections.
The comparison square commutes on cochains, so its lift uses the zero homotopy. -/
@[expose] def inheritedStarMap
    (hσ : SpecialNonempty (last.obj σ)) (nb : Nbhd d σ) (m : ℕ) :
    (extZ m).obj (lComplex m chart[nb]) ⟶ starFiber Ch hσ nb m :=
  CochainComplex.mappingCocone.lift ((extZ m).map (starFiberMap Ch hσ nb m))
    ((extZ m).map inheritedSource[hσ, nb, m]) 0 (by
      rw [CochainComplex.HomComplex.δ_zero, zero_add, ← Functor.map_comp]
      exact (congrArg (fun f ↦ CochainComplex.HomComplex.Cochain.ofHom ((extZ m).map f))
        (sw330_85_inheritedSquare Ch hσ nb m)).trans (by
          rw [Functor.map_zero, CochainComplex.HomComplex.Cochain.ofHom_zero]))

end EnlargedGraph

section Faces

variable (Ch : Choices) {d : ℕ} {τ σ : Str} (ι : τ ⟶ σ)

local notation "hτ[" hs "]" => specialNonempty_face ι hs
local notation "vτ[" hs "]" => vars Ch τ hτ[hs]
local notation "vσ[" hs "]" => vars Ch σ hs
local notation "faceIndices[" hs "]" =>
  Fin.append (fun k ↦ Fin.castAdd d (faceVars Ch ι hs k)) (fun j ↦ Fin.natAdd vσ[hs] j)

section

private theorem sw330_85_faceIndicesStrictMono (hσ : SpecialNonempty (last.obj σ)) :
    StrictMono faceIndices[hσ] := by
  intro a b
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b =>
      intro hab
      rw [Fin.append_left, Fin.append_left]
      exact Fin.strictMono_castAdd d ((faceVars Ch ι hσ).strictMono
        ((Fin.strictMono_castAdd d).lt_iff_lt.mp hab))
    | right b =>
      intro _
      rw [Fin.append_left, Fin.append_right, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
      exact (faceVars Ch ι hσ a).isLt.trans_le (Nat.le_add_right _ _)
  | right a =>
    induction b using Fin.addCases with
    | left b =>
      intro hab
      rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hab
      exact (not_lt_of_ge ((Nat.le_add_right _ _).trans' b.isLt.le) hab).elim
    | right b =>
      intro hab
      rw [Fin.append_right, Fin.append_right, Fin.natAdd_lt_natAdd_iff]
      exact (Fin.natAdd_lt_natAdd_iff _).mp hab

end

/-- The ordered inclusion of the retained blocks and the extra chart factor. -/
@[expose] def faceStarVars (hσ : SpecialNonempty (last.obj σ)) :
    Fin (vτ[hσ] + d) ↪o Fin (vσ[hσ] + d) :=
  OrderEmbedding.ofStrictMono faceIndices[hσ] (by
    exact sw330_85_faceIndicesStrictMono Ch ι hσ (d := d))

local notation "starFaceSource[" hs ", " nt ", " ns ", " hi ", " m "]" =>
  biprod.map (CategoryTheory.Functor.map (ratCC m)
      (CategoryTheory.Functor.map (dFunctor m) (CategoryTheory.Functor.map last ι)))
    (Limits.Pi.map (fun p : Nat.Primes ↦ CategoryTheory.Functor.map (toSmC m)
      (faceHPrec p (idealStarAt Ch p τ hτ[hs] nt)
        (faceStarVars Ch ι hs (d := d)) (idealStarAt Ch p σ hs ns) m
        (idealStarAt_face Ch p ι hs nt ns hi))))

section

private theorem sw330_85_faceSquare
    (hσ : SpecialNonempty (last.obj σ)) (nbτ : Nbhd d τ) (nbσ : Nbhd d σ)
    (hι : IsNbFace ι nbτ nbσ) (m : ℕ) :
    (extZ m).map (starFiberMap Ch hτ[hσ] nbτ m) ≫ (extZ m).map (faceW m ι) =
      (extZ m).map starFaceSource[hσ, nbτ, nbσ, hι, m] ≫ (extZ m).map (starFiberMap Ch hσ nbσ m) := by
  sorry

end

/-- Paper: Complete Lemma A.4.2.16, p. 520. On enlarged arithmetic fibres a face
includes the indicated original factors, fixes the additional variables and acts by
the last-algebra map on ordinary forms. -/
@[expose] def faceStarMap
    (hσ : SpecialNonempty (last.obj σ)) (nbτ : Nbhd d τ) (nbσ : Nbhd d σ)
    (hι : IsNbFace ι nbτ nbσ) (m : ℕ) :
    starFiber Ch hτ[hσ] nbτ m ⟶ starFiber Ch hσ nbσ m :=
  (shiftFunctor _ (-1 : ℤ)).map (CochainComplex.mappingCone.map _ _
    ((extZ m).map starFaceSource[hσ, nbτ, nbσ, hι, m]) ((extZ m).map (faceW m ι))
    (by exact sw330_85_faceSquare Ch ι hσ nbτ nbσ hι m))

end Faces

section Diagram

variable {d : ℕ} {J : Type*} [Category* J] {F : J ⥤ Str}
    (N : ∀ j, Nbhd d (F.obj j))

local notation "lastChart[" j "]" => Nbhd.chart (N j) (Fin.last (Str.len (Functor.obj F j)))
local notation "lastRing[" j "]" => AffObj.ring (Functor.obj last (Functor.obj F j))
local notation "widehat[" j "]" => AdicCompletion (hIdeal lastRing[j]) lastRing[j]

/-- Paper: Complete Lemma A.4.2.16, p. 520. The inherited-coordinate diagram consists
of the last charts' completed Jackson complexes, with coefficientwise completed
restriction on the same exterior symbols. -/
structure InheritedRestrictions where
  /-- The strict diagram of inherited forms. -/
  forms : J ⥤ CochainComplex (ModuleCat.{0} S) ℕ
  /-- The inherited coordinates at the last algebra give each term. -/
  obj_eq : ∀ j, forms.obj j = (lastChart[j]).complex
  /-- The maps on coefficients are induced by the last-algebra maps on completion. -/
  map_spec : ∀ {i j : J} (f : i ⟶ j),
    ∃ α : widehat[i] →ₐ[S] widehat[j],
      (∀ (n : ℕ) (x : widehat[i]),
        AdicCompletion.evalₐ (hIdeal (last.obj (F.obj j)).ring) n (α x) =
          rmMap (toAlg (last.map (F.map f))) n
            (AdicCompletion.evalₐ (hIdeal (last.obj (F.obj i)).ring) n x)) ∧
      ∀ r x (I : Fin r ↪o Fin d),
        (eqToHom (obj_eq i).symm ≫ forms.map f ≫ eqToHom (obj_eq j)).f r x I = α (x I)

variable (Ch : Choices) (m : ℕ)

/-- Paper: Complete Lemma A.4.2.16, p. 520. The two comparisons into the enlarged
diagram are natural and are precisely the maps from the factor inclusions and
from the inherited étale sections. -/
structure InheritedStarComparison
    (faces : ∀ {i j : J} (f : i ⟶ j), IsNbFace (F.map f) (N i) (N j))
    (L : InheritedRestrictions N) where
  /-- The arithmetic fibres of the enlarged graphs form a strict diagram. -/
  enlarged : J ⥤ CZ[m]
  /-- The enlargement agrees with the graph construction at nonempty special fibres. -/
  obj_eq : ∀ j (hj : SpecialNonempty (last.obj (F.obj j))),
    enlarged.obj j = starFiber Ch hj (N j) m
  /-- At an empty special fibre the enlarged arithmetic fibre vanishes. -/
  obj_zero : ∀ j, ¬ SpecialNonempty (last.obj (F.obj j)) → IsZero (enlarged.obj j)
  /-- Its structure maps are the named maps of enlarged arithmetic fibres. -/
  map_eq : ∀ {i j : J} (f : i ⟶ j) (hj : SpecialNonempty (last.obj (F.obj j))),
    enlarged.map f = eqToHom (obj_eq i (specialNonempty_face (F.map f) hj)) ≫
      faceStarMap Ch (F.map f) hj (N i) (N j) (faces f) m ≫ eqToHom (obj_eq j hj).symm
  /-- The change of presentation induced by inclusion of the original polynomial factors. -/
  factor : F ⋙ fiberFunctor m Ch ⟶ enlarged
  /-- The comparison from the diagram in the inherited coordinates. -/
  inherited : L.forms ⋙ toSmC m ⋙ extZ m ⟶ enlarged
  /-- On each nonzero graph the first leg is the factor inclusion on arithmetic fibres. -/
  factor_app : ∀ j (hj : SpecialNonempty (last.obj (F.obj j))),
    factor.app j = eqToHom (fiberFunctor_obj m Ch (F.obj j) hj) ≫
      factorStarMap Ch hj (N j) m ≫ eqToHom (obj_eq j hj).symm
  /-- On each nonzero graph the second leg is the section and inverse Taylor comparison. -/
  inherited_app : ∀ j (hj : SpecialNonempty (last.obj (F.obj j))),
    inherited.app j = (toSmC m ⋙ extZ m).map (eqToHom (L.obj_eq j)) ≫
      inheritedStarMap Ch hj (N j) m ≫ eqToHom (obj_eq j hj).symm
  /-- Both comparisons invert in the localization at objectwise quasi-isomorphisms. -/
  quasiIso : ∀ j, QuasiIso (factor.app j) ∧ QuasiIso (inherited.app j)

/-- Paper: Complete Lemma A.4.2.16, p. 520. Clause c2. On any diagram of strings of
étale neighbourhoods of the fixed polynomial chart, the change of presentation by
the additional factor identifies the arithmetic fibres with the strict diagram of
inherited restrictions. The same inherited diagram works for every choice of
individual presentations. -/
theorem inherited_exact (hm : 1 ≤ m)
    (faces : ∀ {i j : J} (f : i ⟶ j), IsNbFace (F.map f) (N i) (N j)) :
    ∃ L : InheritedRestrictions N, ∀ Ch : Choices,
      Nonempty (InheritedStarComparison N Ch m faces L) := by
  sorry

/-- Paper: Complete Lemma A.4.2.16, p. 520. The comparisons have a joint
non-vacuity witness on an étale restriction of the polynomial line that inverts
the chart variable, with nonempty special fibre and nonzero derived restriction. -/
theorem inherited_exact_witness :
    ∃ (F : Set.Iic (1 : ℕ) ⥤ Str) (N : ∀ j, Nbhd 1 (F.obj j))
      (faces : ∀ {i j} (f : i ⟶ j), IsNbFace (F.map f) (N i) (N j))
      (L : InheritedRestrictions N) (Ch : Choices)
      (B : InheritedStarComparison N Ch 1 faces L)
      (i j : Set.Iic (1 : ℕ)) (f : i ⟶ j),
      (F.obj i).len < (F.obj j).len ∧ SpecialNonempty (last.obj (F.obj j)) ∧
      ¬ IsUnit (gStar (N i) (MvPolynomial.X 0)) ∧ IsUnit (gStar (N j) (MvPolynomial.X 0)) ∧
      DerivedCategory.Q.map ((L.forms ⋙ toSmC 1 ⋙ extZ 1).map f) ≠ 0 ∧
      DerivedCategory.Q.map (B.factor.app j) ≠ 0 ∧ DerivedCategory.Q.map (B.inherited.app j) ≠ 0 := by
  sorry

end Diagram

end Masullo.ADI.AffineDiagram
