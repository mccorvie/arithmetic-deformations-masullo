module

public import Masullo.PartIII.Chapter4.DecalageComparison
public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre
public import Masullo.PartIII.Chapter4.SplitFramedComplex.PathMap
import Masullo.PartIII.Chapter4.SplitFramedComplex_Imports

/-! Complete, Part III, Chapter 4, §III.4.6.2 ("Split primes and the obstruction at other primes"),
pp. 358–360.

* **Pullbacks at the split places** (III.4.6.2.1): `u^* = (ρ_{g'})_w ∘ GΩ(u)_w ∘ (ρ_g)_w^{-1}`
  (`completedPullback`), built from the comparisons of `fixedRho`; functoriality and reduction to the
  ordinary pullback of forms; the places of local degree one (`localDegreeOne_of_splitCompletely`).
* **Simultaneous completion** (III.4.6.2.2): see `SplitFramedComplex.SimultaneousCompletion`.
* **The first division fibre** (III.4.6.2.2, (III.4.6.2.3)): the restricted power series modules
  `N_d = O⟨x^Q⟩` and `M_d = O⟨x^p⟩` over the Hodge–Tate fibre `O = D/(t)` (`tateModule`), the
  substitution action on the source (`sourceAction`, with `IsNSubstitution`), the coordinate-pinned
  target (`targetCoordinates`), proposed functorial targets (`SplitTarget`) and the automatic
  continuity of `O`-linear maps (`autoCont`).
* **Proposition III.4.6.2.1** (`3lt:inert`, p. 359): a natural `O`-linear transformation
  `N_d → M_d` vanishes if `f > 1` (`inert_obstruction`, `inert_obstruction_no_comparison`), and the
  obstruction at a place with `f > 1` (`obstructionAtPlace`).
* **Ramification** (p. 360): `no_completed_framed_pullbacks_of_ramified`, via
  `IntegralModel.no_frobeniusLift_of_ramified`.

The joint non-vacuity witnesses are in `SplitFramedComplex.Witnesses`. All standing hypotheses are
passed explicitly (`CONVENTIONS.md`, `STANDING_HYPOTHESES.md`). -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits
open Masullo.ADII.Higher Masullo.ADII.Scholze

attribute [local instance] HasDerivedCategory.standard

/-! ### Pullbacks at the split places -/

section SplitPullbacks

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {w : HeightOneSpectrum (𝓞 H)} {π : w.adicCompletionIntegers H}

/-- Paper: Complete §III.4.6.2.1, (III.4.6.2.1), pp. 358–359. The pullback
`u^* = (ρ_{g'})_w ∘ GΩ(u)_w ∘ (ρ_g)_w^{-1}` of the completed framed complexes along an arbitrary
`B`-algebra homomorphism `u` of smooth framed charts, given the specified completed comparisons
`(ρ_g)_w` (the isomorphisms of `fixedRho`, whose `hom` is the completion of `ρ_g`). For a change of
frame take `u = 1`. -/
@[expose] def completedPullback (cc : CompletionCalculus w π) (hρ : fixedRho M cc)
    {X Y : FramedChart H} (u : X ⟶ Y) :
    completedFramedObj M cc (fun ch : FramedChart H ↦ ch) X ⟶
      completedFramedObj M cc (fun ch : FramedChart H ↦ ch) Y :=
  (hρ.choose X).inv ≫ (completedSiteFunctor M cc chartRingFunctor).map u ≫ (hρ.choose Y).hom

/-- Characterizing equation for `completedPullback`. -/
theorem completedPullback_def (cc : CompletionCalculus w π) (hρ : fixedRho M cc)
    {X Y : FramedChart H} (u : X ⟶ Y) :
    completedPullback M cc hρ u =
      (hρ.choose X).inv ≫ (completedSiteFunctor M cc chartRingFunctor).map u ≫
        (hρ.choose Y).hom := by
  rfl

/-- Paper: Complete §III.4.6.2.1, (III.4.6.2.1), p. 359. The formula
`u^* = (ρ_{g'})_w ∘ GΩ(u)_w ∘ (ρ_g)_w^{-1}` in terms of the completions of the comparisons
`ρ_g = frameComparison` themselves, in the equivalent form `(ρ_g)_w ≫ u^* = GΩ(u)_w ≫ (ρ_{g'})_w`
(the completed `ρ_g` are isomorphisms by `fixedRho`). -/
theorem completedPullback_eq_rho (cc : CompletionCalculus w π) (hρ : fixedRho M cc)
    {X Y : FramedChart H} (u : X ⟶ Y) :
    cc.Λ.map ((siteOnAffinesIso M (chosenSiteModel M) X.ring).hom ≫ frameComparison M X) ≫
        completedPullback M cc hρ u =
      (completedSiteFunctor M cc chartRingFunctor).map u ≫
        cc.Λ.map ((siteOnAffinesIso M (chosenSiteModel M) Y.ring).hom ≫ frameComparison M Y) := by
  have h1 := (hρ.choose_spec.1 X)
  have h2 := (hρ.choose_spec.1 Y)
  refine (congrArg (· ≫ completedPullback M cc hρ u) h1.symm).trans ?_
  refine Eq.trans ?_ (congrArg (fun z ↦ (completedSiteFunctor M cc chartRingFunctor).map u ≫ z) h2)
  rw [completedPullback_def]
  exact Iso.hom_inv_id_assoc _ _

/-- Paper: Complete §III.4.6.2.1, p. 359 ("The two comparisons at the intermediate chart are inverse
to one another in a composite"). The pullbacks are compatible with identities. -/
theorem completedPullback_id (cc : CompletionCalculus w π) (hρ : fixedRho M cc)
    (X : FramedChart H) :
    completedPullback M cc hρ (𝟙 X) = 𝟙 _ := by
  rw [completedPullback_def, CategoryTheory.Functor.map_id]
  simp only [Category.id_comp, Iso.inv_hom_id]

/-- Paper: Complete §III.4.6.2.1, p. 359. The pullbacks are compatible with composition. -/
theorem completedPullback_comp (cc : CompletionCalculus w π) (hρ : fixedRho M cc)
    {X Y Z : FramedChart H} (u : X ⟶ Y) (u' : Y ⟶ Z) :
    completedPullback M cc hρ (u ≫ u') =
      completedPullback M cc hρ u ≫ completedPullback M cc hρ u' := by
  simp only [completedPullback_def, CategoryTheory.Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- Paper: Complete §III.4.6.2.1, p. 359 ("These maps induce ordinary pullback at `h = 0` by
naturality of (III.4.5.1.5)"). After derived reduction modulo `h` and the fixed identification with
the completed ordinary forms, `u^*` is the ordinary pullback of differential forms. -/
theorem completedPullback_reduction (cc : CompletionCalculus w π) (hρ : fixedRho M cc)
    {X Y : FramedChart H} (u : X ⟶ Y) :
    (derivedModHLift (w.adicCompletionIntegers H)).map (completedPullback M cc hρ u) ≫
        (completedReduction M cc chartRingFunctor (fun ch ↦ ch) (fun _ ↦ rfl) Y).hom =
      (completedReduction M cc chartRingFunctor (fun ch ↦ ch) (fun _ ↦ rfl) X).hom ≫
        (completedFormsFunctor cc chartRingFunctor).map u := by
  rw [completedPullback_def]
  exact hρ.choose_spec.2.2 u

/-- Paper: Complete §III.4.6.2.1, pp. 358–359 (the deduction of clause (3) of Theorem III.4.5.1.1).
If the completed comparisons are the specified `ρ_g` (`fixedRho`), then the completed framed
complexes admit functorial pullbacks together with a natural morphism from the completed site
theory with the fixed reductions (`FunctorialCompletedComparison`) over the category of all
smooth framed charts: take `P` the completed site theory itself, `θ = 1`. -/
theorem fixedRho_functorialCompletedComparison (cc : CompletionCalculus w π)
    (hρ : fixedRho M cc) :
    FunctorialCompletedComparison M cc chartRingFunctor (fun ch : FramedChart H ↦ ch)
      (fun _ ↦ rfl) := by
  refine (functorialCompletedComparison_def M cc _ _ _).2 ((localComparison_def _ _ _ _ _ _).2 ?_)
  refine ⟨completedSiteFunctor M cc chartRingFunctor, hρ.choose, 𝟙 _, ?_, ?_⟩
  · intro X Y u
    exact hρ.choose_spec.2.2 u
  · intro X
    simp only [NatTrans.id_app, Category.id_comp]
    exact hρ.choose_spec.2.1 X

end SplitPullbacks

section SplitPlaces

variable {F : Type} [Field F] [NumberField F]

/-- Paper: Complete §III.4.6.2.1, p. 359 ("the result applies, for example, to all rational primes
splitting completely in `F`"). If `p` splits completely in `F`, i.e. the number of primes of `A`
over `p` is `[F : ℚ]`, then every place `v ∣ p` has local degree one: `e_v = f_v = 1`. -/
theorem localDegreeOne_of_splitCompletely (p : ℕ) (hsplit :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)).ncard = Module.finrank ℤ (𝓞 F))
    (v : HeightOneSpectrum (𝓞 F)) (hv : residueChar v = p) :
    v.asIdeal.ramificationIdx ℤ = 1 ∧ v.asIdeal.inertiaDeg ℤ = 1 := by
  have hp : Nat.Prime p := hv ▸ residueChar_prime v
  have hpr : (Ideal.span {(p : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)]
    exact Nat.prime_iff_prime_int.mp hp
  have hfin : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)).Finite := by
    apply Set.finite_of_ncard_pos
    rw [hsplit]
    exact Module.finrank_pos
  let _ : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)) := hfin.fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 F)
  have hcard : Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)) =
      Module.finrank ℤ (𝓞 F) := by
    rw [← hsplit, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hmem : v.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F) := by
    have := v.isPrime
    refine ⟨v.isPrime, ⟨?_⟩⟩
    have hc : CharP (𝓞 F ⧸ v.asIdeal) p := hv ▸ ringChar.charP (𝓞 F ⧸ v.asIdeal)
    ext n
    rw [Ideal.mem_span_singleton, ← CharP.intCast_eq_zero_iff (𝓞 F ⧸ v.asIdeal) p n,
      Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
    simp
  have hle : ∀ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
      1 ≤ q.val.ramificationIdx ℤ * q.val.inertiaDeg ℤ := by
    intro q
    have := q.2.1
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
      (Ideal.ramificationIdx_pos (q := q.val) ℤ).ne' (Ideal.inertiaDeg_pos (q := q.val) ℤ).ne')
  have hall : ∀ q ∈ (Finset.univ : Finset ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F))),
      1 = q.val.ramificationIdx ℤ * q.val.inertiaDeg ℤ := by
    apply (Finset.sum_eq_sum_iff_of_le (fun q _ ↦ hle q)).mp
    simp only [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_one]
    exact hsum.symm
  have := hall ⟨v.asIdeal, hmem⟩ (Finset.mem_univ _)
  exact ⟨Nat.eq_one_of_mul_eq_one_right this.symm, Nat.eq_one_of_mul_eq_one_left this.symm⟩


end SplitPlaces

/-! ### The first division fibre: restricted power series modules -/

section TateModules

variable {O : Type*} [CommRing O]

/-- Paper: Complete §III.4.6.2.2, (III.4.6.2.3), p. 359 ("Angle brackets denote restricted power
series"). The `O`-module of restricted power series in the variables `σ` over `O` with respect to
the ideal `m`: the series whose coefficients tend to zero `m`-adically, i.e. for each `n` only
finitely many coefficients lie outside `m^n`. -/
@[expose] def restrictedSeries (m : Ideal O) (σ : Type*) : Submodule O (MvPowerSeries σ O) where
  carrier := {f | ∀ n : ℕ, {μ : σ →₀ ℕ | MvPowerSeries.coeff μ f ∉ m ^ n}.Finite}
  zero_mem' := fun n ↦ by simp
  add_mem' := fun {f g} hf hg n ↦
    ((hf n).union (hg n)).subset fun μ hμ ↦ by
      by_contra hc
      have h1 : MvPowerSeries.coeff μ f ∈ m ^ n := by
        by_contra h
        exact hc (Or.inl h)
      have h2 : MvPowerSeries.coeff μ g ∈ m ^ n := by
        by_contra h
        exact hc (Or.inr h)
      exact hμ (by rw [map_add]; exact Ideal.add_mem _ h1 h2)
  smul_mem' := fun r {f} hf n ↦
    (hf n).subset fun μ hμ ↦ by
      by_contra hc
      have h1 : MvPowerSeries.coeff μ f ∈ m ^ n := by
        by_contra h
        exact hc h
      exact hμ (by rw [MvPowerSeries.coeff_smul]; exact Ideal.mul_mem_left _ r h1)

/-- Characterizing equation for `restrictedSeries`. -/
theorem mem_restrictedSeries_iff (m : Ideal O) (σ : Type*) (f : MvPowerSeries σ O) :
    f ∈ restrictedSeries m σ ↔
      ∀ n : ℕ, {μ : σ →₀ ℕ | MvPowerSeries.coeff μ f ∉ m ^ n}.Finite := by
  rfl

/-- Paper: Complete §III.4.6.2.2, (III.4.6.2.3), p. 359. The `O`-submodule of power series supported
on the exponents divisible by `q` in every variable: the series in `x_1^q, …, x_d^q`. -/
@[expose] def supportedOnMultiples (σ : Type*) (q : ℕ) : Submodule O (MvPowerSeries σ O) where
  carrier := {f | ∀ μ : σ →₀ ℕ, MvPowerSeries.coeff μ f ≠ 0 → ∀ i, q ∣ μ i}
  zero_mem' := fun μ h ↦ absurd (by simp) h
  add_mem' := fun {f g} hf hg μ h i ↦ by
    by_cases h1 : MvPowerSeries.coeff μ f = 0
    · refine hg μ (fun h2 ↦ h ?_) i
      simp only [map_add, h1, h2, add_zero]
    · exact hf μ h1 i
  smul_mem' := fun r {f} hf μ h i ↦ hf μ (fun h1 ↦ h (by
    simp only [MvPowerSeries.coeff_smul, h1, mul_zero])) i

/-- Characterizing equation for `supportedOnMultiples`. -/
theorem mem_supportedOnMultiples_iff (σ : Type*) (q : ℕ) (f : MvPowerSeries σ O) :
    f ∈ supportedOnMultiples (O := O) σ q ↔
      ∀ μ : σ →₀ ℕ, MvPowerSeries.coeff μ f ≠ 0 → ∀ i, q ∣ μ i := by
  rfl

/-- Paper: Complete §III.4.6.2.2, (III.4.6.2.3), p. 359. The module `O⟨x_1^q,…,x_d^q⟩` of restricted
power series in `x_1^q,…,x_d^q`, a submodule of the restricted power series `O⟨x_1,…,x_d⟩`. With
`q = Q` this is `N_d`, with `q = p` it is `M_d`. -/
@[expose] def tateModule (m : Ideal O) (d q : ℕ) : Submodule O (MvPowerSeries (Fin d) O) :=
  restrictedSeries m (Fin d) ⊓ supportedOnMultiples (Fin d) q

/-- Characterizing equation for `tateModule`. -/
theorem mem_tateModule_iff (m : Ideal O) (d q : ℕ) (f : MvPowerSeries (Fin d) O) :
    f ∈ tateModule m d q ↔ f ∈ restrictedSeries m (Fin d) ∧
      f ∈ supportedOnMultiples (O := O) (Fin d) q := by
  rfl

/-- The constant `1` of `O⟨x^q⟩`. -/
@[expose] def tateOne (m : Ideal O) (d q : ℕ) : tateModule m d q :=
  ⟨1, (mem_tateModule_iff m d q 1).2
    ⟨(mem_restrictedSeries_iff m (Fin d) 1).2 fun n ↦
        (Set.finite_singleton (0 : Fin d →₀ ℕ)).subset fun μ hμ ↦ by
          by_contra hc
          exact hμ (by simp [MvPowerSeries.coeff_one, Set.mem_singleton_iff.not.mp hc]),
      (mem_supportedOnMultiples_iff (Fin d) q 1).2 fun μ h i ↦ by
        by_cases hμ : μ = 0
        · simp [hμ]
        · exact absurd (by simp [MvPowerSeries.coeff_one, hμ]) h⟩⟩

/-- Characterizing equation for `tateOne`. -/
theorem tateOne_coe (m : Ideal O) (d q : ℕ) :
    ((tateOne m d q : tateModule m d q) : MvPowerSeries (Fin d) O) = 1 := by rfl

/-- Paper: Complete §III.4.6.2.2, p. 359 ("the reduction modulo `h`"). Reduction of a restricted
power series modulo `m`: only finitely many coefficients lie outside `m`, and the result is the
polynomial over `O/m` with the reduced coefficients. -/
@[expose] def reduceRestricted (m : Ideal O) (σ : Type*) (f : restrictedSeries m σ) :
    MvPolynomial σ (O ⧸ m) :=
  ∑ μ ∈ ((mem_restrictedSeries_iff m σ f.1).1 f.2 1).toFinset, MvPolynomial.monomial μ
    (Ideal.Quotient.mk m (MvPowerSeries.coeff μ f.1))

/-- Reduction of an element of `O⟨x^q⟩` modulo `m`, as a polynomial in `x_1,…,x_d` over `O/m`. -/
@[expose] def reduceTate (m : Ideal O) (d q : ℕ) (f : tateModule m d q) :
    MvPolynomial (Fin d) (O ⧸ m) :=
  reduceRestricted m (Fin d) ⟨f.1, f.2.1⟩

/-- Paper: Complete §III.4.6.2.2, p. 359 ("continuity", used on p. 360). A linear map between the modules
`O⟨x^q⟩` is continuous for the `m`-adic topology of the coefficients: for each `n` there is `k` such
that series with all coefficients in `m^k` go to series with all coefficients in `m^n`. -/
def IsTateContinuous (m : Ideal O) {d d' q q' : ℕ}
    (η : tateModule m d q →ₗ[O] tateModule m d' q') : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, ∀ f : tateModule m d q, (∀ μ, MvPowerSeries.coeff μ f.1 ∈ m ^ k) →
    ∀ μ, MvPowerSeries.coeff μ (η f).1 ∈ m ^ n

/-- Characterizing equation for `IsTateContinuous`. -/
theorem isTateContinuous_def (m : Ideal O) {d d' q q' : ℕ}
    (η : tateModule m d q →ₗ[O] tateModule m d' q') :
    IsTateContinuous m η ↔ ∀ n : ℕ, ∃ k : ℕ, ∀ f : tateModule m d q,
      (∀ μ, MvPowerSeries.coeff μ f.1 ∈ m ^ k) →
        ∀ μ, MvPowerSeries.coeff μ (η f).1 ∈ m ^ n := by
  rfl

/-- Paper: Complete §III.4.6.2.2, (III.4.6.2.3), p. 359. The substitution `x ↦ φ(x)` acting on
`N_d = O⟨x_1^Q,…,x_d^Q⟩`: it sends the universal coordinate `x_i^Q` to `φ(x_i)^{σ_v}(x^Q)`,
where `σc : B →+* O` is the composite of `σ_v` with the structure map. `Ψ` is such a substitution if on
each monomial `(x^Q)^ν` it is `∏_i (φ(x_i)^{σ_v}(x^Q))^{ν_i}` and `Ψ` is continuous (continuity then
determines `Ψ`, the monomials spanning a dense submodule). -/
@[expose] def IsNSubstitution {B : Type*} [CommRing B] (m : Ideal O) (σc : B →+* O) (Q : ℕ) {d d' : ℕ}
    (φ : MvPolynomial (Fin d) B →ₐ[B] MvPolynomial (Fin d') B)
    (Ψ : tateModule m d Q →ₗ[O] tateModule m d' Q) : Prop :=
  IsTateContinuous m Ψ ∧ ∀ (f : tateModule m d Q) (ν : Fin d →₀ ℕ),
    (f : MvPowerSeries (Fin d) O) =
        MvPowerSeries.monomial (ν.mapRange (fun n ↦ Q * n) (by simp)) 1 →
      ((Ψ f : tateModule m d' Q) : MvPowerSeries (Fin d') O) =
        ∏ i, (MvPolynomial.eval₂ ((MvPowerSeries.C).comp σc)
          (fun j : Fin d' ↦ (MvPowerSeries.X j) ^ Q) (φ (MvPolynomial.X i))) ^ (ν i)

/-- Characterizing equation for `IsNSubstitution`. -/
theorem isNSubstitution_def {B : Type*} [CommRing B] (m : Ideal O) (σc : B →+* O) (Q : ℕ)
    {d d' : ℕ} (φ : MvPolynomial (Fin d) B →ₐ[B] MvPolynomial (Fin d') B)
    (Ψ : tateModule m d Q →ₗ[O] tateModule m d' Q) :
    IsNSubstitution m σc Q φ Ψ ↔ IsTateContinuous m Ψ ∧
      ∀ (f : tateModule m d Q) (ν : Fin d →₀ ℕ),
        (f : MvPowerSeries (Fin d) O) =
            MvPowerSeries.monomial (ν.mapRange (fun n ↦ Q * n) (by simp)) 1 →
          ((Ψ f : tateModule m d' Q) : MvPowerSeries (Fin d') O) =
            ∏ i, (MvPolynomial.eval₂ ((MvPowerSeries.C).comp σc)
              (fun j : Fin d' ↦ (MvPowerSeries.X j) ^ Q) (φ (MvPolynomial.X i))) ^ (ν i) := by
  rfl

/-- Paper: Complete §III.4.6.2.2, p. 359 ("We allow any proposed functorial pullbacks on them
satisfying the reduction requirement"). A proposed functorial target on polynomial algebras with
values `M_d = O⟨x_1^p,…,x_d^p⟩`: `O`-linear pullbacks `pull φ : M_d → M_{d'}` along every `B`-algebra
homomorphism `φ : B[x_1,…,x_d] → B[x_1,…,x_{d'}]`, compatible with identities and composition, whose
reduction modulo `m` is **ordinary substitution** `x_i ↦ φ(x_i)` on the `p`th powers (`red` is
`B → O → O/m`). -/
structure SplitTarget {B : Type*} [CommRing B] (m : Ideal O) (red : B →+* O ⧸ m) (p : ℕ) where
  /-- The pullback along `φ`. -/
  pull : ∀ {d d' : ℕ}, (MvPolynomial (Fin d) B →ₐ[B] MvPolynomial (Fin d') B) →
    (tateModule m d p →ₗ[O] tateModule m d' p)
  /-- Pullback along the identity is the identity. -/
  pull_id : ∀ d : ℕ, pull (AlgHom.id B (MvPolynomial (Fin d) B)) = LinearMap.id
  /-- Pullback is contravariantly functorial. -/
  pull_comp : ∀ {d d' d'' : ℕ} (φ : MvPolynomial (Fin d) B →ₐ[B] MvPolynomial (Fin d') B)
    (ψ : MvPolynomial (Fin d') B →ₐ[B] MvPolynomial (Fin d'') B),
    pull (ψ.comp φ) = pull ψ ∘ₗ pull φ
  /-- The reduction requirement: modulo `m` the pullback is ordinary substitution. -/
  reduce_pull : ∀ {d d' : ℕ} (φ : MvPolynomial (Fin d) B →ₐ[B] MvPolynomial (Fin d') B)
    (f : tateModule m d p),
    reduceTate m d' p (pull φ f) = MvPolynomial.aeval
      (fun i ↦ MvPolynomial.map red (φ (MvPolynomial.X i))) (reduceTate m d p f)

end TateModules

section iii46ObsContinuity

variable {O : Type*} [CommRing O]

private theorem iii46Obs_exists_div {π : O} (hπ : IsSMulRegular O π) (n d q : ℕ)
    (g : tateModule (Ideal.span {π}) d q)
    (hg : ∀ μ, MvPowerSeries.coeff μ g.1 ∈ Ideal.span {π} ^ n) :
    ∃ g' : tateModule (Ideal.span {π}) d q, g = (π ^ n) • g' := by
  have hc : ∀ μ, ∃ c : O, MvPowerSeries.coeff μ g.1 = π ^ n * c := fun μ ↦ by
    have := hg μ
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at this
    obtain ⟨c, hc⟩ := this
    exact ⟨c, by rw [← hc, mul_comm]⟩
  choose c hc using hc
  have hreg : IsSMulRegular O (π ^ n) := hπ.pow n
  have hinj : ∀ a b : O, π ^ n * a = π ^ n * b → a = b := fun a b h ↦ hreg h
  have hcoeff : ∀ μ, MvPowerSeries.coeff μ (show MvPowerSeries (Fin d) O from fun μ ↦ c μ) =
      c μ := fun μ ↦ rfl
  have hmem : (show MvPowerSeries (Fin d) O from fun μ ↦ c μ) ∈
      tateModule (Ideal.span {π}) d q := by
    refine (mem_tateModule_iff _ d q _).2 ⟨(mem_restrictedSeries_iff _ _ _).2 fun N ↦ ?_,
      (mem_supportedOnMultiples_iff _ q _).2 fun μ hne i ↦ ?_⟩
    · refine (g.2.1 (n + N)).subset fun μ hμ hmem' ↦ hμ ?_
      rw [hcoeff, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hmem'
      obtain ⟨e, he⟩ := hmem'
      refine ⟨e, hinj _ _ ?_⟩
      rw [← hc μ, ← he]
      ring
    · rw [hcoeff] at hne
      refine g.2.2 μ ?_ i
      rw [hc μ]
      intro h0
      exact hne (hinj _ _ (by rw [h0, mul_zero]))
  refine ⟨⟨_, hmem⟩, ?_⟩
  apply Subtype.ext
  ext μ
  rw [Submodule.coe_smul, MvPowerSeries.coeff_smul, hc μ]
  show _ = (π ^ n) * c μ
  rfl

private theorem iii46Obs_isTateContinuous {π : O} (hπ : IsSMulRegular O π) {d d' q q' : ℕ}
    (η : tateModule (Ideal.span {π}) d q →ₗ[O] tateModule (Ideal.span {π}) d' q') :
    IsTateContinuous (Ideal.span {π}) η := by
  intro n
  refine ⟨n, fun f hf μ ↦ ?_⟩
  obtain ⟨f', hf'⟩ := iii46Obs_exists_div hπ n d q f hf
  rw [hf', map_smul, Submodule.coe_smul, MvPowerSeries.coeff_smul, Ideal.span_singleton_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end iii46ObsContinuity


/-! ### Proposition III.4.6.2.1 and the ramified obstruction -/

section FirstDivisionFibre

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))

/-- Paper: Complete §III.4.6.2.2, p. 359. The maximal ideal `(h̄)` of the complete discrete valuation
ring `O = D/(t)` of the first division fibre (`htFibreRing`, complete DVR by
`htFibreRing_equiv_localDiscQuotient`): `h̄`, the image of `h`, is a uniformizer and the residue field
is `k`. -/
@[expose] def fibreMaximalIdeal : Ideal (htFibreRing M v w) :=
  Ideal.span {toHtFibreRing M v w PowerSeries.X}

/-- Characterizing equation for `fibreMaximalIdeal`. -/
theorem fibreMaximalIdeal_def :
    fibreMaximalIdeal M v w = Ideal.span {toHtFibreRing M v w PowerSeries.X} := by rfl

/-- Paper: Complete §III.4.6.2.2, p. 359. The coefficient reduction `B → O → O/(h̄) = k`. -/
@[expose] def fibreResidueCoeff : 𝓞 H →+* htFibreRing M v w ⧸ fibreMaximalIdeal M v w :=
  (Ideal.Quotient.mk _).comp ((toHtFibreRing M v w).comp PowerSeries.C)

/-- Characterizing equation for `fibreResidueCoeff`. -/
theorem fibreResidueCoeff_def (b : 𝓞 H) :
    fibreResidueCoeff M v w b =
      Ideal.Quotient.mk (fibreMaximalIdeal M v w) (toHtFibreRing M v w (PowerSeries.C b)) := by
  rfl

/-- Paper: Complete §III.4.6.2.2, p. 359. The coefficient map `B → O` of the Frobenius twist: `σ_v`
on `B` followed by the structure map `B → S → O` (the `B`-algebra structure of `R' = R ⊗_{B,σ_v} O`,
`twistedHtFibreRing`). A substitution `x ↦ f` sends the universal coordinate `x^Q` to
`f^{σ_v}(x_1^Q,…,x_d^Q)`. -/
@[expose] def fibreFrobeniusCoeff : 𝓞 H →+* htFibreRing M v w :=
  (toHtFibreRing M v w).comp (PowerSeries.C.comp
    (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))).toRingHom)

/-- Characterizing equation for `fibreFrobeniusCoeff`. -/
theorem fibreFrobeniusCoeff_def (b : 𝓞 H) :
    fibreFrobeniusCoeff M v w b = toHtFibreRing M v w (PowerSeries.C
      (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) b)) := by
  rfl

section iii46ObsFibreFacts

private theorem iii46Obs_constantCoeff :
    (M.localDivisionFactor v w 1).constantCoeff =
      algebraMap (𝓞 H) (w.adicCompletionIntegers H) (c.pi v) := by
  rw [IntegralModel.localDivisionFactor, IntegralModel.divisionFactor, pow_zero]
  change (localDiscMap w (M.firstDivisionFactor v)).constantCoeff = _
  rw [localDiscMap, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, M.firstDivisionFactor_constantCoeff v]

private theorem iii46Obs_pi_mem (hw : w.asIdeal.LiesOver v.asIdeal) : c.pi v ∈ w.asIdeal := by
  have hmem : c.pi v ∈ Ideal.span {c.pi v} := Ideal.mem_span_singleton_self _
  rw [c.generates v] at hmem
  have hle : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) ≤ w.asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    exact le_of_eq hw.over
  exact hle hmem

private theorem iii46Obs_X_ne_zero (hw : w.asIdeal.LiesOver v.asIdeal) :
    toHtFibreRing M v w PowerSeries.X ≠ 0 := by
  obtain ⟨_, _, e, he⟩ := htFibreRing_equiv_localDiscQuotient M v hw
  intro h0
  have h1 := he PowerSeries.X
  rw [h0, map_zero] at h1
  have hX : (PowerSeries.X : PowerSeries (w.adicCompletionIntegers H)) ∈
      Ideal.span {M.localDivisionFactor v w 1} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have : localDiscMap w (PowerSeries.X : PowerSeries (𝓞 H)) = PowerSeries.X :=
      PowerSeries.map_X _
    rw [← this]
    exact h1.symm
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hX
  have hc0 := iii46Obs_constantCoeff M v w
  have hpi_ne : c.pi v ≠ 0 := by
    intro h
    have := c.generates v
    rw [h, Ideal.span_singleton_eq_bot.mpr rfl] at this
    exact v.ne_bot ((Ideal.map_eq_bot_iff_of_injective
      (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 H))).mp this.symm)
  have hpi_mem := iii46Obs_pi_mem (c := c) v w hw
  have hconst := congrArg PowerSeries.constantCoeff ha
  rw [map_mul, PowerSeries.constantCoeff_X, hc0] at hconst
  have hne : algebraMap (𝓞 H) (w.adicCompletionIntegers H) (c.pi v) ≠ 0 :=
    fun h ↦ hpi_ne (FaithfulSMul.algebraMap_injective (𝓞 H) (w.adicCompletionIntegers H)
      (h.trans (map_zero _).symm))
  have ha0 : PowerSeries.constantCoeff a = 0 := by
    rcases mul_eq_zero.mp hconst with h | h
    · exact h
    · exact absurd h hne
  obtain ⟨a', ha'⟩ := (PowerSeries.X_dvd_iff).mpr ha0
  have h1' : a' * M.localDivisionFactor v w 1 = 1 := by
    apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := w.adicCompletionIntegers H))
    rw [ha', mul_assoc] at ha
    rw [mul_one]
    exact ha
  have hunit : IsUnit (M.localDivisionFactor v w 1) :=
    IsUnit.of_mul_eq_one a' (by rw [mul_comm]; exact h1')
  have := (PowerSeries.isUnit_iff_constantCoeff).mp hunit
  rw [hc0] at this
  exact ((w.isUnit_algebraMap_adicCompletionIntegers_iff _).mp this) hpi_mem

private theorem iii46Obs_X_nonunit (hw : w.asIdeal.LiesOver v.asIdeal) :
    ¬ IsUnit (toHtFibreRing M v w PowerSeries.X) := by
  obtain ⟨_, _, e, he⟩ := htFibreRing_equiv_localDiscQuotient M v hw
  rintro ⟨u, hu⟩
  have h1 := he PowerSeries.X
  have h2 : e (toHtFibreRing M v w PowerSeries.X) * e (↑u⁻¹) = 1 := by
    rw [← map_mul, ← hu, Units.mul_inv, map_one]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (e (↑u⁻¹))
  have hX : localDiscMap w (PowerSeries.X : PowerSeries (𝓞 H)) = PowerSeries.X :=
    PowerSeries.map_X _
  rw [h1, hX, ← hb, ← map_mul,
    ← map_one (Ideal.Quotient.mk (Ideal.span {M.localDivisionFactor v w 1})),
    Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h2
  obtain ⟨a, ha⟩ := h2
  have hconst := congrArg PowerSeries.constantCoeff ha
  have hc0 := iii46Obs_constantCoeff M v w
  have hpi_mem := iii46Obs_pi_mem (c := c) v w hw
  rw [map_mul, map_sub, map_mul, PowerSeries.constantCoeff_X, map_one, hc0, zero_mul,
    zero_sub] at hconst
  have hu' : IsUnit (algebraMap (𝓞 H) (w.adicCompletionIntegers H) (c.pi v)) := by
    have : IsUnit (-(1 : w.adicCompletionIntegers H)) := by simp
    rw [← hconst] at this
    exact isUnit_of_mul_isUnit_right this
  exact ((w.isUnit_algebraMap_adicCompletionIntegers_iff _).mp hu') hpi_mem

end iii46ObsFibreFacts

/-- Paper: Complete §III.4.6.2.2, (III.4.6.2.3), first line, p. 359 (`3lt:twozero`). For the polynomial
algebra `P_d = B[x_1,…,x_d]` the degree-zero cohomology of the completed `GΩ_{P_d} ⊗ᴸ O` (derived
`h`-complete over `O`, Theorem III.4.4.1.1) is `N_d = O⟨x_1^Q,…,x_d^Q⟩`, `Q = |A/𝔭_v|`
(`R' = R ⊗_{B,σ_v} O = O[y]`, `y = x^Q`, `H^0(B𝒰^d, 𝒪) = O`; completion gives restricted power
series), **functorially in the substitutions**: there is one family of `O`-linear isomorphisms
`e d : H⁰(GΩ_{P_d}^∧ ⊗ᴸ O) ≅ N_d` such that for every `B`-algebra map `φ : P_d → P_{d'}` the map
induced on `H⁰` by the functorial completed deformed de Rham complex (`adamsComplexExtFunctor`,
completed at `h`) is transported to a substitution `Ψ` in the sense of `IsNSubstitution`
(`x^Q ↦ φ(x)^{σ_v}(x^Q)`). Merely having abstract isomorphisms of the two modules does not determine
the substitution: reindexing `x⁹ⁿ ↦ x³ⁿ` is an `O`-linear isomorphism of two one-variable modules, yet
scaling by `i` at the Gaussian `3` acts on the source generator by `i` and on the target modulo `h`
by `-i`. -/
theorem sourceAction (hw : w.asIdeal.LiesOver v.asIdeal) :
    let O := htFibreRing M v w
    let m := fibreMaximalIdeal M v w
    let Q := v.asIdeal.absNorm
    let C := adamsComplexExtFunctor M
    let L := derivedBaseChangeFunctor (toHtFibreRing M v w) ⋙
      DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0
    let h := (PowerSeries.X : PowerSeries (𝓞 H))
    ∃ e : ∀ d, L.obj (DerivedCategory.Q.obj
        (derivedElemCompletion h (C.obj (polynomialChart H d).ring.obj))) ≅
        ModuleCat.of O (tateModule m d Q),
      ∀ {d d'} (φ : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] MvPolynomial (Fin d') (𝓞 H)),
        IsNSubstitution m (fibreFrobeniusCoeff M v w) Q φ
          ((e d).inv ≫ L.map (DerivedCategory.Q.map
            (derivedElemCompletionMapF h (C.map (CommAlgCat.ofHom φ)))) ≫ (e d').hom).hom := by
  sorry

/-- Paper: Complete §III.4.6.2.2, (III.4.6.2.3), second line, p. 359 (`3lt:twozero`). The degree-zero
cohomology of the completed framed complex `C_{G,g}(P_d)` after base change to `O` is
`M_d = O⟨x_1^p,…,x_d^p⟩`: the differential `∑ dx_i ∧ D_i` with `D_i(x_i^n) = s_n(h) x_i^{n-1}` and
`s_n` vanishing modulo `t` for `p ∣ n` and a unit there otherwise. The identification is
**coordinate-pinned**: for every `ν` the class of the cycle `x^{pν}` (the constant series `x^{pν}`
in degree `0` of the termwise base change) goes to the monomial `x^{pν}` of `M_d`.

Deviation: the completion `(−)_w ⊗ᴸ_D O` is modelled as the derived `h̄`-adic completion of the
termwise base change `C ⊗_S O`, which is the same since `ϖ_w` is a unit multiple of `h̄^{Q-1}` in `O`
and the base change of the (flat over `S`) framed complex is underived. -/
theorem targetCoordinates (hw : w.asIdeal.LiesOver v.asIdeal) (d : ℕ) :
    let S := PowerSeries (𝓞 H)
    let O := htFibreRing M v w
    let p := residueChar v
    let m := fibreMaximalIdeal M v w
    let f := toHtFibreRing M v w
    let C := M.framedComplex (polyFrameTaylor H d)
    let D := C.extend ComplexShape.embeddingUpNat
    let A := ((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj D
    let h := f PowerSeries.X
    let L := derivedElemCompletion h A
    let q := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} O) 0
    ∃ e : (DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0).obj
        (DerivedCategory.Q.obj L) ≅ ModuleCat.of O (tateModule m d p),
      ∀ ν : Fin d →₀ ℕ,
        let μ := ν.mapRange (fun n ↦ p * n) (by simp)
        let z := (C.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)).inv
          (fun _ ↦ PowerSeries.C (MvPolynomial.monomial μ 1))
        let u := (ModuleCat.extendRestrictScalarsAdj f).unit.app (D.X 0) z
        ∃ a : L.cycles 0, L.iCycles 0 a = (derivedElemCompletionMap h A).f 0 u ∧
          ((q.inv.app L ≫ e.hom) (L.homologyπ 0 a)).val = MvPowerSeries.monomial μ 1 := by
  sorry

/-- Paper: Complete Proposition III.4.6.2.1 (`3lt:inert`), proof, "linearity and continuity", p. 359.
Every `O`-linear map between the modules `O⟨x^q⟩`, `O⟨x^{q'}⟩` of restricted power series is
automatically continuous for the `m`-adic topology of the coefficients: the series are restricted,
so a coefficientwise `h̄ⁿ`-divisibility permits division inside the restricted module (`m = (h̄)` is
principal, generated by a non-zero-divisor), and `O`-linearity gives continuity. -/
theorem autoCont (hw : w.asIdeal.LiesOver v.asIdeal) {d e q q' : ℕ}
    (f : tateModule (fibreMaximalIdeal M v w) d q →ₗ[htFibreRing M v w]
      tateModule (fibreMaximalIdeal M v w) e q') :
    IsTateContinuous (fibreMaximalIdeal M v w) f := by
  have := htFibreRing_isDomain M v hw
  exact iii46Obs_isTateContinuous (π := toHtFibreRing M v w PowerSeries.X)
    (mul_right_injective₀ (iii46Obs_X_ne_zero M v w hw)) f

/-- Paper: Complete Proposition III.4.6.2.1 (`3lt:inert`, "The obstruction in residue degree greater
than one"), p. 359. Suppose `f > 1`. For any proposed functorial target `T` on the modules
`M_d = O⟨x^p⟩` (reduction modulo `h̄` is ordinary substitution on `p`th powers), a natural
`O`-linear transformation `η_d : N_d → M_d` on polynomial algebras vanishes. Here `N_d = O⟨x^Q⟩` carries
the substitutions `IsNSubstitution` (`x^Q ↦ f^{σ_v}(x^Q)`, the action `sourceAction`) and naturality
means `η_{d'} ∘ Ψ_φ = T.pull φ ∘ η_d` for every substitution `φ` and every `Ψ_φ` acting as the
substitution on monomials. No continuity hypothesis on `η` is needed: it is automatic (`autoCont`),
and used in the last step "linearity and continuity give the assertion". The proof compares the coefficient `λ(a)` of `u(x)` in `u(ax)` with
`σ_v(a)` via `c_n λ(a^n) = σ_v(a) c_n`, forcing `a^p = a^Q` on `A/𝔭_v = 𝔽_Q`, false for `f > 1`. -/
theorem inert_obstruction (hw : w.asIdeal.LiesOver v.asIdeal)
    (hf : 1 < v.asIdeal.inertiaDeg ℤ)
    (T : SplitTarget (fibreMaximalIdeal M v w) (fibreResidueCoeff M v w) (residueChar v))
    (η : ∀ d : ℕ, tateModule (fibreMaximalIdeal M v w) d v.asIdeal.absNorm →ₗ[htFibreRing M v w]
      tateModule (fibreMaximalIdeal M v w) d (residueChar v))
    (hnat : ∀ {d d' : ℕ} (φ : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] MvPolynomial (Fin d') (𝓞 H))
      (Ψ : tateModule (fibreMaximalIdeal M v w) d v.asIdeal.absNorm →ₗ[htFibreRing M v w]
        tateModule (fibreMaximalIdeal M v w) d' v.asIdeal.absNorm),
      IsNSubstitution (fibreMaximalIdeal M v w) (fibreFrobeniusCoeff M v w) v.asIdeal.absNorm φ Ψ →
        η d' ∘ₗ Ψ = T.pull φ ∘ₗ η d) :
    ∀ d, η d = 0 := by
  sorry

/-- Paper: Complete Proposition III.4.6.2.1 (`3lt:inert`), last sentence, p. 359. In particular
there is no natural comparison reducing at `h = 0` to the map `ε_R` of (III.4.5.1.5), which is the
identity on constants: no natural `η` with `η_d(1) ≡ 1 (mod h̄)` for all `d` (continuity is
automatic, `autoCont`). -/
theorem inert_obstruction_no_comparison (hw : w.asIdeal.LiesOver v.asIdeal)
    (hf : 1 < v.asIdeal.inertiaDeg ℤ)
    (T : SplitTarget (fibreMaximalIdeal M v w) (fibreResidueCoeff M v w) (residueChar v)) :
    ¬ ∃ η : (∀ d : ℕ, tateModule (fibreMaximalIdeal M v w) d v.asIdeal.absNorm →ₗ[htFibreRing M v w]
      tateModule (fibreMaximalIdeal M v w) d (residueChar v)),
      (∀ {d d' : ℕ} (φ : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] MvPolynomial (Fin d') (𝓞 H))
        (Ψ : tateModule (fibreMaximalIdeal M v w) d v.asIdeal.absNorm →ₗ[htFibreRing M v w]
          tateModule (fibreMaximalIdeal M v w) d' v.asIdeal.absNorm),
        IsNSubstitution (fibreMaximalIdeal M v w) (fibreFrobeniusCoeff M v w) v.asIdeal.absNorm φ Ψ →
          η d' ∘ₗ Ψ = T.pull φ ∘ₗ η d) ∧
      ∀ d, reduceTate (fibreMaximalIdeal M v w) d (residueChar v)
        (η d (tateOne (fibreMaximalIdeal M v w) d v.asIdeal.absNorm)) = 1 := by
  rintro ⟨η, hnat, hred⟩
  have h0 := inert_obstruction M v w hw hf T η hnat 0
  have hne : fibreMaximalIdeal M v w ≠ ⊤ := by
    rw [fibreMaximalIdeal_def, Ne, Ideal.span_singleton_eq_top]
    exact iii46Obs_X_nonunit M v w hw
  have := Ideal.Quotient.nontrivial_iff.mpr hne
  have h1 := hred 0
  rw [h0, LinearMap.zero_apply] at h1
  have h2 : reduceTate (fibreMaximalIdeal M v w) 0 (residueChar v) 0 = 0 := by
    unfold reduceTate reduceRestricted
    apply Finset.sum_eq_zero
    intro μ _
    simp
  rw [h2] at h1
  exact zero_ne_one h1

end FirstDivisionFibre

section Ramification

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

/-- Paper: Complete §III.4.6.2.3 ("Ramification"), p. 360. If `e > 1` we cannot even choose the
pullbacks on the framed complexes functorially: the argument of Theorem III.4.1.3.1 (`3lt:nofun`)
applies after completion at the one place `w`, with `T = D/(s_p)` in place of `O`. For the completed
framed complexes of the polynomial algebras there is no functor to `D(V⟦h⟧)` with these values whose
derived reduction modulo `h` is naturally isomorphic to the completed ordinary forms with their usual
pullbacks. The argument is `IntegralModel.no_frobeniusLift_of_ramified`: the first coefficient forces
a unital map `B → T` lifting `a ↦ a^p mod p`, and evaluating at the first two primitive divisors
(both divide `s_p`) forces the first unit coefficient to have the two different indices `Q - 2` and
`Q(Q-1) - 1`. It also explains why using only the first primitive divisor would miss this
obstruction when `f = 1`.

The completion is at the place `w` itself: `π` is a uniformizer of `V = 𝒪_{H_w}` (`hπ`). Without
`hπ` the statement is false: for `π = 1` all first Koszul cones are cones of the identity, the zero
functors satisfy `CompletionCalculus`, and the constant zero functor has both denied properties. -/
theorem no_completed_framed_pullbacks_of_ramified (s : LocalGround g v w)
    (π : w.adicCompletionIntegers H) (hπ : Irreducible π) (cc : CompletionCalculus w π)
    (hv : 2 ≤ v.asIdeal.ramificationIdx ℤ) :
    ¬ ∃ C : PolynomialAlg (𝓞 H) ⥤
        DerivedCategory (ModuleCat.{1} (ULift.{1} (PowerSeries (w.adicCompletionIntegers H)))),
      (∀ P : PolynomialAlg (𝓞 H), Nonempty (C.obj P ≅
        completedFramedObj M cc (fun P : PolynomialAlg (𝓞 H) ↦ polynomialChart H P.dim) P)) ∧
      Nonempty (C ⋙ derivedModHLift (w.adicCompletionIntegers H) ≅
        completedFormsFunctor cc polynomialAlgebraFunctor) := by
  sorry

/-- Paper: Complete Proposition III.4.6.2.1 (`3lt:inert`) with (III.4.6.2.3), pp. 359–360. At a place
`w ∣ v` of residue degree `f > 1` (`1 < inertiaDeg`) the completed framed complexes admit no
functorial pullbacks together with a natural morphism from the completed site theory with the fixed
reductions: `¬ HasFunctorialCompletedComparison`. Derived from the first division fibre
(`sourceAction`, `targetCoordinates`, `autoCont`, `inert_obstruction_no_comparison`) and the fixed
reductions, independently of the forward theorem `completedFrameComparison_criterion`. -/
theorem obstructionAtPlace (s : LocalGround g v w) (π : w.adicCompletionIntegers H)
    (hπ : Irreducible π) (cc : CompletionCalculus w π) (hf : 1 < v.asIdeal.inertiaDeg ℤ) :
    ¬ HasFunctorialCompletedComparison M cc := by
  sorry

end Ramification

end Masullo.ADIII
