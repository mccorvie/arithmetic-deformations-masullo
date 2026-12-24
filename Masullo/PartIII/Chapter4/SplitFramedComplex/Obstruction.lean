module

public import Masullo.PartIII.Chapter4.DecalageComparison
public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre
public import Masullo.PartIII.Chapter4.SplitFramedComplex.PathMap
import Masullo.PartIII.Chapter4.SplitFramedComplex_Imports
import Masullo.PartIII.Chapter4.SplitFramedComplex.Obstruction_Imports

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


section iii46ObsBasis

open scoped Pointwise
open Submodule
variable {O : Type*} [CommRing O]

private def obsMonomial (m : Ideal O) (d q : ℕ) (ν : Fin d →₀ ℕ) : tateModule m d q :=
  ⟨MvPowerSeries.monomial (q • ν) 1, (mem_tateModule_iff _ _ _ _).2
    ⟨(mem_restrictedSeries_iff _ _ _).2 fun n ↦
        (Set.finite_singleton (q • ν)).subset fun μ hμ ↦ by
          by_contra h
          exact hμ (by rw [MvPowerSeries.coeff_monomial_ne (Set.mem_singleton_iff.not.mp h)];
                        exact (m ^ n).zero_mem),
      (mem_supportedOnMultiples_iff _ _ _).2 fun μ hμ i ↦ by
        rw [MvPowerSeries.eq_of_coeff_monomial_ne_zero hμ, Finsupp.smul_apply, nsmul_eq_mul]
        exact dvd_mul_right _ _⟩⟩

private theorem obs_scale_injective {q : ℕ} (hq : 0 < q) (d : ℕ) :
    Function.Injective (fun ν : Fin d →₀ ℕ ↦ q • ν) := by
  intro a b h
  ext i
  have hi := DFunLike.congr_fun h i
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at hi
  exact Nat.eq_of_mul_eq_mul_left hq hi

private def obsCoeff (m : Ideal O) (d q : ℕ) (ν : Fin d →₀ ℕ) :
    tateModule m d q →ₗ[O] O :=
  (MvPowerSeries.coeff (q • ν)).comp (tateModule m d q).subtype

private theorem obsCoeff_apply (m : Ideal O) (d q : ℕ) (ν : Fin d →₀ ℕ)
    (f : tateModule m d q) :
    obsCoeff m d q ν f = MvPowerSeries.coeff (q • ν) f.1 := rfl

private theorem obsCoeff_monomial (m : Ideal O) (d q : ℕ) (hq : 0 < q)
    (ν μ : Fin d →₀ ℕ) :
    obsCoeff m d q ν (obsMonomial m d q μ) = if ν = μ then 1 else 0 := by
  classical
  rw [obsCoeff_apply]
  change MvPowerSeries.coeff (q • ν) (MvPowerSeries.monomial (q • μ) 1) = _
  simp only [MvPowerSeries.coeff_monomial, (obs_scale_injective hq d).eq_iff]

private theorem obs_scaled_coeff_mem (m : Ideal O) {d q n : ℕ}
    (f : tateModule m d q)
    (h : ∀ ν, obsCoeff m d q ν f ∈ m ^ n) (μ : Fin d →₀ ℕ) :
    MvPowerSeries.coeff μ f.1 ∈ m ^ n := by
  by_cases hz : MvPowerSeries.coeff μ f.1 = 0
  · rw [hz]; exact (m ^ n).zero_mem
  let ν := μ.mapRange (fun a ↦ a / q) (Nat.zero_div q)
  have hν : q • ν = μ := by
    ext i
    simp only [ν, Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
    exact Nat.mul_div_cancel' (f.2.2 μ hz i)
  simpa only [obsCoeff_apply, hν] using h ν

private theorem obs_coeff_mem_pow_smul {π : O} (hπ : IsSMulRegular O π)
    {d q : ℕ} (n : ℕ) (f : tateModule (Ideal.span {π}) d q) :
    f ∈ ((Ideal.span {π}) ^ n • ⊤ : Submodule O (tateModule (Ideal.span {π}) d q)) ↔
      ∀ μ, MvPowerSeries.coeff μ f.1 ∈ (Ideal.span {π}) ^ n := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨g, -, rfl⟩ μ
    rw [Submodule.coe_smul, MvPowerSeries.coeff_smul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · intro hf
    obtain ⟨g, hg⟩ := iii46Obs_exists_div hπ n d q f (by simpa only [Ideal.span_singleton_pow] using hf)
    exact ⟨g, Submodule.mem_top, hg.symm⟩

private theorem obs_ring_separated {m : Ideal O} [IsHausdorff m O]
    (a : O) (h : ∀ n, a ∈ m ^ n) : a = 0 := by
  apply IsHausdorff.haus' (I := m)
  intro n
  rw [SModEq.sub_mem, sub_zero]
  change a ∈ (m ^ n) * ⊤
  rw [Ideal.mul_top]
  exact h n

private theorem obs_tate_complete {π : O} (hπ : IsSMulRegular O π)
    [IsAdicComplete (Ideal.span {π}) O] (d q : ℕ) :
    IsAdicComplete (Ideal.span {π}) (tateModule (Ideal.span {π}) d q) := by
  let m : Ideal O := Ideal.span {π}
  refine { toIsHausdorff := ?_, toIsPrecomplete := ?_ }
  · refine { haus' := ?_ }
    intro f hf
    apply Subtype.ext
    apply MvPowerSeries.ext
    intro μ
    rw [Submodule.coe_zero, map_zero]
    apply obs_ring_separated (m := m)
    intro n
    have hn := SModEq.sub_mem.mp (hf n)
    rw [sub_zero] at hn
    exact (obs_coeff_mem_pow_smul hπ n f).1 hn μ
  · refine { prec' := ?_ }
    intro f hf
    have hc (μ : Fin d →₀ ℕ) : ∃ a : O, ∀ n,
        MvPowerSeries.coeff μ (f n).1 - a ∈ m ^ n := by
      obtain ⟨a, ha⟩ := IsPrecomplete.prec (I := m) (M := O) inferInstance
        (f := fun n ↦ MvPowerSeries.coeff μ (f n).1) (fun {i j} hij ↦ by
          rw [SModEq.sub_mem]
          change MvPowerSeries.coeff μ (f i).1 - MvPowerSeries.coeff μ (f j).1 ∈ (m ^ i) * ⊤
          rw [Ideal.mul_top, ← map_sub, ← Submodule.coe_sub]
          exact (obs_coeff_mem_pow_smul hπ i _).1 (SModEq.sub_mem.mp (hf hij)) μ)
      refine ⟨a, fun n ↦ ?_⟩
      have hn := SModEq.sub_mem.mp (ha n)
      change _ ∈ (m ^ n) * ⊤ at hn
      rwa [Ideal.mul_top] at hn
    choose a ha using hc
    let L : MvPowerSeries (Fin d) O := fun μ ↦ a μ
    have hL (μ : Fin d →₀ ℕ) : MvPowerSeries.coeff μ L = a μ := rfl
    have hmem : L ∈ tateModule m d q := by
      refine (mem_tateModule_iff _ _ _ _).2 ⟨?_, ?_⟩
      · intro n
        refine ((f n).2.1 n).subset fun μ hμ hfn ↦ hμ ?_
        rw [hL]
        have H := (m ^ n).sub_mem hfn (ha μ n)
        rwa [sub_sub_cancel] at H
      · intro μ hμ i
        by_contra hd
        apply hμ
        rw [hL]
        apply obs_ring_separated (m := m)
        intro n
        have h0 : MvPowerSeries.coeff μ (f n).1 = 0 := by
          by_contra hne
          exact hd ((f n).2.2 μ hne i)
        have hn := ha μ n
        rw [h0, zero_sub, neg_mem_iff] at hn
        exact hn
    refine ⟨⟨L, hmem⟩, fun n ↦ ?_⟩
    rw [SModEq.sub_mem, obs_coeff_mem_pow_smul hπ n]
    intro μ
    rw [Submodule.coe_sub, map_sub, hL]
    exact ha μ n

private theorem obs_reduction_coeff (m : Ideal O) (d q : ℕ)
    (f : tateModule m d q) (μ : Fin d →₀ ℕ) :
    (reduceTate m d q f).coeff μ =
      Ideal.Quotient.mk m (MvPowerSeries.coeff μ f.1) := by
  classical
  unfold reduceTate reduceRestricted
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · symm
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have H : MvPowerSeries.coeff μ f.1 ∈ m ^ 1 := by
      by_contra hn
      exact h ((f.2.1 1).mem_toFinset.mpr hn)
    simpa only [pow_one] using H

private theorem obs_combination_coeff (m : Ideal O) {d q : ℕ} (hq : 0 < q)
    (x : (Fin d →₀ ℕ) →₀ O) (ν : Fin d →₀ ℕ) :
    obsCoeff m d q ν (Finsupp.linearCombination O (obsMonomial m d q) x) = x ν := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.zero_apply]
  | add f g hf hg => simp only [map_add, hf, hg, Finsupp.add_apply]
  | single i a =>
    rw [Finsupp.linearCombination_single, map_smul, obsCoeff_monomial _ _ _ hq]
    by_cases h : ν = i
    · subst i
      simp only [ite_true, smul_eq_mul, mul_one, Finsupp.single_eq_same]
    · simp [h, Finsupp.single_eq_of_ne h]

private theorem obs_approx {π : O} (hπ : IsSMulRegular O π) {d q : ℕ} (hq : 0 < q)
    (f : tateModule (Ideal.span {π}) d q) (n : ℕ) :
    ∃ x : (Fin d →₀ ℕ) →₀ O, f - Finsupp.linearCombination O
        (obsMonomial (Ideal.span {π}) d q) x ∈
      ((Ideal.span {π}) ^ n • ⊤ : Submodule O (tateModule (Ideal.span {π}) d q)) := by
  classical
  let m : Ideal O := Ideal.span {π}
  let s : Set (Fin d →₀ ℕ) := {ν | obsCoeff m d q ν f ∉ m ^ n}
  have hs : s.Finite :=
    (f.2.1 n).preimage (obs_scale_injective hq d).injOn
  let x : (Fin d →₀ ℕ) →₀ O := Finsupp.onFinset hs.toFinset
    (fun ν ↦ if ν ∈ s then obsCoeff m d q ν f else 0) (fun ν h ↦ by
      by_contra hnot
      exact h (ite_eq_right (fun hmem ↦ hnot (hs.mem_toFinset.mpr hmem))))
  refine ⟨x, (obs_coeff_mem_pow_smul hπ n _).2 ?_⟩
  apply obs_scaled_coeff_mem m
  intro ν
  rw [map_sub, obs_combination_coeff m hq]
  rw [show x ν = if ν ∈ s then obsCoeff m d q ν f else 0 from Finsupp.onFinset_apply]
  by_cases h : ν ∈ s
  · rw [ite_eq_left h, sub_self]
    exact (m ^ n).zero_mem
  · rw [ite_eq_right h, sub_zero]
    exact Classical.not_not.mp h

private theorem obs_linear_ext {π : O} (hπ : IsSMulRegular O π)
    {d q : ℕ} (hq : 0 < q)
    {N : Type*} [AddCommGroup N] [Module O N] [IsHausdorff (Ideal.span {π}) N]
    (F G : tateModule (Ideal.span {π}) d q →ₗ[O] N)
    (h : ∀ ν, F (obsMonomial (Ideal.span {π}) d q ν) =
      G (obsMonomial (Ideal.span {π}) d q ν)) : F = G := by
  let m : Ideal O := Ideal.span {π}
  have heq : F ∘ₗ Finsupp.linearCombination O (obsMonomial m d q) =
      G ∘ₗ Finsupp.linearCombination O (obsMonomial m d q) := by
    apply Finsupp.lhom_ext
    intro ν a
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul]
    rw [h ν]
  ext1 f
  apply (IsHausdorff.eq_iff_smodEq (I := m)).2
  intro n
  obtain ⟨x, hx⟩ := obs_approx hπ hq f n
  have hd : F (Finsupp.linearCombination O (obsMonomial m d q) x) =
      G (Finsupp.linearCombination O (obsMonomial m d q) x) :=
    DFunLike.congr_fun heq x
  have hdiv := (obs_coeff_mem_pow_smul hπ n _).1 hx
  obtain ⟨z, hz⟩ := iii46Obs_exists_div hπ n _ _ _ hdiv
  rw [SModEq.sub_mem]
  have he : F f - G f = F (f - Finsupp.linearCombination O (obsMonomial m d q) x) -
      G (f - Finsupp.linearCombination O (obsMonomial m d q) x) := by
    rw [map_sub, map_sub, hd]
    abel
  rw [he, hz, map_smul, map_smul, ← smul_sub]
  exact Submodule.smul_mem_smul (Ideal.span_singleton_pow π n ▸
    Ideal.mem_span_singleton_self (π ^ n)) Submodule.mem_top

private theorem obs_combination_mod {π : O} {d q : ℕ} (hq : 0 < q)
    (v : (Fin d →₀ ℕ) → tateModule (Ideal.span {π}) d q)
    (hv : ∀ μ ν, Ideal.Quotient.mk (Ideal.span {π})
        (obsCoeff (Ideal.span {π}) d q ν (v μ)) =
      Ideal.Quotient.mk (Ideal.span {π}) (obsCoeff (Ideal.span {π}) d q ν
        (obsMonomial (Ideal.span {π}) d q μ)))
    (x : (Fin d →₀ ℕ) →₀ O) (ν : Fin d →₀ ℕ) :
    Ideal.Quotient.mk (Ideal.span {π})
      (obsCoeff (Ideal.span {π}) d q ν (Finsupp.linearCombination O v x)) =
      Ideal.Quotient.mk (Ideal.span {π}) (x ν) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.zero_apply]
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
  | single i a =>
    rw [Finsupp.linearCombination_single, map_smul, smul_eq_mul, map_mul, hv,
      obsCoeff_monomial _ _ _ hq]
    by_cases h : ν = i
    · subst i
      simp only [ite_true, map_one, mul_one, Finsupp.single_eq_same]
    · simp [h, Finsupp.single_eq_of_ne h]

private theorem obs_finsupp_div {π : O} (hπ : IsSMulRegular O π)
    {α : Type*} (x : α →₀ O) (hx : ∀ i, x i ∈ Ideal.span {π}) :
    ∃ z : α →₀ O, x = π • z := by
  classical
  have H (i : α) : ∃ a : O, x i = π * a := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hx i)
    exact ⟨a, ha.symm.trans (mul_comm _ _)⟩
  choose z hz using H
  have hz0 (i : α) (hi : z i ≠ 0) : i ∈ x.support := by
    rw [Finsupp.mem_support_iff, hz i]
    intro h
    exact hi (hπ (by simpa only [smul_eq_mul, mul_zero] using h))
  refine ⟨Finsupp.onFinset x.support z hz0, ?_⟩
  ext i
  rw [Finsupp.smul_apply, Finsupp.onFinset_apply, smul_eq_mul, ← hz]

private theorem obs_smul_regular_tate {π : O} (hπ : IsSMulRegular O π) (d q : ℕ) :
    IsSMulRegular (tateModule (Ideal.span {π}) d q) π := by
  intro a b h
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro μ
  apply hπ
  have hh := congrArg (fun f : tateModule (Ideal.span {π}) d q ↦
    MvPowerSeries.coeff μ f.1) h
  simpa only [Submodule.coe_smul, MvPowerSeries.coeff_smul, smul_eq_mul] using hh

private theorem obs_combination_div_power {π : O} (hπ : IsSMulRegular O π)
    {d q : ℕ} (L : ((Fin d →₀ ℕ) →₀ O) →ₗ[O] tateModule (Ideal.span {π}) d q)
    (hL : ∀ x ν, Ideal.Quotient.mk (Ideal.span {π})
        (obsCoeff (Ideal.span {π}) d q ν (L x)) = Ideal.Quotient.mk (Ideal.span {π}) (x ν))
    (n : ℕ) (x : (Fin d →₀ ℕ) →₀ O)
    (hx : ∃ y : tateModule (Ideal.span {π}) d q, L x = π ^ n • y) :
    ∃ z : (Fin d →₀ ℕ) →₀ O, x = π ^ n • z := by
  induction n generalizing x with
  | zero => exact ⟨x, by rw [pow_zero, one_smul]⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := hx
    have hdiv (ν : Fin d →₀ ℕ) : x ν ∈ Ideal.span {π} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← hL]
      rw [hy, pow_succ', mul_smul, map_smul, smul_eq_mul, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self π), zero_mul]
    obtain ⟨z, hz⟩ := obs_finsupp_div hπ x hdiv
    have hzy : L z = π ^ n • y := by
      apply obs_smul_regular_tate hπ d q
      change π • L z = π • (π ^ n • y)
      rw [← map_smul, ← hz, hy, pow_succ', mul_smul]
    obtain ⟨z', hz'⟩ := ih z ⟨y, hzy⟩
    exact ⟨z', by rw [hz, hz', pow_succ', mul_smul]⟩

private theorem obs_completion_bijective {π : O} (hπ : IsSMulRegular O π)
    {d q : ℕ} (hq : 0 < q)
    (v : (Fin d →₀ ℕ) → tateModule (Ideal.span {π}) d q)
    (hv : ∀ μ ν, Ideal.Quotient.mk (Ideal.span {π})
        (obsCoeff (Ideal.span {π}) d q ν (v μ)) =
      Ideal.Quotient.mk (Ideal.span {π}) (obsCoeff (Ideal.span {π}) d q ν
        (obsMonomial (Ideal.span {π}) d q μ))) :
    Function.Bijective (AdicCompletion.map (Ideal.span {π}) (Finsupp.linearCombination O v)) := by
  let m : Ideal O := Ideal.span {π}
  let L := Finsupp.linearCombination O v
  have hL := obs_combination_mod hq v hv
  refine ⟨?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    ext n
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    have hn := congrArg (fun z : AdicCompletion m (tateModule m d q) ↦ z.val n) hx
    rw [AdicCompletion.map_val_apply, ← ha, LinearMap.reduceModIdeal_apply] at hn
    have hmem : L a ∈ (m ^ n • ⊤ : Submodule O (tateModule m d q)) :=
      (Submodule.Quotient.mk_eq_zero _).mp hn
    obtain ⟨y, hy⟩ := iii46Obs_exists_div hπ n d q (L a) ((obs_coeff_mem_pow_smul hπ n _).1 hmem)
    obtain ⟨z, hz⟩ := obs_combination_div_power hπ L hL n a ⟨y, hy⟩
    rw [← ha]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [hz]
    exact Submodule.smul_mem_smul
      (Ideal.span_singleton_pow π n ▸ Ideal.mem_span_singleton_self (π ^ n)) Submodule.mem_top
  · apply AdicCompletion.map_surjective_of_mkQ_comp_surjective
    intro y
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, hx⟩ := obs_approx hπ hq f 1
    refine ⟨x, ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    suffices h : L x - f ∈ (m ^ 1 • ⊤ : Submodule O (tateModule m d q)) by
      simpa only [pow_one] using h
    apply (obs_coeff_mem_pow_smul hπ 1 _).2
    apply obs_scaled_coeff_mem m
    intro ν
    rw [pow_one, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, sub_eq_zero, hL]
    have h := (obs_coeff_mem_pow_smul hπ 1 _).1 hx (q • ν)
    rw [← obsCoeff_apply, map_sub, obs_combination_coeff m hq, pow_one,
      ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero] at h
    exact h.symm

/-- Paper: Complete Proposition III.4.6.2.1, p. 360. A family of lifts of the residue
monomials defines a change of basis on restricted series. -/
private theorem obs_changeBasis {π : O} (hπ : IsSMulRegular O π)
    [IsAdicComplete (Ideal.span {π}) O] {d q : ℕ} (hq : 0 < q)
    (v : (Fin d →₀ ℕ) → tateModule (Ideal.span {π}) d q)
    (hv : ∀ μ ν, Ideal.Quotient.mk (Ideal.span {π})
        (obsCoeff (Ideal.span {π}) d q ν (v μ)) =
      Ideal.Quotient.mk (Ideal.span {π}) (obsCoeff (Ideal.span {π}) d q ν
        (obsMonomial (Ideal.span {π}) d q μ))) :
    ∃ e : tateModule (Ideal.span {π}) d q ≃ₗ[O] tateModule (Ideal.span {π}) d q,
      (∀ μ, e (obsMonomial (Ideal.span {π}) d q μ) = v μ) ∧
      (∀ f ν, Ideal.Quotient.mk (Ideal.span {π}) (obsCoeff (Ideal.span {π}) d q ν (e f)) =
        Ideal.Quotient.mk (Ideal.span {π}) (obsCoeff (Ideal.span {π}) d q ν f)) := by
  let m : Ideal O := Ideal.span {π}
  have : IsAdicComplete m (tateModule m d q) := obs_tate_complete hπ d q
  let C := AdicCompletion m ((Fin d →₀ ℕ) →₀ O)
  let F := Finsupp.linearCombination O (obsMonomial m d q)
  let G := Finsupp.linearCombination O v
  let a : C ≃ₗ[O] tateModule m d q :=
    (LinearEquiv.ofBijective ((AdicCompletion.map m F).restrictScalars O)
      (obs_completion_bijective hπ hq _ (fun _ _ ↦ rfl))).trans
        (AdicCompletion.ofLinearEquiv m _).symm
  let b : C ≃ₗ[O] tateModule m d q :=
    (LinearEquiv.ofBijective ((AdicCompletion.map m G).restrictScalars O)
      (obs_completion_bijective hπ hq v hv)).trans (AdicCompletion.ofLinearEquiv m _).symm
  have ha (x : (Fin d →₀ ℕ) →₀ O) : a (AdicCompletion.of m _ x) = F x := by
    change (AdicCompletion.ofLinearEquiv m _).symm
      (AdicCompletion.map m F (AdicCompletion.of m _ x)) = _
    rw [AdicCompletion.map_of, AdicCompletion.ofLinearEquiv_symm_of]
  have hb (x : (Fin d →₀ ℕ) →₀ O) : b (AdicCompletion.of m _ x) = G x := by
    change (AdicCompletion.ofLinearEquiv m _).symm
      (AdicCompletion.map m G (AdicCompletion.of m _ x)) = _
    rw [AdicCompletion.map_of, AdicCompletion.ofLinearEquiv_symm_of]
  let e : tateModule m d q ≃ₗ[O] tateModule m d q := a.symm.trans b
  have he (x : (Fin d →₀ ℕ) →₀ O) : e (F x) = G x := by
    rw [← ha x, show e (a (AdicCompletion.of m _ x)) =
      b (a.symm (a (AdicCompletion.of m _ x))) from rfl, LinearEquiv.symm_apply_apply, hb]
  refine ⟨e, ?_, ?_⟩
  · intro μ
    have h := he (Finsupp.single μ 1)
    simpa only [F, G, Finsupp.linearCombination_single, one_smul] using h
  · intro f ν
    obtain ⟨x, hx⟩ := obs_approx hπ hq f 1
    obtain ⟨y, hy⟩ := iii46Obs_exists_div hπ 1 d q (f - F x)
      ((obs_coeff_mem_pow_smul hπ 1 _).1 hx)
    have hfy : f = F x + π • y := by
      rw [pow_one] at hy
      rw [← hy]
      abel
    rw [hfy, map_add e, map_smul e, he]
    simp only [map_add, LinearMap.map_smul, smul_eq_mul, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self π), zero_mul, add_zero]
    rw [obs_combination_mod hq v hv, obs_combination_coeff m hq]
end iii46ObsBasis

section iii46ObsLiftedCoordinates

variable {B O : Type*} [CommRing B] [CommRing O]

private def obsSingle (n : ℕ) : Fin 1 →₀ ℕ := Finsupp.single 0 n

private theorem obsSingle_apply (n : ℕ) : obsSingle n 0 = n := Finsupp.single_eq_same

private theorem obsSingle_surj (ν : Fin 1 →₀ ℕ) : obsSingle (ν 0) = ν := by
  apply Finsupp.ext
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi, obsSingle_apply]

private theorem obsSingle_inj : Function.Injective obsSingle :=
  fun _ _ h ↦ by simpa only [obsSingle_apply] using DFunLike.congr_fun h 0

private theorem obs_poly_monomial_onevar (B : Type*) [CommRing B] (n : ℕ) :
    MvPolynomial.monomial (obsSingle n) (1 : B) = MvPolynomial.X 0 ^ n :=
  MvPolynomial.X_pow_eq_monomial.symm

private theorem obs_onevar_coeff (m : Ideal O) (p : ℕ) (hp : 0 < p) (n k : ℕ) :
    obsCoeff m 1 p (obsSingle n) (obsMonomial m 1 p (obsSingle k)) =
      if n = k then 1 else 0 := by
  classical
  simp only [obsCoeff_monomial m _ _ hp, obsSingle_inj.eq_iff]

private theorem obs_reduce_monomial (m : Ideal O) (d p : ℕ) (ν : Fin d →₀ ℕ) :
    reduceTate m d p (obsMonomial m d p ν) = MvPolynomial.monomial (p • ν) 1 := by
  classical
  apply MvPolynomial.ext
  intro μ
  rw [obs_reduction_coeff]
  change Ideal.Quotient.mk m
    (MvPowerSeries.coeff μ (MvPowerSeries.monomial (p • ν) 1)) = _
  rw [MvPowerSeries.coeff_monomial, MvPolynomial.coeff_monomial]
  by_cases h : μ = p • ν
  · simp [h]
  · simp [h, Ne.symm h]

private theorem obs_reduce_sub (m : Ideal O) (d p : ℕ) (f g : tateModule m d p) :
    reduceTate m d p (f - g) = reduceTate m d p f - reduceTate m d p g := by
  apply MvPolynomial.ext
  intro μ
  rw [obs_reduction_coeff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, obs_reduction_coeff, obs_reduction_coeff,
    Submodule.coe_sub, map_sub, map_sub]

private def obsSubst {d : ℕ} (g : MvPolynomial (Fin d) B) :
    MvPolynomial (Fin 1) B →ₐ[B] MvPolynomial (Fin d) B :=
  MvPolynomial.aeval (fun _ ↦ g)

private theorem obsSubst_X {d : ℕ} (g : MvPolynomial (Fin d) B) :
    obsSubst g (MvPolynomial.X 0) = g := MvPolynomial.aeval_X _ _

private theorem obsSubst_comp {d e : ℕ} (φ : MvPolynomial (Fin d) B →ₐ[B] MvPolynomial (Fin e) B)
    (g : MvPolynomial (Fin d) B) : φ.comp (obsSubst g) = obsSubst (φ g) := by
  apply MvPolynomial.algHom_ext
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi, AlgHom.comp_apply, obsSubst_X, obsSubst_X]

private def obsLift {m : Ideal O} {red : B →+* O ⧸ m} {p : ℕ}
    (T : SplitTarget m red p) (u : tateModule m 1 p) {d : ℕ}
    (g : MvPolynomial (Fin d) B) : tateModule m d p :=
  T.pull (obsSubst g) u

private theorem obsLift_pull {m : Ideal O} {red : B →+* O ⧸ m} {p : ℕ}
    (T : SplitTarget m red p) (u : tateModule m 1 p) {d e : ℕ}
    (g : MvPolynomial (Fin d) B)
    (φ : MvPolynomial (Fin d) B →ₐ[B] MvPolynomial (Fin e) B) :
    T.pull φ (obsLift T u g) = obsLift T u (φ g) := by
  unfold obsLift
  rw [← LinearMap.comp_apply, ← T.pull_comp, obsSubst_comp]

/-- Paper: Complete Proposition III.4.6.2.1, p. 360. Subtract evaluation at zero from
the standard lift of the pth power to obtain a normalized coordinate. -/
private theorem obs_normalize {m : Ideal O} {red : B →+* O ⧸ m} {p : ℕ} (hp : 0 < p)
    (T : SplitTarget m red p) :
    ∃ u : tateModule m 1 p, obsLift T u (0 : MvPolynomial (Fin 1) B) = 0 ∧
      reduceTate m 1 p u = MvPolynomial.X 0 ^ p := by
  let z := obsMonomial m 1 p (obsSingle 1)
  let P := T.pull (obsSubst (0 : MvPolynomial (Fin 1) B))
  have hz : reduceTate m 1 p z = MvPolynomial.X 0 ^ p := by
    rw [obs_reduce_monomial, MvPolynomial.X_pow_eq_monomial]
    have hn : p • obsSingle 1 = Finsupp.single (0 : Fin 1) p := by
      apply Finsupp.ext
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi, Finsupp.smul_apply, obsSingle_apply, Finsupp.single_eq_same, nsmul_eq_mul, mul_one, Nat.cast_id]
    rw [hn]
  refine ⟨z - P z, ?_, ?_⟩
  · have hP : P.comp P = P := by
      change T.pull (obsSubst (0 : MvPolynomial (Fin 1) B)) ∘ₗ
        T.pull (obsSubst (0 : MvPolynomial (Fin 1) B)) = _
      rw [← T.pull_comp, obsSubst_comp, map_zero]
    show P (z - P z) = 0
    rw [map_sub, ← LinearMap.comp_apply, hP, sub_self]
  · rw [obs_reduce_sub, hz]
    have hPz : reduceTate m 1 p (P z) = 0 := by
      rw [T.reduce_pull, hz, map_pow, MvPolynomial.aeval_X, obsSubst_X, map_zero,
        zero_pow hp.ne']
    rw [hPz, sub_zero]

private theorem obsLift_zero {m : Ideal O} {red : B →+* O ⧸ m} {p : ℕ}
    (T : SplitTarget m red p) (u : tateModule m 1 p)
    (hu : obsLift T u (0 : MvPolynomial (Fin 1) B) = 0) (d : ℕ) :
    obsLift T u (0 : MvPolynomial (Fin d) B) = 0 := by
  have h := obsLift_pull T u (0 : MvPolynomial (Fin 1) B)
    (obsSubst (0 : MvPolynomial (Fin d) B))
  rw [hu, map_zero, map_zero] at h
  exact h.symm

/-- Paper: Complete Proposition III.4.6.2.1, p. 360. The normalized coordinate
and its monomial substitutions give compatible restricted-series bases. -/
private theorem obs_target_basis {π : O} (hπ : IsSMulRegular O π)
    [IsAdicComplete (Ideal.span {π}) O] {red : B →+* O ⧸ Ideal.span {π}} {p : ℕ}
    (hp : 0 < p) (T : SplitTarget (Ideal.span {π}) red p) :
    ∃ (u : tateModule (Ideal.span {π}) 1 p)
      (E : ∀ d, tateModule (Ideal.span {π}) d p ≃ₗ[O] tateModule (Ideal.span {π}) d p),
      obsLift T u (0 : MvPolynomial (Fin 1) B) = 0 ∧
      reduceTate (Ideal.span {π}) 1 p u = MvPolynomial.X 0 ^ p ∧
      (∀ d μ, E d (obsMonomial (Ideal.span {π}) d p μ) =
        obsLift T u (MvPolynomial.monomial μ 1)) ∧
      (∀ d f ν, Ideal.Quotient.mk (Ideal.span {π}) (obsCoeff (Ideal.span {π}) d p ν (E d f)) =
        Ideal.Quotient.mk (Ideal.span {π}) (obsCoeff (Ideal.span {π}) d p ν f)) := by
  let m : Ideal O := Ideal.span {π}
  obtain ⟨u, hu, hured⟩ := obs_normalize hp T
  have hred (d : ℕ) (μ : Fin d →₀ ℕ) :
      reduceTate m d p (obsLift T u (MvPolynomial.monomial μ 1)) =
        reduceTate m d p (obsMonomial m d p μ) := by
    rw [obsLift, T.reduce_pull, hured, map_pow, MvPolynomial.aeval_X, obsSubst_X,
      MvPolynomial.map_monomial, map_one, MvPolynomial.monomial_pow, one_pow,
      obs_reduce_monomial]
  have hb (d : ℕ) := obs_changeBasis hπ hp
    (fun μ : Fin d →₀ ℕ ↦ obsLift T u (MvPolynomial.monomial μ 1))
    (fun μ ν ↦ by
      have h := congrArg (fun f : MvPolynomial (Fin d) (O ⧸ m) ↦ f.coeff (p • ν)) (hred d μ)
      simpa only [obs_reduction_coeff, obsCoeff_apply] using h)
  choose E hE hER using hb
  exact ⟨u, E, hu, hured, hE, hER⟩

private def obsPull {m : Ideal O} {red : B →+* O ⧸ m} {p : ℕ}
    (T : SplitTarget m red p) (E : ∀ d, tateModule m d p ≃ₗ[O] tateModule m d p)
    {d e : ℕ} (φ : MvPolynomial (Fin d) B →ₐ[B] MvPolynomial (Fin e) B) :
    tateModule m d p →ₗ[O] tateModule m e p :=
  (E e).symm.toLinearMap ∘ₗ T.pull φ ∘ₗ (E d).toLinearMap

private theorem obsPull_monomial {m : Ideal O} {red : B →+* O ⧸ m} {p : ℕ}
    (T : SplitTarget m red p) (u : tateModule m 1 p)
    (E : ∀ d, tateModule m d p ≃ₗ[O] tateModule m d p)
    (hE : ∀ d μ, E d (obsMonomial m d p μ) = obsLift T u (MvPolynomial.monomial μ 1))
    {d e : ℕ} (φ : MvPolynomial (Fin d) B →ₐ[B] MvPolynomial (Fin e) B)
    (ν : Fin d →₀ ℕ) :
    obsPull T E φ (obsMonomial m d p ν) =
      (E e).symm (obsLift T u (φ (MvPolynomial.monomial ν 1))) := by
  simp only [obsPull, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hE, obsLift_pull]

private structure ObsCoordinates {m : Ideal O} {red : B →+* O ⧸ m} {p : ℕ}
    (T : SplitTarget m red p) where
  u : tateModule m 1 p
  E : ∀ d, tateModule m d p ≃ₗ[O] tateModule m d p
  zero : obsLift T u (0 : MvPolynomial (Fin 1) B) = 0
  reduction : reduceTate m 1 p u = MvPolynomial.X 0 ^ p
  monomial : ∀ d μ, E d (obsMonomial m d p μ) = obsLift T u (MvPolynomial.monomial μ 1)
  reduce_E : ∀ d f ν, Ideal.Quotient.mk m (obsCoeff m d p ν (E d f)) =
    Ideal.Quotient.mk m (obsCoeff m d p ν f)

private theorem obsPull_monomial_eq {m : Ideal O} {red : B →+* O ⧸ m} {p : ℕ}
    {T : SplitTarget m red p} (A : ObsCoordinates T)
    {d e : ℕ} (φ : MvPolynomial (Fin d) B →ₐ[B] MvPolynomial (Fin e) B)
    (ν : Fin d →₀ ℕ) (μ : Fin e →₀ ℕ)
    (h : φ (MvPolynomial.monomial ν 1) = MvPolynomial.monomial μ 1) :
    obsPull T A.E φ (obsMonomial m d p ν) = obsMonomial m e p μ := by
  rw [obsPull_monomial T A.u A.E A.monomial, h, ← A.monomial, LinearEquiv.symm_apply_apply]

private theorem obsPull_monomial_zero {m : Ideal O} {red : B →+* O ⧸ m} {p : ℕ}
    {T : SplitTarget m red p} (A : ObsCoordinates T)
    {d e : ℕ} (φ : MvPolynomial (Fin d) B →ₐ[B] MvPolynomial (Fin e) B)
    (ν : Fin d →₀ ℕ) (h : φ (MvPolynomial.monomial ν 1) = 0) :
    obsPull T A.E φ (obsMonomial m d p ν) = 0 := by
  rw [obsPull_monomial T A.u A.E A.monomial, h, obsLift_zero T A.u A.zero, map_zero]

private def obsPower (B : Type*) [CommRing B] (j : ℕ) :
    MvPolynomial (Fin 1) B →ₐ[B] MvPolynomial (Fin 1) B :=
  obsSubst (MvPolynomial.X 0 ^ j)

private def obsScaling (a : B) :
    MvPolynomial (Fin 1) B →ₐ[B] MvPolynomial (Fin 1) B :=
  obsSubst (MvPolynomial.C a * MvPolynomial.X 0)

private theorem obsPower_monomial {m : Ideal O} {red : B →+* O ⧸ m} {p : ℕ}
    {T : SplitTarget m red p} (A : ObsCoordinates T) (j k : ℕ) :
    obsPull T A.E (obsPower B j) (obsMonomial m 1 p (obsSingle k)) =
      obsMonomial m 1 p (obsSingle (j * k)) := by
  apply obsPull_monomial_eq A
  simp only [obs_poly_monomial_onevar, obsPower, map_pow, obsSubst_X, pow_mul]

private theorem obsPower_coeff {π : O} (hπ : IsSMulRegular O π)
    [IsHausdorff (Ideal.span {π}) O] {red : B →+* O ⧸ Ideal.span {π}} {p : ℕ} (hp : 0 < p)
    {T : SplitTarget (Ideal.span {π}) red p} (A : ObsCoordinates T)
    {n j : ℕ} (hn : 0 < n) (hj : n ≤ j) :
    obsCoeff (Ideal.span {π}) 1 p (obsSingle n) ∘ₗ obsPull T A.E (obsPower B j) =
      if j = n then obsCoeff (Ideal.span {π}) 1 p (obsSingle 1) else 0 := by
  classical
  apply obs_linear_ext hπ hp
  intro ν
  let k := ν 0
  have hν : obsSingle k = ν := obsSingle_surj ν
  rw [← hν]
  rw [LinearMap.comp_apply, obsPower_monomial, obs_onevar_coeff _ _ hp]
  by_cases h : j = n
  · subst j
    rw [ite_eq_left rfl, obs_onevar_coeff _ _ hp]
    have H : n = n * k ↔ 1 = k := by
      constructor
      · intro H
        apply Nat.eq_of_mul_eq_mul_left hn
        rwa [mul_one]
      · intro H
        rw [← H, mul_one]
    simp only [H]
  · rw [ite_eq_right h, LinearMap.zero_apply]
    have hh : n ≠ j * k := by
      intro heq
      have hk : 0 < k := by
        by_contra! hk
        have : k = 0 := by omega
        rw [this, mul_zero] at heq
        omega
      have hle : j ≤ j * k := by
        calc
          j = j * 1 := (mul_one j).symm
          _ ≤ j * k := Nat.mul_le_mul_left j hk
      omega
    simp only [ite_eq_right hh]

private def obsLambda {m : Ideal O} {red : B →+* O ⧸ m} {p : ℕ}
    {T : SplitTarget m red p} (A : ObsCoordinates T) (a : B) : O :=
  obsCoeff m 1 p (obsSingle 1) ((A.E 1).symm (obsLift T A.u (MvPolynomial.C a * MvPolynomial.X 0)))

private theorem obsLambda_one {m : Ideal O} {red : B →+* O ⧸ m} {p : ℕ} (hp : 0 < p)
    {T : SplitTarget m red p} (A : ObsCoordinates T) : obsLambda A 1 = 1 := by
  rw [obsLambda, map_one, one_mul, ← pow_one (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) B),
    ← obs_poly_monomial_onevar, ← A.monomial, LinearEquiv.symm_apply_apply, obs_onevar_coeff _ _ hp,
    ite_eq_left rfl]

private theorem obsLambda_zero {m : Ideal O} {red : B →+* O ⧸ m} {p : ℕ}
    {T : SplitTarget m red p} (A : ObsCoordinates T) : obsLambda A 0 = 0 := by
  rw [obsLambda, map_zero, zero_mul, A.zero, map_zero, map_zero]

private theorem obsLambda_reduction {m : Ideal O} {red : B →+* O ⧸ m} {p : ℕ}
    {T : SplitTarget m red p} (A : ObsCoordinates T) (a : B) :
    Ideal.Quotient.mk m (obsLambda A a) = red a ^ p := by
  let z : tateModule m 1 p := obsLift T A.u (MvPolynomial.C a * MvPolynomial.X 0)
  rw [obsLambda, ← A.reduce_E 1, LinearEquiv.apply_symm_apply]
  change Ideal.Quotient.mk m (obsCoeff m 1 p (obsSingle 1) z) = _
  rw [obsCoeff_apply, ← obs_reduction_coeff]
  dsimp only [z, obsLift]
  rw [T.reduce_pull, A.reduction, map_pow, MvPolynomial.aeval_X, obsSubst_X,
    map_mul, MvPolynomial.map_C, MvPolynomial.map_X, mul_pow,
    ← map_pow (MvPolynomial.C : (O ⧸ m) →+* MvPolynomial (Fin 1) (O ⧸ m)),
    MvPolynomial.coeff_C_mul, ← obs_poly_monomial_onevar (O ⧸ m) p, MvPolynomial.coeff_monomial]
  have hn : p • obsSingle 1 = obsSingle p := by
    apply Finsupp.ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    simp only [hi, Finsupp.smul_apply, obsSingle_apply, nsmul_eq_mul, mul_one, Nat.cast_id]
  rw [hn, ite_eq_left rfl, mul_one]

private def obsDiag (B : Type*) [CommRing B] :
    MvPolynomial (Fin 2) B →ₐ[B] MvPolynomial (Fin 1) B :=
  MvPolynomial.aeval (fun _ ↦ MvPolynomial.X 0)

private def obsAxis0 (B : Type*) [CommRing B] :
    MvPolynomial (Fin 2) B →ₐ[B] MvPolynomial (Fin 1) B :=
  MvPolynomial.aeval (fun i ↦ if i = 0 then MvPolynomial.X 0 else 0)

private def obsAxis1 (B : Type*) [CommRing B] :
    MvPolynomial (Fin 2) B →ₐ[B] MvPolynomial (Fin 1) B :=
  MvPolynomial.aeval (fun i ↦ if i = 1 then MvPolynomial.X 0 else 0)

private theorem obsDiag_monomial (B : Type*) [CommRing B] (ν : Fin 2 →₀ ℕ) :
    obsDiag B (MvPolynomial.monomial ν 1) =
      MvPolynomial.monomial (obsSingle (ν 0 + ν 1)) 1 := by
  rw [obsDiag, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
    ← pow_add, obs_poly_monomial_onevar]

private theorem obsAxis0_monomial (B : Type*) [CommRing B] (ν : Fin 2 →₀ ℕ) :
    obsAxis0 B (MvPolynomial.monomial ν 1) =
      if ν 1 = 0 then MvPolynomial.monomial (obsSingle (ν 0)) 1 else 0 := by
  rw [obsAxis0, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  simp only [ite_true, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  by_cases h : ν 1 = 0
  · simp only [h, pow_zero, mul_one, ite_true, obs_poly_monomial_onevar]
  · simp only [zero_pow h, mul_zero, ite_eq_right h]

private theorem obsAxis1_monomial (B : Type*) [CommRing B] (ν : Fin 2 →₀ ℕ) :
    obsAxis1 B (MvPolynomial.monomial ν 1) =
      if ν 0 = 0 then MvPolynomial.monomial (obsSingle (ν 1)) 1 else 0 := by
  rw [obsAxis1, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  simp only [ite_true, ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
  by_cases h : ν 0 = 0
  · simp only [h, pow_zero, one_mul, ite_true, obs_poly_monomial_onevar]
  · simp only [zero_pow h, zero_mul, ite_eq_right h]

/-- Paper: Complete Proposition III.4.6.2.1, p. 360. Identifying the two variables adds
their first coefficients, as can be checked on the lifted monomials. -/
private theorem obsDiag_coeff {π : O} (hπ : IsSMulRegular O π)
    [IsHausdorff (Ideal.span {π}) O] {red : B →+* O ⧸ Ideal.span {π}} {p : ℕ} (hp : 0 < p)
    {T : SplitTarget (Ideal.span {π}) red p} (A : ObsCoordinates T) :
    obsCoeff (Ideal.span {π}) 1 p (obsSingle 1) ∘ₗ obsPull T A.E (obsDiag B) =
      (obsCoeff (Ideal.span {π}) 1 p (obsSingle 1) ∘ₗ obsPull T A.E (obsAxis0 B)) +
      (obsCoeff (Ideal.span {π}) 1 p (obsSingle 1) ∘ₗ obsPull T A.E (obsAxis1 B)) := by
  classical
  apply obs_linear_ext hπ hp
  intro ν
  simp only [LinearMap.comp_apply, LinearMap.add_apply]
  rw [obsPull_monomial_eq A _ _ _ (obsDiag_monomial B ν), obs_onevar_coeff _ _ hp]
  by_cases h0 : ν 0 = 0 <;> by_cases h1 : ν 1 = 0
  · rw [obsPull_monomial_eq A _ _ _ (by rw [obsAxis0_monomial, ite_eq_left h1]),
      obsPull_monomial_eq A _ _ _ (by rw [obsAxis1_monomial, ite_eq_left h0])]
    simp only [obs_onevar_coeff _ _ hp, h0, h1, add_zero, Nat.one_ne_zero, ite_false, add_zero]
  · rw [obsPull_monomial_zero A _ _ (by rw [obsAxis0_monomial, ite_eq_right h1]),
      obsPull_monomial_eq A _ _ _ (by rw [obsAxis1_monomial, ite_eq_left h0])]
    simp only [obs_onevar_coeff _ _ hp, h0, zero_add, map_zero]
  · rw [obsPull_monomial_eq A _ _ _ (by rw [obsAxis0_monomial, ite_eq_left h1]),
      obsPull_monomial_zero A _ _ (by rw [obsAxis1_monomial, ite_eq_right h0])]
    simp only [obs_onevar_coeff _ _ hp, h1, add_zero, map_zero]
  · rw [obsPull_monomial_zero A _ _ (by rw [obsAxis0_monomial, ite_eq_right h1]),
      obsPull_monomial_zero A _ _ (by rw [obsAxis1_monomial, ite_eq_right h0])]
    have h : 1 ≠ ν 0 + ν 1 := by omega
    simp only [ite_eq_right h, map_zero, add_zero]

/-- Paper: Complete Proposition III.4.6.2.1, p. 360. Restriction to the coordinate
axes and identifying variables give additivity of the first coefficient. -/
private theorem obsLambda_add {π : O} (hπ : IsSMulRegular O π)
    [IsHausdorff (Ideal.span {π}) O] {red : B →+* O ⧸ Ideal.span {π}} {p : ℕ} (hp : 0 < p)
    {T : SplitTarget (Ideal.span {π}) red p} (A : ObsCoordinates T) (a b : B) :
    obsLambda A (a + b) = obsLambda A a + obsLambda A b := by
  let g : MvPolynomial (Fin 2) B := MvPolynomial.C a * MvPolynomial.X 0 +
    MvPolynomial.C b * MvPolynomial.X 1
  let z := (A.E 2).symm (obsLift T A.u g)
  have h := DFunLike.congr_fun (obsDiag_coeff hπ hp A) z
  simp only [LinearMap.comp_apply, LinearMap.add_apply, obsPull, LinearEquiv.coe_toLinearMap,
    z, LinearEquiv.apply_symm_apply, obsLift_pull] at h
  have hd : obsDiag B g = MvPolynomial.C (a + b) * MvPolynomial.X 0 := by
    simp only [g, obsDiag, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, ← add_mul]
    rfl
  have h0 : obsAxis0 B g = MvPolynomial.C a * MvPolynomial.X 0 := by
    simp [g, obsAxis0]
  have h1 : obsAxis1 B g = MvPolynomial.C b * MvPolynomial.X 0 := by
    simp [g, obsAxis1]
  rw [hd, h0, h1] at h
  exact h


private theorem obsSubst_C {d : ℕ} (g : MvPolynomial (Fin d) B) (a : B) :
    obsSubst g (MvPolynomial.C a) = MvPolynomial.C a := by
  rw [obsSubst, MvPolynomial.aeval_C]
  rfl

private theorem obsScaling_on_monomial {m : Ideal O} {red : B →+* O ⧸ m} {p : ℕ}
    {T : SplitTarget m red p} (A : ObsCoordinates T) (b : B) (j : ℕ) :
    obsPull T A.E (obsScaling b) (obsMonomial m 1 p (obsSingle j)) =
      obsPull T A.E (obsPower B j)
        ((A.E 1).symm (obsLift T A.u (MvPolynomial.C (b ^ j) * MvPolynomial.X 0))) := by
  rw [obsPull_monomial T A.u A.E A.monomial, obs_poly_monomial_onevar, map_pow, obsScaling,
    obsSubst_X, mul_pow, ← map_pow (MvPolynomial.C : B →+* MvPolynomial (Fin 1) B)]
  simp only [obsPull, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, obsLift_pull, obsPower, map_mul, obsSubst_C, obsSubst_X]

private theorem obsScaling_coeff {π : O} (hπ : IsSMulRegular O π)
    [IsHausdorff (Ideal.span {π}) O] {red : B →+* O ⧸ Ideal.span {π}} {p : ℕ} (hp : 0 < p)
    {T : SplitTarget (Ideal.span {π}) red p} (A : ObsCoordinates T) (b : B)
    {n j : ℕ} (hn : 0 < n) (hj : n ≤ j) :
    obsCoeff (Ideal.span {π}) 1 p (obsSingle n)
        (obsPull T A.E (obsScaling b) (obsMonomial (Ideal.span {π}) 1 p (obsSingle j))) =
      if j = n then obsLambda A (b ^ j) else 0 := by
  rw [obsScaling_on_monomial]
  have h := DFunLike.congr_fun (obsPower_coeff hπ hp A hn hj)
    ((A.E 1).symm (obsLift T A.u (MvPolynomial.C (b ^ j) * MvPolynomial.X 0)))
  rw [LinearMap.comp_apply] at h
  rw [h]
  split_ifs <;> rfl

private theorem obsScaling_zero_coeff {π : O} (hπ : IsSMulRegular O π)
    [IsHausdorff (Ideal.span {π}) O] {red : B →+* O ⧸ Ideal.span {π}} {p : ℕ} (hp : 0 < p)
    {T : SplitTarget (Ideal.span {π}) red p} (A : ObsCoordinates T) :
    obsCoeff (Ideal.span {π}) 1 p (obsSingle 0) ∘ₗ obsPull T A.E (obsScaling (0 : B)) =
      obsCoeff (Ideal.span {π}) 1 p (obsSingle 0) := by
  apply obs_linear_ext hπ hp
  intro ν
  let k := ν 0
  have hν : obsSingle k = ν := obsSingle_surj ν
  rw [← hν, LinearMap.comp_apply]
  by_cases hk : k = 0
  · rw [obsPull_monomial_eq A _ _ (obsSingle k) (by
      simp only [hk, obs_poly_monomial_onevar, pow_zero, map_one])]
  · rw [obsPull_monomial_zero A _ _ (by
      rw [obs_poly_monomial_onevar, map_pow, obsScaling, obsSubst_X, map_zero, zero_mul,
        zero_pow hk]), map_zero, obs_onevar_coeff _ _ hp]
    simp only [ite_eq_right (Ne.symm hk)]

/-- A functional supported on the first n + 1 basis terms is computed by a finite sum.
In particular, on a series whose coefficients below n vanish only the term at n remains. -/
private theorem obs_leading_functional {π : O} (hπ : IsSMulRegular O π)
    [IsHausdorff (Ideal.span {π}) O] {p : ℕ} (hp : 0 < p)
    (L : tateModule (Ideal.span {π}) 1 p →ₗ[O] O) (n : ℕ)
    (hL : ∀ j, n < j → L (obsMonomial (Ideal.span {π}) 1 p (obsSingle j)) = 0)
    (f : tateModule (Ideal.span {π}) 1 p)
    (hf : ∀ j, j < n → obsCoeff (Ideal.span {π}) 1 p (obsSingle j) f = 0) :
    L f = L (obsMonomial (Ideal.span {π}) 1 p (obsSingle n)) *
      obsCoeff (Ideal.span {π}) 1 p (obsSingle n) f := by
  classical
  let m : Ideal O := Ideal.span {π}
  let a (j : ℕ) := L (obsMonomial m 1 p (obsSingle j))
  let H : tateModule m 1 p →ₗ[O] O :=
    ∑ j ∈ Finset.range (n + 1), a j • obsCoeff m 1 p (obsSingle j)
  have heq : L = H := by
    apply obs_linear_ext hπ hp
    intro ν
    let k := ν 0
    have hν : obsSingle k = ν := obsSingle_surj ν
    rw [← hν]
    change a k = H (obsMonomial m 1 p (obsSingle k))
    simp only [H, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      obs_onevar_coeff _ _ hp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · apply hL
      have : ¬ k < n + 1 := fun hh ↦ h (Finset.mem_range.mpr hh)
      omega
  conv_lhs => rw [heq]
  simp only [H, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single n]
  · intro j hj hjn
    rw [hf j (by have := Finset.mem_range.mp hj; omega), mul_zero]
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim

private theorem obs_nonzero_coefficient (m : Ideal O) (p : ℕ)
    (f : tateModule m 1 p) (hf : f ≠ 0) :
    ∃ j, obsCoeff m 1 p (obsSingle j) f ≠ 0 := by
  by_contra! h
  apply hf
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro μ
  rw [Submodule.coe_zero, map_zero]
  by_contra hμ
  let ν := μ.mapRange (fun a ↦ a / p) (Nat.zero_div p)
  have hν : p • ν = μ := by
    apply Finsupp.ext
    intro i
    simp only [ν, Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
    exact Nat.mul_div_cancel' (f.2.2 μ hμ i)
  apply hμ
  have H := h (ν 0)
  rw [obsSingle_surj ν, obsCoeff_apply, hν] at H
  exact H

/-- Paper: Complete Proposition III.4.6.2.1, p. 360. A vector which is an eigenvector
for every coefficient scaling with the prescribed twisted eigenvalue must vanish. -/
private theorem obs_eigenvector_zero {π : O} (hπ : IsSMulRegular O π)
    [IsDomain O] [CharZero O] [IsAdicComplete (Ideal.span {π}) O]
    {red : B →+* O ⧸ Ideal.span {π}} {p : ℕ} (hp : 0 < p)
    (T : SplitTarget (Ideal.span {π}) red p) (σc : B →+* O)
    (hdiff : ∃ b, red b ^ p ≠ Ideal.Quotient.mk (Ideal.span {π}) (σc b))
    (y : tateModule (Ideal.span {π}) 1 p)
    (hy : ∀ b, T.pull (obsScaling b) y = σc b • y) : y = 0 := by
  classical
  let m : Ideal O := Ideal.span {π}
  obtain ⟨u, E, hzero, hred, hE, hER⟩ := obs_target_basis hπ hp T
  let A : ObsCoordinates T := ⟨u, E, hzero, hred, hE, hER⟩
  let f := (A.E 1).symm y
  have hs (b : B) : obsPull T A.E (obsScaling b) f = σc b • f := by
    simp only [obsPull, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, f,
      LinearEquiv.apply_symm_apply, hy, map_smul]
  have hf0 : obsCoeff m 1 p (obsSingle 0) f = 0 := by
    have h := DFunLike.congr_fun (obsScaling_zero_coeff hπ hp A) f
    rw [LinearMap.comp_apply, hs, map_zero, zero_smul, map_zero] at h
    exact h.symm
  by_contra hne
  have hf : f ≠ 0 := fun h ↦ hne ((A.E 1).symm.injective (h.trans (map_zero _).symm))
  have hnon := obs_nonzero_coefficient m p f hf
  let n := Nat.find hnon
  have hnz : obsCoeff m 1 p (obsSingle n) f ≠ 0 := Nat.find_spec hnon
  have hn : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    exact hnz (this.symm ▸ hf0)
  have hsmall (j : ℕ) (hj : j < n) : obsCoeff m 1 p (obsSingle j) f = 0 :=
    Classical.not_not.mp (Nat.find_min hnon hj)
  have hcancel (a : B) : obsLambda A (a ^ n) = σc a := by
    let L := obsCoeff m 1 p (obsSingle n) ∘ₗ obsPull T A.E (obsScaling a)
    have hL (j : ℕ) (hj : n < j) : L (obsMonomial m 1 p (obsSingle j)) = 0 := by
      rw [LinearMap.comp_apply, obsScaling_coeff hπ hp A a hn hj.le, ite_eq_right (Ne.symm hj.ne)]
    have heq := obs_leading_functional hπ hp L n hL f hsmall
    rw [LinearMap.comp_apply, hs a, map_smul, smul_eq_mul] at heq
    have hLn : L (obsMonomial m 1 p (obsSingle n)) = obsLambda A (a ^ n) := by
      rw [LinearMap.comp_apply, obsScaling_coeff hπ hp A a hn le_rfl, ite_eq_left rfl]
    rw [hLn] at heq
    exact mul_right_cancel₀ hnz heq.symm
  have hnat (k : ℕ) : obsLambda A (k : B) = (k : O) := by
    induction k with
    | zero => simpa only [Nat.cast_zero] using obsLambda_zero A
    | succ k hk => rw [Nat.cast_succ, obsLambda_add hπ hp A, hk, obsLambda_one hp A, Nat.cast_succ]
  have htwo := hcancel (2 : B)
  have htwo' := hnat (2 ^ n)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at htwo'
  rw [htwo', map_ofNat] at htwo
  have htwoNat : (2 : ℕ) ^ n = 2 := by exact_mod_cast htwo
  have hn1 : n = 1 := by
    by_contra h
    have hn2 : 2 ≤ n := by omega
    have hh : (2 : ℕ) ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn2
    omega
  obtain ⟨b, hb⟩ := hdiff
  have he := hcancel b
  rw [hn1, pow_one] at he
  exact hb ((obsLambda_reduction A b).symm.trans (congrArg (Ideal.Quotient.mk m) he))

/-- Extend any family of monomial images linearly to restricted series using adic completion. -/
private theorem obs_extend_monomials {π : O} (hπ : IsSMulRegular O π)
    [IsAdicComplete (Ideal.span {π}) O] {d e q r : ℕ} (hq : 0 < q)
    (v : (Fin d →₀ ℕ) → tateModule (Ideal.span {π}) e r) :
    ∃ Ψ : tateModule (Ideal.span {π}) d q →ₗ[O] tateModule (Ideal.span {π}) e r,
      ∀ ν, Ψ (obsMonomial (Ideal.span {π}) d q ν) = v ν := by
  let m : Ideal O := Ideal.span {π}
  have : IsAdicComplete m (tateModule m d q) := obs_tate_complete hπ d q
  have : IsAdicComplete m (tateModule m e r) := obs_tate_complete hπ e r
  let A := AdicCompletion m ((Fin d →₀ ℕ) →₀ O)
  let F := Finsupp.linearCombination O (obsMonomial m d q)
  let a : A ≃ₗ[O] tateModule m d q :=
    (LinearEquiv.ofBijective ((AdicCompletion.map m F).restrictScalars O)
      (obs_completion_bijective hπ hq _ (fun _ _ ↦ rfl))).trans
        (AdicCompletion.ofLinearEquiv m _).symm
  let G := Finsupp.linearCombination O v
  let Ψ := (AdicCompletion.ofLinearEquiv m (tateModule m e r)).symm.toLinearMap ∘ₗ
    (AdicCompletion.map m G).restrictScalars O ∘ₗ a.symm.toLinearMap
  refine ⟨Ψ, fun ν ↦ ?_⟩
  have ha : a (AdicCompletion.of m _ (Finsupp.single ν 1)) = obsMonomial m d q ν := by
    change (AdicCompletion.ofLinearEquiv m _).symm
      (AdicCompletion.map m F (AdicCompletion.of m _ (Finsupp.single ν 1))) = _
    rw [AdicCompletion.map_of, AdicCompletion.ofLinearEquiv_symm_of]
    dsimp only [F]
    rw [Finsupp.linearCombination_single, one_smul]
  rw [← ha]
  change (AdicCompletion.ofLinearEquiv m _).symm (AdicCompletion.map m G
    (a.symm (a (AdicCompletion.of m _ (Finsupp.single ν 1))))) = _
  rw [LinearEquiv.symm_apply_apply, AdicCompletion.map_of, AdicCompletion.ofLinearEquiv_symm_of]
  dsimp only [G]
  rw [Finsupp.linearCombination_single, one_smul]

private theorem obs_scaling_substitution {π : O} (hπ : IsSMulRegular O π)
    [IsAdicComplete (Ideal.span {π}) O] (σc : B →+* O) {q : ℕ} (hq : 0 < q) (b : B) :
    ∃ Ψ, IsNSubstitution (Ideal.span {π}) σc q (obsScaling b) Ψ ∧
      Ψ (obsMonomial (Ideal.span {π}) 1 q (obsSingle 1)) =
        σc b • obsMonomial (Ideal.span {π}) 1 q (obsSingle 1) := by
  let m : Ideal O := Ideal.span {π}
  obtain ⟨Ψ, hΨ⟩ := obs_extend_monomials hπ hq
    (fun ν : Fin 1 →₀ ℕ ↦ σc b ^ ν 0 • obsMonomial m 1 q ν)
  refine ⟨Ψ, ⟨iii46Obs_isTateContinuous hπ Ψ, fun f ν hf ↦ ?_⟩, ?_⟩
  · have hf' : f = obsMonomial m 1 q ν := Subtype.ext hf
    rw [hf', hΨ, Fin.prod_univ_one, obsScaling, obsSubst_X, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, RingHom.comp_apply, mul_pow,
      ← map_pow (MvPowerSeries.C (σ := Fin 1)), ← pow_mul,
      Submodule.coe_smul, MvPowerSeries.smul_eq_C_mul]
    rw [MvPowerSeries.X_pow_eq]
    have hscale : q • ν = Finsupp.single (0 : Fin 1) (q * ν 0) := by
      apply Finsupp.ext
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      simp only [hi, Finsupp.smul_apply, Finsupp.single_eq_same, nsmul_eq_mul, Nat.cast_id]
    change MvPowerSeries.C (σc b ^ ν 0) * MvPowerSeries.monomial (q • ν) 1 = _
    rw [hscale]
  · rw [hΨ, obsSingle_apply, pow_one]

private theorem obs_monomial_substitution {π : O} (hπ : IsSMulRegular O π)
    [IsAdicComplete (Ideal.span {π}) O] (σc : B →+* O) {q : ℕ} (hq : 0 < q)
    {d : ℕ} (μ : Fin d →₀ ℕ) :
    ∃ Ψ, IsNSubstitution (Ideal.span {π}) σc q (obsSubst (MvPolynomial.monomial μ 1)) Ψ ∧
      Ψ (obsMonomial (Ideal.span {π}) 1 q (obsSingle 1)) =
        obsMonomial (Ideal.span {π}) d q μ := by
  let m : Ideal O := Ideal.span {π}
  obtain ⟨Ψ, hΨ⟩ := obs_extend_monomials hπ hq
    (fun ν : Fin 1 →₀ ℕ ↦ obsMonomial m d q (ν 0 • μ))
  refine ⟨Ψ, ⟨iii46Obs_isTateContinuous hπ Ψ, fun f ν hf ↦ ?_⟩, ?_⟩
  · have hf' : f = obsMonomial m 1 q ν := Subtype.ext hf
    rw [hf', hΨ, Fin.prod_univ_one, obsSubst_X, MvPolynomial.eval₂_monomial,
      RingHom.comp_apply, map_one, map_one, one_mul]
    change MvPowerSeries.monomial (q • (ν 0 • μ)) 1 =
      (∏ i ∈ μ.support, (MvPowerSeries.X i ^ q) ^ μ i) ^ ν 0
    have hprod : (μ.prod fun j n ↦ ((MvPowerSeries.X j : MvPowerSeries (Fin d) O) ^ q) ^ n) =
        MvPowerSeries.monomial (q • μ) 1 := by
      rw [MvPowerSeries.monomial_smul_eq, map_one, one_mul]
    change _ = (μ.prod fun j n ↦ ((MvPowerSeries.X j : MvPowerSeries (Fin d) O) ^ q) ^ n) ^ ν 0
    rw [hprod, MvPowerSeries.monomial_pow, one_pow, smul_comm]
  · rw [hΨ, obsSingle_apply, one_smul]

private theorem obs_substitution_unique {π : O} (hπ : IsSMulRegular O π)
    [IsAdicComplete (Ideal.span {π}) O] {q : ℕ} (hq : 0 < q) (σc : B →+* O)
    {d d' : ℕ} (φ : MvPolynomial (Fin d) B →ₐ[B] MvPolynomial (Fin d') B)
    (Ψ Ψ' : tateModule (Ideal.span {π}) d q →ₗ[O] tateModule (Ideal.span {π}) d' q)
    (hΨ : IsNSubstitution (Ideal.span {π}) σc q φ Ψ)
    (hΨ' : IsNSubstitution (Ideal.span {π}) σc q φ Ψ') : Ψ = Ψ' := by
  have : IsAdicComplete (Ideal.span {π}) (tateModule (Ideal.span {π}) d' q) :=
    obs_tate_complete hπ d' q
  apply obs_linear_ext hπ hq
  intro ν
  apply Subtype.ext
  rw [hΨ.2 (obsMonomial (Ideal.span {π}) d q ν) ν rfl,
    hΨ'.2 (obsMonomial (Ideal.span {π}) d q ν) ν rfl]

private theorem obs_inert_generic {π : O} (hπ : IsSMulRegular O π)
    [IsDomain O] [CharZero O] [IsAdicComplete (Ideal.span {π}) O]
    {red : B →+* O ⧸ Ideal.span {π}} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (T : SplitTarget (Ideal.span {π}) red p) (σc : B →+* O)
    (hdiff : ∃ b, red b ^ p ≠ Ideal.Quotient.mk (Ideal.span {π}) (σc b))
    (η : ∀ d : ℕ, tateModule (Ideal.span {π}) d q →ₗ[O] tateModule (Ideal.span {π}) d p)
    (hnat : ∀ {d} (φ : MvPolynomial (Fin 1) B →ₐ[B] MvPolynomial (Fin d) B)
      (Ψ : tateModule (Ideal.span {π}) 1 q →ₗ[O] tateModule (Ideal.span {π}) d q),
      IsNSubstitution (Ideal.span {π}) σc q φ Ψ → η d ∘ₗ Ψ = T.pull φ ∘ₗ η 1) :
    ∀ d, η d = 0 := by
  let m : Ideal O := Ideal.span {π}
  let x := obsMonomial m 1 q (obsSingle 1)
  have hcoord : η 1 x = 0 := by
    apply obs_eigenvector_zero hπ hp T σc hdiff
    intro b
    obtain ⟨Ψ, hΨ, himage⟩ := obs_scaling_substitution hπ σc hq b
    have h := DFunLike.congr_fun (hnat (obsScaling b) Ψ hΨ) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      himage, map_smul] at h
    exact h.symm
  intro d
  have : IsAdicComplete m (tateModule m d p) := obs_tate_complete hπ d p
  apply obs_linear_ext hπ hq
  intro ν
  let φ : MvPolynomial (Fin 1) B →ₐ[B] MvPolynomial (Fin d) B :=
    obsSubst (MvPolynomial.monomial ν 1)
  obtain ⟨Ψ, hΨ, himage⟩ := obs_monomial_substitution hπ σc hq ν
  have h := DFunLike.congr_fun (hnat φ Ψ hΨ) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, himage, hcoord, map_zero] at h
  simpa only [LinearMap.zero_apply] using h

end iii46ObsLiftedCoordinates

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

private theorem iii46Obs_fibre_complete (hw : w.asIdeal.LiesOver v.asIdeal) :
    IsAdicComplete (fibreMaximalIdeal M v w) (htFibreRing M v w) := by
  have : IsDomain (htFibreRing M v w) := htFibreRing_isDomain M v hw
  have : IsLocalRing (htFibreRing M v w) := htFibreRing_isLocalRing M v hw
  obtain ⟨_, hc, _, _⟩ := htFibreRing_equiv_localDiscQuotient M v hw
  have : IsAdicComplete (IsLocalRing.maximalIdeal (htFibreRing M v w)) (htFibreRing M v w) := hc
  exact IsAdicComplete.span_singleton_of_mem
    ((IsLocalRing.mem_maximalIdeal _).2 (iii46Obs_X_nonunit M v w hw))

end iii46ObsFibreFacts

section iii46ObsArithmetic

private theorem obs_residue_map (hw : w.asIdeal.LiesOver v.asIdeal) :
    ∃ r : (htFibreRing M v w ⧸ fibreMaximalIdeal M v w) →+* (𝓞 H ⧸ w.asIdeal),
      ∀ b : 𝓞 H, r (fibreResidueCoeff M v w b) = Ideal.Quotient.mk w.asIdeal b := by
  let := w.isMaximal
  let : Field (𝓞 H ⧸ w.asIdeal) := Ideal.Quotient.field _
  let s : PowerSeries (𝓞 H) →+* (𝓞 H ⧸ w.asIdeal) :=
    (Ideal.Quotient.mk w.asIdeal).comp PowerSeries.constantCoeff
  have hs (a : discUnitMonoid w) : IsUnit (s a) := by
    apply isUnit_iff_ne_zero.mpr
    show Ideal.Quotient.mk w.asIdeal (PowerSeries.constantCoeff a) ≠ 0
    exact (Ideal.Quotient.eq_zero_iff_mem.not.mpr a.2)
  let f : htLocalizedDisc (H := H) w →+* (𝓞 H ⧸ w.asIdeal) := IsLocalization.lift hs
  have hf (a : PowerSeries (𝓞 H)) : f (algebraMap _ _ a) = s a :=
    IsLocalization.lift_eq hs a
  have hc : c.pi v ∈ w.asIdeal := iii46Obs_pi_mem (c := c) v w hw
  have hF : htFibreIdeal M v w ≤ RingHom.ker f := by
    rw [htFibreIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
      hf, IntegralModel.divisionFactor, pow_zero]
    show Ideal.Quotient.mk w.asIdeal (M.firstDivisionFactor v).constantCoeff = 0
    rw [M.firstDivisionFactor_constantCoeff]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hc
  let fO : htFibreRing M v w →+* (𝓞 H ⧸ w.asIdeal) := Ideal.Quotient.lift _ f hF
  have hO (a : PowerSeries (𝓞 H)) : fO (toHtFibreRing M v w a) = s a := by
    exact hf a
  have hm : fibreMaximalIdeal M v w ≤ RingHom.ker fO := by
    rw [fibreMaximalIdeal_def, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      RingHom.mem_ker, hO]
    simp only [s, RingHom.comp_apply, PowerSeries.constantCoeff_X, map_zero]
  refine ⟨Ideal.Quotient.lift _ fO (fun _ ha ↦ hm ha), fun b ↦ ?_⟩
  rw [fibreResidueCoeff_def]
  change fO (toHtFibreRing M v w (PowerSeries.C b)) = _
  rw [hO]
  simp only [s, RingHom.comp_apply, PowerSeries.constantCoeff_C]

open Polynomial in
private theorem obs_not_all_residue_powers (hf : 1 < v.asIdeal.inertiaDeg ℤ) :
    ∃ a : 𝓞 F ⧸ v.asIdeal, a ^ residueChar v ≠ a := by
  classical
  let := v.isMaximal
  let k := 𝓞 F ⧸ v.asIdeal
  have hp := (residueChar_prime v).one_lt
  have hcard : residueChar v < Nat.card k := by
    rw [← Ideal.absNorm_eq_natCard, absNorm_eq_residueChar_pow_inertiaDeg v]
    simpa only [pow_one] using Nat.pow_lt_pow_right hp hf
  have : Finite k := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype k := Fintype.ofFinite k
  by_contra! h
  have hne : (X ^ residueChar v - X : Polynomial k) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero hp
  have hb := card_le_degree_of_subset_roots (R := k) (p := X ^ residueChar v - X)
    (Z := Finset.univ) (fun x _ ↦ by
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, sub_eq_zero]
      exact h x)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Polynomial.natDegree_X_pow_sub_X hp] at hb
  exact hcard.not_ge hb

private theorem obs_residue_mismatch (hw : w.asIdeal.LiesOver v.asIdeal)
    (hf : 1 < v.asIdeal.inertiaDeg ℤ) :
    ∃ b : 𝓞 H, fibreResidueCoeff M v w b ^ residueChar v ≠
      Ideal.Quotient.mk (fibreMaximalIdeal M v w) (fibreFrobeniusCoeff M v w b) := by
  obtain ⟨r, hr⟩ := obs_residue_map M v w hw
  obtain ⟨a, ha⟩ := obs_not_all_residue_powers v hf
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  let i : 𝓞 F →+* 𝓞 H := algebraMap _ _
  let e := RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))
  have he : e (i b) = i b := e.commutes b
  refine ⟨i b, fun eq ↦ ha ?_⟩
  have eq' := congrArg r eq
  rw [map_pow, hr, fibreFrobeniusCoeff_def, he, ← fibreResidueCoeff_def, hr, ← map_pow] at eq'
  have hm := Ideal.Quotient.eq.mp eq'
  have hm' : b ^ residueChar v - b ∈ v.asIdeal := by
    rw [hw.over]
    show i (b ^ residueChar v - b) ∈ w.asIdeal
    simpa only [map_sub, map_pow] using hm
  rw [← map_pow]
  exact Ideal.Quotient.eq.mpr hm'

private theorem obs_charZero (hw : w.asIdeal.LiesOver v.asIdeal) :
    CharZero (htFibreRing M v w) := by
  obtain ⟨_, _, e, _⟩ := htFibreRing_equiv_localDiscQuotient M v hw
  let V := w.adicCompletionIntegers H
  obtain ⟨P, u, hm, hE, hdeg, hd⟩ := M.localDivisionFactor_exists_eisenstein hw 0
  have hdeg' : 0 < P.natDegree := by
    rw [hdeg, pow_zero, one_mul]
    have := IsDedekindDomain.HeightOneSpectrum.one_lt_absNorm v
    omega
  have : IsAdicComplete (IsLocalRing.maximalIdeal V) V :=
    (HeightOneSpectrum.isAdic_maximalIdeal_adicCompletionIntegers (K := H) w).isAdicComplete_iff.mpr
      ⟨inferInstance, inferInstance⟩
  have hspan : Ideal.span {M.localDivisionFactor v w 1} = Ideal.span {(P : PowerSeries V)} := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, hd, Ideal.span_singleton_mul_left_unit u.isUnit]
  let f : htFibreRing M v w ≃+* (PowerSeries V ⧸ Ideal.span {(P : PowerSeries V)}) :=
    e.trans (Ideal.quotEquivOfEq hspan)
  let hdist : P.IsDistinguishedAt (IsLocalRing.maximalIdeal V) := ⟨hE.isWeaklyEisensteinAt, hm⟩
  let f' : htFibreRing M v w ≃+* (Polynomial V ⧸ Ideal.span {P}) :=
    f.trans hdist.algEquivQuotient.symm.toRingEquiv
  let j : V →+* (Polynomial V ⧸ Ideal.span {P}) :=
    (Ideal.Quotient.mk _).comp Polynomial.C
  have hj : Function.Injective j := by
    intro a b hab
    have hh : Ideal.Quotient.mk (Ideal.span {P}) (Polynomial.C (a - b)) = 0 := by
      rw [map_sub, map_sub]
      exact sub_eq_zero.mpr hab
    by_contra hab'
    have hp : P ∣ Polynomial.C (a - b) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hh)
    have hle := Polynomial.natDegree_le_of_dvd hp
      (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr hab'))
    rw [Polynomial.natDegree_C] at hle
    omega
  exact charZero_of_injective_ringHom (f := f'.symm.toRingHom.comp j) (f'.symm.injective.comp hj)

end iii46ObsArithmetic

section MonomialCoordinates

variable {O B : Type} [CommRing O] [CommRing B]

private theorem obs_free_iso {π : O} (hπ : IsSMulRegular O π)
    [IsAdicComplete (Ideal.span {π}) O] (d q : ℕ) (hq : 0 < q) :
    let m := Ideal.span {π}
    ∃ e : ModuleCat.of O (AdicCompletion m ((Fin d →₀ ℕ) →₀ O)) ≅
        ModuleCat.of O (tateModule m d q),
      ∀ ν, e.hom (AdicCompletion.of m _ (Finsupp.single ν 1)) = obsMonomial m d q ν := by
  intro m
  have : IsAdicComplete m (tateModule m d q) := obs_tate_complete hπ d q
  let f := Finsupp.linearCombination O (obsMonomial m d q)
  let e := (LinearEquiv.ofBijective ((AdicCompletion.map m f).restrictScalars O)
    (obs_completion_bijective hπ hq _ (fun _ _ ↦ rfl))).trans (AdicCompletion.ofLinearEquiv m _).symm
  refine ⟨e.toModuleIso, fun ν ↦ ?_⟩
  change (AdicCompletion.ofLinearEquiv m _).symm
    (AdicCompletion.map m f (AdicCompletion.of m _ (Finsupp.single ν 1))) = _
  rw [AdicCompletion.map_of, AdicCompletion.ofLinearEquiv_symm_of]
  simp only [f, Finsupp.linearCombination_single, one_smul]

private theorem obs_eval_expansion {d q : ℕ} (m : Ideal O) (σ : B →+* O)
    (p : MvPolynomial (Fin d) B) :
    ((∑ ν ∈ p.support, σ (p.coeff ν) • obsMonomial m d q ν : tateModule m d q) :
      MvPowerSeries (Fin d) O) =
    MvPolynomial.eval₂ (MvPowerSeries.C.comp σ) (fun i ↦ MvPowerSeries.X i ^ q) p := by
  let ev := MvPolynomial.eval₂Hom (MvPowerSeries.C.comp σ)
    (fun i : Fin d ↦ MvPowerSeries.X i ^ q)
  change _ = ev p
  conv_rhs => rw [p.as_sum, map_sum]
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Submodule.coe_smul, MvPowerSeries.smul_eq_C_mul]
  change MvPowerSeries.C _ * MvPowerSeries.monomial (q • ν) 1 =
    MvPolynomial.eval₂Hom _ _ (MvPolynomial.monomial _ _)
  rw [MvPowerSeries.monomial_smul_eq, map_one, one_mul, MvPolynomial.eval₂Hom_monomial]
  rfl

private theorem obs_eval_image {d r q : ℕ} (m : Ideal O) (σ : B →+* O)
    (φ : MvPolynomial (Fin d) B →ₐ[B] MvPolynomial (Fin r) B) (ν : Fin d →₀ ℕ) :
    let p := φ (MvPolynomial.monomial ν 1)
    ((∑ μ ∈ p.support, σ (p.coeff μ) • obsMonomial m r q μ : tateModule m r q) :
      MvPowerSeries (Fin r) O) =
      ∏ i, (MvPolynomial.eval₂ (MvPowerSeries.C.comp σ)
        (fun j : Fin r ↦ MvPowerSeries.X j ^ q) (φ (MvPolynomial.X i))) ^ ν i := by
  intro p
  rw [obs_eval_expansion]
  let ev := MvPolynomial.eval₂Hom (MvPowerSeries.C.comp σ)
    (fun i : Fin r ↦ MvPowerSeries.X i ^ q)
  change ev (φ (MvPolynomial.monomial ν 1)) = _
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, map_pow]
  rfl

end MonomialCoordinates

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
  intro O m Q C L h
  have : IsDomain O := htFibreRing_isDomain M v hw
  have : IsAdicComplete (Ideal.span {toHtFibreRing M v w PowerSeries.X}) O :=
    iii46Obs_fibre_complete M v w hw
  have hr : IsSMulRegular O (toHtFibreRing M v w PowerSeries.X) :=
    mul_right_injective₀ (iii46Obs_X_ne_zero M v w hw)
  have hQ : 0 < Q := Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  obtain ⟨b, a, ha, hsub⟩ := ObstructionTransport.adams_generators M v w hw hr
  choose j hj using fun d ↦ obs_free_iso hr d Q hQ
  let e := fun d ↦ a d ≪≫ j d
  have he (d ν) : (e d).hom (b d ν) = obsMonomial m d Q ν := by
    change (j d).hom ((a d).hom (b d ν)) = _
    rw [ha, hj]
    rfl
  refine ⟨e, ?_⟩
  intro d r φ
  refine (isNSubstitution_def _ _ _ _ _).mpr ⟨iii46Obs_isTateContinuous hr _, ?_⟩
  intro f ν hf
  let V := ObstructionTransport.adamsH0 M v w
  have hx : (e d).inv f = b d ν := by
    have h' : f = obsMonomial m d Q ν := Subtype.ext hf
    rw [h', ← he]
    exact ConcreteCategory.congr_hom (e d).hom_inv_id (b d ν)
  change ((e r).hom (V.map (X := ⟨d⟩) (Y := ⟨r⟩) φ ((e d).inv f))).val = _
  rw [hx, hsub, map_sum]
  simp only [map_smul, he]
  exact obs_eval_image m (fibreFrobeniusCoeff M v w) φ ν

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
  intro _S O p m f C D A h L q
  have : IsDomain O := htFibreRing_isDomain M v hw
  have : IsAdicComplete (Ideal.span {toHtFibreRing M v w PowerSeries.X}) O :=
    iii46Obs_fibre_complete M v w hw
  have hr : IsSMulRegular O h := mul_right_injective₀ (iii46Obs_X_ne_zero M v w hw)
  obtain ⟨a, ha⟩ := ObstructionTransport.framed_generators M v w hw hr d
  obtain ⟨j, hj⟩ := obs_free_iso hr d p (residueChar_prime v).pos
  refine ⟨q.app L ≪≫ a ≪≫ j, fun ν ↦ ?_⟩
  obtain ⟨z, hz, he⟩ := ha ν
  refine ⟨z, hz, ?_⟩
  have hq : q.inv.app L ≫ (q.app L ≪≫ a ≪≫ j).hom = a.hom ≫ j.hom := by
    erw [Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Iso.inv_hom_id_app_assoc]
    rfl
  erw [hq]
  change (j.hom (a.hom (L.homologyπ 0 z))).val = _
  erw [he, hj]
  rfl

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
  let O := htFibreRing M v w
  let π := toHtFibreRing M v w PowerSeries.X
  have : IsDomain O := htFibreRing_isDomain M v hw
  have : CharZero O := obs_charZero M v w hw
  have : IsAdicComplete (Ideal.span {π}) O := iii46Obs_fibre_complete M v w hw
  have hreg : IsSMulRegular O π :=
    mul_right_injective₀ (iii46Obs_X_ne_zero M v w hw)
  have hQ : 0 < v.asIdeal.absNorm :=
    Nat.zero_lt_of_lt (IsDedekindDomain.HeightOneSpectrum.one_lt_absNorm v)
  exact obs_inert_generic hreg (residueChar_prime v).pos hQ T (fibreFrobeniusCoeff M v w)
    (obs_residue_mismatch M v w hw hf) η (fun φ Ψ hΨ ↦ hnat φ Ψ hΨ)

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

section iii46ObsFibreComparison

open ObstructionTransport

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

/-- Paper: Complete §III.4.6.2.2, p. 359. The quotient map from the completed local
formal disc to the first division fibre, transported along its canonical equivalence. -/
@[expose] def completedFirstFibreMap (hw : w.asIdeal.LiesOver v.asIdeal) :
    PowerSeries (w.adicCompletionIntegers H) →+* htFibreRing M v w :=
  (htFibreRing_equiv_localDiscQuotient M v hw).2.2.choose.symm.toRingHom.comp
    (Ideal.Quotient.mk (Ideal.span {M.localDivisionFactor v w 1}))

/-- Compatibility with the structure map from the global disc. -/
theorem completedFirstFibreMap_comp (hw : w.asIdeal.LiesOver v.asIdeal) :
    (completedFirstFibreMap M hw).comp (localDiscMap w) = toHtFibreRing M v w := by
  ext x
  let e := (htFibreRing_equiv_localDiscQuotient M v hw).2.2.choose
  have he := (htFibreRing_equiv_localDiscQuotient M v hw).2.2.choose_spec x
  change e.symm (Ideal.Quotient.mk _ (localDiscMap w x)) = _
  rw [← he, RingEquiv.symm_apply_apply]

/-- Paper: Complete §III.4.6.2.2, (III.4.6.2.3), p. 359. Degree-zero cohomology
after derived base change from the completed local disc to the first division fibre. -/
@[expose] def completedFirstFibreH0 (hw : w.asIdeal.LiesOver v.asIdeal) :
    DerivedCategory (ModuleCat.{1} (ULift.{1} (PowerSeries (w.adicCompletionIntegers H)))) ⥤
      ModuleCat.{1} (ULift.{1} (htFibreRing M v w)) :=
  (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{1, 1, 0}
    (uliftRingHom (completedFirstFibreMap M hw))).functor ⋙
      DerivedCategory.homologyFunctor (ModuleCat.{1} (ULift.{1} (htFibreRing M v w))) 0

/-- Paper: Complete (III.4.6.2.3), p. 359, first line. On the already
parameter-completed Adams cochains, passing through the pair completion over
the local disc does not change the first fibre. The map here is the explicit
cochain map of pair completions, with no site comparison involved. -/
private theorem obs_local_adams (s : LocalGround g v w)
    (π : w.adicCompletionIntegers H) (hπ : Irreducible π) :
    let O := htFibreRing M v w
    let F₀ := completedFirstFibreH0 M s.liesOver
    let U := polynomialAdams M ⋙
      (moduleCatLift (PowerSeries (𝓞 H))).mapHomologicalComplex (ComplexShape.up ℤ)
    let V := adamsH0 M v w ⋙ moduleCatLift O
    ∃ e : ∀ X, F₀.obj (DerivedCategory.Q.obj (completedAtPlace w π (U.obj X))) ≅ V.obj X,
      ∀ {X Y} (f : X ⟶ Y),
        F₀.map (DerivedCategory.Q.map (completedAtPlaceMap w π (U.map f))) ≫ (e Y).hom =
          (e X).hom ≫ V.map f := by
  sorry

/-- Paper: Complete §III.4.6.2.2, (III.4.6.2.3), p. 359, first line.
Identify the actual completed site fibre with the lifted model of sourceAction,
intertwining the Adams substitution maps with the maps of the completed site functor. -/
theorem completedSite_adamsFirstFibre (s : LocalGround g v w)
    (π : w.adicCompletionIntegers H) (hπ : Irreducible π) (cc : CompletionCalculus w π) :
    let O := htFibreRing M v w
    let F₀ := completedFirstFibreH0 M s.liesOver
    let G := completedSiteFunctor M cc polynomialAlgebraFunctor
    let C := adamsComplexExtFunctor M
    let h := (PowerSeries.X : PowerSeries (𝓞 H))
    let L := derivedBaseChangeFunctor (toHtFibreRing M v w) ⋙
      DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0
    ∃ e : ∀ d : ℕ, F₀.obj (G.obj ⟨d⟩) ≅ (moduleCatLift O).obj
        (L.obj (DerivedCategory.Q.obj (derivedElemCompletion h (C.obj (polynomialChart H d).ring.obj)))),
      ∀ {d d'} (φ : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] MvPolynomial (Fin d') (𝓞 H)),
        F₀.map (G.map (X := ⟨d⟩) (Y := ⟨d'⟩) φ) ≫ (e d').hom =
          (e d).hom ≫ (moduleCatLift O).map (L.map (DerivedCategory.Q.map
            (derivedElemCompletionMapF h (C.map (CommAlgCat.ofHom φ))))) := by
  intro O F₀ G C h L
  let U := polynomialAdams M ⋙
    (moduleCatLift (PowerSeries (𝓞 H))).mapHomologicalComplex (ComplexShape.up ℤ)
  let V := adamsH0 M v w ⋙ moduleCatLift O
  obtain ⟨i⟩ := polynomialSiteAdams M (chosenSiteModel M)
  let j := i ≪≫ Functor.isoWhiskerLeft (polynomialAdams M)
    (moduleCatLift (PowerSeries (𝓞 H))).mapDerivedCategoryFactors
  let k : G ⋙ F₀ ≅ U ⋙ DerivedCategory.Q ⋙ cc.Λ ⋙ F₀ :=
    Functor.isoWhiskerRight (Functor.isoWhiskerRight j cc.Λ) F₀
  obtain ⟨e, he⟩ := obs_local_adams M s π hπ
  let a := fun X ↦ k.app X ≪≫ F₀.mapIso (cc.Λ_obj (U.obj X)) ≪≫ e X
  have ha {X Y} (f : X ⟶ Y) :
      (G ⋙ F₀).map f ≫ (a Y).hom = (a X).hom ≫ V.map f := by
    simp only [a, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
    rw [← Category.assoc, k.hom.naturality, Category.assoc]
    congr 1
    change F₀.map (cc.Λ.map (DerivedCategory.Q.map (U.map f))) ≫ _ = _
    erw [← Category.assoc, ← F₀.map_comp, cc.Λ_map, F₀.map_comp, Category.assoc, he f]
  exact ⟨fun d ↦ a ⟨d⟩, fun {d r} φ ↦ ha (X := ⟨d⟩) (Y := ⟨r⟩) φ⟩

section ReadCoordinates

variable {O : Type} [CommRing O] {t : O} {d p : ℕ}

private theorem obs_read_all (ht : IsSMulRegular O t) (hp : 0 < p)
    (W : ModuleCat.{1} (ULift.{1} O)) :
    let m := Ideal.span {t}
    let ρ := (Ideal.Quotient.mk m).comp (ULift.ringEquiv (R := O)).toRingHom
    ∀ (read : W →ₛₗ[ρ] MvPolynomial (Fin d) (O ⧸ m))
      (a : (moduleCatLift O).obj (ModuleCat.of O (tateModule m d p)) ⟶ W),
      (∀ ν, read (a (ULift.up (obsMonomial m d p ν))) = MvPolynomial.monomial (p • ν) 1) →
      ∀ z, read (a (ULift.up z)) = reduceTate m d p z := by
  intro m ρ read a ha z
  let f : tateModule m d p →ₛₗ[Ideal.Quotient.mk m] MvPolynomial (Fin d) (O ⧸ m) :=
    { toFun := fun x ↦ read (a (ULift.up x))
      map_add' := fun x y ↦ by
        change read (a (ULift.up x + ULift.up y)) = _
        erw [map_add a.hom, map_add]
      map_smul' := fun c x ↦ by
        change read (a ((ULift.up c : ULift.{1} O) • ULift.up x)) = _
        erw [map_smul a.hom, map_smulₛₗ]
        rfl }
  let g : tateModule m d p →ₛₗ[Ideal.Quotient.mk m] MvPolynomial (Fin d) (O ⧸ m) :=
    { toFun := reduceTate m d p
      map_add' := fun x y ↦ by
        ext μ
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, obs_reduction_coeff, obs_reduction_coeff,
          obs_reduction_coeff, Submodule.coe_add, map_add, map_add]
      map_smul' := fun c x ↦ by
        ext μ
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, obs_reduction_coeff, obs_reduction_coeff,
          Submodule.coe_smul, map_smul, smul_eq_mul, map_mul, smul_eq_mul] }
  let b := Finsupp.linearCombination O (obsMonomial m d p)
  have hb (x : (Fin d →₀ ℕ) →₀ O) : f (b x) = g (b x) := by
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | single i c =>
      have h : f (obsMonomial m d p i) = g (obsMonomial m d p i) :=
        (ha i).trans (obs_reduce_monomial m d p i).symm
      dsimp only [b]
      rw [Finsupp.linearCombination_single, map_smulₛₗ, map_smulₛₗ, h]
  obtain ⟨x, hx⟩ := obs_approx ht hp z 1
  obtain ⟨y, hy⟩ := iii46Obs_exists_div ht 1 d p _ ((obs_coeff_mem_pow_smul ht 1 _).mp hx)
  have hz : z = t • y + b x := sub_eq_iff_eq_add.mp (by rw [pow_one] at hy; exact hy)
  change f z = g z
  rw [hz, map_add, map_add, map_smulₛₗ, map_smulₛₗ,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t), zero_smul, zero_smul,
    hb]

end ReadCoordinates

private def obs_specialize (s : LocalGround g v w) :
    completedFirstFibreH0 M s.liesOver ⟶
      derivedModHLift (w.adicCompletionIntegers H) ⋙
        residueFunctor (completedFirstFibreMap M s.liesOver) (fibreMaximalIdeal M v w) := by
  apply specialize
  have hx := DFunLike.congr_fun (completedFirstFibreMap_comp M s.liesOver) PowerSeries.X
  rw [RingHom.comp_apply, show localDiscMap w PowerSeries.X = PowerSeries.X from
    PowerSeries.map_X _] at hx
  rw [hx, fibreMaximalIdeal_def]
  exact Ideal.mem_span_singleton_self _

/-- Paper: Complete (III.4.6.2.3), p. 359, second line. Compute the local
base change on objects, and evaluate the ordinary forms after residue base
change in degree zero. Only the values on the original constant monomial
cycles are specified. This calculation does not involve a proposed framed
pullback, nor a choice of coordinates on the completed kernel. -/
private theorem obs_framed_specialization (s : LocalGround g v w)
    (π : w.adicCompletionIntegers H) (hπ : Irreducible π) (cc : CompletionCalculus w π) :
    let O := htFibreRing M v w
    let m := fibreMaximalIdeal M v w
    let p := residueChar v
    let F₀ := completedFirstFibreH0 M s.liesOver
    let chart := fun P : PolynomialAlg (𝓞 H) ↦ polynomialChart H P.dim
    let C := completedFramedObj M cc chart
    let R := completedReduction M cc polynomialAlgebraFunctor chart (fun _ ↦ rfl)
    let D := residueFunctor (completedFirstFibreMap M s.liesOver) m
    let W := completedFormsFunctor cc polynomialAlgebraFunctor ⋙ D
    let r := fun d ↦ (obs_specialize M s).app (C ⟨d⟩) ≫ D.map (R ⟨d⟩).hom
    let ρ := (Ideal.Quotient.mk m).comp (ULift.ringEquiv (R := O)).toRingHom
    let t := toHtFibreRing M v w PowerSeries.X
    let L := fun d ↦ derivedElemCompletion t (framedTerms M v w d)
    let H₀ := DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0
    let q := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} O) 0
    ∃ read : ∀ d, W.obj ⟨d⟩ →ₛₗ[ρ] MvPolynomial (Fin d) (O ⧸ m),
      (∀ {d d'} (φ : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] MvPolynomial (Fin d') (𝓞 H)) y,
        read d' (W.map (X := ⟨d⟩) (Y := ⟨d'⟩) φ y) =
          MvPolynomial.aeval
            (fun i ↦ MvPolynomial.map (fibreResidueCoeff M v w) (φ (MvPolynomial.X i)))
            (read d y)) ∧
      ∀ d, ∃ a : F₀.obj (C ⟨d⟩) ≅ (moduleCatLift O).obj (H₀.obj (DerivedCategory.Q.obj (L d))),
        ∀ (ν : Fin d →₀ ℕ) (z : (L d).cycles 0),
          (L d).iCycles 0 z =
            (derivedElemCompletionMap t (framedTerms M v w d)).f 0 (framedPower M v w d ν) →
          read d ((a.inv ≫ r d) (ULift.up (q.inv.app (L d) ((L d).homologyπ 0 z)))) =
            MvPolynomial.monomial (p • ν) 1 := by
  sorry

/-- Paper: Complete §III.4.6.2.2, (III.4.6.2.3), p. 359, second line.
The first fibre of the completed framed object is the lifted model of targetCoordinates.
In the coordinate-pinned identification, a map with ordinary pullback as its fixed
reduction modulo h induces ordinary substitution modulo the fibre maximal ideal. -/
theorem completedFramed_firstFibreCoordinates (s : LocalGround g v w)
    (π : w.adicCompletionIntegers H) (hπ : Irreducible π) (cc : CompletionCalculus w π) :
    let O := htFibreRing M v w
    let m := fibreMaximalIdeal M v w
    let p := residueChar v
    let F₀ := completedFirstFibreH0 M s.liesOver
    let chart := fun P : PolynomialAlg (𝓞 H) ↦ polynomialChart H P.dim
    let C := completedFramedObj M cc chart
    let R := completedReduction M cc polynomialAlgebraFunctor chart (fun _ ↦ rfl)
    let Ω := completedFormsFunctor cc polynomialAlgebraFunctor
    let L := fun d : ℕ ↦
      derivedElemCompletion (toHtFibreRing M v w PowerSeries.X)
        (((ModuleCat.extendScalars (toHtFibreRing M v w)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj ((M.framedComplex (polyFrameTaylor H d)).extend
            ComplexShape.embeddingUpNat))
    let K := fun d : ℕ ↦ (DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0).obj
      (DerivedCategory.Q.obj (L d))
    ∃ a : ∀ d : ℕ, F₀.obj (C ⟨d⟩) ≅ (moduleCatLift O).obj (K d),
      let e := fun d : ℕ ↦ a d ≪≫ (moduleCatLift O).mapIso
        ((targetCoordinates M v w s.liesOver d).choose)
      ∀ {d d'} (φ : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] MvPolynomial (Fin d') (𝓞 H))
        (f : C ⟨d⟩ ⟶ C ⟨d'⟩),
        (derivedModHLift (w.adicCompletionIntegers H)).map f ≫ (R ⟨d'⟩).hom =
          (R ⟨d⟩).hom ≫ Ω.map (X := ⟨d⟩) (Y := ⟨d'⟩) φ →
        ∀ (Ψ : tateModule m d p →ₗ[O] tateModule m d' p),
          (moduleCatLift O).map (ModuleCat.ofHom Ψ) = (e d).inv ≫ F₀.map f ≫ (e d').hom →
          ∀ z, reduceTate m d' p (Ψ z) = MvPolynomial.aeval
            (fun i ↦ MvPolynomial.map (fibreResidueCoeff M v w) (φ (MvPolynomial.X i)))
            (reduceTate m d p z) := by
  intro O m p F₀ chart C R Ω L K
  let t := toHtFibreRing M v w PowerSeries.X
  have : IsDomain O := htFibreRing_isDomain M v s.liesOver
  have ht : IsSMulRegular O t := mul_right_injective₀ (iii46Obs_X_ne_zero M v w s.liesOver)
  let D := residueFunctor (completedFirstFibreMap M s.liesOver) m
  let W := Ω ⋙ D
  let r := fun d ↦ (obs_specialize M s).app (C ⟨d⟩) ≫ D.map (R ⟨d⟩).hom
  obtain ⟨read, hread, ha⟩ := obs_framed_specialization M s π hπ cc
  choose a ha using ha
  refine ⟨a, ?_⟩
  intro e
  have hr (d : ℕ) (z : tateModule m d p) :
      read d (((e d).inv ≫ r d) (ULift.up z)) = reduceTate m d p z := by
    refine obs_read_all ht (residueChar_prime v).pos (W.obj ⟨d⟩) (read d) ((e d).inv ≫ r d) ?_ z
    intro ν
    let j := (targetCoordinates M v w s.liesOver d).choose
    let q := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} O) 0
    obtain ⟨u, hu, hj⟩ := (targetCoordinates M v w s.liesOver d).choose_spec ν
    let y := q.inv.app (L d) ((L d).homologyπ 0 u)
    have hy : j.hom y = obsMonomial m d p ν := Subtype.ext hj
    have hj' : j.inv (obsMonomial m d p ν) = y := by
      rw [← hy]
      exact ConcreteCategory.congr_hom j.hom_inv_id y
    change read d (((a d).inv ≫ r d) (ULift.up (j.inv (obsMonomial m d p ν)))) = _
    rw [hj']
    exact ha d ν u hu
  intro d d' φ f hf Ψ hΨ z
  have hnat : F₀.map f ≫ r d' = r d ≫ W.map (X := ⟨d⟩) (Y := ⟨d'⟩) φ := by
    dsimp only [r, W, Functor.comp_map]
    rw [← Category.assoc, (obs_specialize M s).naturality, Category.assoc, Functor.comp_map,
      ← D.map_comp, hf, D.map_comp, Category.assoc]
  have he : (moduleCatLift O).map (ModuleCat.ofHom Ψ) ≫ (e d').inv ≫ r d' =
      ((e d).inv ≫ r d) ≫ W.map (X := ⟨d⟩) (Y := ⟨d'⟩) φ := by
    rw [hΨ, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, hnat]
    exact (Category.assoc _ _ _).symm
  rw [← hr, ← hr, ← hread φ]
  exact congrArg (read d') (ConcreteCategory.congr_hom he (ULift.up z))

/-- Paper: Complete Proposition III.4.6.2.1, p. 360, last sentence.
On the polynomial algebra in zero variables, the fixed reduction of the comparison
sends the constant one to one. Thus its degree-zero map on the first division fibre
is nonzero. -/
theorem completedEpsilon_firstFibrePoint_nonzero (s : LocalGround g v w)
    (π : w.adicCompletionIntegers H) (hπ : Irreducible π) (cc : CompletionCalculus w π) :
    let X : PolynomialAlg (𝓞 H) := ⟨0⟩
    let chart := fun P : PolynomialAlg (𝓞 H) ↦ polynomialChart H P.dim
    ∀ f : (completedSiteFunctor M cc polynomialAlgebraFunctor).obj X ⟶
      completedFramedObj M cc chart X,
      (derivedModHLift (w.adicCompletionIntegers H)).map f ≫
        (completedReduction M cc polynomialAlgebraFunctor chart (fun _ ↦ rfl) X).hom =
        (completedEpsilon M cc polynomialAlgebraFunctor).app X →
      (completedFirstFibreH0 M s.liesOver).map f ≠ 0 := by
  intro X chart f hf
  let O := htFibreRing M v w
  let F₀ := completedFirstFibreH0 M s.liesOver
  have : IsLocalRing O := htFibreRing_isLocalRing M v s.liesOver
  have hsur : Function.Surjective (completedFirstFibreMap M s.liesOver) :=
    (htFibreRing_equiv_localDiscQuotient M v s.liesOver).2.2.choose.symm.surjective.comp
      Ideal.Quotient.mk_surjective
  have hi : IsIso f := point_iso M cc f hf
  intro hz
  apply point_fibre_nonzero M (completedFirstFibreMap M s.liesOver) hsur hπ cc
  apply (IsZero.iff_id_eq_zero _).mpr
  exact (F₀.mapIso (asIso f)).inv_hom_id.symm.trans (by
    change _ ≫ F₀.map f = 0
    rw [hz, comp_zero])

private theorem obs_fibre_substitution_unique
    (hw : w.asIdeal.LiesOver v.asIdeal) {d d' : ℕ}
    (φ : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] MvPolynomial (Fin d') (𝓞 H))
    (Ψ Ψ' : tateModule (fibreMaximalIdeal M v w) d v.asIdeal.absNorm →ₗ[htFibreRing M v w]
      tateModule (fibreMaximalIdeal M v w) d' v.asIdeal.absNorm)
    (hΨ : IsNSubstitution (fibreMaximalIdeal M v w) (fibreFrobeniusCoeff M v w)
      v.asIdeal.absNorm φ Ψ)
    (hΨ' : IsNSubstitution (fibreMaximalIdeal M v w) (fibreFrobeniusCoeff M v w)
      v.asIdeal.absNorm φ Ψ') : Ψ = Ψ' := by
  let O := htFibreRing M v w
  let t := toHtFibreRing M v w PowerSeries.X
  have : IsDomain O := htFibreRing_isDomain M v hw
  have : IsAdicComplete (Ideal.span {t}) O := iii46Obs_fibre_complete M v w hw
  have hreg : IsSMulRegular O t := mul_right_injective₀ (iii46Obs_X_ne_zero M v w hw)
  have hQ : 0 < v.asIdeal.absNorm :=
    Nat.zero_lt_of_lt (IsDedekindDomain.HeightOneSpectrum.one_lt_absNorm v)
  exact obs_substitution_unique hreg hQ (fibreFrobeniusCoeff M v w) φ Ψ Ψ' hΨ hΨ'

end iii46ObsFibreComparison

section Ramification

open ObstructionTransport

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
  intro h
  have h' := (functorialCompletedComparison_def M cc _ _ _).1
    ((hasFunctorialCompletedComparison_def M cc).1 h)
  obtain ⟨P, i, θ, hred, hcmp⟩ := (localComparison_def _ _ _ _ _ _).1 h'
  let O := htFibreRing M v w
  let m := fibreMaximalIdeal M v w
  let p := residueChar v
  let Q := v.asIdeal.absNorm
  let F₀ := completedFirstFibreH0 M s.liesOver
  let G := completedSiteFunctor M cc polynomialAlgebraFunctor
  let J := PolynomialAlg (𝓞 H)
  let C := adamsComplexExtFunctor M
  let L := derivedBaseChangeFunctor (toHtFibreRing M v w) ⋙
    DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0
  obtain ⟨aS, haS⟩ := completedSite_adamsFirstFibre M s π hπ cc
  obtain ⟨eS, heS⟩ := sourceAction M v w s.liesOver
  let source := fun d : ℕ ↦ aS d ≪≫ (moduleCatLift O).mapIso (eS d)
  have hsource {d d' : ℕ}
      (φ : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] MvPolynomial (Fin d') (𝓞 H))
      (Ψ : tateModule m d Q →ₗ[O] tateModule m d' Q)
      (hΨ : IsNSubstitution m (fibreFrobeniusCoeff M v w) Q φ Ψ) :
      obsCoordinateMap (source d) (source d') (F₀.map (G.map (X := ⟨d⟩) (Y := ⟨d'⟩) φ)) =
        Ψ := by
    rw [obs_fibre_substitution_unique M s.liesOver φ Ψ _ hΨ (heS φ)]
    apply obsLiftMap_injective
    rw [obsCoordinateMap_lift]
    change _ = (moduleCatLift O).map ((eS d).inv ≫ L.map
      (DerivedCategory.Q.map (derivedElemCompletionMapF PowerSeries.X
        (C.map (CommAlgCat.ofHom φ)))) ≫ (eS d').hom)
    simp only [source, Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom,
      Functor.map_comp, Category.assoc]
    have hA := congrArg (fun z ↦ z ≫ (moduleCatLift O).map (eS d').hom) (haS φ)
    simp only [Category.assoc] at hA
    change F₀.map (G.map (X := ⟨d⟩) (Y := ⟨d'⟩) φ) ≫ (aS d').hom ≫
        (moduleCatLift O).map (eS d').hom =
      (aS d).hom ≫ (moduleCatLift O).map (L.map (DerivedCategory.Q.map
        (derivedElemCompletionMapF PowerSeries.X (C.map (CommAlgCat.ofHom φ))))) ≫
          (moduleCatLift O).map (eS d').hom at hA
    rw [hA, Iso.inv_hom_id_assoc]
    exact congrArg (fun z ↦ (moduleCatLift O).map (eS d).inv ≫ z)
      ((moduleCatLift O).map_comp (L.map (DerivedCategory.Q.map
        (derivedElemCompletionMapF PowerSeries.X (C.map (CommAlgCat.ofHom φ))))) (eS d').hom).symm
  obtain ⟨aT, haT⟩ := completedFramed_firstFibreCoordinates M s π hπ cc
  let target := fun d : ℕ ↦ aT d ≪≫ (moduleCatLift O).mapIso
    ((targetCoordinates M v w s.liesOver d).choose)
  let targetP := fun d : ℕ ↦ F₀.mapIso (i (⟨d⟩ : J)) ≪≫ target d
  let T : SplitTarget m (fibreResidueCoeff M v w) p :=
    { pull := fun {d d'} φ ↦ obsCoordinateMap (targetP d) (targetP d')
        (F₀.map (P.map (X := ⟨d⟩) (Y := ⟨d'⟩) φ))
      pull_id := fun d ↦ by
        change obsCoordinateMap (targetP d) (targetP d) (F₀.map (P.map (𝟙 (⟨d⟩ : J)))) = _
        rw [P.map_id, F₀.map_id, obsCoordinateMap_id]
      pull_comp := fun {d e f} φ ψ ↦ by
        let φ' : (⟨d⟩ : J) ⟶ ⟨e⟩ := φ
        let ψ' : (⟨e⟩ : J) ⟶ ⟨f⟩ := ψ
        change obsCoordinateMap (targetP d) (targetP f) (F₀.map (P.map (φ' ≫ ψ'))) = _
        rw [P.map_comp, F₀.map_comp, obsCoordinateMap_comp]
      reduce_pull := fun {d d'} φ z ↦ by
        let φ' : (⟨d⟩ : J) ⟶ ⟨d'⟩ := φ
        let f := (i (⟨d⟩ : J)).inv ≫ P.map φ' ≫ (i (⟨d'⟩ : J)).hom
        apply haT φ f (hred φ') _ ?_ z
        change _ = (target d).inv ≫ F₀.map f ≫ (target d').hom
        rw [obsCoordinateMap_lift]
        simp only [targetP, Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom,
          f, Functor.map_comp, Category.assoc]
        rfl }
  let η (d : ℕ) : tateModule m d Q →ₗ[O] tateModule m d p :=
    obsCoordinateMap (source d) (targetP d) (F₀.map (θ.app (⟨d⟩ : J)))
  have hnat {d d' : ℕ}
      (φ : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] MvPolynomial (Fin d') (𝓞 H))
      (Ψ : tateModule m d Q →ₗ[O] tateModule m d' Q)
      (hΨ : IsNSubstitution m (fibreFrobeniusCoeff M v w) Q φ Ψ) :
      η d' ∘ₗ Ψ = T.pull φ ∘ₗ η d := by
    let φ' : (⟨d⟩ : J) ⟶ ⟨d'⟩ := φ
    rw [← hsource φ Ψ hΨ]
    change obsCoordinateMap (source d') (targetP d') (F₀.map (θ.app ⟨d'⟩)) ∘ₗ
        obsCoordinateMap (source d) (source d') (F₀.map (G.map φ')) =
      obsCoordinateMap (targetP d) (targetP d') (F₀.map (P.map φ')) ∘ₗ
        obsCoordinateMap (source d) (targetP d) (F₀.map (θ.app ⟨d⟩))
    rw [← obsCoordinateMap_comp, ← obsCoordinateMap_comp, ← F₀.map_comp, ← F₀.map_comp,
      θ.naturality φ']
  have hz := inert_obstruction M v w s.liesOver hf T η hnat 0
  have hθ : F₀.map (θ.app (⟨0⟩ : J)) = 0 :=
    obsCoordinateMap_zero (source 0) (targetP 0) _ hz
  apply completedEpsilon_firstFibrePoint_nonzero M s π hπ cc
    (θ.app (⟨0⟩ : J) ≫ (i (⟨0⟩ : J)).hom) (hcmp ⟨0⟩)
  rw [Functor.map_comp, hθ, zero_comp]

end Ramification

end Masullo.ADIII
