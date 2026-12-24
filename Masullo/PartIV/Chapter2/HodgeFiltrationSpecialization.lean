module

public import Masullo.PartIV.Chapter2.PeriodSpecialization
public import Masullo.PartIV.Chapter2.ElementaryDivisors
import Masullo.PartIV.Chapter2.HodgeFiltrationSpecialization_Imports

/-! Complete IV.2.7.2, pp. 433–434. The variable j indexes the source disc.
The paper's pair is (w,j+1). We use Fargues's description by pairs,
with representative φ_p⁻¹(x_C) on the cover [SW2, Theorem 14.1.1 (1)–(3)]. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII

section Flags
variable {O K E M W : Type*} [CommRing O] [CommRing K] [Field E] [Algebra O K]
    [AddCommGroup M] [Module O M] [Module K M] [IsScalarTower O K M]
    [AddCommGroup W] [Module E W] {π : O →+* E} [RingHomSurjective π]
    {L : Submodule O M}

/-- Paper: Complete IV.2.7.2.1 (sht:front), p. 433. Reduce the intersection
with L after translating Λ by the integral power z^a in the punctured module. -/
@[expose] def latticeFiltration (z : Kˣ) (Λ : Submodule O M) (ρ : L →ₛₗ[π] W)
    (a : ℤ) : Submodule E W :=
  let mul : M →ₗ[O] M := (↑(z ^ a) : K) • LinearMap.id
  ((Λ.map mul).comap L.subtype).map ρ

/-- Paper: Complete IV.2.7.2.1, p. 433. Image membership without choosing lifts. -/
theorem mem_latticeFiltration (z : Kˣ) (Λ : Submodule O M) (ρ : L →ₛₗ[π] W)
    (a : ℤ) (x : W) :
    x ∈ latticeFiltration z Λ ρ a ↔
      ∃ y : L, (∃ u ∈ Λ, (↑(z ^ a) : K) • u = y.val) ∧ ρ y = x := Iff.rfl

/-- Paper: Complete Theorem IV.2.7.2.1, p. 433. The inverse image formula
for any lattice between L and z⁻¹L. -/
theorem recover_minuscule (z : Kˣ) (Λ : Submodule O M) (ρ : L →ₛₗ[π] W)
    (ker : ∀ y : L, ρ y = 0 ↔ ∃ u ∈ L, (z : K) • u = y.val)
    (lo : L ≤ Λ) (hi : ∀ x ∈ Λ, (z : K) • x ∈ L) (x : M) :
    x ∈ Λ ↔ ∃ h : (z : K) • x ∈ L, ρ ⟨_, h⟩ ∈ latticeFiltration z Λ ρ 1 := by
  constructor
  · intro hx
    refine ⟨hi x hx, ?_⟩
    rw [mem_latticeFiltration]
    exact ⟨⟨_, hi x hx⟩, ⟨x, hx, by rw [zpow_one]⟩, rfl⟩
  · rintro ⟨h, hx⟩
    obtain ⟨y, ⟨u, hu, hy⟩, he⟩ := (mem_latticeFiltration _ _ _ _ _).mp hx
    rw [zpow_one] at hy
    obtain ⟨t, ht, eq⟩ := (ker (y - ⟨_, h⟩)).mp (by rw [map_sub, he, sub_self])
    change (z : K) • t = y.val - (z : K) • x at eq
    rw [← hy, ← smul_sub] at eq
    have et : t = u - x := (z.isUnit.smul_left_cancel).mp eq
    rw [et] at ht
    simpa only [sub_sub_cancel] using Λ.sub_mem hu (lo ht)

/-- Paper: Complete Theorem IV.2.7.2.1, p. 433. Multiplication by z induces
the isomorphism Λ/L ≃ Fil¹, with the residue scalar action on the right. -/
theorem minuscule_quotient (z : Kˣ) (Λ : Submodule O M) (ρ : L →ₛₗ[π] W)
    (ker : ∀ y : L, ρ y = 0 ↔ ∃ u ∈ L, (z : K) • u = y.val)
    (_lo : L ≤ Λ) (hi : ∀ x ∈ Λ, (z : K) • x ∈ L) :
    letI := Module.compHom (latticeFiltration z Λ ρ 1) π
    ∃ e : (Λ ⧸ L.comap Λ.subtype) ≃ₗ[O] (latticeFiltration z Λ ρ 1),
      ∀ x : Λ, (e (Submodule.Quotient.mk x)).val = ρ ⟨_, hi x x.property⟩ := by
  let _ := Module.compHom (latticeFiltration z Λ ρ 1) π
  let u : Λ →ₗ[O] L := ((z : K) • Λ.subtype).codRestrict L (fun x => hi x x.property)
  let f : Λ →ₗ[O] (latticeFiltration z Λ ρ 1) :=
    { toFun := fun x => ⟨ρ (u x), (mem_latticeFiltration _ _ _ _ _).mpr
        ⟨u x, ⟨x, x.property, by rw [zpow_one]; rfl⟩, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (by
        change ρ (u (x + y)) = ρ (u x) + ρ (u y)
        rw [map_add, map_add])
      map_smul' := fun a x => Subtype.ext (by
        change ρ (u (a • x)) = π a • ρ (u x)
        rw [map_smul, ρ.map_smulₛₗ]) }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨v, ⟨x, hx, ex⟩, ey⟩ := (mem_latticeFiltration _ _ _ _ _).mp y.property
    rw [zpow_one] at ex
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    change ρ (u ⟨x, hx⟩) = y.val
    exact (congrArg ρ (Subtype.ext ex : u ⟨x, hx⟩ = v)).trans ey
  have hk : L.comap Λ.subtype = LinearMap.ker f := by
    ext x
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change x.val ∈ L ↔ ρ (u x) = 0
    rw [ker]
    refine ⟨fun hx => ⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨t, ht, he⟩
    have : t = x.val := z.isUnit.smul_left_cancel.mp he
    exact this ▸ ht
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hf),
    fun _ => rfl⟩

end Flags

variable {p : ℕ} [Fact p.Prime]

/-- Paper: Complete IV.2.7.2, p. 433. Scalar restriction from B_dR to B_dR⁺. -/
instance instModulePeriodPullback (R : DeRhamPeriods p) {A T : Type*} [CommRing A]
    (f : A →+* R.K) [AddCommGroup T] [Module A T] :
    Module R.B (PullbackModule f T) := Module.compHom _ (algebraMap R.B R.K)

instance instTowerPeriodPullback (R : DeRhamPeriods p) {A T : Type*} [CommRing A]
    (f : A →+* R.K) [AddCommGroup T] [Module A T] :
    IsScalarTower R.B R.K (PullbackModule f T) where
  smul_assoc a b x := by rw [Algebra.smul_def, mul_smul]; rfl

/-- Paper: Complete IV.2.7.2, p. 433. The coefficient map for the entire pair.
Deviation: Uses the accepted stand-in `FarguesPair` (`Masullo.PartIV.Shtukas.FarguesPair`, Ruling C) axiomatizing the Fargues–Fontaine curve pair `(B_dR^+, B_dR)` and period ring data rather than constructing the Fargues–Fontaine curve natively. -/
@[expose] def DeRhamPeriods.zp (R : DeRhamPeriods p) : ℤ_[p] →+* R.K :=
  (algebraMap R.B R.K).comp (R.inc.comp (algebraMap ℤ_[p] R.A))

/-- Paper: Complete IV.2.7.2, p. 433. Fargues's one-leg description for a
given underlying module T. The lattice replaces the completed trivial lattice. -/
structure FarguesPair (R : DeRhamPeriods p) (T : Type*) [AddCommGroup T] [Module ℤ_[p] T] where
  finite : Module.Finite ℤ_[p] T
  free : Module.Free ℤ_[p] T
  Ξ : Submodule R.B (PullbackModule R.zp T)
  full : Ξ.IsFullLattice R.K

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c}
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable {R : DeRhamPeriods p}
variable {U : DivisionTower G v w p} {J : PeriodEvaluation R U} {d : DiscPeriods J}
variable {j r : ℕ}

local notation "P⁺" => DivisionDisc G v w (𝓞 F) (j + 1)
local notation "P∘" => PuncturedDivisionDisc G v w (𝓞 F) (j + 1)
local notation "z₊" => divisionFactorDisc G v w (𝓞 F) (j + 1)
local notation "fⱼ" => puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g (DivisionTower.hw U)) j

/-- Paper: Complete IV.2.7.2.1, p. 433. The two residue fields E₀,E here
mean E_j,E_{j+1}. The map on residue fields comes from the map of discs,
and O is the full ring of integers of E₀. -/
structure DiscFields (d : DiscPeriods J) (j : ℕ) where
  E₀ : Type
  [field₀ : Field E₀]
  [alg₀ : Algebra ℚ_[p] E₀]
  [finite₀ : FiniteDimensional ℚ_[p] E₀]
  E : Type
  [field : Field E]
  [alg : Algebra ℚ_[p] E]
  [finite : FiniteDimensional ℚ_[p] E]
  O : Type
  [ring : CommRing O]
  [zp : Algebra ℤ_[p] O]
  incl : O →+* E₀
  inj : Function.Injective incl
  integral (x : E₀) :
    letI := ((algebraMap ℚ_[p] E₀).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
    x ∈ Set.range incl ↔ IsIntegral ℤ_[p] x
  zp_eq (a : ℤ_[p]) : incl (algebraMap ℤ_[p] O a) =
    algebraMap ℚ_[p] E₀ (algebraMap ℤ_[p] ℚ_[p] a)
  step : E₀ →ₐ[ℚ_[p]] E
  ι : E →ₐ[ℚ_[p]] ℂ_[p]
  prev : DivisionDisc G v w (𝓞 F) j →+* E₀
  red : DivisionDisc G v w (𝓞 F) (j + 1) →+* E
  prev_surj : Function.Surjective prev
  [surj : RingHomSurjective red]
  prev_kernel : RingHom.ker prev = Ideal.span {divisionFactorDisc G v w (𝓞 F) j}
  kernel : RingHom.ker red = Ideal.span {divisionFactorDisc G v w (𝓞 F) (j + 1)}
  compatible : red.comp (divisionDiscFrob G (𝓞 F) (canonicalLocalGround g (DivisionTower.hw U)) j) =
    step.toRingHom.comp prev
  embedding (x : DivisionDisc G v w (𝓞 F) (j + 1)) : ι (red x) = R.res (d.ε (j + 1) x)
  specialize : GlobalDisc F H (𝓞 F) →+* O
  source : incl.comp specialize = prev.comp (globalToDivisionDisc G v w (𝓞 F) j)

attribute [instance] DiscFields.field₀ DiscFields.alg₀ DiscFields.finite₀ DiscFields.field
  DiscFields.alg DiscFields.finite DiscFields.ring DiscFields.zp DiscFields.surj

section ResidueFields

open IsDedekindDomain.HeightOneSpectrum
open scoped AdicCompletionExtension

local notation "V" => w.adicCompletionIntegers H

private theorem natCast_prime_mem (U : DivisionTower G v w p) : (p : 𝓞 H) ∈ w.asIdeal := by
  have hp : (p : 𝓞 F) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← U.below]
    exact CharP.cast_eq_zero _ _
  rwa [← map_natCast (algebraMap (𝓞 F) (𝓞 H)), ← Ideal.mem_comap, ← Ideal.under,
    ← U.hw.over]

private theorem integral_padic_coefficients (U : DivisionTower G v w p) :
    ∃ f : ℤ_[p] →+* V, Continuous f ∧
      let : Algebra ℤ_[p] V := f.toAlgebra
      Module.Finite ℤ_[p] V := by
  let pp : Nat.Primes := ⟨p, Fact.out⟩
  let q := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm pp
  have : w.asIdeal.LiesOver q.asIdeal :=
    (Rat.HeightOneSpectrum.liesOver_asIdeal_primesEquiv_symm_iff (R := 𝓞 ℚ) w.isPrime.ne_top pp).mpr
      (natCast_prime_mem U)
  let e := PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) pp
  let f := adicCompletionIntegersExtension ℚ H q w
  let fz := f.comp e.toRingEquiv.toRingHom
  refine ⟨fz, ?_, ?_⟩
  · have hf : Continuous f := continuous_induced_rng.mpr <| by
      refine ((continuous_adicCompletionExtension ℚ H q w).comp continuous_subtypeVal).congr ?_
      exact fun x => (coe_adicCompletionIntegersExtension ℚ H q w x).symm
    exact hf.comp e.continuous
  · let := fz.toAlgebra
    let : Algebra ℤ_[p] (q.adicCompletionIntegers ℚ) := e.toRingEquiv.toRingHom.toAlgebra
    have hf : algebraMap (q.adicCompletionIntegers ℚ) V = f :=
      algebraMap_adicCompletionIntegersExtensionAlgebra ℚ H q w
    have : IsScalarTower ℤ_[p] (q.adicCompletionIntegers ℚ) V := by
      apply IsScalarTower.of_algebraMap_eq'
      rw [hf]
      rfl
    have : Module.Finite ℤ_[p] (q.adicCompletionIntegers ℚ) :=
      Module.Finite.of_surjective (Algebra.linearMap ℤ_[p] _) e.surjective
    exact Module.Finite.trans (q.adicCompletionIntegers ℚ) V

private theorem period_residue_on_local (d : DiscPeriods J) (j : ℕ)
    (x : LocalDisc F H w (𝓞 F)) :
    R.res (d.ε j (toDivisionDisc G v w (𝓞 F) j x)) = (U.ι j x : ℂ_[p]) := by
  rw [← RingHom.comp_apply, d.induced j, RingHom.comp_apply, d.reduces,
    ← RingHom.comp_apply, J.theta_i]

private theorem period_residue_kernel (d : DiscPeriods J) (j : ℕ) :
    RingHom.ker (R.res.toRingHom.comp (d.ε j)) =
      Ideal.span {divisionFactorDisc G v w (𝓞 F) j} := by
  let t := divisionFactorDisc G v w (𝓞 F) j
  have := divisionDisc_isDomain G U.hw j
  have := divisionDisc_isDiscreteValuationRing G U.hw j
  have ht : (Ideal.span {t}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (divisionFactorDisc_irreducible G U.hw j)
  have hz : R.res (R.inc R.ξ) = 0 := by
    rw [R.reduce_inc, show R.θ R.ξ = 0 from RingHom.mem_ker.mp (by
      rw [R.ker_theta]; exact Ideal.subset_span (Set.mem_singleton _))]
    rfl
  apply (ht.eq_of_le (RingHom.ker_ne_top _) (Ideal.span_le.mpr ?_)).symm
  intro x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  apply RingHom.mem_ker.mpr
  change R.res (d.ε j t) = 0
  refine (RingHom.mem_ker (f := R.res.toRingHom)).mp ?_
  have hm : d.ε j t ∈ Ideal.span {R.inc R.ξ} := by
    rw [← d.parameter j]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact (Ideal.span_le.mpr fun z hz' => by
    obtain rfl := Set.mem_singleton_iff.mp hz'
    exact RingHom.mem_ker.mpr hz) hm

private theorem division_quotient_finite (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    Module.Finite V (PowerSeries V ⧸ Ideal.span {G.localDivisionFactor v w j}) := by
  cases j with
  | zero =>
    have hk : RingHom.ker (PowerSeries.constantCoeff (R := V)) =
        Ideal.span {G.localDivisionFactor v w 0} := by
      ext x
      rw [RingHom.mem_ker, Ideal.mem_span_singleton,
        show G.localDivisionFactor v w 0 = PowerSeries.X from PowerSeries.map_X _,
        PowerSeries.X_dvd_iff]
    let e := (Ideal.quotEquivOfEq hk.symm).trans
      (RingHom.quotientKerEquivOfSurjective PowerSeries.constantCoeff_surj)
    apply Module.Finite.of_surjective (Algebra.linearMap V _)
    intro x
    use e x
    apply e.injective
    exact PowerSeries.constantCoeff_C (e x)
  | succ j =>
    obtain ⟨P, u, hm, hE, _, hfactor⟩ := G.localDivisionFactor_exists_eisenstein hw j
    let hW : (G.localDivisionFactor v w (j + 1)).IsWeierstrassFactorization P
        (u : PowerSeries V) :=
      ⟨⟨hE.isWeaklyEisensteinAt, hm⟩, u.isUnit, hfactor.trans (mul_comm _ _)⟩
    have : Module.Finite V (AdjoinRoot P) := hm.finite_adjoinRoot
    let e : AdjoinRoot P ≃ₐ[V]
        (PowerSeries V ⧸ Ideal.span {G.localDivisionFactor v w (j + 1)}) := hW.algEquivQuotient
    exact Module.Finite.of_surjective e.toLinearMap e.surjective

private structure DiscResidueData (d : DiscPeriods J) (j : ℕ) where
  E : Type
  [field : Field E]
  [alg : Algebra ℚ_[p] E]
  finite : FiniteDimensional ℚ_[p] E
  red : DivisionDisc G v w (𝓞 F) j →+* E
  surj : Function.Surjective red
  ker : RingHom.ker red = Ideal.span {divisionFactorDisc G v w (𝓞 F) j}
  embed : E →ₐ[ℚ_[p]] ℂ_[p]
  eval (x) : embed (red x) = R.res (d.ε j x)
  integral (x : GlobalDisc F H (𝓞 F)) :
    letI := ((algebraMap ℚ_[p] E).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
    IsIntegral ℤ_[p] (red (globalToDivisionDisc G v w (𝓞 F) j x))

attribute [local instance] DiscResidueData.field DiscResidueData.alg

private theorem iterated_inverse_fixed {A : Type*} [Ring A] (σ : A ≃+* A) (x : A)
    (hx : σ x = x) (j : ℕ) : (σ.symm ^ j) x = x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ']
    change σ.symm ((σ.symm ^ j) x) = x
    rw [ih]
    exact σ.symm_apply_eq.mpr hx.symm

private theorem discResidueData_exists (d : DiscPeriods J) (j : ℕ) :
    Nonempty (DiscResidueData d j) := by
  let A := DivisionDisc G v w (𝓞 F) j
  let t := divisionFactorDisc G v w (𝓞 F) j
  let I := Ideal.span {G.localDivisionFactor v w j}
  let Q := PowerSeries V ⧸ I
  let π : V := algebraMap (𝓞 H) V (algebraMap (𝓞 F) (𝓞 H) (canonicalGlobalUniformizer v))
  let qπ : Q := Ideal.Quotient.mk I (PowerSeries.C π)
  let E := Localization.Away qπ
  have := divisionDisc_isDomain G U.hw j
  have := divisionDisc_isDiscreteValuationRing G U.hw j
  obtain ⟨iso, hiso⟩ := divisionDisc_residueField_iso G U.hw j
  let : Field E := (iso.symm.toMulEquiv.isField (Field.toIsField _)).toField
  obtain ⟨f, hcont, hfinite⟩ := integral_padic_coefficients U
  let : Algebra ℤ_[p] V := f.toAlgebra
  have : Module.Finite ℤ_[p] V := hfinite
  have : Module.Finite V Q := division_quotient_finite (G := G) U.hw j
  let : Algebra ℤ_[p] Q := inferInstanceAs (Algebra ℤ_[p] (PowerSeries V ⧸ I))
  have : IsScalarTower ℤ_[p] V Q := inferInstanceAs (IsScalarTower ℤ_[p] V (PowerSeries V ⧸ I))
  have : Module.Finite ℤ_[p] Q := Module.Finite.trans V Q
  have hπ : Irreducible π := by
    have h := localUniformizer_irreducible (canonicalLocalGround g U.hw) _
      (canonicalLocalUniformizer_irreducible v)
    rw [canonicalLocalUniformizer_eq, (canonicalLocalGround g U.hw).intMap_extends] at h
    exact h
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (x := (p : V)) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hπ
  have hn₀ : n ≠ 0 := by
    rintro rfl
    have hp := hn.symm.isUnit (by rw [pow_zero]; exact isUnit_one)
    exact period_prime_nonunit p (by simpa only [map_natCast] using hp.map U.emb)
  have hnp : Associated (p : Q) (qπ ^ n) := by
    have eq : algebraMap V Q π = qπ := rfl
    simpa only [map_natCast, map_pow, eq] using hn.map (algebraMap V Q)
  have hpQ : IsLocalization.Away (p : Q) E :=
    IsLocalization.Away.of_dvd_pow_of_dvd_pow (n := 1) hnp.dvd
      (by simpa only [pow_one] using (dvd_pow_self _ hn₀).trans hnp.symm.dvd)
  have : IsLocalization.Away (algebraMap ℤ_[p] Q (p : ℤ_[p])) E := by rw [map_natCast]; exact hpQ
  have : IsHausdorff (Ideal.span {(p : ℤ_[p])}) ℤ_[p] :=
    PadicInt.maximalIdeal_eq_span_p (p := p) ▸ inferInstance
  have : IsLocalization.Away (p : ℤ_[p]) ℚ_[p] :=
    TauCeti.PreValuationRing.isLocalization_away_of_isFractionRing PadicInt.prime_p.ne_zero ℚ_[p]
  let ι := IsLocalization.Away.map ℚ_[p] E (algebraMap ℤ_[p] Q) (p : ℤ_[p])
  let : Algebra ℚ_[p] E := ι.toAlgebra
  let : Algebra ℤ_[p] E := inferInstanceAs (Algebra ℤ_[p] (Localization.Away qπ))
  have hι (x : ℤ_[p]) :
      ι (algebraMap ℤ_[p] ℚ_[p] x) = algebraMap Q E (algebraMap ℤ_[p] Q x) :=
    IsLocalization.map_eq _ x
  have : IsScalarTower ℤ_[p] Q E := inferInstanceAs (IsScalarTower ℤ_[p] Q (Localization.Away qπ))
  have : IsScalarTower ℤ_[p] ℚ_[p] E :=
    IsScalarTower.of_algebraMap_eq fun x => (IsScalarTower.algebraMap_apply ℤ_[p] Q E x).trans
      (hι x).symm
  have hfin : FiniteDimensional ℚ_[p] E := Module.Finite.of_isLocalization ℤ_[p] Q
    (Submonoid.powers (p : ℤ_[p]))
  let ρ : A →+* E := iso.toRingHom.comp (IsLocalRing.residue A)
  have hconst (b : PowerSeries V) :
      ρ (toDivisionDisc G v w (𝓞 F) j (LocalDisc.fromBase F H w (𝓞 F) b)) =
        algebraMap Q E (Ideal.Quotient.mk I b) := hiso b
  have hρ : RingHom.ker ρ = Ideal.span {t} := by
    rw [RingHom.ker_comp_of_injective _ iso.injective, IsLocalRing.ker_residue]
    exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp
      (divisionFactorDisc_irreducible G U.hw j)
  have hsurj : Function.Surjective ρ := iso.surjective.comp IsLocalRing.residue_surjective
  let redC := R.res.toRingHom.comp (d.ε j)
  have hc : RingHom.ker ρ ≤ RingHom.ker redC := by
    rw [hρ, period_residue_kernel d j]
  let emb : E →+* ℂ_[p] := ρ.liftOfSurjective hsurj ⟨redC, hc⟩
  have he (x : A) : emb (ρ x) = redC x := RingHom.liftOfSurjective_comp_apply ρ hsurj _ x
  have hfC (x : ℤ_[p]) :
      (U.emb (f x) : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] x) := by
    apply congr_fun (PadicInt.denseRange_intCast.equalizer
      (continuous_subtypeVal.comp (U.continuous.comp hcont))
      ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtypeVal) _)
    funext a
    change (U.emb (f (a : ℤ_[p])) : ℂ_[p]) =
      algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])
    simp only [map_intCast, SubringClass.coe_intCast, PadicInt.coe_intCast]
  let σ := (canonicalLocalGround g U.hw).tauInt
  have hσc : Continuous σ := continuous_induced_rng.mpr <|
    ((canonicalLocalGround g U.hw).tau_continuous.comp continuous_subtypeVal).congr
      (fun x => ((canonicalLocalGround g U.hw).tauInt_coe x).symm)
  have hσ (x : ℤ_[p]) : σ (f x) = f x := by
    apply congr_fun (PadicInt.denseRange_intCast.equalizer (hσc.comp hcont) hcont _)
    funext a
    simp only [Function.comp_apply, map_intCast]
  have heZ (x : ℤ_[p]) : emb (ι (algebraMap ℤ_[p] ℚ_[p] x)) =
      algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] x) := by
    rw [hι]
    let b := PowerSeries.C (f x)
    have hq : algebraMap ℤ_[p] Q x = Ideal.Quotient.mk I b := by
      change (algebraMap ℤ_[p] (PowerSeries V ⧸ I)) x = _
      rw [← Ideal.Quotient.mk_comp_algebraMap, RingHom.comp_apply, PowerSeries.algebraMap_apply]
      rfl
    rw [hq, ← hconst b, he]
    change R.res (d.ε j (toDivisionDisc G v w (𝓞 F) j
      (LocalDisc.fromBase F H w (𝓞 F) (PowerSeries.C (f x))))) = _
    rw [period_residue_on_local, U.constants, iterated_inverse_fixed σ _ (hσ x), hfC]
  have heQ : emb.comp ι = algebraMap ℚ_[p] ℂ_[p] := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ_[p]))
    exact RingHom.ext heZ
  let embQ : E →ₐ[ℚ_[p]] ℂ_[p] :=
    { toRingHom := emb, commutes' := fun a => RingHom.congr_fun heQ a }
  let ψ := embQ.equivFieldRange
  refine ⟨{
    E := embQ.fieldRange
    finite := Module.Finite.equiv ψ.toLinearEquiv
    red := ψ.toRingHom.comp ρ
    surj := ψ.surjective.comp hsurj
    ker := (RingHom.ker_comp_of_injective _ ψ.injective).trans hρ
    embed := embQ.fieldRange.val
    eval := fun x => he x
    integral := ?_ }⟩
  let : Algebra ℤ_[p] embQ.fieldRange :=
    ((algebraMap ℚ_[p] embQ.fieldRange).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] embQ.fieldRange := IsScalarTower.of_algebraMap_eq' rfl
  intro x
  obtain ⟨b, hb⟩ := (PowerSeries.map_surjective _
    (LocalCoeffRing.fromInt_bijective F H w).surjective) (localFamilyDiscMap F H w (𝓞 F) x)
  have h := IsIntegral.algebraMap (R := ℤ_[p]) (B := E)
    (Algebra.IsIntegral.isIntegral (R := ℤ_[p]) (Ideal.Quotient.mk I b))
  change IsIntegral ℤ_[p]
    (ψ (ρ (toDivisionDisc G v w (𝓞 F) j (localFamilyDiscMap F H w (𝓞 F) x))))
  rw [← hb]
  exact ((hconst b).symm ▸ h).map (ψ.toAlgHom.restrictScalars ℤ_[p])

/-- Paper: Complete IV.2.7.2, p. 433. The two residue fields and the integral
specialization exist at every edge. -/
theorem discFields_exist (d : DiscPeriods J) (j : ℕ) : Nonempty (DiscFields d j) := by
  obtain ⟨a⟩ := discResidueData_exists d j
  obtain ⟨b⟩ := discResidueData_exists d (j + 1)
  let s := divisionDiscFrob G (𝓞 F) (canonicalLocalGround g U.hw) j
  have hC (x) : b.embed (b.red (s x)) = a.embed (a.red x) := by
    rw [b.eval, a.eval, ← RingHom.comp_apply, d.compatible j]
  have hker : RingHom.ker a.red ≤ RingHom.ker (b.red.comp s) := by
    intro x hx
    apply RingHom.mem_ker.mpr
    apply b.embed.injective
    change b.embed (b.red (s x)) = b.embed 0
    rw [hC, RingHom.mem_ker.mp hx, map_zero, map_zero]
  let e := a.red.liftOfSurjective a.surj ⟨b.red.comp s, hker⟩
  have he (x) : e (a.red x) = b.red (s x) := RingHom.liftOfSurjective_comp_apply a.red a.surj _ x
  let step : a.E →ₐ[ℚ_[p]] b.E :=
    { toRingHom := e
      commutes' := fun y => b.embed.injective (by
        obtain ⟨u, hu⟩ := a.surj (algebraMap ℚ_[p] a.E y)
        change b.embed (e (algebraMap ℚ_[p] a.E y)) = b.embed (algebraMap ℚ_[p] b.E y)
        rw [b.embed.commutes, ← hu, he, hC, hu, a.embed.commutes]) }
  let : Algebra ℤ_[p] a.E := ((algebraMap ℚ_[p] a.E).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  let O := integralClosure ℤ_[p] a.E
  let spec := (a.red.comp (globalToDivisionDisc G v w (𝓞 F) j)).codRestrict O a.integral
  refine ⟨{
    E₀ := a.E
    finite₀ := a.finite
    E := b.E
    finite := b.finite
    O := O
    incl := O.val.toRingHom
    inj := Subtype.val_injective
    integral := fun x => ?_
    zp_eq := fun _ => rfl
    step := step
    ι := b.embed
    prev := a.red
    red := b.red
    prev_surj := a.surj
    surj := ⟨b.surj⟩
    prev_kernel := a.ker
    kernel := b.ker
    compatible := ?_
    embedding := b.eval
    specialize := spec
    source := rfl }⟩
  · exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hy => ⟨⟨x, hy⟩, rfl⟩⟩
  · exact RingHom.ext fun x => (he x).symm

end ResidueFields

/-- Paper: Complete IV.2.7.2.1, p. 433. Λ is the inverse image of the target
lattice under the actual comparison on the punctured disc. -/
@[expose] def comparisonLattice (X : Shtuka G (𝓞 F) r) (hw : w.asIdeal.LiesOver v.asIdeal)
    (j : ℕ) :=
  (ambientLattice X v w (j + 1)).comap
    ((X.edge v w hw j).toLinearMap.restrictScalars (DivisionDisc G v w (𝓞 F) (j + 1)))

local notation "zᵤ" => IsUnit.unit (IsLocalization.Away.algebraMap_isUnit (S := P∘) z₊)
local notation "T[" k "," X "]" => PullbackModule (DiscFields.specialize k) (Shtuka.carrier X)
local notation "ιₛ[" k "]" => RingHom.comp (AlgHom.toRingHom (DiscFields.step k)) (DiscFields.incl k)
local notation "W[" k "," X "]" => PullbackModule ιₛ[k] T[k,X]

/-- Paper: Complete IV.2.7.2.1, p. 433. W = E_{j+1} ⊗_O T as the quotient
of the pulled-back lattice by z, with the identification fixed on generators. -/
structure HodgeReduction (k : DiscFields d j) (X : Shtuka G (𝓞 F) r) where
  ρ : frobAmbientLattice X U.hw j →ₛₗ[k.red] W[k,X]
  onto : Function.Surjective ρ
  kernel (y : frobAmbientLattice X U.hw j) : ρ y = 0 ↔
    ∃ u ∈ frobAmbientLattice X U.hw j, (zᵤ : P∘) • u = y.val
  generators (m : X.carrier) : ∃ y : frobAmbientLattice X U.hw j,
    y.val = PullbackModule.tmul fⱼ 1
      (PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) j) 1 m) ∧
    ρ y = PullbackModule.tmul ιₛ[k] 1 (PullbackModule.tmul k.specialize 1 m)

section CoefficientChange

private theorem generators_span_pullback {A B M : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] (f : A →+* B) :
    Submodule.span B (Set.range (PullbackModule.toBase f M)) = ⊤ := by
  apply top_unique
  intro x _
  induction x using PullbackModule.inductionOn with
  | tmul a m =>
    simpa only [PullbackModule.toBase_apply, PullbackModule.smul_tmul, mul_one] using
      Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self m :
        PullbackModule.toBase f M m ∈ Set.range (PullbackModule.toBase f M)))
  | add x y hx hy => exact Submodule.add_mem _ (hx Submodule.mem_top) (hy Submodule.mem_top)

private def pullbackCoeff {S A B M : Type*} [CommRing S] [CommRing A] [CommRing B]
    [AddCommGroup M] [Module S M] (f : S →+* A) (q : A →+* B) :
    PullbackModule f M →ₛₗ[q] PullbackModule (q.comp f) M :=
  PullbackModule.liftSemi f q (PullbackModule.toBase (q.comp f) M)

private theorem pullbackCoeff_tmul {S A B M : Type*} [CommRing S] [CommRing A] [CommRing B]
    [AddCommGroup M] [Module S M] (f : S →+* A) (q : A →+* B) (a : A) (m : M) :
    pullbackCoeff f q (PullbackModule.tmul f a m) = PullbackModule.tmul (q.comp f) (q a) m := by
  rw [pullbackCoeff, PullbackModule.liftSemi_tmul, PullbackModule.toBase_apply,
    PullbackModule.smul_tmul, mul_one]

private def coeffLinear {S A B : Type*} [CommRing S] [CommRing A] [CommRing B]
    (f : S →+* A) (q : A →+* B) : ScalarTarget f →ₗ[S] ScalarTarget (q.comp f) where
  toFun := q
  map_add' := map_add q
  map_smul' s a := map_mul q (f s) a

private theorem pullbackCoeff_eq_rTensor {S A B M : Type*} [CommRing S] [CommRing A] [CommRing B]
    [AddCommGroup M] [Module S M] (f : S →+* A) (q : A →+* B) (x : PullbackModule f M) :
    pullbackCoeff f q x = (coeffLinear f q).rTensor M x := by
  induction x using PullbackModule.inductionOn with
  | tmul a m =>
    rw [pullbackCoeff_tmul]
    exact (LinearMap.rTensor_tmul M (coeffLinear f q)
      m ((ScalarTarget.ringEquiv f).symm a)).symm
  | add x y hx hy =>
    rw [map_add, hx, hy]
    exact ((LinearMap.rTensor M (coeffLinear f q)).map_add x y).symm

private theorem pullbackCoeff_injective {S A B M : Type*} [CommRing S] [CommRing A] [CommRing B]
    [AddCommGroup M] [Module S M] [Module.Flat S M] (f : S →+* A) (q : A →+* B)
    (hq : Function.Injective q) : Function.Injective (pullbackCoeff (M := M) f q) := by
  intro x y h
  rw [pullbackCoeff_eq_rTensor, pullbackCoeff_eq_rTensor] at h
  exact Module.Flat.rTensor_preserves_injective_linearMap (coeffLinear f q) hq h

-- Tensor the exact sequence given by multiplication by t followed by reduction.
private theorem pullbackCoeff_reduces {S A B M : Type*} [CommRing S] [CommRing A] [CommRing B]
    [AddCommGroup M] [Module S M] (f : S →+* A) (q : A →+* B) (t : A)
    (hq : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {t}) :
    Function.Surjective (pullbackCoeff (M := M) f q) ∧
    ∀ x, pullbackCoeff f q x = 0 ↔ ∃ y : PullbackModule f M, t • y = x := by
  let mult := LinearMap.mul S (ScalarTarget f) ((ScalarTarget.ringEquiv f).symm t)
  have hex : Function.Exact mult (coeffLinear f q) := fun a => by
    have ha : q (ScalarTarget.ringEquiv f a) = 0 ↔ ScalarTarget.ringEquiv f a ∈ RingHom.ker q :=
      RingHom.mem_ker.symm
    rw [hk, Ideal.mem_span_singleton] at ha
    exact ha.trans ⟨fun ⟨b, hb⟩ => ⟨(ScalarTarget.ringEquiv f).symm b, hb.symm⟩,
      fun ⟨b, hb⟩ => ⟨ScalarTarget.ringEquiv f b, hb.symm⟩⟩
  have hm (x : PullbackModule f M) : mult.rTensor M x = t • x := by
    induction x using PullbackModule.inductionOn with
    | tmul a m =>
      exact LinearMap.rTensor_tmul M mult m ((ScalarTarget.ringEquiv f).symm a)
    | add x y hx hy =>
      exact ((mult.rTensor M).map_add x y).trans
        ((congrArg₂ (fun a b : PullbackModule f M => a + b) hx hy).trans (smul_add t x y).symm)
  constructor
  · intro x
    obtain ⟨y, hy⟩ := LinearMap.rTensor_surjective M (g := coeffLinear f q) hq x
    exact ⟨y, (pullbackCoeff_eq_rTensor f q y).trans hy⟩
  · intro x
    rw [pullbackCoeff_eq_rTensor]
    refine (rTensor_exact M hex hq x).trans ⟨?_, ?_⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, (hm y).symm.trans hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, (hm y).trans hy⟩

-- Flatness embeds the integral pullback into the generic fibre. Its image is generated
-- by the images of the original module.
private theorem pullback_equiv_span {S A K M N : Type*} [CommRing S] [CommRing A] [CommRing K]
    [Algebra A K] [AddCommGroup M] [Module S M] [Module.Flat S M]
    [AddCommGroup N] [Module A N] [Module K N] [IsScalarTower A K N]
    (f : S →+* A) (e : PullbackModule ((algebraMap A K).comp f) M ≃ₗ[K] N)
    (hinj : Function.Injective (algebraMap A K)) (g : M → N) (L : Submodule A N)
    (hg : ∀ m, e (PullbackModule.tmul ((algebraMap A K).comp f) 1 m) = g m)
    (hL : L = Submodule.span A (Set.range g)) :
    ∃ e' : PullbackModule f M ≃ₗ[A] L, ∀ m, (e' (PullbackModule.tmul f 1 m)).val = g m := by
  let ι := algebraMap A K
  let u : PullbackModule f M →ₗ[A] N :=
    { toFun := fun m => e (pullbackCoeff f ι m)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun a x => by
        rw [(pullbackCoeff f ι).map_smulₛₗ, e.map_smul, algebraMap_smul, RingHom.id_apply] }
  have hu (m : M) : u (PullbackModule.tmul f 1 m) = g m := by
    change e (pullbackCoeff f ι (PullbackModule.tmul f 1 m)) = _
    rw [pullbackCoeff_tmul, map_one, hg]
  have hi : Function.Injective u := e.injective.comp (pullbackCoeff_injective f ι hinj)
  have hr : L = LinearMap.range u := by
    have hg' : g = u ∘ PullbackModule.toBase f M := funext fun m => by
      rw [Function.comp_apply, PullbackModule.toBase_apply, hu]
    rw [hL, hg', Set.range_comp, ← Submodule.map_span,
      generators_span_pullback, Submodule.map_top]
  exact ⟨(LinearEquiv.ofInjective u hi).trans (LinearEquiv.ofEq _ _ hr.symm), hu⟩

end CoefficientChange

section FrobGenerators

private theorem frobAmbientLattice_span (X : Shtuka G (𝓞 F) r) :
    frobAmbientLattice X U.hw j =
      Submodule.span P⁺ (Set.range fun m : X.carrier =>
        PullbackModule.tmul fⱼ 1 (PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) j) 1 m)) := by
  let f := globalToPuncturedDisc G v w (𝓞 F) j
  let d := divisionDiscFrob G (𝓞 F) (canonicalLocalGround g U.hw) j
  let u := PullbackModule.toBase fⱼ (PullbackModule f X.carrier)
  have hsm (a : DivisionDisc G v w (𝓞 F) j) (x : PullbackModule f X.carrier) :
      u (a • x) = d a • u x := by
    dsimp only [u]
    rw [← algebraMap_smul (PuncturedDivisionDisc G v w (𝓞 F) j), LinearMap.map_smulₛₗ,
      ← algebraMap_smul P∘]
    exact congrArg (fun t : P∘ => t • PullbackModule.toBase fⱼ _ x)
      (RingHom.congr_fun (puncturedDiscFrob_comp_algebraMap G (𝓞 F)
        (canonicalLocalGround g U.hw) j) a)
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    change PullbackModule.tmul fⱼ 1 x ∈ _
    rw [← PullbackModule.toBase_apply]
    change u x ∈ _
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, rfl⟩ := hy
      simp only [u, PullbackModule.toBase_apply]
      exact Submodule.subset_span (Set.mem_range_self m)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [hsm]; exact Submodule.smul_mem _ _ hx
  · rintro _ ⟨m, rfl⟩
    refine Submodule.subset_span ⟨⟨_, Submodule.subset_span (Set.mem_range_self m)⟩, ?_⟩
    simp only [PullbackModule.toBase_apply]

end FrobGenerators

section FrobSource

private theorem iterated_pullback_equiv_span {S A B K M : Type*}
    [CommRing S] [CommRing A] [CommRing B] [CommRing K] [Algebra A K]
    [AddCommGroup M] [Module S M] [Module.Flat S M]
    (f : S →+* A) (u : S →+* B) (v : B →+* K)
    [Module A (PullbackModule v (PullbackModule u M))]
    [IsScalarTower A K (PullbackModule v (PullbackModule u M))]
    (h : (algebraMap A K).comp f = v.comp u) (hinj : Function.Injective (algebraMap A K))
    (L : Submodule A (PullbackModule v (PullbackModule u M)))
    (hL : L = Submodule.span A (Set.range fun m : M =>
      PullbackModule.tmul v 1 (PullbackModule.tmul u 1 m))) :
    ∃ e : PullbackModule f M ≃ₗ[A] L, ∀ m : M, (e (PullbackModule.tmul f 1 m)).val =
      PullbackModule.tmul v 1 (PullbackModule.tmul u 1 m) := by
  let e := (PullbackModule.congr h M).trans (PullbackModule.compEquiv u v M).symm
  refine pullback_equiv_span f e hinj _ L ?_ hL
  intro m
  simp only [e, LinearEquiv.trans_apply, PullbackModule.congr_tmul,
    PullbackModule.compEquiv_symm_tmul]

private theorem frobAmbientLattice_equiv_at_edge (X : Shtuka G (𝓞 F) r) :
    let f := (divisionDiscFrob G (𝓞 F) (canonicalLocalGround g U.hw) j).comp
      (globalToDivisionDisc G v w (𝓞 F) j)
    ∃ e : PullbackModule f X.carrier ≃ₗ[P⁺] frobAmbientLattice X U.hw j,
      ∀ m : X.carrier, (e (PullbackModule.tmul f 1 m)).val =
        PullbackModule.tmul fⱼ 1 (PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) j) 1 m) := by
  dsimp only
  let f := (divisionDiscFrob G (𝓞 F) (canonicalLocalGround g U.hw) j).comp
    (globalToDivisionDisc G v w (𝓞 F) j)
  have := divisionDisc_isDomain G U.hw (j + 1)
  have := puncturedDivisionDisc_isFractionRing G U.hw (j + 1)
  have hc : (algebraMap P⁺ P∘).comp f =
      (fⱼ).comp (globalToPuncturedDisc G v w (𝓞 F) j) := by
    dsimp only [f]
    rw [← RingHom.comp_assoc]
    exact frobDivisionToPunctured_ringHom_eq G (canonicalLocalGround g U.hw) (𝓞 F) j
  exact iterated_pullback_equiv_span f _ _ hc
    (IsFractionRing.injective P⁺ P∘) _ (frobAmbientLattice_span (U := U) (j := j) X)

end FrobSource

/-- Paper: Complete IV.2.7.2.1, p. 433. Identification using both ends of the edge. -/
theorem hodgeReduction_exists (k : DiscFields d j) (X : Shtuka G (𝓞 F) r) :
    Nonempty (HodgeReduction k X) := by
  let f := (divisionDiscFrob G (𝓞 F) (canonicalLocalGround g U.hw) j).comp
    (globalToDivisionDisc G v w (𝓞 F) j)
  obtain ⟨e, he⟩ := frobAmbientLattice_equiv_at_edge (U := U) (j := j) X
  have h : k.red.comp f = ιₛ[k].comp k.specialize := by
    dsimp only [f]
    rw [← RingHom.comp_assoc, k.compatible, RingHom.comp_assoc, ← k.source, RingHom.comp_assoc]
  let Eiso := (PullbackModule.congr h X.carrier).trans
    (PullbackModule.compEquiv k.specialize ιₛ[k] X.carrier).symm
  let q := pullbackCoeff (M := X.carrier) f k.red
  obtain ⟨hs, hk⟩ := pullbackCoeff_reduces (M := X.carrier) f k.red z₊
    RingHomSurjective.is_surjective k.kernel
  let ρ := Eiso.toLinearMap.comp (q.comp e.symm.toLinearMap)
  have hz : (zᵤ : P∘) = algebraMap P⁺ P∘ z₊ := IsUnit.unit_spec _
  refine ⟨⟨ρ, Eiso.surjective.comp (hs.comp e.symm.surjective), ?_, ?_⟩⟩
  · intro y
    change Eiso (q (e.symm y)) = 0 ↔ _
    rw [← Eiso.map_zero, Eiso.injective.eq_iff, hk]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨e x, (e x).property, ?_⟩
      rw [hz, algebraMap_smul]
      exact congrArg Subtype.val ((e.map_smul _ _).symm.trans
        ((congrArg e hx).trans (e.apply_symm_apply y)))
    · rintro ⟨u, hu, hx⟩
      refine ⟨e.symm ⟨u, hu⟩, ?_⟩
      rw [hz, algebraMap_smul] at hx
      rw [← e.symm.map_smul, show z₊ • (⟨u, hu⟩ : frobAmbientLattice X U.hw j) = y
        from Subtype.ext hx]
  · intro m
    refine ⟨e (PullbackModule.tmul f 1 m), he m, ?_⟩
    change Eiso (q (e.symm (e (PullbackModule.tmul f 1 m)))) = _
    rw [e.symm_apply_apply]
    dsimp only [q, Eiso]
    rw [pullbackCoeff_tmul, map_one, LinearEquiv.trans_apply,
      PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul]

variable {k : DiscFields d j} {X : Shtuka G (𝓞 F) r}

/-- Paper: Complete IV.2.7.2.1, p. 433. The Hodge filtration of this edge. -/
@[expose] def HodgeReduction.fil (b : HodgeReduction k X) (a : ℤ) : Submodule k.E W[k,X] :=
  latticeFiltration zᵤ (comparisonLattice X U.hw j) b.ρ a

section ReducedBasis

private theorem exists_reduced_basis {A E M W I : Type*} [CommRing A] [Field E]
    [AddCommGroup M] [Module A M] [AddCommGroup W] [Module E W] [Fintype I]
    {π : A →+* E} [RingHomSurjective π] {t : A} (ht : π t = 0)
    (b : Module.Basis I A M) (ρ : M →ₛₗ[π] W) (hρ : Function.Surjective ρ)
    (hk : ∀ x, ρ x = 0 → ∃ y, t • y = x) :
    ∃ e : Module.Basis I E W, ∀ i, e i = ρ (b i) := by
  classical
  have hli : LinearIndependent E (fun i => ρ (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    choose u hu using fun i => RingHomSurjective.is_surjective (σ := π) (c i)
    have hx : ρ (b.equivFun.symm u) = 0 := by
      simpa only [Module.Basis.equivFun_symm_apply, map_sum, ρ.map_smulₛₗ, hu] using hc
    obtain ⟨y, hy⟩ := hk _ hx
    have hi := congrArg (fun m => b.equivFun m i) hy
    rw [map_smul, Pi.smul_apply, smul_eq_mul, LinearEquiv.apply_symm_apply] at hi
    rw [← hu i, ← hi, map_mul, ht, zero_mul]
  have hsp : ⊤ ≤ Submodule.span E (Set.range fun i => ρ (b i)) := by
    rw [Set.range_comp' (f := b) (g := ρ), ← Submodule.map_span, b.span_eq,
      Submodule.map_top, LinearMap.range_eq_top.mpr hρ]
  exact ⟨Module.Basis.mk hli hsp, Module.Basis.mk_apply hli hsp⟩

end ReducedBasis

section DiagonalFiltration

private theorem diagonal_coordinates {A K M N I : Type*} [CommRing A] [CommRing K]
    [Algebra A K] [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module A N] [Module K N] [IsScalarTower A K N]
    {B : Submodule A N} [B.IsFullLattice K]
    (a : Module.Basis I A M) (b : Module.Basis I A B)
    (f : M →ₗ[A] N) (s : I → K) (hf : ∀ i, f (a i) = s i • (b i : N))
    (x : M) (i : I) :
    (b.extendOfIsFullLattice K).repr (f x) i = s i * algebraMap A K (a.repr x i) := by
  classical
  let c := b.extendOfIsFullLattice K
  let lhs := ((c.coord i).restrictScalars A).comp f
  let rhs := s i • ((Algebra.linearMap A K).comp (a.coord i))
  have he : lhs = rhs := by
    apply a.ext
    intro l
    change c.repr (f (a l)) i = s i * algebraMap A K (a.repr (a l) i)
    rw [hf, ← Module.Basis.extendOfIsFullLattice_apply K b l, map_smul, Finsupp.smul_apply,
      smul_eq_mul, c.repr_self_apply, a.repr_self_apply]
    split
    · rename_i h
      rw [h, map_one]
    · simp only [map_zero, mul_zero]
  exact LinearMap.congr_fun he x

private theorem diagonal_filtration {A K E M N W I : Type*}
    [CommRing A] [CommRing K] [Field E] [Algebra A K] [Fintype I]
    [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower A K M]
    [AddCommGroup N] [Module A N] [Module K N] [IsScalarTower A K N]
    [AddCommGroup W] [Module E W] {π : A →+* E} [RingHomSurjective π]
    {L : Submodule A M} {B : Submodule A N} [B.IsFullLattice K]
    (α : M ≃ₗ[K] N) (a : Module.Basis I A L) (b : Module.Basis I A B)
    (ρ : L →ₛₗ[π] W) (e : Module.Basis I E W) (he : ∀ i, e i = ρ (a i))
    (z : Kˣ) (t : A) (hz : (z : K) = algebraMap A K t) (ht : π t = 0)
    (hinj : Function.Injective (algebraMap A K)) (lam : I → ℤ)
    (hdiag : ∀ i, α (a i : M) = (↑(z ^ lam i) : K) • (b i : N)) (n : ℤ) :
    latticeFiltration z (B.comap (α.toLinearMap.restrictScalars A)) ρ n =
      Submodule.span E (e '' {i | n ≤ lam i}) := by
  classical
  let c := b.extendOfIsFullLattice K
  have hcoord (x : L) (i : I) :
      c.repr (α (x : M)) i = (↑(z ^ lam i) : K) * algebraMap A K (a.repr x i) :=
    diagonal_coordinates a b ((α.toLinearMap.restrictScalars A).comp L.subtype) _ hdiag x i
  have hred (x : L) (i : I) : e.repr (ρ x) i = π (a.repr x i) := by
    have eq : (e.coord i).comp ρ = π.toSemilinearMap.comp (a.coord i) := by
      apply a.ext
      intro l
      change e.repr (ρ (a l)) i = π (a.repr (a l) i)
      rw [← he, e.repr_self_apply, a.repr_self_apply]
      split <;> simp only [map_one, map_zero]
    exact LinearMap.congr_fun eq x
  have hpow (m : ℕ) : (↑(z ^ (m : ℤ)) : K) = algebraMap A K (t ^ m) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, hz, map_pow]
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨y, ⟨u, hu, hy⟩, rfl⟩ := (mem_latticeFiltration _ _ _ _ _).mp hx
    let v : B := ⟨α u, hu⟩
    have hv (i : I) : c.repr (α u) i = algebraMap A K (b.repr v i) :=
      diagonal_coordinates b b B.subtype (fun _ => 1)
        (fun i => (one_smul K (b i : N)).symm) v i |>.trans (one_mul _)
    rw [e.mem_span_image, Finsupp.support_subset_iff]
    intro i hi
    have hn : lam i < n := lt_of_not_ge hi
    have hl := congrArg (fun x => c.repr (α x) i) hy
    rw [α.map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, hv, hcoord] at hl
    have hp : (↑(z ^ n) : K) = (↑(z ^ lam i) : K) * ↑(z ^ (n - lam i)) := by
      rw [← Units.val_mul, ← zpow_add, add_sub_cancel]
    rw [hp, mul_assoc] at hl
    have hm := (z ^ lam i).isUnit.mul_left_cancel hl
    have hpos : 0 < n - lam i := sub_pos.mpr hn
    have hnat := Int.toNat_of_nonneg hpos.le
    rw [← hnat, hpow, ← map_mul] at hm
    have hcoeff := hinj hm
    have hnzero : (n - lam i).toNat ≠ 0 := by omega
    rw [hred, ← hcoeff, map_mul, map_pow, ht, zero_pow hnzero, zero_mul]
  · rintro _ ⟨i, hi, rfl⟩
    change n ≤ lam i at hi
    let u := (↑(z ^ (-n)) : K) • (a i : M)
    refine (mem_latticeFiltration _ _ _ _ _).mpr ⟨a i, ⟨u, ?_, ?_⟩, (he i).symm⟩
    · change α u ∈ B
      have hnum := Int.toNat_of_nonneg (sub_nonneg.mpr hi)
      rw [show α u = (↑(z ^ (lam i - n)) : K) • (b i : N) by
        rw [show α u = (↑(z ^ (-n)) : K) • α (a i : M) from α.map_smul _ _,
          hdiag, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_eq_sub]]
      rw [← hnum, hpow, algebraMap_smul]
      exact B.smul_mem _ (b i).property
    · change (↑(z ^ n) : K) • ((↑(z ^ (-n)) : K) • (a i : M)) = (a i : M)
      rw [smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]

end DiagonalFiltration

/-- Paper: Complete Theorem IV.2.7.2.1 (sht:flag), p. 433. One basis reads off
all jumps with their multiplicities and the signs of (IV.2.3.1.1). -/
theorem hodge_jumps (b : HodgeReduction k X) :
    ∃ e : Module.Basis (Fin r) k.E W[k,X], ∀ a : ℤ,
      b.fil a = Submodule.span k.E (e '' {i | a ≤ hodgeType X U.hw j i}) := by
  have ht : k.red z₊ = 0 := by
    apply RingHom.mem_ker.mp
    rw [k.kernel]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hz : (zᵤ : P∘) = algebraMap P⁺ P∘ z₊ := IsUnit.unit_spec _
  have := divisionDisc_isDomain G U.hw (j + 1)
  have := puncturedDivisionDisc_isFractionRing G U.hw (j + 1)
  have := ambientLattice_isFullLattice X U.hw (j + 1)
  obtain ⟨_, a, c, hd⟩ := hodgeType_spec X U.hw j
  obtain ⟨e, he⟩ := exists_reduced_basis ht a b.ρ b.onto fun y hy => by
    obtain ⟨u, hu, e⟩ := (b.kernel y).mp hy
    exact ⟨⟨u, hu⟩, Subtype.ext (by rw [hz, algebraMap_smul] at e; exact e)⟩
  exact ⟨e, diagonal_filtration (X.edge v w U.hw j) a c b.ρ e he zᵤ z₊ hz ht
    (IsFractionRing.injective P⁺ P∘) _ (fun i => hd i)⟩

section DiagonalBounds

private theorem linearMap_mem_of_basis {A M N I : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (b : Module.Basis I A M) (f : M →ₗ[A] N) (L : Submodule A N)
    (h : ∀ i, f (b i) ∈ L) (x : M) : f x ∈ L := by
  have htop : (⊤ : Submodule A M) ≤ L.comap f := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact h i
  exact htop Submodule.mem_top

end DiagonalBounds

/-- Paper: Complete Theorem IV.2.7.2.1, p. 433. The bounds giving the
hypotheses of minuscule_quotient and recover_minuscule. -/
theorem minuscule_bounds (X : Shtuka G (𝓞 F) r)
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ)
    (h : ∀ i, hodgeType X hw j i = 0 ∨ hodgeType X hw j i = 1) :
    frobAmbientLattice X hw j ≤ comparisonLattice X hw j ∧
    ∀ x ∈ comparisonLattice X hw j,
      algebraMap (DivisionDisc G v w (𝓞 F) (j + 1)) (PuncturedDivisionDisc G v w (𝓞 F) (j + 1))
        (divisionFactorDisc G v w (𝓞 F) (j + 1)) • x ∈ frobAmbientLattice X hw j := by
  let A := DivisionDisc G v w (𝓞 F) (j + 1)
  let K := PuncturedDivisionDisc G v w (𝓞 F) (j + 1)
  let t := divisionFactorDisc G v w (𝓞 F) (j + 1)
  let z : Kˣ := (IsLocalization.Away.algebraMap_isUnit (S := K) t).unit
  let L := frobAmbientLattice X hw j
  let B := ambientLattice X v w (j + 1)
  let e := X.edge v w hw j
  obtain ⟨_, a, b, hd⟩ := hodgeType_spec X hw j
  have hz : (z : K) = algebraMap A K t := IsUnit.unit_spec _
  have hd' (i : Fin r) : e (a i : _) = (z ^ hodgeType X hw j i : Kˣ) • (b i : _) :=
    hd i
  have he (i : Fin r) :
      e (a i : _) = (b i : _) ∨ e (a i : _) = (z : K) • (b i : _) := by
    rcases h i with h0 | h1
    · left
      simpa only [h0, zpow_zero, one_smul] using hd' i
    · right
      simpa only [h1, zpow_one, Units.smul_def] using hd' i
  constructor
  · intro x hx
    change e x ∈ B
    refine linearMap_mem_of_basis a ((e.toLinearMap.restrictScalars A).comp L.subtype)
      B ?_ ⟨x, hx⟩
    intro i
    change e (a i : _) ∈ B
    rcases he i with hi | hi
    · rw [hi]
      exact (b i).property
    · rw [hi, hz, algebraMap_smul]
      exact B.smul_mem t (b i).property
  · intro x hx
    have hx' : e x ∈ B := hx
    let m := (t • (e.symm.toLinearMap.restrictScalars A)).comp B.subtype
    have hb (i : Fin r) : m (b i) ∈ L := by
      change t • e.symm (b i : _) ∈ L
      rcases he i with hi | hi
      · rw [← hi, e.symm_apply_apply]
        exact L.smul_mem t (a i).property
      · rw [← algebraMap_smul K, ← hz, ← e.symm.map_smul, ← hi, e.symm_apply_apply]
        exact (a i).property
    have hm := linearMap_mem_of_basis b m L hb ⟨e x, hx'⟩
    change t • e.symm (e x) ∈ L at hm
    rw [e.symm_apply_apply] at hm
    exact (algebraMap_smul K t x).symm ▸ hm

/-- Paper: Complete Theorem IV.2.7.2.1, p. 433. Recovery of the actual
inverse-image lattice from Fil¹ in the minuscule case. -/
theorem HodgeReduction.recover (b : HodgeReduction k X)
    (h : ∀ i, hodgeType X U.hw j i = 0 ∨ hodgeType X U.hw j i = 1)
    (x : PullbackModule fⱼ (PullbackModule (globalToPuncturedDisc G v w (𝓞 F) j) X.carrier)) :
    x ∈ comparisonLattice X U.hw j ↔
      ∃ hx : (zᵤ : P∘) • x ∈ frobAmbientLattice X U.hw j, b.ρ ⟨_, hx⟩ ∈ b.fil 1 := by
  obtain ⟨lo, hi⟩ := minuscule_bounds X U.hw j h
  exact recover_minuscule zᵤ _ b.ρ b.kernel lo hi x

/-- Paper: Complete IV.2.7.2, p. 433. The ℤ_p-module underlying T. -/
instance instZpSpecialization (k : DiscFields d j) (M : Type*) [AddCommGroup M]
    [Module (GlobalDisc F H (𝓞 F)) M] : Module ℤ_[p] (PullbackModule k.specialize M) :=
  Module.compHom _ (algebraMap ℤ_[p] k.O)

/-- Paper: Complete IV.2.7.2, p. 433. A coefficient embedding lifted to B_dR. -/
@[expose] def DiscFields.factor (k : DiscFields d j) (τ : k.E₀ →ₐ[ℚ_[p]] ℂ_[p]) :
    k.O →+* R.K := (algebraMap R.B R.K).comp ((R.lift τ).toRingHom.comp k.incl)

local notation "τ₀" => AlgHom.comp (DiscFields.ι k) (DiscFields.step k)
local notation "ιₖ" => RingHom.comp (algebraMap R.B R.K) (AlgHom.toRingHom (DeRhamPeriods.lift R (DiscFields.ι k)))
local notation "V[" k "," X "," τ "]" => PullbackModule (DiscFields.factor k τ) T[k,X]

/-- Paper: Complete IV.2.7.2.2 (sht:rees), p. 433. The sum of the B_dR⁺-spans
of the lifted flag spaces multiplied by ξ^(-a) on the selected factor. -/
@[expose] def reesLattice (b : HodgeReduction k X) (lift : W[k,X] →ₛₗ[ιₖ] V[k,X,τ₀]) :
    Submodule R.B V[k,X,τ₀] :=
  ⨆ a : ℤ, Submodule.span R.B
    ((fun x => (algebraMap R.B R.K (R.inc R.ξ)) ^ (-a) • lift x) '' (b.fil a : Set W[k,X]))

/-- Paper: Complete Theorem IV.2.7.2.1, p. 433. The pair with O-action.
The tensor splitting and the finite-field lift are specified on pure tensors.
Membership in Ξ is componentwise, using the unchanged lattices away from τ₀. -/
structure HodgeSpecialization (b : HodgeReduction k X) where
  pair : FarguesPair R T[k,X]
  basis : Module.Basis (Fin r) k.O T[k,X]
  rankZp : Module.finrank ℤ_[p] T[k,X] = r * Module.finrank ℚ_[p] k.E₀
  split : PullbackModule R.zp T[k,X] ≃ₗ[R.K]
    ((τ : k.E₀ →ₐ[ℚ_[p]] ℂ_[p]) → V[k,X,τ])
  split_tmul (s : R.K) (t : T[k,X]) (τ : k.E₀ →ₐ[ℚ_[p]] ℂ_[p]) :
    split (PullbackModule.tmul R.zp s t) τ = PullbackModule.tmul (k.factor τ) s t
  lift : W[k,X] →ₛₗ[ιₖ] V[k,X,τ₀]
  lift_tmul (s : k.E) (t : T[k,X]) :
    lift (PullbackModule.tmul ιₛ[k] s t) = PullbackModule.tmul (k.factor τ₀) (ιₖ s) t
  full : (reesLattice b lift).IsFullLattice R.K
  components (x : PullbackModule R.zp T[k,X]) : x ∈ pair.Ξ ↔
    split x τ₀ ∈ reesLattice b lift ∧
      ∀ τ, τ ≠ τ₀ → split x τ ∈ Submodule.span R.B
        (Set.range (PullbackModule.toBase (k.factor τ) T[k,X]))
  stable (o : k.O) (x : PullbackModule R.zp T[k,X]) (hx : x ∈ pair.Ξ) :
    split.symm (fun τ => k.factor τ o • split x τ) ∈ pair.Ξ

section HodgeAssembly

open scoped TensorProduct

private instance specializationScalarTower (k : DiscFields d j) (M : Type*) [AddCommGroup M]
    [Module (GlobalDisc F H (𝓞 F)) M] :
    IsScalarTower ℤ_[p] k.O (PullbackModule k.specialize M) where
  smul_assoc a b x := by rw [Algebra.smul_def, mul_smul]; rfl

private theorem integral_specialization_data (k : DiscFields d j) (X : Shtuka G (𝓞 F) r) :
    Nonempty (Module.Basis (Fin r) k.O T[k,X]) ∧
    Module.Finite ℤ_[p] T[k,X] ∧ Module.Free ℤ_[p] T[k,X] ∧
    Module.finrank ℤ_[p] T[k,X] = r * Module.finrank ℚ_[p] k.E₀ := by
  let : Algebra ℤ_[p] k.E₀ := ((algebraMap ℚ_[p] k.E₀).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  let : Algebra k.O k.E₀ := k.incl.toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] k.E₀ := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower ℤ_[p] k.O k.E₀ := IsScalarTower.of_algebraMap_eq (k.zp_eq · |>.symm)
  have : IsIntegralClosure k.O ℤ_[p] k.E₀ :=
    { algebraMap_injective := k.inj
      isIntegral_iff := fun {x} => (k.integral x).symm }
  have : HenselianRing ℤ_[p] (IsLocalRing.maximalIdeal ℤ_[p]) :=
    IsAdicComplete.henselianRing _ _
  have : IsLocalRing k.O := TauCeti.IsIntegralClosure.isLocalRing ℤ_[p] k.E₀ k.O
  have : Module.Finite ℤ_[p] k.O := IsIntegralClosure.finite ℤ_[p] ℚ_[p] k.E₀ k.O
  have : Module.IsTorsionFree ℤ_[p] k.E₀ :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      ((algebraMap ℚ_[p] k.E₀).injective.comp (IsFractionRing.injective ℤ_[p] ℚ_[p]))
  have : Module.Free ℤ_[p] k.O := IsIntegralClosure.module_free ℤ_[p] ℚ_[p] k.E₀ k.O
  have hrO : Module.finrank ℤ_[p] k.O = Module.finrank ℚ_[p] k.E₀ :=
    IsIntegralClosure.rank ℤ_[p] ℚ_[p] k.E₀ k.O
  have ht : Module.Finite k.O T[k,X] :=
    inferInstanceAs (Module.Finite (ScalarTarget k.specialize)
      (ScalarTarget k.specialize ⊗[GlobalDisc F H (𝓞 F)] X.carrier))
  have hflat : Module.Flat k.O T[k,X] :=
    inferInstanceAs (Module.Flat (ScalarTarget k.specialize)
      (ScalarTarget k.specialize ⊗[GlobalDisc F H (𝓞 F)] X.carrier))
  have hfree : Module.Free k.O T[k,X] := Module.free_of_flat_of_isLocalRing
  have hrank : Module.finrank k.O T[k,X] = r := by
    let A := GlobalDisc F H (𝓞 F)
    let : Algebra A k.O := k.specialize.toAlgebra
    let e : k.O ⊗[A] X.carrier ≃ₗ[k.O] T[k,X] := LinearEquiv.refl _ _
    let q : PrimeSpectrum k.O := ⟨IsLocalRing.maximalIdeal _, inferInstance⟩
    have : Module.Free k.O (k.O ⊗[A] X.carrier) := hfree
    have h := Module.rankAtStalk_baseChange (R := A) (M := X.carrier) q
    rw [Module.rankAtStalk_eq_finrank_of_free] at h
    exact e.finrank_eq.symm.trans (h.trans (X.rank_eq _))
  refine ⟨⟨Module.finBasisOfFinrankEq _ _ hrank⟩, Module.Finite.trans k.O T[k,X],
    Module.Free.trans (R := ℤ_[p]) (S := k.O) (M := T[k,X]), ?_⟩
  calc
    Module.finrank ℤ_[p] T[k,X] = Module.finrank ℤ_[p] k.O * Module.finrank k.O T[k,X] :=
      (Module.finrank_mul_finrank ℤ_[p] k.O T[k,X]).symm
    _ = _ := by rw [hrO, hrank, mul_comm]

private theorem period_split_over_puncture (k : DiscFields d j) :
    letI : Algebra ℚ_[p] R.K := ((algebraMap R.B R.K).comp (algebraMap ℚ_[p] R.B)).toAlgebra
    ∃ e : (R.K ⊗[ℚ_[p]] k.E₀) ≃ₗ[R.K] ((k.E₀ →ₐ[ℚ_[p]] ℂ_[p]) → R.K),
      ∀ s a τ, e (s ⊗ₜ[ℚ_[p]] a) τ = s * algebraMap R.B R.K (R.lift τ a) := by
  classical
  let : Algebra ℚ_[p] R.K := ((algebraMap R.B R.K).comp (algebraMap ℚ_[p] R.B)).toAlgebra
  have : IsScalarTower ℚ_[p] R.B R.K := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨eB, heB⟩ := R.split k.E₀
  let e₁ := (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ_[p] R.B R.K R.K k.E₀).symm
  let e₂ := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R.K R.K) eB.toLinearEquiv
  let e₃ := TensorProduct.piScalarRight R.B R.K R.K (k.E₀ →ₐ[ℚ_[p]] ℂ_[p])
  refine ⟨(e₁.trans e₂).trans e₃, fun s a τ => ?_⟩
  simp only [e₁, e₂, e₃, LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, AlgEquiv.coe_toLinearEquiv,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, heB, one_mul,
    Algebra.smul_def, mul_comm]

-- The period field is given as a localization away from ξ. This suffices to
-- preserve linear independence without choosing a fraction field presentation.
private theorem full_lattice_of_localized_span {A K V : Type*} [CommRing A] [Field K]
    [Algebra A K] [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower A K V]
    (t : A) [IsLocalization.Away t K] (L : Submodule A V) (hfg : L.FG)
    (hspan : Submodule.span K (L : Set V) = ⊤) : L.IsFullLattice K := by
  exact { toIsLattice := ⟨hfg, fun _ _ h => h.localization K (Submonoid.powers t)⟩
          span_eq_top := hspan }

private theorem canonical_flag_lift (k : DiscFields d j) (X : Shtuka G (𝓞 F) r) :
    let τs := k.ι.comp k.step
    let a := k.step.toRingHom.comp k.incl
    let q := (algebraMap R.B R.K).comp (R.lift k.ι).toRingHom
    let W := PullbackModule a (PullbackModule k.specialize X.carrier)
    let V := PullbackModule (k.factor τs) (PullbackModule k.specialize X.carrier)
    ∃ l : W →ₛₗ[q] V, ∀ x t,
      l (PullbackModule.tmul a x t) = PullbackModule.tmul (k.factor τs) (q x) t := by
  dsimp only
  let τs := k.ι.comp k.step
  let a := k.step.toRingHom.comp k.incl
  let q := (algebraMap R.B R.K).comp (R.lift k.ι).toRingHom
  have hc : R.res.comp ((R.lift k.ι).comp k.step) = τs := by
    rw [← AlgHom.comp_assoc, R.res_lift]
  have hl : R.lift τs = (R.lift k.ι).comp k.step :=
    (R.lift_unique τs).unique (R.res_lift τs) hc
  have h : q.comp a = k.factor τs := RingHom.ext fun o => by
    change algebraMap R.B R.K (R.lift k.ι (k.step (k.incl o))) =
      algebraMap R.B R.K (R.lift τs (k.incl o))
    rw [hl]
    rfl
  let e := (PullbackModule.compEquiv a q (PullbackModule k.specialize X.carrier)).trans
    (PullbackModule.congr h (PullbackModule k.specialize X.carrier))
  refine ⟨e.toLinearMap.comp (PullbackModule.toBase q _), fun x t => ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PullbackModule.toBase_apply]
  simp only [e, a, q, τs, LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul, one_mul,
    PullbackModule.congr_tmul]

-- At level a ≤ λᵢ the i-th generator is an integral multiple of its value at λᵢ.
private theorem diagonal_rees_span {A K E W V I : Type*} [CommRing A] [Field K] [Field E]
    [Algebra A K] [AddCommGroup W] [Module E W] [AddCommGroup V]
    [Module A V] [Module K V] [IsScalarTower A K V]
    (f : E →+* A) (l : W →ₛₗ[(algebraMap A K).comp f] V)
    (t : A) (z : Kˣ) (hz : (z : K) = algebraMap A K t)
    (e : Module.Basis I E W) (lam : I → ℤ) :
    (⨆ a : ℤ, Submodule.span A ((fun x => (↑(z ^ (-a)) : K) • l x) ''
      (Submodule.span E (e '' {i | a ≤ lam i}) : Set W))) =
      Submodule.span A (Set.range fun i => (↑(z ^ (-lam i)) : K) • l (e i)) := by
  let L := Submodule.span A (Set.range fun i => (↑(z ^ (-lam i)) : K) • l (e i))
  have hg (i : I) : (↑(z ^ (-lam i)) : K) • l (e i) ∈ L :=
    Submodule.subset_span (Set.mem_range_self i)
  refine le_antisymm (iSup_le fun a => Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x, hx, rfl⟩
    change (↑(z ^ (-a)) : K) • l x ∈ L
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      have hpos : 0 ≤ lam i - a := sub_nonneg.mpr hi
      have hp : (↑(z ^ (lam i - a)) : K) = algebraMap A K (t ^ (lam i - a).toNat) := by
        nth_rw 1 [← Int.toNat_of_nonneg hpos]
        rw [zpow_natCast, Units.val_pow_eq_pow_val, hz, map_pow]
      have hm : (↑(z ^ (-a)) : K) • l (e i) =
          (↑(z ^ (lam i - a)) : K) • ((↑(z ^ (-lam i)) : K) • l (e i)) := by
        rw [smul_smul, ← Units.val_mul, ← zpow_add]
        congr 3
        omega
      rw [hm, hp, algebraMap_smul]
      exact L.smul_mem _ (hg i)
    | zero => rw [map_zero, smul_zero]; exact L.zero_mem
    | add x y _ _ hx hy => rw [map_add, smul_add]; exact L.add_mem hx hy
    | smul s x _ hx =>
      rw [l.map_smulₛₗ, RingHom.comp_apply, smul_comm, algebraMap_smul]
      exact L.smul_mem _ hx
  · rintro _ ⟨i, rfl⟩
    exact le_iSup (fun a : ℤ => Submodule.span A
      ((fun x => (↑(z ^ (-a)) : K) • l x) '' (Submodule.span E (e '' {j | a ≤ lam j}) : Set W)))
      (lam i) (Submodule.subset_span ⟨e i, Submodule.subset_span ⟨i, show lam i ≤ lam i from le_rfl, rfl⟩, rfl⟩)

private theorem period_split_integral_coefficients (k : DiscFields d j) :
    ∃ e : PullbackModule R.zp k.O ≃ₗ[R.K] ((k.E₀ →ₐ[ℚ_[p]] ℂ_[p]) → R.K),
      ∀ s a τ, e (PullbackModule.tmul R.zp s a) τ = s * k.factor τ a := by
  let : Algebra ℤ_[p] k.E₀ := ((algebraMap ℚ_[p] k.E₀).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  let : Algebra k.O k.E₀ := k.incl.toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] k.E₀ := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower ℤ_[p] k.O k.E₀ := IsScalarTower.of_algebraMap_eq (k.zp_eq · |>.symm)
  have : IsIntegralClosure k.O ℤ_[p] k.E₀ :=
    { algebraMap_injective := k.inj
      isIntegral_iff := fun {x} => (k.integral x).symm }
  let : Algebra ℤ_[p] R.K := R.zp.toAlgebra
  let : Algebra ℚ_[p] R.K := ((algebraMap R.B R.K).comp (algebraMap ℚ_[p] R.B)).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] R.K := IsScalarTower.of_algebraMap_eq fun x =>
    congrArg (algebraMap R.B R.K) (R.inc_zp x)
  have : IsLocalization (Algebra.algebraMapSubmonoid k.O (nonZeroDivisors ℤ_[p])) k.E₀ :=
    IsIntegralClosure.isLocalization ℤ_[p] ℚ_[p] k.E₀ k.O
  have hp : Algebra.IsPushout ℤ_[p] k.O ℚ_[p] k.E₀ :=
    Algebra.isPushout_of_isLocalization (nonZeroDivisors ℤ_[p]) _ _ _
  have hb : IsBaseChange ℚ_[p] ((Algebra.linearMap k.O k.E₀).restrictScalars ℤ_[p]) :=
    (Algebra.isPushout_iff _ _ _ _).mp
      ((Algebra.IsPushout.comm (R := ℤ_[p]) (S := k.O) (R' := ℚ_[p]) (S' := k.E₀)).mp hp)
  obtain ⟨e, he⟩ := period_split_over_puncture k
  let e₁ := (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[p] ℚ_[p] R.K R.K k.O).symm
  let e₂ := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R.K R.K) hb.equiv
  refine ⟨(e₁.trans e₂).trans e, fun s a τ => ?_⟩
  change e (e₂ (e₁ (s ⊗ₜ[ℤ_[p]] a))) τ = _
  simp only [e₁, e₂, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    IsBaseChange.equiv_tmul, one_smul, he]
  rfl

private theorem specialization_tensor_split (k : DiscFields d j) (X : Shtuka G (𝓞 F) r)
    (b : Module.Basis (Fin r) k.O (PullbackModule k.specialize X.carrier)) :
    ∃ e : PullbackModule R.zp (PullbackModule k.specialize X.carrier) ≃ₗ[R.K]
        (∀ τ : k.E₀ →ₐ[ℚ_[p]] ℂ_[p], PullbackModule (k.factor τ) (PullbackModule k.specialize X.carrier)),
      ∀ s t τ, e (PullbackModule.tmul R.zp s t) τ = PullbackModule.tmul (k.factor τ) s t := by
  classical
  let I := k.E₀ →ₐ[ℚ_[p]] ℂ_[p]
  let u := b.equivFun
  obtain ⟨eO, heO⟩ := period_split_integral_coefficients k
  let e₁ := PullbackModule.mapEquiv R.zp (u.restrictScalars ℤ_[p])
  let e₂ : PullbackModule R.zp (Fin r → k.O) ≃ₗ[R.K]
      (Fin r → PullbackModule R.zp k.O) :=
    TensorProduct.piRight ℤ_[p] (ScalarTarget R.zp) (ScalarTarget R.zp) (fun _ : Fin r => k.O)
  let e₃ : (Fin r → PullbackModule R.zp k.O) ≃ₗ[R.K] (I → Fin r → R.K) :=
    (LinearEquiv.piCongrRight fun _ => eO).trans
      { toFun := fun q τ i => q i τ
        invFun := fun q i τ => q τ i
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let eV (τ : I) := (PullbackModule.mapEquiv (k.factor τ) u).trans (PullbackModule.piEquiv (k.factor τ) r)
  refine ⟨((e₁.trans e₂).trans e₃).trans (LinearEquiv.piCongrRight fun τ => (eV τ).symm), ?_⟩
  intro s t τ
  apply (eV τ).injective
  ext i
  simp only [LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply, LinearEquiv.apply_symm_apply,
    e₁, PullbackModule.mapEquiv_tmul, LinearEquiv.restrictScalars_apply, eV, PullbackModule.piEquiv_tmul]
  change eO (PullbackModule.tmul R.zp s (u t i)) τ = _
  exact heO s (u t i) τ

private theorem full_scaled_span {A K E W V I : Type*} [CommRing A] [Field K] [Field E]
    [Algebra A K] [AddCommGroup W] [Module E W] [AddCommGroup V]
    [Module A V] [Module K V] [IsScalarTower A K V] [Finite I]
    (t : A) [IsLocalization.Away t K] {q : E →+* K} (l : W →ₛₗ[q] V)
    (hl : Submodule.span K (Set.range l) = ⊤)
    (e : Module.Basis I E W) (u : I → Kˣ) :
    (Submodule.span A (Set.range fun i => (u i : K) • l (e i))).IsFullLattice K := by
  refine full_lattice_of_localized_span t _ (Submodule.fg_span (Set.finite_range _)) ?_
  rw [Submodule.span_span_of_tower]
  let L := Submodule.span K (Set.range fun i => (u i : K) • l (e i))
  have htop : ⊤ ≤ L.comap l := by
    rw [← e.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (L.smul_mem_iff_of_isUnit (u i).isUnit).mp
      (Submodule.subset_span (Set.mem_range_self i))
  apply top_unique
  rw [← hl, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact htop (Submodule.mem_top (x := x))

private theorem standard_factor_full {A K O T I : Type*} [CommRing A] [Field K] [CommRing O]
    [Algebra A K] [AddCommGroup T] [Module O T] [Finite I]
    (t : A) [IsLocalization.Away t K] (f : O →+* A)
    [Module A (PullbackModule ((algebraMap A K).comp f) T)]
    [IsScalarTower A K (PullbackModule ((algebraMap A K).comp f) T)]
    (e : Module.Basis I O T) :
    (Submodule.span A (Set.range (PullbackModule.toBase ((algebraMap A K).comp f) T))).IsFullLattice K := by
  refine full_lattice_of_localized_span t _ ?_ ?_
  · let l := PullbackModule.toBase ((algebraMap A K).comp f) T
    let L := Submodule.span A (Set.range fun i => l (e i))
    have h : Submodule.span A (Set.range l) = L := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
      · rintro _ ⟨x, rfl⟩
        have hx : x ∈ Submodule.span O (Set.range e) := e.span_eq.symm ▸ Submodule.mem_top
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨i, rfl⟩ := hy
          exact Submodule.subset_span (Set.mem_range_self i)
        | zero => rw [map_zero]; exact L.zero_mem
        | add _ _ _ _ hu hv => rw [map_add]; exact L.add_mem hu hv
        | smul a y _ hy =>
          rw [l.map_smulₛₗ, RingHom.comp_apply, algebraMap_smul]
          exact L.smul_mem _ hy
      · rintro _ ⟨i, rfl⟩
        exact Set.mem_range_self (e i)
    exact h.symm ▸ (Submodule.fg_span (Set.finite_range _) : L.FG)
  · rw [Submodule.span_span_of_tower, generators_span_pullback]

private theorem full_product_transport {A K I M : Type*} {V : I → Type*}
    [CommRing A] [Field K] [Algebra A K] [Finite I]
    [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower A K M]
    [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)] [∀ i, Module K (V i)]
    [∀ i, IsScalarTower A K (V i)]
    (t : A) [IsLocalization.Away t K] (e : M ≃ₗ[K] (∀ i, V i))
    (L : ∀ i, Submodule A (V i)) (h : ∀ i, (L i).IsFullLattice K) :
    ∃ N : Submodule A M, N.IsFullLattice K ∧ ∀ x, x ∈ N ↔ ∀ i, e x i ∈ L i := by
  let P := Submodule.pi Set.univ L
  refine ⟨P.map (e.symm.toLinearMap.restrictScalars A), ?_, fun x => ?_⟩
  · refine full_lattice_of_localized_span t _ ((Submodule.fg_pi fun i => (h i).fg).map _) ?_
    have ht : Submodule.span K (P : Set (∀ i, V i)) = ⊤ :=
      Submodule.span_pi_eq_top fun i => (h i).span_eq_top
    rw [Submodule.map_coe, LinearMap.coe_restrictScalars, ← Submodule.map_span e.symm.toLinearMap,
      ht, Submodule.map_top, LinearMap.range_eq_top.mpr e.symm.surjective]
  · constructor
    · rintro ⟨y, hy, rfl⟩ i
      rw [LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      exact hy i (Set.mem_univ _)
    · exact fun hx => ⟨e x, fun i _ => hx i, e.symm_apply_apply x⟩

private theorem rees_full (b : HodgeReduction k X) (l : W[k,X] →ₛₗ[ιₖ] V[k,X,τ₀])
    (hl : ∀ s t, l (PullbackModule.tmul ιₛ[k] s t) =
      PullbackModule.tmul (k.factor τ₀) (ιₖ s) t) :
    (reesLattice b l).IsFullLattice R.K := by
  obtain ⟨e, he⟩ := hodge_jumps b
  let z := (IsLocalization.Away.algebraMap_isUnit (S := R.K) (R.inc R.ξ)).unit
  have hz : (z : R.K) = algebraMap R.B R.K (R.inc R.ξ) := IsUnit.unit_spec _
  have hspan : Submodule.span R.K (Set.range l) = ⊤ := by
    apply top_unique
    rw [← generators_span_pullback (M := T[k,X]) (k.factor τ₀)]
    apply Submodule.span_mono
    rintro _ ⟨t, rfl⟩
    refine ⟨PullbackModule.tmul ιₛ[k] 1 t, ?_⟩
    rw [hl, map_one, PullbackModule.toBase_apply]
  let jumps := hodgeType X U.hw j
  have hdiag := diagonal_rees_span (R.lift k.ι).toRingHom l (R.inc R.ξ) z hz e jumps
  have h : reesLattice b l =
      Submodule.span R.B (Set.range fun i => (↑(z ^ (-jumps i)) : R.K) • l (e i)) := by
    simpa only [reesLattice, he, Units.val_zpow_eq_zpow_val, hz, jumps] using hdiag
  rw [h]
  exact full_scaled_span (R.inc R.ξ) l hspan e (fun i => z ^ (-jumps i))

private theorem assembled_lattice (basis : Module.Basis (Fin r) k.O T[k,X])
    (e : PullbackModule R.zp T[k,X] ≃ₗ[R.K] ((τ : k.E₀ →ₐ[ℚ_[p]] ℂ_[p]) → V[k,X,τ]))
    (L : Submodule R.B V[k,X,τ₀]) (hL : L.IsFullLattice R.K) :
    ∃ N : Submodule R.B (PullbackModule R.zp T[k,X]), N.IsFullLattice R.K ∧
      (∀ x, x ∈ N ↔ e x τ₀ ∈ L ∧ ∀ τ, τ ≠ τ₀ → e x τ ∈
        Submodule.span R.B (Set.range (PullbackModule.toBase (k.factor τ) T[k,X]))) ∧
      ∀ (o : k.O) x, x ∈ N → e.symm (fun τ => k.factor τ o • e x τ) ∈ N := by
  classical
  let P (τ : k.E₀ →ₐ[ℚ_[p]] ℂ_[p]) : Submodule R.B V[k,X,τ] :=
    Submodule.span R.B (Set.range (PullbackModule.toBase (k.factor τ) T[k,X]))
  -- Keep the integral generators at every embedding except the selected one.
  let Q := Function.update P τ₀ L
  have hQ (τ) : (Q τ).IsFullLattice R.K := by
    by_cases h : τ = τ₀
    · subst τ
      dsimp only [Q]
      rw [Function.update_self]
      exact hL
    · dsimp only [Q]
      rw [Function.update_of_ne h]
      exact standard_factor_full (K := R.K) (R.inc R.ξ)
        ((R.lift τ).toRingHom.comp k.incl) basis
  obtain ⟨N, hN, hn⟩ := full_product_transport (R.inc R.ξ) e Q hQ
  refine ⟨N, hN, fun x => ?_, fun o x hx => ?_⟩
  · rw [hn]
    constructor
    · intro hx
      exact ⟨by simpa only [Q, Function.update_self] using hx τ₀,
        fun τ h => by simpa only [Q, Function.update_of_ne h, P] using hx τ⟩
    · rintro ⟨h₀, h⟩ τ
      by_cases ht : τ = τ₀
      · subst τ
        simpa only [Q, Function.update_self] using h₀
      · simpa only [Q, Function.update_of_ne ht, P] using h τ ht
  · rw [hn, LinearEquiv.apply_symm_apply]
    intro τ
    exact (Q τ).smul_mem (R.lift τ (k.incl o)) ((hn x).mp hx τ)

end HodgeAssembly

/-- Paper: Complete Theorem IV.2.7.2.1, p. 433. The rank-r local shtuka
with coefficients exists for every edge with the indicated choices.
Deviation: represents the printed one-leg local shtuka over `Spa(C^♭)` and its Hodge–Tate
filtration via the accepted algebraic stand-in `FarguesPair` (a finite free `ℤ_p`-module with a
full `B_dR^+`-period lattice, without constructing the geometric Fargues equivalence). -/
theorem specializeHodge (b : HodgeReduction k X) : Nonempty (HodgeSpecialization b) := by
  obtain ⟨⟨basis⟩, hfinite, hfree, hrank⟩ := integral_specialization_data k X
  obtain ⟨e, he⟩ := specialization_tensor_split k X basis
  obtain ⟨l, hl⟩ := canonical_flag_lift k X
  have hL := rees_full b l hl
  obtain ⟨N, hN, hcomp, hstable⟩ := assembled_lattice basis e _ hL
  exact ⟨⟨⟨hfinite, hfree, N, hN⟩, basis, hrank, e, he, l, hl, hL, hcomp, hstable⟩⟩

section SpanTransport

private theorem mem_map_linearEquiv_iff {A M N : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) (L : Submodule A M) (x : M) :
    e x ∈ L.map e.toLinearMap ↔ x ∈ L := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact e.injective h ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

private theorem mem_span_equiv_iff {A M N I J : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) (s : I ≃ J) (g : I → M) (g' : J → N)
    (h : ∀ i, e (g i) = g' (s i)) (x : M) :
    x ∈ Submodule.span A (Set.range g) ↔ e x ∈ Submodule.span A (Set.range g') := by
  have hr : e '' Set.range g = Set.range g' := by
    rw [← Set.range_comp]
    have he : e ∘ g = g' ∘ s := funext h
    rw [he, s.surjective.range_comp]
  rw [← hr]
  simpa only [Submodule.map_span, LinearEquiv.coe_toLinearMap] using
    (mem_map_linearEquiv_iff e (Submodule.span A (Set.range g)) x).symm

private theorem semilinear_eq_of_generating_subtype {A E M W I : Type*} [CommRing A] [Field E]
    [AddCommGroup M] [Module A M] [AddCommGroup W] [Module E W] {π : A →+* E}
    {L : Submodule A M} (g : I → L)
    (hL : L = Submodule.span A (Set.range fun i => (g i : M)))
    {f f' : L →ₛₗ[π] W} (h : ∀ i, f (g i) = f' (g i)) : f = f' := by
  have hg : Submodule.span A (Set.range g) = ⊤ := by
    apply Submodule.map_injective_of_injective L.subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact hL.symm
  have hs : (⊤ : Submodule A L) ≤ LinearMap.ker (f - f') := by
    rw [← hg]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h i))
  ext x
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hs Submodule.mem_top))

end SpanTransport

section NaturalFiltration

private theorem filtration_mem_equiv_iff {A K E M N W W' : Type*}
    [CommRing A] [CommRing K] [Field E] [Algebra A K]
    [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower A K M]
    [AddCommGroup N] [Module A N] [Module K N] [IsScalarTower A K N]
    [AddCommGroup W] [Module E W] [AddCommGroup W'] [Module E W']
    {π : A →+* E} [RingHomSurjective π]
    {L Λ : Submodule A M} {L' Λ' : Submodule A N}
    (u : M ≃ₗ[K] N) (v : W ≃ₗ[E] W')
    (hL : ∀ x, x ∈ L ↔ u x ∈ L') (hΛ : ∀ x, x ∈ Λ ↔ u x ∈ Λ')
    (ρ : L →ₛₗ[π] W) (ρ' : L' →ₛₗ[π] W')
    (hρ : ∀ x : L, ρ' ⟨u x.val, (hL _).mp x.property⟩ = v (ρ x))
    (z : Kˣ) (n : ℤ) (x : W) :
    x ∈ latticeFiltration z Λ ρ n ↔ v x ∈ latticeFiltration z Λ' ρ' n := by
  simp only [mem_latticeFiltration]
  constructor
  · rintro ⟨y, ⟨s, hs, he⟩, rfl⟩
    refine ⟨⟨u y.val, (hL _).mp y.property⟩, ⟨u s, (hΛ _).mp hs, ?_⟩, hρ y⟩
    rw [← u.map_smul, he]
  · rintro ⟨y, ⟨s, hs, he⟩, hr⟩
    let y₀ : L := ⟨u.symm y, (hL _).mpr ((u.apply_symm_apply y.val).symm ▸ y.property)⟩
    have hy : (⟨u y₀.val, (hL _).mp y₀.property⟩ : L') = y := Subtype.ext (u.apply_symm_apply _)
    refine ⟨y₀, ⟨u.symm s, (hΛ _).mpr ((u.apply_symm_apply s).symm ▸ hs), ?_⟩,
      v.injective ?_⟩
    · rw [← u.symm.map_smul, he]
    · rw [← hρ, hy, hr]

private theorem hodgeFiltration_natural {Y : Shtuka G (𝓞 F) r} (e : ShtukaEquiv X Y)
    (b : HodgeReduction k X) (b' : HodgeReduction k Y) (n : ℤ) (x : W[k,X]) :
    x ∈ b.fil n ↔
      PullbackModule.mapEquiv ιₛ[k] (PullbackModule.mapEquiv k.specialize e.toLinearEquiv) x ∈
        b'.fil n := by
  let f := globalToPuncturedDisc G v w (𝓞 F) j
  let f' := globalToPuncturedDisc G v w (𝓞 F) (j + 1)
  let u := PullbackModule.mapEquiv fⱼ (PullbackModule.mapEquiv f e.toLinearEquiv)
  let u' := PullbackModule.mapEquiv f' e.toLinearEquiv
  let v₀ := PullbackModule.mapEquiv ιₛ[k] (PullbackModule.mapEquiv k.specialize e.toLinearEquiv)
  let L := frobAmbientLattice X U.hw j
  let L' := frobAmbientLattice Y U.hw j
  have hL (m) : m ∈ L ↔ u m ∈ L' := by
    dsimp only [L, L']
    rw [frobAmbientLattice_span (U := U), frobAmbientLattice_span (U := U)]
    exact mem_span_equiv_iff (u.restrictScalars P⁺) e.toLinearEquiv.toEquiv _ _
      (fun i => by
        simp only [LinearEquiv.restrictScalars_apply, LinearEquiv.coe_toEquiv, u, f,
          PullbackModule.mapEquiv_tmul]) m
  have hΛ (m) : m ∈ comparisonLattice X U.hw j ↔ u m ∈ comparisonLattice Y U.hw j := by
    change X.edge v w U.hw j m ∈ ambientLattice X v w (j + 1) ↔
      Y.edge v w U.hw j (u m) ∈ ambientLattice Y v w (j + 1)
    have hc : Y.edge v w U.hw j (u m) = u' (X.edge v w U.hw j m) := by
      change (Y.edge v w U.hw j).toLinearMap (u.toLinearMap m) =
        u'.toLinearMap ((X.edge v w U.hw j).toLinearMap m)
      simp only [u, u', f, f', PullbackModule.mapEquiv_toLinearMap]
      exact LinearMap.congr_fun (e.comm v w U.hw j) m
    rw [hc, ambientLattice, ambientLattice]
    exact mem_span_equiv_iff (u'.restrictScalars P⁺) e.toLinearEquiv.toEquiv _ _
      (fun i => by
        simp only [LinearEquiv.restrictScalars_apply, LinearEquiv.coe_toEquiv, u', f',
          PullbackModule.toBase_apply,
          PullbackModule.mapEquiv_tmul]) _
  let uL := ((u.toLinearMap.restrictScalars P⁺).comp L.subtype).codRestrict L'
    (fun m => (hL _).mp m.property)
  let gen (m : X.carrier) := (b.generators m).choose
  have hg (m : X.carrier) := (b.generators m).choose_spec
  have hg' (m : Y.carrier) := (b'.generators m).choose_spec
  have hspan : L = Submodule.span P⁺ (Set.range fun m => (gen m).val) := by
    exact (frobAmbientLattice_span (U := U) (j := j) X).trans
      (congrArg (fun g => Submodule.span P⁺ (Set.range g)) (funext fun m => (hg m).1.symm))
  have hred : b'.ρ.comp uL = v₀.toLinearMap.comp b.ρ := by
    apply semilinear_eq_of_generating_subtype gen hspan
    intro m
    change b'.ρ (uL (gen m)) = v₀ (b.ρ (gen m))
    have he : uL (gen m) = (b'.generators (e.toLinearEquiv m)).choose := by
      apply Subtype.ext
      change u (gen m).val = _
      rw [(hg m).1, (hg' (e.toLinearEquiv m)).1]
      simp only [u, f, PullbackModule.mapEquiv_tmul]
    rw [he, (hg' (e.toLinearEquiv m)).2, (hg m).2]
    simp only [v₀, PullbackModule.mapEquiv_tmul]
  exact filtration_mem_equiv_iff u v₀ hL hΛ b.ρ b'.ρ (LinearMap.congr_fun hred) zᵤ n x

end NaturalFiltration

section NaturalComponents

private theorem rees_mem_equiv_iff {A K E M N W W' : Type*} [CommRing A] [CommRing K] [Field E]
    [Algebra A K] [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower A K M]
    [AddCommGroup N] [Module A N] [Module K N] [IsScalarTower A K N]
    [AddCommGroup W] [Module E W] [AddCommGroup W'] [Module E W'] {ι : E →+* K}
    (u : M ≃ₗ[K] N) (v : W ≃ₗ[E] W') (l : W →ₛₗ[ι] M) (l' : W' →ₛₗ[ι] N)
    (h : ∀ x, u (l x) = l' (v x)) (F : ℤ → Submodule E W) (F' : ℤ → Submodule E W')
    (hF : ∀ a x, x ∈ F a ↔ v x ∈ F' a) (s : ℤ → K) (x : M) :
    (x ∈ ⨆ a, Submodule.span A ((fun y => s a • l y) '' (F a : Set W))) ↔
      (u x ∈ ⨆ a, Submodule.span A ((fun y => s a • l' y) '' (F' a : Set W'))) := by
  let uA := u.restrictScalars A
  have hm (a : ℤ) :
      uA '' ((fun y => s a • l y) '' (F a : Set W)) =
        (fun y => s a • l' y) '' (F' a : Set W') := by
    rw [Set.image_image]
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨v w, (hF a w).mp hw, by
        simp only [uA, LinearEquiv.restrictScalars_apply, u.map_smul, h]⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨v.symm w, (hF a _).mpr ((v.apply_symm_apply w).symm ▸ hw), by
        simp only [uA, LinearEquiv.restrictScalars_apply, u.map_smul, h,
          v.apply_symm_apply]⟩
  have hmap :
      (⨆ a, Submodule.span A ((fun y => s a • l y) '' (F a : Set W))).map uA.toLinearMap =
        ⨆ a, Submodule.span A ((fun y => s a • l' y) '' (F' a : Set W')) := by
    rw [Submodule.map_iSup]
    simp only [Submodule.map_span, LinearEquiv.coe_toLinearMap, hm]
  rw [← hmap]
  exact (mem_map_linearEquiv_iff uA _ x).symm

private theorem split_natural {Y : Shtuka G (𝓞 F) r} (e : ShtukaEquiv X Y)
    {b : HodgeReduction k X} {b' : HodgeReduction k Y}
    (S : HodgeSpecialization b) (S' : HodgeSpecialization b')
    (x : PullbackModule R.zp T[k,X]) (τ : k.E₀ →ₐ[ℚ_[p]] ℂ_[p]) :
    S'.split (PullbackModule.mapEquiv R.zp
        ((PullbackModule.mapEquiv k.specialize e.toLinearEquiv).restrictScalars ℤ_[p]) x) τ =
      PullbackModule.mapEquiv (k.factor τ)
      (PullbackModule.mapEquiv k.specialize e.toLinearEquiv) (S.split x τ) := by
  induction x using PullbackModule.inductionOn with
  | tmul s t =>
    rw [PullbackModule.mapEquiv_tmul, S'.split_tmul, S.split_tmul, PullbackModule.mapEquiv_tmul,
      LinearEquiv.restrictScalars_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

private theorem lift_natural {Y : Shtuka G (𝓞 F) r} (e : ShtukaEquiv X Y)
    {b : HodgeReduction k X} {b' : HodgeReduction k Y}
    (S : HodgeSpecialization b) (S' : HodgeSpecialization b') (x : W[k,X]) :
    PullbackModule.mapEquiv (k.factor τ₀) (PullbackModule.mapEquiv k.specialize e.toLinearEquiv)
        (S.lift x) =
      S'.lift (PullbackModule.mapEquiv ιₛ[k] (PullbackModule.mapEquiv k.specialize e.toLinearEquiv)
        x) := by
  induction x using PullbackModule.inductionOn with
  | tmul s t => rw [S.lift_tmul, PullbackModule.mapEquiv_tmul, PullbackModule.mapEquiv_tmul, S'.lift_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

end NaturalComponents

/-- Paper: Complete Theorem IV.2.7.2.1, p. 433. The isomorphism on T induced
by an isomorphism of shtukas carries the entire direct sum to the new one.
Uniqueness on pure tensors gives the identity and composition laws.
Deviation: represents the printed one-leg local shtuka over `Spa(C^♭)` and its Hodge–Tate
filtration via the accepted algebraic stand-in `FarguesPair` (a finite free `ℤ_p`-module with a
full `B_dR^+`-period lattice, without constructing the geometric Fargues equivalence). -/
theorem specializeHodge_natural {Y : Shtuka G (𝓞 F) r} (e : ShtukaEquiv X Y)
    {b : HodgeReduction k X} {b' : HodgeReduction k Y}
    (S : HodgeSpecialization b) (S' : HodgeSpecialization b') :
    ∃! f : PullbackModule R.zp T[k,X] ≃ₗ[R.K] PullbackModule R.zp T[k,Y],
      (∀ s t, f (PullbackModule.tmul R.zp s t) =
        PullbackModule.tmul R.zp s (PullbackModule.mapEquiv k.specialize e.toLinearEquiv t)) ∧
      ∀ x, x ∈ S.pair.Ξ ↔ f x ∈ S'.pair.Ξ := by
  let u := PullbackModule.mapEquiv k.specialize e.toLinearEquiv
  let f := PullbackModule.mapEquiv R.zp (u.restrictScalars ℤ_[p])
  have hf (s : R.K) (t : T[k,X]) :
      f (PullbackModule.tmul R.zp s t) = PullbackModule.tmul R.zp s (u t) :=
    by
      simpa only [LinearEquiv.restrictScalars_apply] using
        PullbackModule.mapEquiv_tmul R.zp (u.restrictScalars ℤ_[p]) s t
  refine ⟨f, ⟨hf, ?_⟩, ?_⟩
  · intro x
    rw [S.components, S'.components]
    simp only [f, u, split_natural e S S']
    apply and_congr
    · exact rees_mem_equiv_iff (PullbackModule.mapEquiv (k.factor τ₀) u)
        (PullbackModule.mapEquiv ιₛ[k] u) S.lift S'.lift (lift_natural e S S')
        b.fil b'.fil (hodgeFiltration_natural e b b')
        (fun a => (algebraMap R.B R.K (R.inc R.ξ)) ^ (-a)) (S.split x τ₀)
    · refine forall_congr' fun τ => imp_congr_right fun _ => ?_
      exact mem_span_equiv_iff ((PullbackModule.mapEquiv (k.factor τ) u).restrictScalars R.B)
        u.toEquiv _ _ (fun t => by
          simp only [LinearEquiv.restrictScalars_apply, LinearEquiv.coe_toEquiv, PullbackModule.toBase_apply,
            PullbackModule.mapEquiv_tmul]) _
  · rintro g ⟨hg, _⟩
    apply LinearEquiv.toLinearMap_injective
    apply PullbackModule.semilinear_ext
    intro t
    exact (hg 1 t).trans (hf 1 t).symm


section RankTwo

variable {O K E : Type*} [CommRing O] [CommRing K] [Field E] [Algebra O K]
    {π : O →+* E} [RingHomSurjective π] {L : Submodule O (K × K)}
local notation "ιₒ" => algebraMap O K

/-- Paper: Complete IV.2.7.2, p. 433. The two generators in coordinates,
with c any integral lift of the residue parameter. -/
@[expose] def poleTwoLattice (z : Kˣ) (c : O) : Submodule O (K × K) :=
  Submodule.span O {((↑z⁻¹ : K) ^ 2, ιₒ c * ↑z⁻¹), (0, 1)}

/-- Paper: Complete IV.2.7.2, p. 434. Equality forces equality of the
residues, by multiplying the second coordinate by z and reducing. -/
theorem poleTwo_distinct (z : Kˣ) (hι : Function.Injective ιₒ) (t : O)
    (ht : ιₒ t = (z : K)) (hπ : π t = 0) {c c' : O} (hne : π c ≠ π c') :
    poleTwoLattice z c ≠ poleTwoLattice z c' := by
  intro h
  have hm : ((↑z⁻¹ : K) ^ 2, ιₒ c * ↑z⁻¹) ∈ poleTwoLattice z c' :=
    h ▸ Submodule.subset_span (Set.mem_insert _ _)
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hm
  have ha := congrArg Prod.fst hab
  have hb := congrArg Prod.snd hab
  simp only [Prod.fst_add, Prod.smul_fst] at ha
  simp only [Algebra.smul_def, mul_zero, add_zero] at ha
  have ha' : ιₒ a = 1 :=
    ((z⁻¹.isUnit.pow 2).mul_left_inj).mp (ha.trans (one_mul _).symm)
  simp only [Prod.snd_add, Prod.smul_snd] at hb
  simp only [Algebra.smul_def, ha', one_mul, mul_one] at hb
  have he : c' + b * t = c := by
    apply hι
    rw [map_add, map_mul, ht]
    simpa only [add_mul, mul_assoc, Units.inv_mul, mul_one] using
      congrArg (fun y => y * (z : K)) hb
  apply hne
  rw [← he, map_add, map_mul, hπ, mul_zero, add_zero]

/-- Paper: Complete IV.2.7.2, p. 434. The choice of integral lift of a
residue parameter makes no difference to the lattice. -/
theorem poleTwo_same_residue (z : Kˣ) (t : O) (ht : ιₒ t = (z : K))
    (hker : RingHom.ker π = Ideal.span {t}) {c c' : O} (e : π c = π c') :
    poleTwoLattice z c = poleTwoLattice z c' := by
  suffices h : ∀ a b : O, π a = π b → poleTwoLattice z a ≤ poleTwoLattice z b from
    le_antisymm (h c c' e) (h c' c e.symm)
  intro a b hab
  have hd : a - b ∈ RingHom.ker π := by rw [RingHom.mem_ker, map_sub, hab, sub_self]
  rw [hker, Ideal.mem_span_singleton] at hd
  obtain ⟨r, hr⟩ := hd
  apply Submodule.span_le.mpr
  rintro x (rfl | hx)
  · apply Submodule.mem_span_pair.mpr
    refine ⟨1, r, ?_⟩
    have ha : a = b + r * t := by rw [mul_comm, ← hr, add_sub_cancel]
    rw [one_smul, ha, map_add, map_mul, ht]
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    simp only [Algebra.smul_def, mul_zero, add_zero, add_mul, mul_assoc, Units.mul_inv,
      mul_one, and_self]
  · exact Submodule.subset_span (Set.mem_insert_of_mem _ hx)

/-- Paper: Complete IV.2.7.2, p. 434. Coordinates on the original rank-two
lattice, with its ordinary reduction map. -/
structure StandardPlane (π : O →+* E) (L : Submodule O (K × K)) where
  red : L →ₛₗ[π] E × E
  coords (x : L) : ∃ a b : O, x.val = (ιₒ a, ιₒ b) ∧ red x = (π a, π b)
  lift (a b : O) : ∃ x : L, x.val = (ιₒ a, ιₒ b) ∧ red x = (π a, π b)

private theorem poleTwo_le (z : Kˣ) (t : O) (ht : ιₒ t = (z : K)) (hπ : π t = 0)
    (S : StandardPlane π L) (c c' : O) (n : ℤ) :
    latticeFiltration z (poleTwoLattice z c) S.red n ≤
      latticeFiltration z (poleTwoLattice z c') S.red n := by
  intro x hx
  obtain ⟨y, ⟨u, hu, hy⟩, rfl⟩ := (mem_latticeFiltration _ _ _ _ _).mp hx
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hu
  obtain ⟨s, r, hsr, hr⟩ := S.coords y
  obtain ⟨y', hy', hr'⟩ := S.lift s (r + (c' - c) * t * s)
  rw [mem_latticeFiltration]
  refine ⟨y', ⟨_, Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩, ?_⟩, ?_⟩
  · rw [hsr] at hy
    rw [hy', map_add, map_mul, map_mul, map_sub, ht]
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at hy ⊢
    simp only [smul_eq_mul, Algebra.smul_def, mul_zero, add_zero, mul_one] at hy ⊢
    refine ⟨hy.1, ?_⟩
    rw [← hy.2, ← hy.1]
    have hz : (z : K) * (↑z⁻¹ : K) ^ 2 = ↑z⁻¹ := by
      rw [sq, ← mul_assoc, Units.mul_inv, one_mul]
    linear_combination - (↑(z ^ n) : K) * ιₒ a * (ιₒ c' - ιₒ c) * hz
  · rw [hr', hr, map_add, map_mul, map_mul, hπ, mul_zero, zero_mul, add_zero]

/-- Paper: Complete IV.2.7.2, p. 434. All these lattices have the same flag.
The shear taking one to another reduces to the identity. -/
theorem poleTwo_same_filtration (z : Kˣ) (t : O) (ht : ιₒ t = (z : K)) (hπ : π t = 0)
    (S : StandardPlane π L) (c c' : O) (n : ℤ) :
    latticeFiltration z (poleTwoLattice z c) S.red n =
      latticeFiltration z (poleTwoLattice z c') S.red n :=
  le_antisymm (poleTwo_le z t ht hπ S c c' n) (poleTwo_le z t ht hπ S c' c n)

end RankTwo

section RankTwoWitness

private theorem standardPlane_exists {O K E : Type*} [CommRing O] [CommRing K] [Field E]
    [Algebra O K] {π : O →+* E} (hι : Function.Injective (algebraMap O K)) :
    ∃ L : Submodule O (K × K), Nonempty (StandardPlane π L) := by
  let f := (Algebra.linearMap O K).prodMap (Algebra.linearMap O K)
  have hf : Function.Injective f := by
    intro x y h
    exact Prod.ext (hι (congrArg Prod.fst h)) (hι (congrArg Prod.snd h))
  let e := LinearEquiv.ofInjective f hf
  let red : O × O →ₛₗ[π] E × E :=
    { toFun := fun x => (π x.1, π x.2)
      map_add' := fun x y => Prod.ext (map_add π x.1 y.1) (map_add π x.2 y.2)
      map_smul' := fun a x => Prod.ext (map_mul π a x.1) (map_mul π a x.2) }
  refine ⟨LinearMap.range f, ⟨red.comp e.symm.toLinearMap, ?_, ?_⟩⟩
  · intro x
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective x
    exact ⟨a, b, rfl, by
      change red (e.symm (e (a, b))) = (π a, π b)
      rw [e.symm_apply_apply]
      rfl⟩
  · intro a b
    exact ⟨e (a, b), rfl, by
      change red (e.symm (e (a, b))) = (π a, π b)
      rw [e.symm_apply_apply]
      rfl⟩

private theorem poleTwo_full {O K : Type*} [CommRing O] [IsDomain O] [Field K]
    [Algebra O K] [IsFractionRing O K] (z : Kˣ) (c : O) :
    (poleTwoLattice z c).IsFullLattice K := by
  refine { toIsLattice := ?_, span_eq_top := ?_ }
  · exact Submodule.IsLattice.of_fg K
      (Submodule.fg_span ((Set.finite_singleton _).insert _))
  · rw [poleTwoLattice, Submodule.span_span_of_tower]
    apply top_unique
    rintro ⟨a, b⟩ _
    let x := a * (z : K) ^ 2
    refine Submodule.mem_span_pair.mpr ⟨x, b - x * (algebraMap O K c * ↑z⁻¹), ?_⟩
    have hz : (z : K) ^ 2 * (↑z⁻¹ : K) ^ 2 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero, x,
        mul_assoc, hz, mul_one]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, add_sub_cancel]

end RankTwoWitness

/-- Paper: Complete IV.2.7.2, p. 434. Non-vacuity of the counterexample on
the given disc with parameters zero and one, including fullness. -/
theorem poleTwo_witness (k : DiscFields d j) :
    ∃ (L : Submodule P⁺ (P∘ × P∘)) (S : StandardPlane k.red L),
      Function.Injective (algebraMap P⁺ P∘) ∧ k.red z₊ = 0 ∧
      (∀ c : P⁺, (poleTwoLattice zᵤ c).IsFullLattice P∘) ∧
      poleTwoLattice zᵤ (0 : P⁺) ≠ poleTwoLattice zᵤ (1 : P⁺) ∧
      ∀ n, latticeFiltration zᵤ (poleTwoLattice zᵤ 0) S.red n =
        latticeFiltration zᵤ (poleTwoLattice zᵤ 1) S.red n := by
  have := divisionDisc_isDomain G U.hw (j + 1)
  let := puncturedDivisionDiscField G U.hw (j + 1)
  have := puncturedDivisionDisc_isFractionRing G U.hw (j + 1)
  have hinj : Function.Injective (algebraMap P⁺ P∘) := IsFractionRing.injective _ _
  obtain ⟨L, ⟨S⟩⟩ := standardPlane_exists (π := k.red) hinj
  have hz : (algebraMap P⁺ P∘) z₊ = (zᵤ : P∘) := (IsUnit.unit_spec _).symm
  have hr : k.red z₊ = 0 := by
    apply RingHom.mem_ker.mp
    rw [k.kernel]
    exact Ideal.subset_span (Set.mem_singleton _)
  refine ⟨L, S, hinj, hr, poleTwo_full zᵤ, ?_, poleTwo_same_filtration zᵤ z₊ hz hr S 0 1⟩
  apply poleTwo_distinct zᵤ hinj z₊ hz hr
  rw [map_zero, map_one]
  exact zero_ne_one

section FirstTwist

private theorem pullback_line_basis {S A L : Type*} [CommRing S] [CommRing A]
    [AddCommGroup L] [Module A L] (f : S →+* A) (e : PullbackModule f S ≃ₗ[A] L) :
    ∃ b : Module.Basis (Fin 1) A L, ∀ i, b i = e (PullbackModule.tmul f 1 (1 : S)) := by
  refine ⟨(Module.Basis.singleton (Fin 1) A).map ((PullbackModule.selfEquiv f).symm.trans e),
    fun i => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.singleton_apply, LinearEquiv.trans_apply,
    PullbackModule.selfEquiv_symm_apply]

private theorem first_twist_edge (hw : w.asIdeal.LiesOver v.asIdeal) :
    let X := (firstFactorTwistAdicLine G (𝓞 F) v w hw).toShtuka
    let m : X.carrier := (1 : GlobalDisc F H (𝓞 F))
    let z := algebraMap (DivisionDisc G v w (𝓞 F) 1) (PuncturedDivisionDisc G v w (𝓞 F) 1)
      (divisionFactorDisc G v w (𝓞 F) 1)
    X.edge v w hw 0 (PullbackModule.tmul (puncturedDiscFrob G (𝓞 F) (canonicalLocalGround g hw) 0)
      1 (PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) 0) 1 m)) =
      z • PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) 1) 1 m := by
  dsimp only
  let s := canonicalLocalGround g hw
  let ρ := algebraMap (LocalDisc F H w (𝓞 F)) (AdicLocalRing G v w (𝓞 F))
  let α : PullbackModule (legMap G s (𝓞 F) ρ 1) (GlobalDisc F H (𝓞 F))
      ≃ₗ[AdicLocalRing G v w (𝓞 F)]
      PullbackModule (legMap G s (𝓞 F) ρ 0) (GlobalDisc F H (𝓞 F)) :=
    (firstFactorTwistAdicLine G (𝓞 F) v w hw).adicComp v w hw
  refine (restrictAdicComparison_tmul G (𝓞 F) s α 0 1 1 (1 : GlobalDisc F H (𝓞 F))).trans ?_
  refine Eq.trans ?_ (PullbackModule.smul_tmul (globalToPuncturedDisc G v w (𝓞 F) 1)
    (algebraMap (DivisionDisc G v w (𝓞 F) 1) (PuncturedDivisionDisc G v w (𝓞 F) 1)
      (divisionFactorDisc G v w (𝓞 F) 1)) 1 (1 : GlobalDisc F H (𝓞 F))).symm
  dsimp only [α, firstFactorTwistAdicLine]
  rw [ite_eq_left (show v = v ∧ w = w from ⟨rfl, rfl⟩)]
  dsimp only [s, ρ]
  simp only [LinearEquiv.trans_apply, PullbackModule.selfEquiv_tmul, map_one, mul_one,
    LinearEquiv.smulOfUnit, DistribMulAction.toLinearEquiv_apply, Units.smul_def, smul_eq_mul,
    IsUnit.unit_spec, PullbackModule.selfEquiv_symm_apply, PullbackModule.compEquiv_tmul,
    one_mul, PullbackModule.congr_tmul]
  exact congrArg (fun q => PullbackModule.tmul (globalToPuncturedDisc G v w (𝓞 F) 1)
    q (1 : GlobalDisc F H (𝓞 F))) (RingHom.congr_fun
      (adicToPuncturedDisc_comp_algebraMap G (𝓞 F) hw 0) (familyDivisionFactor G v w (𝓞 F) 1))

private theorem first_twist_hodge_type (U : DivisionTower G v w p) :
    let X := (firstFactorTwistAdicLine G (𝓞 F) v w U.hw).toShtuka
    ∀ i, hodgeType X U.hw 0 i = 1 := by
  dsimp only
  let X := (firstFactorTwistAdicLine G (𝓞 F) v w U.hw).toShtuka
  let f := (divisionDiscFrob G (𝓞 F) (canonicalLocalGround g U.hw) 0).comp
    (globalToDivisionDisc G v w (𝓞 F) 0)
  obtain ⟨e, he⟩ := frobAmbientLattice_equiv_at_edge (U := U) (j := 0) X
  obtain ⟨d, hd⟩ := ambientLattice_equiv X U.hw 1
  obtain ⟨a, ha⟩ := pullback_line_basis f e
  obtain ⟨b, hb⟩ := pullback_line_basis (globalToDivisionDisc G v w (𝓞 F) 1) d
  let m : X.carrier := (1 : GlobalDisc F H (𝓞 F))
  suffices h : hodgeType X U.hw 0 = fun _ => 1 from fun i => congrFun h i
  refine (existsUnique_hodgeType X U.hw 0).unique (hodgeType_spec X U.hw 0)
    ⟨fun _ _ _ => le_rfl, a, b, fun i => ?_⟩
  have ha' := (congrArg Subtype.val (ha i)).trans (he m)
  have hb' := (congrArg Subtype.val (hb i)).trans (hd 1 m)
  rw [map_one, one_smul] at hb'
  rw [ha', hb', zpow_one, Units.smul_def, IsUnit.unit_spec]
  exact first_twist_edge (G := G) U.hw

end FirstTwist

/-- Paper: Complete Theorem IV.2.7.2.1, p. 433. The first-factor twist
gives a nonzero minuscule example with an actual jump at one. -/
theorem hodge_specialization_witness (d : DiscPeriods J) :
    let X := (firstFactorTwistAdicLine G (𝓞 F) v w U.hw).toShtuka
    ∃ (k : DiscFields d 0) (b : HodgeReduction k X) (S : HodgeSpecialization b),
      Nonempty (ShtukaEquiv X X) ∧ (∀ i, hodgeType X U.hw 0 i = 1) ∧
      b.fil 1 ≠ ⊥ ∧ b.fil 2 = ⊥ ∧ S.pair.Ξ ≠ ⊥ := by
  dsimp only
  let X := (firstFactorTwistAdicLine G (𝓞 F) v w U.hw).toShtuka
  obtain ⟨k⟩ := discFields_exist d 0
  obtain ⟨b⟩ := hodgeReduction_exists k X
  obtain ⟨S⟩ := specializeHodge b
  have ht : ∀ i, hodgeType X U.hw 0 i = 1 := first_twist_hodge_type U
  obtain ⟨e, he⟩ := hodge_jumps b
  refine ⟨k, b, S, ⟨ShtukaEquiv.refl X⟩, ht, ?_, ?_, ?_⟩
  · intro h
    have hmem : e 0 ∈ b.fil 1 := by
      rw [he]
      exact Submodule.subset_span ⟨0, by simp only [Set.mem_ofPred_eq, ht, le_refl], rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    exact e.ne_zero 0 hmem
  · rw [he]
    simp only [ht, Int.reduceLE, Set.ofPred_false, Set.image_empty, Submodule.span_empty]
  · intro h
    let τ := k.ι.comp k.step
    let eV (η : k.E₀ →ₐ[ℚ_[p]] ℂ_[p]) : V[k,X,η] ≃ₗ[R.K] R.K :=
      (PullbackModule.compEquiv k.specialize (k.factor η) (GlobalDisc F H (𝓞 F))).trans
        (PullbackModule.selfEquiv _)
    let x := S.split.symm (fun η => (eV η).symm 1)
    have hx : x ≠ 0 := by
      intro hzero
      have hτ := congrArg (fun y => eV τ (S.split y τ)) hzero
      exact one_ne_zero (by
        simpa only [x, LinearEquiv.apply_symm_apply, map_zero, Pi.zero_apply] using hτ)
    have hspan := S.pair.full.span_eq_top
    rw [h, Submodule.bot_coe, Submodule.span_zero_singleton] at hspan
    have hm : x ∈ (⊥ : Submodule R.K _) := hspan.symm ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hm
    exact hx hm

end Masullo.PartIV.Shtukas
