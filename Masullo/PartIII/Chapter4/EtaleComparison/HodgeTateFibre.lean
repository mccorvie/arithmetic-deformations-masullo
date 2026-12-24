module

public import Masullo.PartIII.Chapter4.DeformedDeRham
public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre_Descent
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Etale.Basic
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Bockstein
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.Flat.AdicComplete
import TauCeti.RingTheory.PowerSeries.Adic.Complete
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre_Imports

/-! Complete, Part III, Chapter 4, §III.4.4.1 ("The integral Hodge–Tate fibre"), pp. 335–337.

Equation (III.4.4.1.1): the localization `S° = S_{(w,h)}` of the global formal disc at the
prime `(w, h)`, the integral Hodge–Tate fibre `O = S°/(t)` with `t = d_{v,1} = Φ_v(h)/h`, and
the Frobenius-twisted chart `R' = R ⊗_{B,σ_v} O`.

Equation (III.4.4.1.2), p. 336: the flat affine group `𝒰` over `O` with coordinate algebra
`𝒪(𝒰) = ⊕_{n ≥ 0} O · z^n/ϖ^{w_Q(n)} ⊆ O[1/p, z]` and primitive coordinate `z`, together
with the normalized bar complex of the classifying stack `B𝒰^l` of `l` copies of `𝒰`.

Theorem III.4.4.1.1 (integral Hodge–Tate comparison in an étale chart), p. 336.

Standing hypotheses are passed explicitly: `g : Ground F H`, `c : CoherentGenerators g`,
`M : IntegralModel c`, a place `w ∣ v` through `hw` and `s : LocalGround g v w`, and a
uniformizer `ϖ` of `L = F_v` with `hϖ : Irreducible ϖ`
(`CONVENTIONS.md`, `STANDING_HYPOTHESES.md`).

The structure `HodgeTateBar` records the same data as `Masullo.PartIV.Shtukas.HTBar`
(Complete IV.2.5.2 (3), p. 424), which Part IV uses as the chart-level input of this theorem;
Part III cannot import Part IV, so the two declarations are kept in step by hand. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open Masullo.ADII.Scholze
open scoped TensorProduct Simplicial

section IntegralHodgeTateFibre

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "Sdisc" => PowerSeries (𝓞 H)

/-! ### (III.4.4.1.1): the localized disc `S° = S_{(w,h)}` and the fibre `O = S°/(t)` -/

/-- Paper: Complete (III.4.4.1.1), p. 335. The multiplicative set `S ∖ (w, h)` of the prime
`(w, h)` of `S = B⟦h⟧`, realized as the preimage of `B ∖ w` under the constant coefficient:
a power series lies outside `(w, h)` exactly when its constant term lies outside `w`. -/
@[expose] def discUnitMonoid (w : HeightOneSpectrum (𝓞 H)) : Submonoid Sdisc :=
  letI := w.isPrime
  Submonoid.comap (PowerSeries.constantCoeff (R := 𝓞 H)) w.asIdeal.primeCompl

/-- Paper: Complete (III.4.4.1.1), p. 335. `discUnitMonoid w` is the set-theoretic complement of
the ideal `(w, h) = idealWH w` of `S = B⟦h⟧`, which is maximal, being the kernel of
`S → B → B/w`. -/
theorem discUnitMonoid_eq_compl_idealWH (w : HeightOneSpectrum (𝓞 H)) :
    (discUnitMonoid (H := H) w : Set Sdisc) = ((idealWH w : Ideal Sdisc) : Set Sdisc)ᶜ ∧
      (idealWH (H := H) w).IsMaximal := by
  have hmax : w.asIdeal.IsMaximal := w.isMaximal
  have key : idealWH (H := H) w = w.asIdeal.comap (PowerSeries.constantCoeff (R := 𝓞 H)) := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap]
        intro x hx
        simpa using hx
      · rw [Ideal.span_le]
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        simp
    · intro f hf
      have hf' : PowerSeries.constantCoeff f ∈ w.asIdeal := hf
      have : f = PowerSeries.C (PowerSeries.constantCoeff f) + PowerSeries.X * PowerSeries.mk (fun n => PowerSeries.coeff (n+1) f) := by
        ext n
        cases n <;> simp [PowerSeries.coeff_succ_X_mul]
      rw [this]
      refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf')) (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
  refine ⟨?_, ?_⟩
  · ext f
    rw [key]
    simp [discUnitMonoid]
  · rw [key]
    exact Ideal.comap_isMaximal_of_surjective _ (fun b => ⟨PowerSeries.C b, by simp⟩)


/-- Paper: Complete (III.4.4.1.1), p. 335. The localized formal disc `S° = S_{(w,h)}`, the
localization of `S = B⟦h⟧` at the prime `(w, h)`. -/
@[expose] def htLocalizedDisc (w : HeightOneSpectrum (𝓞 H)) : Type :=
  Localization (discUnitMonoid (H := H) w)

instance instCommRingHtLocalizedDisc (w : HeightOneSpectrum (𝓞 H)) :
    CommRing (htLocalizedDisc (H := H) w) :=
  inferInstanceAs (CommRing (Localization (discUnitMonoid (H := H) w)))

instance instAlgebraSHtLocalizedDisc (w : HeightOneSpectrum (𝓞 H)) :
    Algebra Sdisc (htLocalizedDisc (H := H) w) :=
  inferInstanceAs (Algebra Sdisc (Localization (discUnitMonoid (H := H) w)))

instance instIsLocalizationHtLocalizedDisc (w : HeightOneSpectrum (𝓞 H)) :
    IsLocalization (discUnitMonoid (H := H) w) (htLocalizedDisc (H := H) w) :=
  inferInstanceAs (IsLocalization (discUnitMonoid (H := H) w)
    (Localization (discUnitMonoid (H := H) w)))

/-- Paper: Complete (III.4.4.1.1), p. 335. The ideal `(t) = (d_{v,1})` of `S° = S_{(w,h)}`
generated by the first division factor `t = Φ_v(h)/h`. -/
@[expose] def htFibreIdeal (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) :
    Ideal (htLocalizedDisc (H := H) w) :=
  Ideal.span {algebraMap Sdisc (htLocalizedDisc (H := H) w) (M.divisionFactor v 1)}

/-- Paper: Complete (III.4.4.1.1), p. 335. The integral Hodge–Tate fibre `O = S°/(t)`:
first localize `S = B⟦h⟧` at `(w, h)`, then divide by `t = d_{v,1}`. We do *not* invert `p`,
which is what distinguishes this fibre from the rational comparison of Theorem III.4.2.2.1. -/
@[expose] def htFibreRing (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) : Type :=
  htLocalizedDisc (H := H) w ⧸ htFibreIdeal M v w

instance instCommRingHtFibreRing (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) :
    CommRing (htFibreRing M v w) :=
  inferInstanceAs (CommRing (htLocalizedDisc (H := H) w ⧸ htFibreIdeal M v w))

instance instAlgebraLocHtFibreRing (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) :
    Algebra (htLocalizedDisc (H := H) w) (htFibreRing M v w) :=
  inferInstanceAs (Algebra (htLocalizedDisc (H := H) w)
    (htLocalizedDisc (H := H) w ⧸ htFibreIdeal M v w))

/-- Paper: Complete (III.4.4.1.1), p. 335. The structural map `S = B⟦h⟧ → S° → O`. -/
@[expose] def toHtFibreRing (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) :
    Sdisc →+* htFibreRing M v w :=
  (algebraMap (htLocalizedDisc (H := H) w) (htFibreRing M v w)).comp
    (algebraMap Sdisc (htLocalizedDisc (H := H) w))

/-- Paper: Complete (III.4.4.1.1), p. 335. `t` dies in the Hodge–Tate fibre. -/
theorem toHtFibreRing_divisionFactor (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) :
    toHtFibreRing M v w (M.divisionFactor v 1) = 0 := by
  have hmk : Ideal.Quotient.mk (htFibreIdeal M v w)
      (algebraMap Sdisc (htLocalizedDisc (H := H) w) (M.divisionFactor v 1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  exact hmk

/-- Paper: Complete (III.4.4.1.1), p. 335. The uniformizer used in (III.4.4.1.2).

Deviation: the paper scales the divided basis of `𝒪(𝒰)` by powers of a uniformizer `ϖ` of
`L = F_v`, which lives in `𝒪_{F_v}` and not in `S = B⟦h⟧`. We scale instead by the global
coherent generator `π_v = c.pi v ∈ B`. Because `H_w / F_v` is unramified, `π_v` and `ϖ` have
the same normalized valuation in `V_w` (Complete III.4.1.1, p. 304; see
`localUniformizer_span_eq_pi` below), so they differ by a unit of `V_w` and the two scalings
define the same lattice. -/
@[expose] def htFibreUniformizer (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) :
    htFibreRing M v w :=
  toHtFibreRing M v w (PowerSeries.C (c.pi v))

section ecA_uniformizerHelpers

private theorem ecA_piVal {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (s : LocalGround g v w) :
    w.intValuation (c.pi v) = WithZero.exp (-1 : ℤ) := by
  have hne : c.pi v ≠ 0 := by
    intro h
    have := c.generates v
    rw [h, Ideal.span_singleton_zero] at this
    exact Ideal.map_ne_bot_of_ne_bot v.ne_bot this.symm
  let := s.liesOver
  let := g.unramified w
  rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity w hne, c.generates v]
  have hmap : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot v.ne_bot
  have h := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (p := v.asIdeal) (q := w.asIdeal) hmap
  rw [← h, Ideal.ramificationIdx_eq_one]
  simp

end ecA_uniformizerHelpers

/-- Paper: Complete III.4.1.1, p. 304, and (III.4.4.1.2), p. 336. The coherent generator `π_v`
and any uniformizer `ϖ` of `L = F_v` generate the same ideal of `V_w = 𝒪_{H_w}`: both are
uniformizers, because `t(0) = π_v` and `H_w / F_v` is unramified. -/
theorem localUniformizer_span_eq_pi {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ) :
    Ideal.span {algebraMap (𝓞 H) (w.adicCompletionIntegers H) (c.pi v)} =
      Ideal.span {s.intMap ϖ} := by
  rw [localUniformizer_span_eq_maximalIdeal s ϖ hϖ]
  have hval : Valued.v ((algebraMap (𝓞 H) (w.adicCompletionIntegers H) (c.pi v) :
      w.adicCompletionIntegers H) : w.adicCompletion H) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap,
      ecA_piVal (c := c) s]
  exact (Valuation.IsUniformizer.is_generator (TauCeti.isUniformizer_adicCompletion_iff.mpr hval)).symm

section ecA_localHelpers

private theorem ecA_isLocAtPrime (w : HeightOneSpectrum (𝓞 H)) :
    @IsLocalization.AtPrime (PowerSeries (𝓞 H)) _ (htLocalizedDisc (H := H) w) _ _
      (idealWH (H := H) w) (discUnitMonoid_eq_compl_idealWH (H := H) w).2.isPrime := by
  have h := discUnitMonoid_eq_compl_idealWH (H := H) w
  have heq : discUnitMonoid (H := H) w =
      @Ideal.primeCompl _ _ (idealWH (H := H) w) h.2.isPrime :=
    Submonoid.ext fun x => by
      have := Set.ext_iff.mp h.1 x
      simpa using this
  unfold IsLocalization.AtPrime
  rw [← heq]
  infer_instance

private theorem ecA_locDisc_isLocalRing (w : HeightOneSpectrum (𝓞 H)) :
    IsLocalRing (htLocalizedDisc (H := H) w) := by
  have h := discUnitMonoid_eq_compl_idealWH (H := H) w
  have := h.2.isPrime
  have := ecA_isLocAtPrime (H := H) w
  exact IsLocalization.AtPrime.isLocalRing (htLocalizedDisc (H := H) w) (idealWH (H := H) w)

private theorem ecA_divisionFactor_one_mem (v : HeightOneSpectrum (𝓞 F)) {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    M.divisionFactor v 1 ∈ idealWH (H := H) w := by
  have hc : (M.divisionFactor v 1).constantCoeff ∈ w.asIdeal := by
    rw [show (1:ℕ) = 0 + 1 from rfl, M.divisionFactor_constantCoeff]
    let f := (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ 0)).toAlgHom
    have hf : f.toRingHom.comp (algebraMap (𝓞 F) (𝓞 H)) = algebraMap (𝓞 F) (𝓞 H) :=
      RingHom.ext f.commutes
    have hmem : f.toRingHom (c.pi v) ∈ Ideal.map f.toRingHom (Ideal.span {c.pi v}) :=
      Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
    rw [c.generates v, Ideal.map_map, hf] at hmem
    have hle : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) ≤ w.asIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      exact le_of_eq hw.over
    exact hle hmem
  have : M.divisionFactor v 1 = PowerSeries.C (M.divisionFactor v 1).constantCoeff +
      PowerSeries.X * PowerSeries.mk (fun n => PowerSeries.coeff (n+1) (M.divisionFactor v 1)) := by
    ext n
    cases n <;> simp [PowerSeries.coeff_succ_X_mul]
  rw [this]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hc))
    (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))

end ecA_localHelpers

section sw340_n05_disc

-- Apply the adic flatness criterion modulo X, as in DeformedDeRhamFiltration.FormalSite.
open scoped Pointwise in
private theorem sw340_n05_flatReduction {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (x : R) [Module.Flat (R ⧸ Ideal.span {x}) (T ⧸ (Ideal.span {x}).map (algebraMap R T))] :
    Module.Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x T) := by
  apply Module.Flat.of_linearEquiv (M := T ⧸ (Ideal.span {x}).map (algebraMap R T))
  apply LinearEquiv.extendScalarsOfSurjective (R := R) («S» := R ⧸ Ideal.span {x})
    Ideal.Quotient.mk_surjective
  let J := (Ideal.span {x}).map (algebraMap R T)
  have he : x • (⊤ : Submodule R T) = J.restrictScalars R :=
    (Submodule.ideal_span_singleton_smul x ⊤).symm.trans (Ideal.smul_top_eq_map _)
  exact (Submodule.quotEquivOfEq _ _ he).trans (Submodule.Quotient.restrictScalarsEquiv R J)

private theorem sw340_n05_powerSeriesMap_flat {R T : Type} [CommRing R] [CommRing T]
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
  have := sw340_n05_flatReduction (T := B) (PowerSeries.X : A)
  exact Module.Flat.of_flat_quotSMulTop_of_isAdicComplete hr

private theorem sw340_n05_contract {A L D : Type} [CommRing A] [CommRing L] [CommRing D]
    [Algebra A L] [IsLocalRing L] [IsLocalRing D] (U : Submonoid A) [IsLocalization U L]
    (f : A →+* D) (hf : f.Flat) (hu : ∀ x, IsUnit (f x) ↔ x ∈ U) :
    ∃ φ : L →+* D, (∀ a, φ (algebraMap A L a) = f a) ∧
      IsLocalHom φ ∧ ∀ I : Ideal L, (I.map φ).comap φ = I := by
  have h : ∀ u : U, IsUnit (f u) := fun u => (hu _).mpr u.property
  let φ : L →+* D := IsLocalization.lift h
  have he : ∀ a, φ (algebraMap A L a) = f a := IsLocalization.lift_eq h
  let := f.toAlgebra
  let := φ.toAlgebra
  have : IsScalarTower A L D := IsScalarTower.of_algebraMap_eq fun a => (he a).symm
  have : Module.Flat L D := (Module.flat_iff_of_isLocalization L U D).mpr hf
  have : IsLocalHom φ := by
    constructor
    intro x hx
    obtain ⟨⟨a, u⟩, ha⟩ := IsLocalization.surj U x
    have hh := congrArg φ ha
    dsimp only at ha hh
    rw [map_mul, he, he] at hh
    have ha' := (hu a).mp (hh ▸ hx.mul (h u))
    exact isUnit_of_mul_isUnit_left (ha.symm ▸ IsLocalization.map_units L (⟨a, ha'⟩ : U))
  have : Module.FaithfullyFlat L D := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact ⟨φ, he, inferInstance, fun I => I.comap_map_eq_self_of_faithfullyFlat (B := D)⟩

private theorem sw340_n05_discMap (w : HeightOneSpectrum (𝓞 H)) :
    ∃ φ : htLocalizedDisc (H := H) w →+* PowerSeries (w.adicCompletionIntegers H),
      (∀ x : Sdisc, φ (algebraMap Sdisc _ x) = localDiscMap w x) ∧
      IsLocalHom φ ∧ ∀ I : Ideal (htLocalizedDisc (H := H) w), (I.map φ).comap φ = I := by
  have := ecA_locDisc_isLocalRing (H := H) w
  have hf : (algebraMap (𝓞 H) (w.adicCompletionIntegers H)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  have hu : ∀ x : Sdisc, IsUnit (localDiscMap w x) ↔ x ∈ discUnitMonoid (H := H) w := by
    intro x
    rw [PowerSeries.isUnit_iff_constantCoeff, localDiscMap, PowerSeries.constantCoeff_map]
    exact w.isUnit_algebraMap_adicCompletionIntegers_iff _
  exact sw340_n05_contract (L := htLocalizedDisc (H := H) w)
    (discUnitMonoid w) (localDiscMap w) (sw340_n05_powerSeriesMap_flat hf) hu

private theorem sw340_n05_fibreMap (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) :
    ∃ φ : htLocalizedDisc (H := H) w →+* PowerSeries (w.adicCompletionIntegers H),
      (∀ x : Sdisc, φ (algebraMap Sdisc _ x) = localDiscMap w x) ∧
      (Ideal.span {M.localDivisionFactor v w 1}).comap φ = htFibreIdeal M v w := by
  obtain ⟨φ, he, _, hφ⟩ := sw340_n05_discMap (H := H) w
  refine ⟨φ, he, ?_⟩
  have hm : (htFibreIdeal M v w).map φ = Ideal.span {M.localDivisionFactor v w 1} := by
    rw [htFibreIdeal, Ideal.map_span, Set.image_singleton, he]
    rfl
  rw [← hm, hφ]

end sw340_n05_disc

/-- Paper: Complete (III.4.4.1.1), p. 335. The fibre is an integral domain. -/
theorem htFibreRing_isDomain (v : HeightOneSpectrum (𝓞 F)) {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) : IsDomain (htFibreRing M v w) := by
  obtain ⟨φ, _, hφ⟩ := sw340_n05_fibreMap M v w
  have : (Ideal.span {M.localDivisionFactor v w 1}).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp (localDivisionFactor_quotient_isDomain M hw 1)
  apply (Ideal.Quotient.isDomain_iff_prime (htFibreIdeal M v w)).mpr
  rw [← hφ]
  exact Ideal.IsPrime.comap φ

/-- Paper: Complete (III.4.4.1.1), p. 335. The fibre is local. -/
theorem htFibreRing_isLocalRing (v : HeightOneSpectrum (𝓞 F)) {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) : IsLocalRing (htFibreRing M v w) := by
  have := ecA_locDisc_isLocalRing (H := H) w
  have hP : (idealWH (H := H) w).IsMaximal := (discUnitMonoid_eq_compl_idealWH (H := H) w).2
  have := hP.isPrime
  have := ecA_isLocAtPrime (H := H) w
  have hle : htFibreIdeal M v w ≤ IsLocalRing.maximalIdeal (htLocalizedDisc (H := H) w) := by
    unfold htFibreIdeal
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff]
    intro hu
    have hmax := IsLocalization.AtPrime.to_map_mem_maximal_iff (htLocalizedDisc (H := H) w)
      (idealWH (H := H) w) (M.divisionFactor v 1)
    have := hmax.2 (ecA_divisionFactor_one_mem M v hw)
    exact (IsLocalRing.mem_maximalIdeal _).1 this hu
  have : Nontrivial (htFibreRing M v w) :=
    Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top hle)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk (htFibreIdeal M v w)) Ideal.Quotient.mk_surjective

section w353_14_discQuotient

open PowerSeries IsLocalRing

private theorem w353_14_maximalIdeal {V : Type} [CommRing V] [IsLocalRing V]
    (t : PowerSeries V) (ht : maximalIdeal V = Ideal.span {t.constantCoeff}) :
    maximalIdeal (PowerSeries V) = Ideal.span {t} ⊔ Ideal.span {X} := by
  have : IsLocalHom (constantCoeff (R := V)) :=
    ⟨fun f h => isUnit_iff_constantCoeff.mpr h⟩
  rw [← maximalIdeal_comap (constantCoeff (R := V)), ht]
  apply le_antisymm
  · intro f hf
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp
      (show f.constantCoeff ∈ Ideal.span {t.constantCoeff} from hf)
    have hd : f - t * C b ∈ Ideal.span {X} := by
      rw [Ideal.mem_span_singleton, X_dvd_iff, map_sub, map_mul, constantCoeff_C, hb, sub_self]
    exact Submodule.mem_sup.mpr ⟨_, Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self t),
      _, hd, add_sub_cancel _ _⟩
  · refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · exact Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self t.constantCoeff)
    · refine Set.singleton_subset_iff.mpr ?_
      have hx : constantCoeff (X : PowerSeries V) ∈ Ideal.span {t.constantCoeff} := by
        rw [constantCoeff_X]
        exact Ideal.zero_mem _
      exact Ideal.mem_comap.mpr hx

private theorem w353_14_dvrComplete {V : Type} [CommRing V] [IsLocalRing V] [IsDomain V]
    [IsNoetherianRing V] (t : PowerSeries V) (ht : maximalIdeal V = Ideal.span {t.constantCoeff})
    (ht₀ : t.constantCoeff ≠ 0) [IsDomain (PowerSeries V ⧸ Ideal.span {t})] :
    let O := PowerSeries V ⧸ Ideal.span {t}
    let q := Ideal.Quotient.mk (Ideal.span {t})
    letI : IsLocalRing O := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
    maximalIdeal O = Ideal.span {q X} ∧ IsDiscreteValuationRing O ∧
      IsAdicComplete (maximalIdeal O) O := by
  intro O q
  have : IsLocalRing O := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have hm : maximalIdeal O = Ideal.span {q X} := by
    rw [← map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective,
      w353_14_maximalIdeal t ht, Ideal.map_sup,
      show (Ideal.span {t}).map q = ⊥ from Ideal.map_quotient_self _, bot_sup_eq,
      Ideal.map_span, Set.image_singleton]
  have hX : q X ≠ 0 := by
    intro h
    have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    rcases hd with ⟨u, hu⟩
    have htu := irreducible_X.isUnit_or_isUnit hu
    rcases htu with hu' | hu'
    · exact (mem_maximalIdeal _).mp (by
        rw [w353_14_maximalIdeal t ht]
        exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self t)) hu'
    · have hc := congrArg (constantCoeff (R := V)) hu
      rw [constantCoeff_X, map_mul] at hc
      exact ht₀ ((mul_eq_zero.mp hc.symm).resolve_right (hu'.map constantCoeff).ne_zero)
  have hfield : ¬ IsField O := by
    rw [isField_iff_maximalIdeal_eq, hm, Ideal.span_singleton_eq_bot]
    exact hX
  refine ⟨hm, ((IsDiscreteValuationRing.TFAE O hfield).out 5 1).mp ?_, ?_⟩
  · rw [hm]
    infer_instance
  · have hc : IsAdicComplete (Ideal.span {(X : PowerSeries V)}) O :=
      IsAdicComplete.of_finite _ _
    have hc' := (IsAdicComplete.map_algebraMap_iff (S := O)
      (Ideal.span {(X : PowerSeries V)}) O).mpr hc
    rw [Ideal.map_span, Set.image_singleton] at hc'
    exact hm.symm ▸ hc'

private theorem w353_14_powerSeries_quotient_surjective {B V : Type} [CommRing B] [CommRing V]
    (f : B →+* V) (t : PowerSeries V) (I : Ideal (PowerSeries V))
    (ht : t ∈ I)
    (hres : ∀ a : V, ∃ b : B, f b - a ∈ Ideal.span {t.constantCoeff})
    [IsHausdorff (Ideal.span {Ideal.Quotient.mk I X}) (PowerSeries V ⧸ I)] :
    Function.Surjective ((Ideal.Quotient.mk I).comp (PowerSeries.map f)) := by
  let q := Ideal.Quotient.mk I
  let ψ := q.comp (PowerSeries.map f)
  have hmap : (Ideal.span {(X : PowerSeries B)}).map ψ = Ideal.span {q X} := by
    rw [Ideal.map_span, Set.image_singleton, show ψ X = q X from congrArg q (PowerSeries.map_X f)]
  have : IsHausdorff ((Ideal.span {(X : PowerSeries B)}).map ψ) (PowerSeries V ⧸ I) :=
    hmap.symm ▸ inferInstanceAs (IsHausdorff (Ideal.span {q X}) (PowerSeries V ⧸ I))
  apply surjective_of_mk_map_comp_surjective (I := Ideal.span {X}) ψ
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, hb⟩ := hres x.constantCoeff
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hb
  have hh : C (f b) - x - t * C a ∈ Ideal.span {X} := by
    rw [Ideal.mem_span_singleton, X_dvd_iff, map_sub, map_sub, map_mul, constantCoeff_C,
      constantCoeff_C, ha, sub_self]
  refine ⟨C b, Ideal.Quotient.eq.mpr ?_⟩
  have hq := Ideal.mem_map_of_mem q hh
  rw [map_sub, map_sub, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr ht, zero_mul, sub_zero] at hq
  rw [RingHom.comp_apply, PowerSeries.map_C, hmap]
  rwa [Ideal.map_span, Set.image_singleton] at hq

end w353_14_discQuotient

/-- Paper: Complete (III.4.4.1.1), p. 335. By the Eisenstein property of `d_{v,1}`
((III.4.1.1.2), p. 304), `O ≃ V⟦h⟧/(t)` is a complete discrete valuation ring.
The canonical equivalence is compatible with the structural maps from `S = B⟦h⟧`: it identifies
the Hodge–Tate fibre with the quotient of the completed local formal disc `D_w = V_w⟦h⟧` by `t`, and reducing the envelope modulo `t^m` therefore gives the
same answer before and after `h`-factorial completion (Complete Lemma III.4.2.1.2, p. 311). -/
theorem htFibreRing_equiv_localDiscQuotient (v : HeightOneSpectrum (𝓞 F))
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) :
    letI := htFibreRing_isDomain M v hw
    letI := htFibreRing_isLocalRing M v hw
    IsDiscreteValuationRing (htFibreRing M v w) ∧
      IsAdicComplete (IsLocalRing.maximalIdeal (htFibreRing M v w)) (htFibreRing M v w) ∧
      (∃ e : htFibreRing M v w ≃+*
        (PowerSeries (w.adicCompletionIntegers H) ⧸
          Ideal.span {M.localDivisionFactor v w 1}),
        ∀ x : Sdisc, e (toHtFibreRing M v w x) =
          Ideal.Quotient.mk _ (localDiscMap w x)) := by
  have := htFibreRing_isDomain M v hw
  have := htFibreRing_isLocalRing M v hw
  let t := M.localDivisionFactor v w 1
  let I : Ideal (PowerSeries (w.adicCompletionIntegers H)) := Ideal.span {t}
  let O' := PowerSeries (w.adicCompletionIntegers H) ⧸ I
  have : IsDomain O' := localDivisionFactor_quotient_isDomain M hw 1
  have : IsLocalRing O' := IsLocalRing.of_surjective' (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  let s := (localGround_nonempty g hw).some
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  have ht : IsLocalRing.maximalIdeal (w.adicCompletionIntegers H) =
      Ideal.span {t.constantCoeff} := by
    rw [show t = M.localDivisionFactor v w 1 from rfl,
      M.localDivisionFactor_one_constantCoeff_span s π hπ,
      localUniformizer_span_eq_maximalIdeal s π hπ]
  have ht₀ : t.constantCoeff ≠ 0 := by
    intro h
    exact IsDiscreteValuationRing.not_a_field (w.adicCompletionIntegers H)
      (ht.trans (Ideal.span_singleton_eq_bot.mpr h))
  obtain ⟨hm, hDVR, hcomplete⟩ := w353_14_dvrComplete t ht ht₀
  have : IsHausdorff (Ideal.span {Ideal.Quotient.mk I PowerSeries.X}) O' :=
    hm ▸ hcomplete.toIsHausdorff
  have hs : Function.Surjective ((Ideal.Quotient.mk I).comp (localDiscMap w)) :=
    w353_14_powerSeries_quotient_surjective _ t I (Ideal.mem_span_singleton_self t)
      (fun a => w.exists_algebraMap_sub_mem_span_singleton a ht₀)
  obtain ⟨φ, he, hφ⟩ := sw340_n05_fibreMap M v w
  let ψ : htFibreRing M v w →+* O' := Ideal.quotientMap I φ hφ.ge
  let e : htFibreRing M v w ≃+* O' := RingEquiv.ofBijective ψ ⟨Ideal.quotientMap_injective' hφ.le, fun y => by
    obtain ⟨x, hx⟩ := hs y
    refine ⟨toHtFibreRing M v w x, ?_⟩
    exact (congrArg (Ideal.Quotient.mk I) (he x)).trans hx⟩
  have he' : (IsLocalRing.maximalIdeal (htFibreRing M v w)).map e = IsLocalRing.maximalIdeal O' :=
    IsLocalRing.map_maximalIdeal_of_surjective (R := htFibreRing M v w) (S := O')
      e.toRingHom e.surjective
  have : IsDiscreteValuationRing O' := hDVR
  exact ⟨IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (A := O') (B := htFibreRing M v w) e.symm,
    (IsAdicComplete.congr_ringEquiv _ e).mp (he'.symm ▸ hcomplete),
    ⟨e, fun x => congrArg (Ideal.Quotient.mk I) (he x)⟩⟩

/-! ### (III.4.4.1.1): the twisted chart `R' = R ⊗_{B,σ_v} O` -/

/-- Paper: Complete (III.4.4.1.1), p. 335. Distinct one-field wrapper carrying the
Frobenius-twisted `B`-algebra structure `B →^{σ_v} B → O` on the Hodge–Tate fibre, so that no
unfolding diamond with the untwisted structure of `htFibreRing` can arise (the pattern of
`twistedDivisionField`, Complete Theorem III.4.2.2.1, p. 312). -/
structure twistedHtFibreRing (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) :
    Type where
  val : htFibreRing M v w

instance instCommRingTwistedHtFibreRing (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) : CommRing (twistedHtFibreRing M v w) :=
  Equiv.commRing
    { toFun := twistedHtFibreRing.val, invFun := twistedHtFibreRing.mk,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Paper: Complete (III.4.4.1.1), p. 335. Underlying ring isomorphism identifying
`twistedHtFibreRing` with `htFibreRing`. -/
@[expose] def twistedHtFibreRingEquiv (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) : twistedHtFibreRing M v w ≃+* htFibreRing M v w where
  toFun x := x.val
  invFun y := ⟨y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

instance instAlgebraBTwistedHtFibreRing (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) : Algebra (𝓞 H) (twistedHtFibreRing M v w) :=
  (((twistedHtFibreRingEquiv M v w).symm.toRingHom.comp (toHtFibreRing M v w)).comp
    (PowerSeries.C.comp
      (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))).toRingHom)).toAlgebra

instance instAlgebraOTwistedHtFibreRing (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) :
    Algebra (htFibreRing M v w) (twistedHtFibreRing M v w) :=
  (twistedHtFibreRingEquiv M v w).symm.toRingHom.toAlgebra

/-- Paper: Complete (III.4.4.1.1), p. 335. Characterizing formula: the `B`-algebra structure of
`twistedHtFibreRing` is `b ↦ σ_v(b) mod t`, the coefficient homomorphism used for `𝔛'` in
(III.4.4.2.1) and (III.4.4.3.1). -/
theorem twistedHtFibreRing_algebraMap_B (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (b : 𝓞 H) :
    twistedHtFibreRingEquiv M v w (algebraMap (𝓞 H) (twistedHtFibreRing M v w) b) =
      toHtFibreRing M v w
        (PowerSeries.C (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) b)) := by rfl

/-- Paper: Complete (III.4.4.1.1), p. 335. The twisted chart `R' = R ⊗_{B,σ_v} O`. Following the
paper we use `R'` itself (e.g. `O[x]` on the affine line), without completing at `w`. -/
@[expose] def htTwistedAlgebra (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (R : Type) [CommRing R] [Algebra (𝓞 H) R] : Type :=
  TensorProduct (𝓞 H) (twistedHtFibreRing M v w) R

instance instCommRingHtTwistedAlgebra (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (R : Type) [CommRing R] [Algebra (𝓞 H) R] :
    CommRing (htTwistedAlgebra M v w R) :=
  inferInstanceAs (CommRing (TensorProduct (𝓞 H) (twistedHtFibreRing M v w) R))

instance instAlgebraHtTwistedAlgebra (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (R : Type) [CommRing R] [Algebra (𝓞 H) R] :
    Algebra (htFibreRing M v w) (htTwistedAlgebra M v w R) :=
  ((Algebra.TensorProduct.includeLeft : twistedHtFibreRing M v w →ₐ[𝓞 H]
      TensorProduct (𝓞 H) (twistedHtFibreRing M v w) R).toRingHom.comp
    (twistedHtFibreRingEquiv M v w).symm.toRingHom).toAlgebra

/-- Paper: Complete (III.4.4.1.1), p. 335. The element `1 ⊗ x` of `R' = R ⊗_{B,σ_v} O`
attached to `x ∈ R`. -/
@[expose] def htTwistedAlgebra.coord (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    {R : Type} [CommRing R] [Algebra (𝓞 H) R] (x : R) : htTwistedAlgebra M v w R :=
  (1 : twistedHtFibreRing M v w) ⊗ₜ[𝓞 H] x

/-! ### (III.4.4.1.2): the group `𝒰` and the bar complex of `B𝒰^l` -/

section DividedGroup

variable {O : Type} [CommRing O]

/-- Paper: Complete (III.4.4.1.2), p. 336. The coordinate algebra
`𝒪(𝒰^l) = ⊕_{n} O · z^n/ϖ^{w_Q(n)} ⊆ O[1/p, z_1, …, z_l]` of `l` copies of the flat affine
group `𝒰` over `O`: the `O`-subalgebra of the polynomial ring over `O[1/ϖ]` generated by the
scaled monomials `z_i^n / ϖ^{w_Q(n)}`, where `w_Q(n) = ∑_{j ≥ 1} ⌊n/Q^j⌋` is `qFactorialVal`.
Inverting `ϖ` agrees with inverting `p` up to the unit `p/ϖ^{e_v}`. -/
@[expose] def dividedGroupAlgebra (π : O) (Q l : ℕ) :
    Subalgebra O (MvPolynomial (Fin l) (Localization.Away π)) :=
  Algebra.adjoin O
    {z | ∃ (i : Fin l) (n : ℕ), z =
      MvPolynomial.C (IsLocalization.Away.invSelf π ^ qFactorialVal Q n) * MvPolynomial.X i ^ n}

/-- Paper: Complete (III.4.4.1.2), p. 336. The primitive coordinate `z_i` of the `i`-th copy
of `𝒰` lies in the integral lattice (the case `n = 1`, where `w_Q(1) = 0`). -/
theorem dividedGroupAlgebra_mem_X (π : O) (Q l : ℕ) (i : Fin l) :
    MvPolynomial.X i ∈ dividedGroupAlgebra π Q l := by
  have hg : (MvPolynomial.C (IsLocalization.Away.invSelf π ^ qFactorialVal Q 1) *
      MvPolynomial.X i ^ 1 : MvPolynomial (Fin l) (Localization.Away π)) ∈
      dividedGroupAlgebra π Q l :=
    Algebra.subset_adjoin ⟨i, 1, rfl⟩
  have hs := Subalgebra.smul_mem (dividedGroupAlgebra π Q l) hg (π ^ qFactorialVal Q 1)
  convert hs using 1
  rw [Algebra.smul_def, MvPolynomial.algebraMap_apply, ← mul_assoc, ← map_mul,
    map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
  simp

section sw340_n05_binomial

-- As in RamifiedCrystallineSite.Coordinates, count the base-Q carries among the base-p carries.
private theorem sw340_n05_qFactorialVal_sum_through {Q n N : ℕ} (hQ : 1 < Q) (hn : n ≤ N) :
    qFactorialVal Q n = ∑ j ∈ Finset.Icc 1 N, n / Q ^ j := by
  rw [qFactorialVal]
  apply Finset.sum_subset (Finset.Icc_subset_Icc_right hn)
  intro j hj hjn
  have hnj : n < j := by
    rw [Finset.mem_Icc] at hj hjn
    omega
  exact Nat.div_eq_of_lt (hnj.trans (Nat.lt_pow_self hQ))

private def sw340_n05_carryPositions (Q m n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (m + n)).filter (fun j ↦ Q ^ j ≤ m % Q ^ j + n % Q ^ j)

private theorem sw340_n05_qFactorialVal_add_carry {Q : ℕ} (hQ : 1 < Q) (m n : ℕ) :
    qFactorialVal Q (m + n) = qFactorialVal Q m + qFactorialVal Q n +
      (sw340_n05_carryPositions Q m n).card := by
  have hc : (∑ j ∈ Finset.Icc 1 (m + n), if Q ^ j ≤ m % Q ^ j + n % Q ^ j then 1 else 0) =
      (sw340_n05_carryPositions Q m n).card := Finset.sum_boole _ _
  rw [sw340_n05_qFactorialVal_sum_through hQ (le_refl (m + n)),
    sw340_n05_qFactorialVal_sum_through hQ (Nat.le_add_right m n),
    sw340_n05_qFactorialVal_sum_through hQ (Nat.le_add_left n m), ← Finset.sum_add_distrib,
    ← hc, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ Nat.add_div (pow_pos (by omega) j)

-- A carry in base p^f is a carry in base p at a position divisible by f.
private theorem sw340_n05_carryPositions_card_le {p f : ℕ} (hp : p.Prime) (hf : 0 < f) (m n : ℕ) :
    (sw340_n05_carryPositions (p ^ f) m n).card ≤ multiplicity p ((m + n).choose m) := by
  let : Fact p.Prime := ⟨hp⟩
  have hb : Nat.log p (m + n) < f * (m + n) + 1 :=
    Nat.lt_succ_of_le ((Nat.log_le_self p _).trans (Nat.le_mul_of_pos_left _ hf))
  have hchoose := multiplicity_choose' (p := p) (k := m) (n := n) (b := f * (m + n) + 1)
    (by rw [Nat.add_comm n m]; exact hb)
  rw [Nat.add_comm n m] at hchoose
  rw [hchoose, sw340_n05_carryPositions]
  refine Finset.card_le_card_of_injOn (fun j ↦ f * j) ?_ ?_
  · intro j hj
    obtain ⟨hj, hc⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.mul_pos hf hj₁, ?_⟩, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.mul_le_mul_left f hj₂)
    · simpa only [← pow_mul] using hc
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hf h

private theorem sw340_n05_pi_dvd (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) :
    htFibreUniformizer M v w ∣ (residueChar v : htFibreRing M v w) := by
  have hp : (residueChar v : 𝓞 F) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact ringChar.Nat.cast_ringChar
  have hd : c.pi v ∣ (residueChar v : 𝓞 H) := by
    rw [← Ideal.mem_span_singleton, c.generates, ← map_natCast (algebraMap (𝓞 F) (𝓞 H))]
    exact Ideal.mem_map_of_mem _ hp
  have h := map_dvd ((toHtFibreRing M v w).comp PowerSeries.C) hd
  rw [map_natCast] at h
  exact h

private theorem sw340_n05_binom (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (m n : ℕ) :
    ∃ d, qFactorialVal v.asIdeal.absNorm (m + n) =
        qFactorialVal v.asIdeal.absNorm m + qFactorialVal v.asIdeal.absNorm n + d ∧
      htFibreUniformizer M v w ^ d ∣ ((m + n).choose m : htFibreRing M v w) := by
  refine ⟨_, sw340_n05_qFactorialVal_add_carry (HeightOneSpectrum.one_lt_absNorm v) m n, ?_⟩
  have h := sw340_n05_carryPositions_card_le (residueChar_prime v) (v.asIdeal.inertiaDeg_pos ℤ) m n
  rw [← absNorm_eq_residueChar_pow_inertiaDeg v] at h
  have hd := (pow_dvd_pow (residueChar v) h).trans (pow_multiplicity_dvd _ _)
  have hc := map_dvd (Nat.castRingHom (htFibreRing M v w)) hd
  rw [map_pow] at hc
  exact (pow_dvd_pow_of_dvd (sw340_n05_pi_dvd M v w) _).trans hc

variable {B : Type} [CommRing B] [Algebra O B]

private theorem sw340_n05_addTerm (π : O) (Q : ℕ) (r : B) (hr : algebraMap O B π * r = 1)
    (S : Subalgebra O B) (x y : B) (m n d : ℕ)
    (hd : qFactorialVal Q (m + n) = qFactorialVal Q m + qFactorialVal Q n + d)
    (hc : π ^ d ∣ ((m + n).choose m : O))
    (hx : r ^ qFactorialVal Q m * x ^ m ∈ S) (hy : r ^ qFactorialVal Q n * y ^ n ∈ S) :
    r ^ qFactorialVal Q (m + n) * (x ^ m * y ^ n * ((m + n).choose m : B)) ∈ S := by
  obtain ⟨a, ha⟩ := hc
  have he := congrArg (algebraMap O B) ha
  rw [map_natCast, map_mul, map_pow] at he
  rw [hd, pow_add, pow_add, he]
  convert S.mul_mem (S.mul_mem hx hy) (S.algebraMap_mem a) using 1
  calc
    _ = r ^ qFactorialVal Q m * x ^ m * (r ^ qFactorialVal Q n * y ^ n) *
        algebraMap O B a * (algebraMap O B π * r) ^ d := by rw [mul_pow]; ring
    _ = _ := by rw [hr, one_pow, mul_one]

private theorem sw340_n05_add (π : O) (Q : ℕ) (r : B) (hr : algebraMap O B π * r = 1)
    (hc : ∀ m n : ℕ, ∃ d, qFactorialVal Q (m + n) =
      qFactorialVal Q m + qFactorialVal Q n + d ∧ π ^ d ∣ ((m + n).choose m : O))
    (S : Subalgebra O B) (x y : B)
    (hx : ∀ n, r ^ qFactorialVal Q n * x ^ n ∈ S)
    (hy : ∀ n, r ^ qFactorialVal Q n * y ^ n ∈ S) (k : ℕ) :
    r ^ qFactorialVal Q k * (x + y) ^ k ∈ S := by
  rw [add_pow, Finset.mul_sum]
  refine S.sum_mem fun m hm => ?_
  have hmk := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  obtain ⟨d, hd, hp⟩ := hc m (k - m)
  have h := sw340_n05_addTerm π Q r hr S x y m (k - m) d hd hp (hx m) (hy _)
  rwa [Nat.add_sub_of_le hmk] at h

end sw340_n05_binomial

section sw340_n05_flatness

open IsLocalRing PowerSeries

-- Only principality is needed for flatness of the divided lattice. Descend
-- the two generators of the maximal ideal before passing to the quotient.
private theorem sw340_n05_generators {L V : Type} [CommRing L] [IsLocalRing L]
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (φ : L →+* PowerSeries V) [IsLocalHom φ]
    (hc : ∀ I : Ideal L, (I.map φ).comap φ = I) (t h : L)
    (ht : Irreducible (φ t).constantCoeff) (hh : φ h = X) :
    maximalIdeal L = Ideal.span {t} ⊔ Ideal.span {h} := by
  have he : maximalIdeal (PowerSeries V) = Ideal.span {φ t} ⊔ Ideal.span {φ h} := by
    rw [hh]
    apply le_antisymm
    · intro x hx
      have h0 : x.constantCoeff ∈ maximalIdeal V :=
        (mem_maximalIdeal _).mpr (fun hu => (mem_maximalIdeal _).mp hx
          (isUnit_iff_constantCoeff.mpr hu))
      rw [ht.maximalIdeal_eq, Ideal.mem_span_singleton] at h0
      obtain ⟨b, hb⟩ := h0
      have hd : x - φ t * C b ∈ Ideal.span {X} := by
        rw [Ideal.mem_span_singleton, X_dvd_iff, map_sub, map_mul, constantCoeff_C, hb, sub_self]
      exact Submodule.mem_sup.mpr ⟨_, Ideal.mem_span_singleton.mpr (dvd_mul_right _ (C b)),
        _, hd, add_sub_cancel _ _⟩
    · refine sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      · exact (mem_maximalIdeal _).mpr fun hu => ht.not_isUnit (hu.map constantCoeff)
      · exact (mem_maximalIdeal _).mpr irreducible_X.not_isUnit
  rw [← hc (Ideal.span {t} ⊔ Ideal.span {h}), Ideal.map_sup, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_singleton, ← he, maximalIdeal_comap]

private theorem sw340_n05_principal {L : Type} [CommRing L] [IsLocalRing L] [IsNoetherianRing L]
    (t h : L) (hm : maximalIdeal L = Ideal.span {t} ⊔ Ideal.span {h})
    [IsDomain (L ⧸ Ideal.span {t})] : IsPrincipalIdealRing (L ⧸ Ideal.span {t}) := by
  let q := Ideal.Quotient.mk (Ideal.span {t})
  have : IsLocalRing (L ⧸ Ideal.span {t}) := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain _).out 5 1).mp
  rw [← map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective, hm, Ideal.map_sup,
    Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, Set.image_singleton]
  infer_instance

private theorem sw340_n05_fibrePID (v : HeightOneSpectrum (𝓞 F)) {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) : IsPrincipalIdealRing (htFibreRing M v w) := by
  let L := htLocalizedDisc (H := H) w
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing (discUnitMonoid w) L inferInstance
  have : IsLocalRing L := ecA_locDisc_isLocalRing w
  obtain ⟨φ, he, hφ, hc⟩ := sw340_n05_discMap (H := H) w
  let t := algebraMap Sdisc L (M.divisionFactor v 1)
  let h := algebraMap Sdisc L X
  have ht : Irreducible (φ t).constantCoeff := by
    have hmap : φ t = M.localDivisionFactor v w 1 := he _
    let s := (localGround_nonempty g hw).some
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
    rw [hmap, IsDiscreteValuationRing.irreducible_iff_uniformizer,
      M.localDivisionFactor_one_constantCoeff_span s π hπ, localUniformizer_span_eq_maximalIdeal s π hπ]
  have hh : φ h = X := (he _).trans (PowerSeries.map_X _)
  have hd : IsDomain (L ⧸ Ideal.span {t}) := htFibreRing_isDomain M v hw
  exact sw340_n05_principal t h (sw340_n05_generators φ hc t h ht hh)

end sw340_n05_flatness

section sw340_n05_lattices

open MvPolynomial

private def sw340_n05_lattice (π : O) (Q : ℕ) (ι : Type) :
    Subalgebra O (MvPolynomial ι (Localization.Away π)) :=
  Algebra.adjoin O {z | ∃ (i : ι) (n : ℕ), z =
    C (IsLocalization.Away.invSelf π ^ qFactorialVal Q n) * X i ^ n}

variable {ι B : Type} [CommRing B] [Algebra O B]

private theorem sw340_n05_inv (π : O) [Algebra (Localization.Away π) B]
    [IsScalarTower O (Localization.Away π) B] :
    algebraMap O B π * algebraMap (Localization.Away π) B (IsLocalization.Away.invSelf π) = 1 := by
  rw [IsScalarTower.algebraMap_apply O (Localization.Away π) B, ← map_mul,
    IsLocalization.Away.mul_invSelf, map_one]

private theorem sw340_n05_subst (π : O) (Q : ℕ) [Algebra (Localization.Away π) B]
    [IsScalarTower O (Localization.Away π) B] (S : Subalgebra O B) (x : ι → B)
    (hx : ∀ i n, algebraMap (Localization.Away π) B (IsLocalization.Away.invSelf π) ^
      qFactorialVal Q n * x i ^ n ∈ S) :
    sw340_n05_lattice π Q ι ≤ S.comap ((aeval x :
      MvPolynomial ι (Localization.Away π) →ₐ[Localization.Away π] B).restrictScalars O) := by
  apply Algebra.adjoin_le
  rintro _ ⟨i, n, rfl⟩
  rw [SetLike.mem_coe, Subalgebra.mem_comap, AlgHom.restrictScalars_apply, map_mul,
    aeval_C, map_pow, map_pow, aeval_X]
  exact hx i n

private theorem sw340_n05_image (π : O) (Q : ℕ) [Algebra (Localization.Away π) B]
    [IsScalarTower O (Localization.Away π) B] (S : Subalgebra O B)
    (f : MvPolynomial ι (Localization.Away π) →ₐ[O] B)
    (hf : ∀ z : sw340_n05_lattice π Q ι, f z ∈ S) (i : ι) (n : ℕ) :
    algebraMap (Localization.Away π) B (IsLocalization.Away.invSelf π) ^ qFactorialVal Q n *
      f (X i) ^ n ∈ S := by
  let r : Localization.Away π := IsLocalization.Away.invSelf π
  have he : f (C r) = algebraMap (Localization.Away π) B r := by
    have hr : algebraMap O B π * f (C r) = 1 := by
      rw [← f.commutes, ← map_mul, MvPolynomial.algebraMap_apply, ← map_mul,
        IsLocalization.Away.mul_invSelf, map_one, map_one]
    calc
      f (C r) = f (C r) * (algebraMap O B π * algebraMap (Localization.Away π) B r) :=
        by rw [sw340_n05_inv, mul_one]
      _ = _ := by rw [← mul_assoc, mul_comm (f _), hr, one_mul]
  have h := hf ⟨C (r ^ qFactorialVal Q n) * X i ^ n, Algebra.subset_adjoin ⟨i, n, rfl⟩⟩
  dsimp only at h
  rw [map_mul, map_pow, map_pow, map_pow, he] at h
  exact h

private theorem sw340_n05_tensorInj [IsDomain O] [IsPrincipalIdealRing O]
    [Module.Flat O B] (A : Subalgebra O B) :
    Function.Injective (Algebra.TensorProduct.map A.val A.val) := by
  have : Module.IsTorsionFree O A := inferInstance
  have : Module.Flat O A := inferInstance
  exact TensorProduct.map_injective_of_flat_flat A.val.toLinearMap A.val.toLinearMap
    Subtype.val_injective Subtype.val_injective

end sw340_n05_lattices

section sw340_n05_coproduct

open MvPolynomial

private theorem sw340_n05_comul [IsDomain O] [IsPrincipalIdealRing O] (π : O) (Q l : ℕ)
    (hc : ∀ m n : ℕ, ∃ d, qFactorialVal Q (m + n) =
      qFactorialVal Q m + qFactorialVal Q n + d ∧ π ^ d ∣ ((m + n).choose m : O)) :
    ∃ Δ : dividedGroupAlgebra π Q l →ₐ[O]
        (dividedGroupAlgebra π Q l) ⊗[O] (dividedGroupAlgebra π Q l),
      ∀ i : Fin l,
        Δ ⟨X i, dividedGroupAlgebra_mem_X π Q l i⟩ =
          (⟨X i, dividedGroupAlgebra_mem_X π Q l i⟩ ⊗ₜ[O] 1) +
            (1 ⊗ₜ[O] ⟨X i, dividedGroupAlgebra_mem_X π Q l i⟩) := by
  -- Evaluate in the ambient tensor product. Flatness lets us pull the
  -- resulting map back from the range of j to the integral tensor product.
  let P := MvPolynomial (Fin l) (Localization.Away π)
  let A := dividedGroupAlgebra π Q l
  let B := P ⊗[O] P
  have : Module.Flat O P := Module.Flat.trans O (Localization.Away π) P
  let j : A ⊗[O] A →ₐ[O] B := Algebra.TensorProduct.map A.val A.val
  have hinj : Function.Injective j := sw340_n05_tensorInj A
  let L : P →ₐ[O] B := Algebra.TensorProduct.includeLeft
  let R : P →ₐ[O] B := Algebra.TensorProduct.includeRight
  have hL : ∀ a : A, L a ∈ j.range := fun a => ⟨a ⊗ₜ[O] 1, rfl⟩
  have hR : ∀ a : A, R a ∈ j.range := fun a => ⟨1 ⊗ₜ[O] a, rfl⟩
  let x := fun i : Fin l => L (X i) + R (X i)
  let F := (aeval x : P →ₐ[Localization.Away π] B).restrictScalars O
  have hm : A ≤ j.range.comap F := sw340_n05_subst π Q j.range x fun i =>
    sw340_n05_add π Q _ (sw340_n05_inv π) hc j.range _ _
      (sw340_n05_image π Q j.range L hL i) (sw340_n05_image π Q j.range R hR i)
  let g := (F.comp A.val).codRestrict j.range (fun a => hm a.property)
  let e := AlgEquiv.ofInjective j hinj
  refine ⟨e.symm.toAlgHom.comp g, fun i => ?_⟩
  apply e.injective
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
  apply Subtype.ext
  let z : A := ⟨X i, dividedGroupAlgebra_mem_X π Q l i⟩
  exact (aeval_X (R := Localization.Away π) x i).trans
    (map_add j (z ⊗ₜ[O] 1) (1 ⊗ₜ[O] z)).symm

end sw340_n05_coproduct

/-- Paper: Complete (III.4.4.1.2), p. 336. The comultiplication `Δ z = z ⊗ 1 + 1 ⊗ z` is
integral on the divided basis: on expanding `(z ⊗ 1 + 1 ⊗ z)^n` the divisibilities of the
divided scalars show that every term stays in the lattice, so `𝒰` is an affine group over `O`
with primitive coordinates.

The statement is made for the actual Hodge–Tate fibre `O = S°/(t)`, its scalar
`π = htFibreUniformizer` and `Q = N(v)`: for arbitrary rings and scales it fails (for `O = ℤ`,
`π = 3`, `Q = 2`, `l = 1` the image of `z²/3` would need the coefficient `2/3` in bidegree
`(1,1)`), because the divisibility of binomial coefficients by the Legendre-type valuations
`w_Q` uses that `π` has the valuation of a uniformizer of `𝔭_v` and `Q = N(𝔭_v)`. -/
theorem exists_dividedGroupAlgebra_comul (v : HeightOneSpectrum (𝓞 F))
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (l : ℕ) :
    let O := htFibreRing M v w
    let π := htFibreUniformizer M v w
    let Q := v.asIdeal.absNorm
    ∃ Δ : dividedGroupAlgebra π Q l →ₐ[O]
        (dividedGroupAlgebra π Q l) ⊗[O] (dividedGroupAlgebra π Q l),
      ∀ i : Fin l,
        Δ ⟨MvPolynomial.X i, dividedGroupAlgebra_mem_X π Q l i⟩ =
          (⟨MvPolynomial.X i, dividedGroupAlgebra_mem_X π Q l i⟩ ⊗ₜ[O] 1) +
            (1 ⊗ₜ[O] ⟨MvPolynomial.X i, dividedGroupAlgebra_mem_X π Q l i⟩) := by
  have := htFibreRing_isDomain M v hw
  have := sw340_n05_fibrePID M v hw
  exact sw340_n05_comul _ _ l (sw340_n05_binom M v w)

/-- Paper: Complete (III.4.4.1.2), p. 336. The normalized bar model of `B𝒰^l`: a cosimplicial
`O`-algebra whose degree-`a` term is the coordinate algebra of `𝒰^{l · a}` — one group variable
for each successive edge, with trivial action on the coefficients — presented as the integral
divided lattice inside the polynomials on `l` variables per edge, and whose structural maps
subdivide edges by adding the corresponding group coordinates.

This is the same data as `Masullo.PartIV.Shtukas.HTBar` (Complete IV.2.5.2 (3), p. 424). -/
structure HodgeTateBar (O : Type) [CommRing O] (π : O) (Q l : ℕ) where
  bar : SimplexCategory ⥤ CommAlgCat.{0} O
  embed (a) : bar.obj a →ₐ[O] MvPolynomial (Fin a.len × Fin l) (Localization.Away π)
  inj (a) : Function.Injective (embed a)
  lattice (a) : (embed a).range = Algebra.adjoin O
    { z | ∃ (i : Fin a.len × Fin l) (n : ℕ), z =
      MvPolynomial.C (IsLocalization.Away.invSelf π ^ qFactorialVal Q n) *
        MvPolynomial.X i ^ n }
  subdivision {a b} (f : a ⟶ b) (u : bar.obj a) :
    embed b (bar.map f u) = MvPolynomial.aeval (fun i : Fin a.len × Fin l =>
      ∑ j : Fin b.len, if f.toOrderHom i.1.castSucc ≤ j.castSucc ∧
        j.castSucc < f.toOrderHom i.1.succ then MvPolynomial.X (j, i.2) else 0) (embed a u)

section sw340_n05_edges

variable {D : Type} [AddCommGroup D] {n : ℕ}

private def sw340_n05_partial (x : Fin n → D) (k : Fin (n+1)) : D :=
  ∑ j : Fin n, if j.castSucc < k then x j else 0

private theorem sw340_n05_interval (x : Fin n → D) {a b : Fin (n+1)} (h : a ≤ b) :
    (∑ j : Fin n, if a ≤ j.castSucc ∧ j.castSucc < b then x j else 0) =
      sw340_n05_partial x b - sw340_n05_partial x a := by
  rw [sw340_n05_partial, sw340_n05_partial, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> first | omega | exact (sub_zero _).symm | exact (sub_self _).symm

private theorem sw340_n05_step (x : Fin n → D) (i : Fin n) :
    sw340_n05_partial x i.succ - sw340_n05_partial x i.castSucc = x i := by
  rw [← sw340_n05_interval x Fin.castSucc_lt_succ.le, Finset.sum_eq_single i]
  · exact ite_eq_left ⟨le_rfl, Fin.castSucc_lt_succ⟩
  · intro j _ hj
    exact ite_eq_right fun h => hj (le_antisymm (Fin.castSucc_lt_succ_iff.mp h.2)
      (Fin.castSucc_le_castSucc_iff.mp h.1))
  · exact fun h => (h (Finset.mem_univ i)).elim

private theorem sw340_n05_telescope (G : Fin (n+1) → D) (k : Fin (n+1)) :
    sw340_n05_partial (fun j : Fin n => G j.succ - G j.castSucc) k = G k - G 0 := by
  induction k using Fin.induction with
  | zero => simp only [sw340_n05_partial, Fin.not_lt_zero, ite_false, Finset.sum_const_zero, sub_self]
  | succ i ih =>
    rw [← sub_add_cancel (sw340_n05_partial _ i.succ) (sw340_n05_partial
      (fun j : Fin n => G j.succ - G j.castSucc) i.castSucc), sw340_n05_step, ih, sub_add_sub_cancel]

open MvPolynomial

private def sw340_n05_edges (K : Type) [CommRing K] (l : ℕ)
    {a b : SimplexCategory} (f : a ⟶ b) (i : Fin a.len × Fin l) :
    MvPolynomial (Fin b.len × Fin l) K :=
  ∑ j : Fin b.len, if f.toOrderHom i.1.castSucc ≤ j.castSucc ∧
    j.castSucc < f.toOrderHom i.1.succ then X (j, i.2) else 0

variable {K : Type} [CommRing K] {a b d : SimplexCategory} {l : ℕ}

private theorem sw340_n05_edges_id :
    sw340_n05_edges K l (𝟙 a) = X := by
  funext i
  rw [sw340_n05_edges, SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq, id_eq,
    sw340_n05_interval _ Fin.castSucc_lt_succ.le, sw340_n05_step]

-- Each edge is the difference of two partial sums, so internal vertices cancel.
private theorem sw340_n05_edges_comp (f : a ⟶ b) (g : b ⟶ d) :
    (fun i => aeval (sw340_n05_edges K l g) (sw340_n05_edges K l f i)) =
      sw340_n05_edges K l (f ≫ g) := by
  funext i
  let G := fun k => sw340_n05_partial (fun j : Fin d.len => (X (j, i.2) :
    MvPolynomial (Fin d.len × Fin l) K)) (g.toOrderHom k)
  have he (j : Fin b.len) : sw340_n05_edges K l g (j, i.2) = G j.succ - G j.castSucc :=
    sw340_n05_interval _ (g.toOrderHom.monotone Fin.castSucc_lt_succ.le)
  rw [sw340_n05_edges, map_sum]
  simp only [apply_ite (aeval _), aeval_X, map_zero, he]
  rw [sw340_n05_interval _ (f.toOrderHom.monotone Fin.castSucc_lt_succ.le),
    sw340_n05_telescope, sw340_n05_telescope, sub_sub_sub_cancel_right]
  exact (sw340_n05_interval _ ((f ≫ g).toOrderHom.monotone Fin.castSucc_lt_succ.le)).symm

end sw340_n05_edges

section sw340_n05_bar

open MvPolynomial

private theorem sw340_n05_sum (π : O) (Q : ℕ)
    (hc : ∀ m n : ℕ, ∃ d, qFactorialVal Q (m + n) =
      qFactorialVal Q m + qFactorialVal Q n + d ∧ π ^ d ∣ ((m + n).choose m : O))
    {ι J : Type} (x : J → ι) (s : Finset J) (n : ℕ) :
    algebraMap (Localization.Away π) (MvPolynomial ι (Localization.Away π))
      (IsLocalization.Away.invSelf π) ^ qFactorialVal Q n * (∑ j ∈ s, X (x j)) ^ n ∈
        sw340_n05_lattice π Q ι := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.sum_empty]
    cases n with
    | zero =>
      have hz : qFactorialVal Q 0 = 0 := by simp only [qFactorialVal, Nat.zero_div, Finset.sum_const_zero]
      rw [hz, pow_zero, pow_zero, mul_one]
      exact one_mem _
    | succ n =>
      rw [zero_pow (Nat.succ_ne_zero n), mul_zero]
      exact zero_mem _
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    apply sw340_n05_add π Q _ (sw340_n05_inv π) hc _ _ _ _ ih
    intro k
    rw [MvPolynomial.algebraMap_eq, ← map_pow]
    exact Algebra.subset_adjoin ⟨x j, k, rfl⟩

private theorem sw340_n05_bar (π : O) (Q l : ℕ)
    (hc : ∀ m n : ℕ, ∃ d, qFactorialVal Q (m + n) =
      qFactorialVal Q m + qFactorialVal Q n + d ∧ π ^ d ∣ ((m + n).choose m : O)) :
    Nonempty (HodgeTateBar O π Q l) := by
  let K := Localization.Away π
  let A := fun a : SimplexCategory => sw340_n05_lattice π Q (Fin a.len × Fin l)
  let φ := fun {a b : SimplexCategory} (f : a ⟶ b) =>
    (aeval (sw340_n05_edges K l f) : MvPolynomial (Fin a.len × Fin l) K →ₐ[K]
      MvPolynomial (Fin b.len × Fin l) K).restrictScalars O
  have hφ {a b : SimplexCategory} (f : a ⟶ b) : A a ≤ (A b).comap (φ f) := by
    refine sw340_n05_subst π Q (A b) (sw340_n05_edges K l f) ?_
    intro i n
    rw [sw340_n05_edges, ← Finset.sum_filter]
    exact sw340_n05_sum π Q hc (fun j => (j, i.2)) _ n
  let m := fun {a b : SimplexCategory} (f : a ⟶ b) =>
    ((φ f).comp (A a).val).codRestrict (A b) (fun z => hφ f z.property)
  let U : SimplexCategory ⥤ CommAlgCat.{0} O :=
    { obj := fun a => CommAlgCat.of O (A a)
      map := fun f => CommAlgCat.ofHom (m f)
      map_id := by
        intro a
        refine CommAlgCat.hom_ext (AlgHom.ext fun z => ?_)
        apply Subtype.ext
        have h : ∀ p : MvPolynomial (Fin a.len × Fin l) K,
            aeval (sw340_n05_edges K l (𝟙 a)) p = p := by
          rw [sw340_n05_edges_id]
          exact aeval_X_left_apply
        exact h ((A a).val z)
      map_comp := by
        intro a b d f g
        refine CommAlgCat.hom_ext (AlgHom.ext fun z => ?_)
        apply Subtype.ext
        have h (p : MvPolynomial (Fin a.len × Fin l) K) :
            aeval (sw340_n05_edges K l (f ≫ g)) p =
              aeval (sw340_n05_edges K l g) (aeval (sw340_n05_edges K l f) p) := by
          rw [comp_aeval_apply, sw340_n05_edges_comp]
        exact h ((A a).val z) }
  exact ⟨⟨U, fun a => (A a).val, fun _ => Subtype.val_injective,
    fun a => (A a).range_val, fun _ _ => rfl⟩⟩

end sw340_n05_bar

/-- Paper: Complete (III.4.4.1.2), p. 336. Existence of the normalized bar model of `B𝒰^l`
for the Hodge–Tate fibre: the cosimplicial structural maps are determined by addition of the
group coordinates, and the coproduct of `exists_dividedGroupAlgebra_comul` keeps them integral
on the divided basis. As for the comultiplication, the statement is made for the actual data
`(O, π, Q) = (S°/(t), π_v, N(v))`, not for arbitrary rings. -/
theorem exists_hodgeTateBar (v : HeightOneSpectrum (𝓞 F))
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (l : ℕ) :
    Nonempty (HodgeTateBar (htFibreRing M v w) (htFibreUniformizer M v w)
      v.asIdeal.absNorm l) := by
  -- Subdivision uses only the global divisibility π_v ∣ p, independently of the place w.
  exact sw340_n05_bar _ _ l (sw340_n05_binom M v w)

/-- Paper: Complete (III.4.4.1.2), p. 336. `RΓ(B𝒰^l, 𝒪)`: the normalized bar complex of the
classifying stack, extended by zero in negative degrees. -/
@[expose] def hodgeTateBarComplex {π : O} {Q l : ℕ} (U : HodgeTateBar O π Q l) :
    CochainComplex (ModuleCat.{0} O) ℤ :=
  ((RelativeAlgebra.cochains O).obj U.bar).extend ComplexShape.embeddingUpNat

end DividedGroup

/-! ### Theorem III.4.4.1.1: the integral Hodge–Tate comparison in an étale chart -/

section Comparison

attribute [local instance] HasDerivedCategory.standard

local notation "bch" => derivedBaseChangeFunctor

variable (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))

/-- Paper: Complete Theorem III.4.4.1.1, (III.4.4.1.3), p. 336. The cochain-level right-hand
side `R' ⊗_O RΓ(B𝒰^l, 𝒪)` of the integral Hodge–Tate comparison: the bar complex extended to
the twisted chart `R'` and viewed again over `O`. The extension is underived because `R'` is
flat over `O`. -/
@[expose] def htBarChartComplex {π : htFibreRing M v w} {Q l : ℕ}
    (U : HodgeTateBar (htFibreRing M v w) π Q l) (R : Type) [CommRing R] [Algebra (𝓞 H) R] :
    CochainComplex (ModuleCat.{0} (htFibreRing M v w)) ℤ :=
  let i := algebraMap (htFibreRing M v w) (htTwistedAlgebra M v w R)
  ((ModuleCat.restrictScalars i).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (((ModuleCat.extendScalars i).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (hodgeTateBarComplex U))

/-- Paper: Complete Theorem III.4.4.1.1, (III.4.4.1.3), p. 336. The right-hand side of the
integral Hodge–Tate comparison in `D(O)`. -/
@[expose] def htBarChart {π : htFibreRing M v w} {Q l : ℕ}
    (U : HodgeTateBar (htFibreRing M v w) π Q l) (R : Type) [CommRing R] [Algebra (𝓞 H) R] :
    DerivedCategory (ModuleCat.{0} (htFibreRing M v w)) :=
  DerivedCategory.Q.obj (htBarChartComplex M v w U R)

section w353_14_frameBaseChange

open MvPolynomial

attribute [local instance] MvPolynomial.algebraMvPolynomial

private theorem w353_14_frameBaseChange {B S R ι : Type} [CommRing B] [CommRing S] [CommRing R]
    [Algebra B S] [Algebra B R] (frame : MvPolynomial ι B →ₐ[B] R)
    (et : frame.toRingHom.Etale) :
    ∃ fr : MvPolynomial ι S →ₐ[S] S ⊗[B] R,
      (∀ i, fr (X i) = (1 : S) ⊗ₜ[B] frame (X i)) ∧ fr.toRingHom.Etale := by
  let P := MvPolynomial ι B
  let A := MvPolynomial ι S
  let : Algebra P R := frame.toRingHom.toAlgebra
  have : IsScalarTower B P R := IsScalarTower.of_algebraMap_eq fun b => (frame.commutes b).symm
  let e := Algebra.IsPushout.cancelBaseChangeAlg B S P A R
  let f := IsScalarTower.toAlgHom S A (A ⊗[P] R)
  have hf : f.toRingHom.Etale :=
    RingHom.Etale.isStableUnderBaseChange.tensorProduct A et
  refine ⟨e.toAlgHom.comp f, fun i => ?_, RingHom.Etale.respectsIso.1 _ e.toRingEquiv hf⟩
  rw [AlgHom.comp_apply, show f (X i) = (X i : A) ⊗ₜ[P] (1 : R) from rfl,
    ← show algebraMap P A (X i) = (X i : A) from MvPolynomial.map_X _ _,
    Algebra.TensorProduct.tmul_one_eq_one_tmul]
  exact Algebra.IsPushout.cancelBaseChangeAlg_tmul B S P A R (frame (X i))

end w353_14_frameBaseChange

/-- Paper: Complete Theorem III.4.4.1.1, p. 336. `ψ_v` acts by `σ_v` on `B` and takes each
variable of the presentation to its `Q`-th power; accordingly a frame coordinate on
`R' = R ⊗_{B,σ_v} O` is represented by `X_i^Q`. Concretely, an étale frame of dimension `l`
for `R` over `B` induces an étale frame for `R'` over `O` on the elements `1 ⊗ x_i`. -/
theorem htTwistedAlgebra_frame_etale (hw : w.asIdeal.LiesOver v.asIdeal)
    (R : (smoothBAlgebras H).FullSubcategory) (l : ℕ)
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj) (et : frame.toRingHom.Etale) :
    ∃ fr : MvPolynomial (Fin l) (htFibreRing M v w) →ₐ[htFibreRing M v w]
        htTwistedAlgebra M v w R.obj,
      (∀ i : Fin l, fr (MvPolynomial.X i) =
        htTwistedAlgebra.coord M v w (frame (MvPolynomial.X i))) ∧
      fr.toRingHom.Etale := by
  let O := htFibreRing M v w
  let S := twistedHtFibreRing M v w
  let T := htTwistedAlgebra M v w R.obj
  obtain ⟨f, hf, hEt⟩ := w353_14_frameBaseChange (S := S) frame et
  let e := MvPolynomial.mapEquiv (Fin l) (twistedHtFibreRingEquiv M v w).symm
  let fr : MvPolynomial (Fin l) O →ₐ[O] T :=
    MvPolynomial.aeval fun i => htTwistedAlgebra.coord M v w (frame (MvPolynomial.X i))
  let f' : MvPolynomial (Fin l) O →+* T := f.toRingHom.comp e.toRingHom
  refine ⟨fr, MvPolynomial.aeval_X _, ?_⟩
  have hfr : fr.toRingHom = f' := by
    apply MvPolynomial.ringHom_ext
    · intro b
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      have hb : f (e (MvPolynomial.C b)) =
          algebraMap S (S ⊗[𝓞 H] R.obj) ((twistedHtFibreRingEquiv M v w).symm b) := by
        rw [MvPolynomial.mapEquiv_apply, MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq,
          f.commutes]
        rfl
      exact hb.symm
    · intro i
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      have hi : f (e (MvPolynomial.X i)) = (1 : S) ⊗ₜ[𝓞 H] frame (MvPolynomial.X i) := by
        rw [MvPolynomial.mapEquiv_apply, MvPolynomial.map_X, hf]
      exact hi.symm
  rw [hfr]
  exact RingHom.Etale.respectsIso.2 _ e hEt

section BocksteinClasses

open CochainComplex.DerivedExtensionScalars
open scoped Classical ChangeOfRings

/-- Paper: Complete Theorem III.4.4.1.1, p. 338 (proof of the Bockstein compatibility). The
vertex power `x^Q ∈ C_Ad(R)^0` of a coordinate `x ∈ R`: the class of the image of
`X_{(0,x)}^Q` in the degree-zero term of the Adams complex of the one-element set `{x}`, where
`Q = N(v)`. Its divided boundary is the Bockstein representative of the primitive coordinate. -/
@[expose] def vertexPower (R : CommAlgCat.{0} (𝓞 H)) (x : R) :
    ((adamsComplexExtFunctor M).obj R).X 0 :=
  let U : Finset R := {x}
  let u := fun p : Fin 1 × U ↦ p.2.val
  let K := RingHom.ker (presentationMap H u)
  let X : MvPolynomial (Fin 1 × U) Sdisc := MvPolynomial.X (0, ⟨x, Finset.mem_singleton_self _⟩)
  let a := toFactorialCompletion M K (presentationMap_ker_mem_h u)
    (algebraMap _ (adamsEnvelope M K) (X ^ v.asIdeal.absNorm))
  let b := (eqToHom (adamsComplexOfSet_X M R U 0).symm) a
  let e := ((adamsComplexFunctor M).obj R).extendXIso
    ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)
  e.inv ((adamsComplexFromSet M R U).f 0 b)

/-- Paper: Complete Theorem III.4.4.1.1, p. 338. A chosen isomorphism `α` of derived objects
*transports the class* of a cochain `u` of `C` to that of a cochain `z` of `B` in degree `n`:
both are cocycles, and `α` carries the cohomology class of `u` to that of `z`. -/
@[expose] def transportsClass {O : Type} [CommRing O] {C B : CochainComplex (ModuleCat.{0} O) ℤ}
    (α : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj B)
    (n : ℤ) (u : C.X n) (z : B.X n) : Prop :=
  let h := DerivedCategory.homologyFunctor (ModuleCat.{0} O) n
  let q := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} O) n
  ∃ (a : C.cycles n) (b : B.cycles n), C.iCycles n a = u ∧ B.iCycles n b = z ∧
    (q.inv.app C ≫ h.map α.hom ≫ q.hom.app B) (C.homologyπ n a) = B.homologyπ n b

section IntegralComparisonRegularity

open Masullo.ADII.Hab

private theorem sw340_n05_flatQuotient {S L : Type} [CommRing S] [CommRing L] [Algebra S L]
    (U : Submonoid S) [IsLocalization U L] (t : S) (J : Ideal L)
    (hJ : J = (Ideal.span {t}).map (algebraMap S L)) :
    ∃ g : (S ⧸ Ideal.span {t}) →+* (L ⧸ J), g.Flat ∧
      g.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk J).comp (algebraMap S L) := by
  subst J
  let I : Ideal S := Ideal.span {t}
  refine ⟨algebraMap (S ⧸ I) (L ⧸ I.map (algebraMap S L)), RingHom.flat_algebraMap_iff.mpr ?_, ?_⟩
  · exact IsLocalization.flat _ (Algebra.algebraMapSubmonoid (S ⧸ I) U)
  · apply RingHom.ext
    intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.algebraMap_quotient_map_quotient]

private theorem sw340_n05_flatFibre :
    ∃ g : (Sdisc ⧸ Ideal.span {M.divisionFactor v 1}) →+* htFibreRing M v w,
      g.Flat ∧ g.comp (Ideal.Quotient.mk _) = toHtFibreRing M v w := by
  apply sw340_n05_flatQuotient (discUnitMonoid (H := H) w) _ (htFibreIdeal M v w)
  rw [Ideal.map_span, Set.image_singleton, htFibreIdeal]

private theorem htFactorNe : M.divisionFactor v 1 ≠ 0 := by
  have hn : (M.divisionFactor v (0 + 1)).constantCoeff ≠ 0 := by
    rw [M.divisionFactor_constantCoeff]
    apply (map_ne_zero_iff _ (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ 0)).injective).mpr
    intro h
    have hspan := c.generates v
    rw [h, Ideal.span_singleton_zero] at hspan
    exact Ideal.map_ne_bot_of_ne_bot v.ne_bot hspan.symm
  exact fun h => hn ((congrArg PowerSeries.constantCoeff h).trans (map_zero _))

private theorem htComparisonOfRegular (R : CommAlgCat.{0} (𝓞 H))
    (h : ∀ i, IsSMulRegular (((adamsComplexExtFunctor M).obj R).X i) (M.divisionFactor v 1)) :
    IsIso ((derivedExtensionScalarsGeneral.{0,0,0} (toHtFibreRing M v w)).comparison.app
      ((adamsComplexExtFunctor M).obj R)) := by
  obtain ⟨φ, hφ, e⟩ := sw340_n05_flatFibre M v w
  rw [← e]
  exact isIso_baseChange_comparison_comp_flat _ φ hφ _
    (Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl
      (IsRegular.of_ne_zero (htFactorNe M v)) _ h)

private theorem htComparison (R : CommAlgCat.{0} (𝓞 H)) :
    IsIso ((derivedExtensionScalarsGeneral.{0,0,0} (toHtFibreRing M v w)).comparison.app
      ((adamsComplexExtFunctor M).obj R)) :=
  htComparisonOfRegular M v w R (adamsComplexExt_divisionFactor_regular M R v 1)

end IntegralComparisonRegularity

section IntegralVertexBoundary
open AlgebraicTopology SimplexCategory

local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

private theorem htEdgeFraction {ι : Type} {K : Ideal P[ι]} {x y : ι}
    (h : MvPolynomial.X y - MvPolynomial.X x ∈ K) :
    ∃ z : adamsEnvelope M K, algebraMap P[ι] (adamsEnvelope M K)
      (MvPolynomial.X y ^ v.asIdeal.absNorm - MvPolynomial.X x ^ v.asIdeal.absNorm) =
        M.divisionFactor v 1 • z := by
  let f : P[ι] := MvPolynomial.X y - MvPolynomial.X x
  let a := includePrimeLoc M v ι
  let d := M.divisionFactor v 1
  let j := algebraMap P[ι] (Localization (allDenoms M ι))
  have hf : primeFraction M v f ∈ primeEnvelope M v K :=
    Algebra.mem_sInf.mpr fun _ hE => hE.1 f h
  let z : adamsEnvelope M K := ⟨a (primeFraction M v f),
    Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨v, _, hf, rfl⟩)⟩
  have hz : j (MvPolynomial.C d) * a (primeFraction M v f) = j (polyFrobenius M v ι f) := by
    dsimp only [j]
    rw [← a.commutes, ← a.commutes, ← map_mul]
    congr 1
    rw [primeFraction, Localization.mk_eq_mk', mul_comm]
    exact IsLocalization.mk'_spec _ (polyFrobenius M v ι f)
      (⟨MvPolynomial.C d, Submonoid.subset_closure ⟨0, rfl⟩⟩ : primeDenoms M v ι)
  refine ⟨z, ?_⟩
  rw [Algebra.smul_def]
  apply Subtype.ext
  simp only [f, map_sub, polyFrobenius, MvPolynomial.eval₂Hom_X'] at hz
  exact (map_sub j _ _).trans hz.symm

private theorem htVertexBoundary (R : CommAlgCat.{0} (𝓞 H)) (x : R) :
    let C := (adamsComplexExtFunctor M).obj R
    ∃ b : C.X 1, C.d 0 1 (vertexPower M v R x) = M.divisionFactor v 1 • b := by
  let U : Finset R := {x}
  let i : U := ⟨x, Finset.mem_singleton_self _⟩
  let u := fun p : Fin 1 × U => p.2.val
  let u' := fun p : Fin 2 × U => p.2.val
  let K := RingHom.ker (presentationMap H u)
  let J := RingHom.ker (presentationMap H u')
  let p : P[Fin 1 × U] := MvPolynomial.X (0,i) ^ v.asIdeal.absNorm
  let a := toFactorialCompletion M K (presentationMap_ker_mem_h u)
    (algebraMap _ (adamsEnvelope M K) p)
  have hr : MvPolynomial.X (1,i) - MvPolynomial.X (0,i) ∈ J := by
    simp only [J, RingHom.mem_ker, presentationMap, map_sub, MvPolynomial.eval₂Hom_X', u', sub_self]
  obtain ⟨z, hz⟩ := htEdgeFraction M v hr
  let toJ := toFactorialCompletion M J (presentationMap_ker_mem_h u')
  refine htPushBoundary (adamsComplexFromSet M R U) (adamsComplexOfSet_X M R U 1)
    (M.divisionFactor v 1) ((eqToHom (adamsComplexOfSet_X M R U 0).symm) a) (toJ z) ?_
  refine (htTwoFaces (adamsCosimplicial M R U) _ (adamsComplexOfSet_eq M R U)
    (adamsCosimplicial_obj M R U ⦋0⦌) (adamsCosimplicial_obj M R U ⦋1⦌)
    (adamsComplexOfSet_X M R U 0) (adamsComplexOfSet_X M R U 1) a).trans ?_
  have hδ (k : Fin 2) := adamsCosimplicial_map_toFactorialCompletion M R U (δ k) p
  simp only [p, map_pow (MvPolynomial.rename _), MvPolynomial.rename_X] at hδ
  refine (congrArg₂ (· - ·) (hδ 0) (hδ 1)).trans ?_
  have ht := congrArg toJ hz
  simp only [map_sub, map_smul] at ht
  exact ht

end IntegralVertexBoundary

section IntegralBarRepresentatives

variable {O : Type} [CommRing O] {π : O} {Q l : ℕ} (U : HodgeTateBar O π Q l)

private theorem htBarPrimitive (i : Fin l) :
    ∃ z : U.bar.obj ⦋1⦌, U.embed ⦋1⦌ z = MvPolynomial.X (0,i) := by
  have hg : (MvPolynomial.C (IsLocalization.Away.invSelf π ^ qFactorialVal Q 1) *
      MvPolynomial.X (0,i) ^ 1 : MvPolynomial (Fin 1 × Fin l) (Localization.Away π)) ∈
      (U.embed ⦋1⦌).range := by
    rw [U.lattice]
    exact Algebra.subset_adjoin ⟨(0,i), 1, rfl⟩
  have hs := Subalgebra.smul_mem (U.embed ⦋1⦌).range hg (π ^ qFactorialVal Q 1)
  rw [Algebra.smul_def, MvPolynomial.algebraMap_apply, ← mul_assoc, ← map_mul, map_pow,
    ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, map_one, one_mul, pow_one] at hs
  exact hs

private theorem htBarRepresentatives (i : Fin l) :
    let N := (RelativeAlgebra.cochains O).obj U.bar
    let inc := (RelativeTotal.inclusion O).app ((RelativeAlgebra.modules O).obj U.bar)
    ∃ (u : N.X 0) (z : N.X 1),
      U.embed ⦋0⦌ (inc.f 0 u) = 1 ∧ U.embed ⦋1⦌ (inc.f 1 z) = MvPolynomial.X (0,i) := by
  let Y := (RelativeAlgebra.modules O).obj U.bar
  obtain ⟨z, hz⟩ := htBarPrimitive U i
  have hz' : z ∈ RelativeTotal.term Y 1 := by
    refine (RelativeTotal.mem_term Y 0 z).mpr fun k => ?_
    have hk : U.bar.map (SimplexCategory.σ k) z = 0 := by
      apply U.inj ⦋0⦌
      rw [U.subdivision, hz, MvPolynomial.aeval_X, map_zero]
      exact Fintype.sum_empty (ι := Fin 0) _
    exact hk
  let z' : RelativeTotal.term Y 1 := ⟨z, hz'⟩
  let u : RelativeTotal.term Y 0 := ⟨(1 : U.bar.obj ⦋0⦌), Submodule.mem_top⟩
  refine ⟨u, z', ?_, ?_⟩
  · exact (congrArg (U.embed ⦋0⦌) (RelativeTotal.inclusion_val Y 0 u)).trans (map_one _)
  · exact (congrArg (U.embed ⦋1⦌) (RelativeTotal.inclusion_val Y 1 z')).trans hz

end IntegralBarRepresentatives

section Cycles
open HomologicalComplex
variable {O : Type} [CommRing O] {π : O} {Q l : ℕ} (U : HodgeTateBar O π Q l)

private theorem htBarUnit_cycle
    (u : RelativeTotal.term ((RelativeAlgebra.modules O).obj U.bar) 0)
    (hu : U.embed ⦋0⦌ u.val = 1) :
    (RelativeTotal.normalized ((RelativeAlgebra.modules O).obj U.bar)).d 0 1 u = 0 := by
  let Y := (RelativeAlgebra.modules O).obj U.bar
  change (RelativeTotal.normalized Y).d 0 1 u = 0
  rw [RelativeTotal.normalized_d]
  apply Subtype.ext
  change (RelativeTotal.step Y 0 u).val = 0
  rw [RelativeTotal.step_val, Fin.sum_univ_two]
  have h : u.val = (1 : U.bar.obj ⦋0⦌) := U.inj ⦋0⦌ (hu.trans (map_one _).symm)
  change (-1 : ℤ) ^ (0 : Fin 2).val • (U.bar.map (SimplexCategory.δ 0)).hom u.val +
    (-1 : ℤ) ^ (1 : Fin 2).val • (U.bar.map (SimplexCategory.δ 1)).hom u.val = 0
  rw [h]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    map_one, add_neg_cancel]

private theorem htBarPrimitive_cycle (i : Fin l)
    (z : RelativeTotal.term ((RelativeAlgebra.modules O).obj U.bar) 1)
    (hz : U.embed ⦋1⦌ z.val = MvPolynomial.X (0,i)) :
    (RelativeTotal.normalized ((RelativeAlgebra.modules O).obj U.bar)).d 1 2 z = 0 := by
  let Y := (RelativeAlgebra.modules O).obj U.bar
  let zz : U.bar.obj ⦋1⦌ := z.val
  have hzz : U.embed ⦋1⦌ zz = MvPolynomial.X (0,i) := hz
  change (RelativeTotal.normalized Y).d 1 2 z = 0
  rw [RelativeTotal.normalized_d]
  apply Subtype.ext
  change (RelativeTotal.step Y 1 z).val = 0
  apply U.inj ⦋2⦌
  rw [RelativeTotal.step_val, Fin.sum_univ_three]
  change U.embed ⦋2⦌ ((-1 : ℤ) ^ (0 : Fin 3).val • (U.bar.map (SimplexCategory.δ 0)) zz +
    (-1 : ℤ) ^ (1 : Fin 3).val • (U.bar.map (SimplexCategory.δ 1)) zz +
    (-1 : ℤ) ^ (2 : Fin 3).val • (U.bar.map (SimplexCategory.δ 2)) zz) = U.embed ⦋2⦌ 0
  have h0 : U.embed ⦋2⦌ ((U.bar.map (SimplexCategory.δ (0 : Fin 3))) zz) =
      MvPolynomial.X (1,i) := by
    rw [U.subdivision, hzz, MvPolynomial.aeval_X, Fin.sum_univ_two]
    change 0 + MvPolynomial.X (1,i) = _
    exact zero_add _
  have h1 : U.embed ⦋2⦌ ((U.bar.map (SimplexCategory.δ (1 : Fin 3))) zz) =
      MvPolynomial.X (0,i) + MvPolynomial.X (1,i) := by
    rw [U.subdivision, hzz, MvPolynomial.aeval_X, Fin.sum_univ_two]
    rfl
  have h2 : U.embed ⦋2⦌ ((U.bar.map (SimplexCategory.δ (2 : Fin 3))) zz) =
      MvPolynomial.X (0,i) := by
    rw [U.subdivision, hzz, MvPolynomial.aeval_X, Fin.sum_univ_two]
    change MvPolynomial.X (0,i) + 0 = _
    exact add_zero _
  simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 from rfl, pow_zero, pow_one,
    neg_one_zsmul, one_zsmul, show (-1 : ℤ)^2 = 1 by decide, map_add, map_neg, map_zero, h0, h1, h2]
  abel

end Cycles

section Transport
open HomologicalComplex
variable {O : Type} [CommRing O] {A B : CochainComplex (ModuleCat.{0} O) ℤ}

private theorem htCycle_lift {n : ℤ} (z : B.X n) (hz : B.d n (n+1) z = 0) :
    ∃ b : B.cycles n, B.iCycles n b = z := by
  let f : ModuleCat.of O O ⟶ B.X n := ModuleCat.ofHom (LinearMap.toSpanSingleton O _ z)
  have hf : f ≫ B.d n (n+1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change B.d n (n+1) (a • z) = 0
    rw [map_smul, hz, smul_zero]
  have hn : (ComplexShape.up ℤ).next n = n+1 := ComplexShape.next_eq' _ rfl
  refine ⟨B.liftCycles f (n+1) hn hf 1, ?_⟩
  have h := ConcreteCategory.congr_hom (B.liftCycles_i f (n+1) hn hf) (1 : O)
  exact h.trans (one_smul O z)

private theorem htTransports_of_qi (f : B ⟶ A) (hf : QuasiIso f)
    (n : ℤ) (z : B.X n) (u : A.X n) (hz : B.d n (n+1) z = 0) (he : f.f n z = u) :
    transportsClass (@asIso _ _ _ _ (DerivedCategory.Q.map f)
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hf)).symm n u z := by
  let α := (@asIso _ _ _ _ (DerivedCategory.Q.map f)
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hf)).symm
  let h := DerivedCategory.homologyFunctor (ModuleCat.{0} O) n
  let q := DerivedCategory.homologyFunctorFactors (ModuleCat.{0} O) n
  obtain ⟨b, hb⟩ := htCycle_lift z hz
  let a := cyclesMap f n b
  have ha : A.iCycles n a = u := by
    have hh := ConcreteCategory.congr_hom (cyclesMap_i f n) b
    exact hh.trans (by rw [ModuleCat.comp_apply, hb, he])
  refine ⟨a, b, ha, hb, ?_⟩
  have hπ : homologyMap f n (B.homologyπ n b) = A.homologyπ n a :=
    ConcreteCategory.congr_hom (homologyπ_naturality f n) b
  have hinv : homologyMap f n ≫ q.inv.app A ≫ h.map α.hom ≫ q.hom.app B = 𝟙 _ := by
    have hnat : homologyMap f n ≫ q.inv.app A = q.inv.app B ≫ h.map α.inv :=
      q.inv.naturality f
    rw [← Category.assoc, hnat, Category.assoc, ← h.map_comp_assoc, α.inv_hom_id,
      h.map_id, Category.id_comp, q.inv_hom_id_app]
    rfl
  change (q.inv.app A ≫ h.map α.hom ≫ q.hom.app B) (A.homologyπ n a) = B.homologyπ n b
  rw [← hπ]
  exact ConcreteCategory.congr_hom hinv (B.homologyπ n b)

end Transport

section PresentationComparison
open HomologicalComplex AlgebraicTopology

/-- Identify a nonnegative term of the intrinsic Adams complex with the
corresponding module of the intrinsic cosimplicial algebra. -/
@[expose] def htAdamsTermIso (R : CommAlgCat.{0} (𝓞 H)) (n : ℕ) :
    ((adamsComplexExtFunctor M).obj R).X (n : ℤ) ≅
      (RelativeAlgebra.underlying Sdisc).obj (((adamsCosimplicialFunctor M).obj R).obj ⦋n⦌) :=
  htAlternatingTermIso ((adamsCosimplicialFunctor M).obj R ⋙ RelativeAlgebra.underlying Sdisc)
    ((adamsComplexFunctor M).obj R) (adamsComplexFunctor_obj M R) n

/-- The cochain isomorphism induced by identifying the underlying cosimplicial
modules of a reduced chart presentation with those of the intrinsic Adams complex. -/
private def htReducedAdamsChartIso (R : CommAlgCat.{0} (𝓞 H))
    (Y : SimplexCategory ⥤ CommAlgCat.{0} (htTwistedAlgebra M v w R))
    (e : Y ⋙ RelativeAlgebra.underlying (htTwistedAlgebra M v w R) ⋙
        ModuleCat.restrictScalars (algebraMap (htFibreRing M v w) (htTwistedAlgebra M v w R)) ≅
      (adamsCosimplicialFunctor M).obj R ⋙ RelativeAlgebra.underlying Sdisc ⋙ ModuleCat.extendScalars (toHtFibreRing M v w)) :
    htChartAlternatingComplex (O := htFibreRing M v w) Y ≅
      ((ModuleCat.extendScalars (toHtFibreRing M v w)).mapHomologicalComplex (.up ℤ)).obj
        ((adamsComplexExtFunctor M).obj R) :=
  htChartAlternatingIso (toHtFibreRing M v w)
    ((adamsCosimplicialFunctor M).obj R ⋙ RelativeAlgebra.underlying Sdisc)
    ((adamsComplexFunctor M).obj R) Y e
    (adamsComplexFunctor_obj M R)

/-- Reading the comparison in a nonnegative term through the Adams term
isomorphism gives the map of cosimplicial modules used to define it. -/
private theorem htReducedAdamsChartIso_read (R : CommAlgCat.{0} (𝓞 H))
    (Y : SimplexCategory ⥤ CommAlgCat.{0} (htTwistedAlgebra M v w R))
    (e : Y ⋙ RelativeAlgebra.underlying (htTwistedAlgebra M v w R) ⋙
        ModuleCat.restrictScalars (algebraMap (htFibreRing M v w) (htTwistedAlgebra M v w R)) ≅
      (adamsCosimplicialFunctor M).obj R ⋙ RelativeAlgebra.underlying Sdisc ⋙
        ModuleCat.extendScalars (toHtFibreRing M v w))
    (n : ℕ) (y : Y.obj ⦋n⦌) :
    let K := (alternatingCofaceMapComplex (ModuleCat (htTwistedAlgebra M v w R))).obj
      (Y ⋙ RelativeAlgebra.underlying _)
    (ModuleCat.extendScalars (toHtFibreRing M v w)).map (htAdamsTermIso M R n).hom
      ((htReducedAdamsChartIso M v w R Y e).hom.f (n : ℤ)
        ((K.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)).inv y)) =
      e.hom.app ⦋n⦌ y :=
  htChartAlternatingIso_read (toHtFibreRing M v w)
    ((adamsCosimplicialFunctor M).obj R ⋙ RelativeAlgebra.underlying Sdisc)
    ((adamsComplexFunctor M).obj R) Y e
    (adamsComplexFunctor_obj M R) n y

private theorem htAdamsChartCoordinate_eq (R : CommAlgCat.{0} (𝓞 H))
    (X : SimplexCategory ⥤ CommAlgCat.{0} (htFibreRing M v w))
    (Y : SimplexCategory ⥤ CommAlgCat.{0} (htTwistedAlgebra M v w R))
    (η : X ⋙ htAlgebraBaseChange (htFibreRing M v w) (htTwistedAlgebra M v w R) ⟶ Y)
    (cmp : Y ⋙ RelativeAlgebra.underlying (htTwistedAlgebra M v w R) ⋙
        ModuleCat.restrictScalars (algebraMap (htFibreRing M v w) (htTwistedAlgebra M v w R)) ≅
      (adamsCosimplicialFunctor M).obj R ⋙ RelativeAlgebra.underlying Sdisc ⋙ ModuleCat.extendScalars (toHtFibreRing M v w))
    (n : ℕ) (a : htTwistedAlgebra M v w R)
    (u : ((RelativeAlgebra.cochains (htFibreRing M v w)).obj X).X n)
    (b : ((adamsComplexExtFunctor M).obj R).X (n : ℤ))
    (he : cmp.hom.app ⦋n⦌ ((η.app ⦋n⦌).hom
        (a ⊗ₜ[htFibreRing M v w] (((RelativeTotal.inclusion (htFibreRing M v w)).app
          ((RelativeAlgebra.modules (htFibreRing M v w)).obj X)).f n u))) =
      (1 : htFibreRing M v w) ⊗ₜ[Sdisc,toHtFibreRing M v w] (htAdamsTermIso M R n).hom b) :
    let O := htFibreRing M v w
    let T := htTwistedAlgebra M v w R
    let N := (RelativeAlgebra.cochains O).obj X
    (htChartAlternatingMap X η ≫ (htReducedAdamsChartIso M v w R Y cmp).hom).f (n : ℤ)
      (a ⊗ₜ[O,algebraMap O T] (N.extendXIso ComplexShape.embeddingUpNat
        (ComplexShape.embeddingUpNat_f n)).inv u) = ((1 : O) ⊗ₜ[Sdisc,toHtFibreRing M v w] b) := by
  intro O T N
  let F := ModuleCat.extendScalars (toHtFibreRing M v w)
  have hi : IsIso (F.map (htAdamsTermIso M R n).hom) := inferInstance
  apply (ModuleCat.mono_iff_injective (F.map (htAdamsTermIso M R n).hom)).mp inferInstance
  change F.map (htAdamsTermIso M R n).hom
    ((htChartAlternatingMap X η ≫ (htReducedAdamsChartIso M v w R Y cmp).hom).f (n : ℤ) _) =
      (ModuleCat.extendScalars (toHtFibreRing M v w)).map (htAdamsTermIso M R n).hom
        ((1 : O) ⊗ₜ[Sdisc,toHtFibreRing M v w] b)
  rw [HomologicalComplex.comp_f]
  change (ModuleCat.extendScalars (toHtFibreRing M v w)).map (htAdamsTermIso M R n).hom
    ((htReducedAdamsChartIso M v w R Y cmp).hom.f (n : ℤ)
      ((htChartAlternatingMap X η).f (n : ℤ)
        (a ⊗ₜ[O,algebraMap O T] (N.extendXIso ComplexShape.embeddingUpNat
          (ComplexShape.embeddingUpNat_f n)).inv u))) = _
  rw [htChartAlternatingMap_apply X η n a u, htReducedAdamsChartIso_read,
    ModuleCat.ExtendScalars.map_tmul]
  exact he

open Masullo.ADII.Hab in
private theorem htFibreSurjective (hw : w.asIdeal.LiesOver v.asIdeal)
    (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ) :
    Function.Surjective (toHtFibreRing M v w) := by
  let t := M.localDivisionFactor v w 1
  let I : Ideal (PowerSeries (w.adicCompletionIntegers H)) := Ideal.span {t}
  let O' := PowerSeries (w.adicCompletionIntegers H) ⧸ I
  have : IsDomain O' := localDivisionFactor_quotient_isDomain M hw 1
  have ht : IsLocalRing.maximalIdeal (w.adicCompletionIntegers H) =
      Ideal.span {t.constantCoeff} :=
    ((M.localDivisionFactor_one_constantCoeff_span s ϖ hϖ).trans
      (localUniformizer_span_eq_maximalIdeal s ϖ hϖ)).symm
  have ht₀ : t.constantCoeff ≠ 0 := by
    intro h
    exact IsDiscreteValuationRing.not_a_field (w.adicCompletionIntegers H)
      (ht.trans (Ideal.span_singleton_eq_bot.mpr h))
  obtain ⟨hm, _, hcomplete⟩ := w353_14_dvrComplete t ht ht₀
  have : IsHausdorff (Ideal.span {Ideal.Quotient.mk I PowerSeries.X}) O' :=
    hm ▸ hcomplete.toIsHausdorff
  obtain ⟨_, _, e, he⟩ := htFibreRing_equiv_localDiscQuotient M v hw
  intro y
  obtain ⟨x, hx⟩ := w353_14_powerSeries_quotient_surjective
    (algebraMap (𝓞 H) (w.adicCompletionIntegers H)) t I (Ideal.mem_span_singleton_self t)
    (fun a => w.exists_algebraMap_sub_mem_span_singleton a ht₀) (e y)
  exact ⟨x, e.injective ((he x).trans hx)⟩

section VertexAlgebras

open HTPresentation

variable (R : (smoothBAlgebras H).FullSubcategory)

local notation "Ad" => Functor.obj (adamsCosimplicialFunctor M) (ObjectProperty.FullSubcategory.obj R)
local notation "O₀" => htFibreRing M v w
local notation "f₀" => toHtFibreRing M v w

local notation "Stage[" B "," U "]" => Functor.obj (adamsCosimplicialDiagram M B) U

section VertexFibres

local notation "E[" U "]" => adamsEnvelope M
  (RingHom.ker (presentationMap H fun p : Fin 1 × ↥U => Subtype.val (Prod.snd p)))

private theorem htTwistedFlat : Module.Flat O₀ (htTwistedAlgebra M v w R.obj) := by
  let J := twistedHtFibreRing M v w
  have : Algebra.Smooth (𝓞 H) R.obj := R.property
  have hf : Module.Flat J (J ⊗[𝓞 H] R.obj) := inferInstance
  apply RingHom.flat_algebraMap_iff.mp
  exact RingHom.Flat.respectsIso.2 _ (twistedHtFibreRingEquiv M v w).symm
    (RingHom.flat_algebraMap_iff.mpr hf)

/-- Paper: Complete III.4.4.1.1, p. 337. After inverting h, the uncompleted
vertex fractions give a faithfully flat cover. This is the normal bundle
calculation after the finite free substitution of powers. -/
private theorem htVertexGeneric (hw : w.asIdeal.LiesOver v.asIdeal)
    (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ)
    (U : Finset R.obj) (hU : Algebra.adjoin (𝓞 H) (U : Set R.obj) = ⊤) :
    let : Algebra Sdisc O₀ := (f₀).toAlgebra
    ∀ b : (htTwistedAlgebra M v w R.obj) →ₐ[O₀] O₀ ⊗[Sdisc] E[U],
      (∀ i : U, b (htTwistedAlgebra.coord M v w i.val) =
        (1 : O₀) ⊗ₜ[Sdisc] algebraMap (MvPolynomial (Fin 1 × U) Sdisc) E[U]
          (MvPolynomial.X (0,i) ^ v.asIdeal.absNorm)) →
      GenericCover (algebraMap O₀ (htTwistedAlgebra M v w R.obj) (f₀ PowerSeries.X)) b := by sorry

/-- Paper: Complete III.4.4.1.1, p. 337. Modulo h the uncompleted vertex
fractions are faithfully flat over the reduced twisted chart. This is the
special residue fibre of the successive divided Frobenius equations. -/
private theorem htVertexResidue (hw : w.asIdeal.LiesOver v.asIdeal)
    (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ)
    (U : Finset R.obj) (hU : Algebra.adjoin (𝓞 H) (U : Set R.obj) = ⊤) :
    let : Algebra Sdisc O₀ := (f₀).toAlgebra
    ∀ b : (htTwistedAlgebra M v w R.obj) →ₐ[O₀] O₀ ⊗[Sdisc] E[U],
      (∀ i : U, b (htTwistedAlgebra.coord M v w i.val) =
        (1 : O₀) ⊗ₜ[Sdisc] algebraMap (MvPolynomial (Fin 1 × U) Sdisc) E[U]
          (MvPolynomial.X (0,i) ^ v.asIdeal.absNorm)) →
      ResidueCover (algebraMap O₀ (htTwistedAlgebra M v w R.obj) (f₀ PowerSeries.X)) b := by sorry

end VertexFibres

/-- Paper: Complete III.4.4.1.1, pp. 336–337. For a single finite generating
presentation, the vertex of the reduced Adams algebra is faithfully flat over
the twisted chart acting through the powers. This is the cover by roots and
simultaneous lifts of the relations. -/
private theorem htFiniteVertexFaithfullyFlat (hw : w.asIdeal.LiesOver v.asIdeal)
    (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ)
    (U : Finset R.obj) (hU : Algebra.adjoin (𝓞 H) (U : Set R.obj) = ⊤)
    (a : Chart (reduce f₀ Stage[R.obj, U]) (htTwistedAlgebra M v w R.obj))
    (ha : ∀ i : U, a.base (htTwistedAlgebra.coord M v w i.val) =
      red f₀ Stage[R.obj, U] ⦋0⦌ (stagePower M R.obj v U i)) :
    Module.FaithfullyFlat (htTwistedAlgebra M v w R.obj) (a.diagram.obj ⦋0⦌) := by
  have := htTwistedFlat M v w R
  exact vertexOfFibres M v R.obj U f₀ (toHtFibreRing_divisionFactor M v w)
    (sw340_n05_flatFibre M v w) R.property hU a (fun i => htTwistedAlgebra.coord M v w i.val)
    ha (fun b hb => ⟨htVertexGeneric M v w R hw s ϖ hϖ U hU b hb,
      htVertexResidue M v w R hw s ϖ hϖ U hU b hb⟩)

section LastVertex

private theorem htOtherUnit (hw : w.asIdeal.LiesOver v.asIdeal)
    (b : HeightOneSpectrum (𝓞 F)) (hb : b ≠ v) (j : ℕ) :
    IsUnit (f₀ (M.divisionFactor b (j+1))) :=
  otherUnit M v hw f₀ (fun x hx =>
    (IsLocalization.map_units (htLocalizedDisc (H := H) w)
      (⟨x,hx⟩ : discUnitMonoid w)).map (algebraMap (htLocalizedDisc (H := H) w) O₀)) b hb j

/-- Paper: Complete III.4.4.1.1, p. 337. For the extra polynomial
variables, extend a simplex by the given roots and arbitrary divided
edge coordinates. Only the values of the roots are prescribed at the
new vertex. The assertion concerns existence alone. -/
private theorem htRootLifting (hw : w.asIdeal.LiesOver v.asIdeal)
    (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ)
    (U : Finset R.obj) (hU : Algebra.adjoin (𝓞 H) (U : Set R.obj) = ⊤)
    (a : Chart (reduce f₀ Stage[R.obj, U]) (htTwistedAlgebra M v w R.obj))
    (ha : ∀ i : U, a.base (htTwistedAlgebra.coord M v w i.val) =
      red f₀ Stage[R.obj, U] ⦋0⦌ (stagePower M R.obj v U i))
    (z : U → (Stage[R.obj, U]).obj ⦋1⦌)
    (hz : ∀ i : U, (vertex Stage[R.obj, U] ⦋1⦌ 1).hom (stagePower M R.obj v U i) -
        (vertex Stage[R.obj, U] ⦋1⦌ 0).hom (stagePower M R.obj v U i) = M.divisionFactor v 1 • z i)
    (n : ℕ) :
    RootLifting (htFibreUniformizer M v w) (qFactorialVal v.asIdeal.absNorm)
      a.diagram (vertexRoots M R.obj U f₀) (fun i => red f₀ Stage[R.obj, U] ⦋1⦌ (z i)) n := by sorry

end LastVertex

/-- Paper: Complete III.4.4.1.1, p. 337. On adjoining one vertex to a
finite generating presentation the last divided difference restricts along
the conormal map to the change of relation lifts. These equations present
the reduced fractions on test rings where the scale acts regularly. -/
private theorem htFiniteLastEdgeEquations (hw : w.asIdeal.LiesOver v.asIdeal)
    (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ)
    (U : Finset R.obj) (hU : Algebra.adjoin (𝓞 H) (U : Set R.obj) = ⊤)
    (P : Algebra.Generators O₀ (htTwistedAlgebra M v w R.obj) U)
    (hp : ∀ i : U, P.val i = htTwistedAlgebra.coord M v w i.val)
    (a : Chart (reduce f₀ Stage[R.obj, U]) (htTwistedAlgebra M v w R.obj))
    (ha : ∀ i, a.base (P.val i) = red f₀ Stage[R.obj, U] ⦋0⦌ (stagePower M R.obj v U i))
    (z : U → (Stage[R.obj, U]).obj ⦋1⦌)
    (hz : ∀ i : U, (vertex Stage[R.obj, U] ⦋1⦌ 1).hom (stagePower M R.obj v U i) -
        (vertex Stage[R.obj, U] ⦋1⦌ 0).hom (stagePower M R.obj v U i) = M.divisionFactor v 1 • z i)
    (n : ℕ) :
    EdgeEquations (htFibreUniformizer M v w) (qFactorialVal v.asIdeal.absNorm)
      P a.diagram (fun i => red f₀ Stage[R.obj, U] ⦋1⦌ (z i)) n := by
  have hf := htFibreSurjective M v w hw s ϖ hϖ
  have hc := clearProjection (discUnitMonoid (H := H) w) (M.divisionFactor v 1)
    (htFibreIdeal M v w) (by rw [htFibreIdeal, Ideal.map_span, Set.image_singleton]) hf
  have hs : ∀ i : U, a.base (htTwistedAlgebra.coord M v w i.val) =
      red f₀ Stage[R.obj, U] ⦋0⦌ (stagePower M R.obj v U i) :=
    fun i => (congrArg a.base (hp i).symm).trans (ha i)
  refine edgeOfRoots a P (stagePower M R.obj v U) ha _ (simplexRegular M v R.obj U 0)
    (stageRegular M v R.obj U) hf hc z hz _ _ (vertexRoots M R.obj U f₀) n ?_
    (rootExtension M v R.obj U f₀ a hf (toHtFibreRing_divisionFactor M v w)
      (htOtherUnit M v w hw) R.property hU _ hs z hz n
      (htRootLifting M v w R hw s ϖ hϖ U hU a hs z hz n))
  let χ := (Algebra.TensorProduct.includeRight : R.obj →ₐ[𝓞 H]
    (twistedHtFibreRing M v w) ⊗[𝓞 H] R.obj)
  refine vertexTest M v R.obj U f₀ a hf (toHtFibreRing_divisionFactor M v w)
    (htOtherUnit M v w hw) R.property hU P χ.toRingHom ?_ hp ha
  intro b
  exact (χ.commutes b).trans
    ((Algebra.TensorProduct.includeLeft : twistedHtFibreRing M v w →ₐ[𝓞 H]
      (twistedHtFibreRing M v w) ⊗[𝓞 H] R.obj).commutes b).symm

private theorem htFiniteStage (hw : w.asIdeal.LiesOver v.asIdeal)
    (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ)
    (U : Finset R.obj) (hU : Algebra.adjoin (𝓞 H) (U : Set R.obj) = ⊤) :
    let X := Stage[R.obj, U]
    let T := htTwistedAlgebra M v w R.obj
    ∃ (P : Algebra.Generators O₀ T U) (a : Chart (reduce f₀ X) T) (z : U → X.obj ⦋1⦌),
      (∀ i : U, P.val i = htTwistedAlgebra.coord M v w i.val) ∧
      (∀ i, a.base (P.val i) = red f₀ X ⦋0⦌ (stagePower M R.obj v U i)) ∧
      (∀ i : U, (vertex X ⦋1⦌ 1).hom (stagePower M R.obj v U i) -
        (vertex X ⦋1⦌ 0).hom (stagePower M R.obj v U i) = M.divisionFactor v 1 • z i) ∧
      Module.FaithfullyFlat T (a.diagram.obj ⦋0⦌) ∧
      ∀ n, EdgeEquations (htFibreUniformizer M v w) (qFactorialVal v.asIdeal.absNorm)
        P a.diagram (fun i => red f₀ X ⦋1⦌ (z i)) n := by
  let J := twistedHtFibreRing M v w
  let : Algebra O₀ (J ⊗[𝓞 H] R.obj) := instAlgebraHtTwistedAlgebra M v w R.obj
  obtain ⟨P, a, z, hp, ha, hz⟩ := twistedStage M R.obj v f₀ (toHtFibreRing_divisionFactor M v w)
    J (twistedHtFibreRingEquiv M v w) (twistedHtFibreRing_algebraMap_B M v w) (fun _ => rfl)
    U hU (stageSurjective U hU)
  exact ⟨P, a, z, hp, ha, hz,
    htFiniteVertexFaithfullyFlat M v w R hw s ϖ hϖ U hU a
      (fun i => (congrArg a.base (hp i).symm).trans (ha i)),
    htFiniteLastEdgeEquations M v w R hw s ϖ hϖ U hU P hp a ha z hz⟩

private theorem htIntrinsicRegular (n : ℕ) :
    IsSMulRegular ((Ad).obj ⦋n⦌) (M.divisionFactor v 1) :=
  IsSMulRegular.of_injective (htAdamsTermIso M R.obj n).inv.hom
    (ConcreteCategory.bijective_of_isIso (htAdamsTermIso M R.obj n).inv).1
    (adamsComplexExt_divisionFactor_regular M R.obj v 1 n)

private theorem htPowerRead (x : R.obj) :
    (htAdamsTermIso M R.obj 0).hom (vertexPower M v R.obj x) = power M R.obj v x :=
  readPower M R.obj v x

private theorem htEdges :
    ∃ z : R.obj → (Ad).obj ⦋1⦌,
      (∀ x : R.obj, (vertex Ad ⦋1⦌ 1).hom (power M R.obj v x) -
        (vertex Ad ⦋1⦌ 0).hom (power M R.obj v x) = M.divisionFactor v 1 • z x) ∧
      ∀ (x : R.obj) (b : ((adamsComplexExtFunctor M).obj R.obj).X 1),
        ((adamsComplexExtFunctor M).obj R.obj).d 0 1 (vertexPower M v R.obj x) =
          M.divisionFactor v 1 • b → z x = (htAdamsTermIso M R.obj 1).hom b := by
  choose b hb using htVertexBoundary M v R.obj
  refine ⟨fun x => (htAdamsTermIso M R.obj 1).hom (b x), fun x => ?_, fun x y hy => ?_⟩
  · have h := readBoundary Ad _ (adamsComplexFunctor_obj M R.obj)
      (M.divisionFactor v 1) (vertexPower M v R.obj x) (b x) (hb x)
    rw [← htPowerRead M v R x]
    exact h
  · exact congrArg (htAdamsTermIso M R.obj 1).hom
      (adamsComplexExt_divisionFactor_regular M R.obj v 1 1 ((hb x).symm.trans hy))

private theorem htChartData :
    ∃ (P : Algebra.Generators O₀ (htTwistedAlgebra M v w R.obj) R.obj)
        (c₀ : Chart (reduce f₀ Ad) (htTwistedAlgebra M v w R.obj)),
      (∀ x, P.val x = htTwistedAlgebra.coord M v w x) ∧
      ∀ x, c₀.base (P.val x) = red f₀ Ad ⦋0⦌ (power M R.obj v x) := by
  let J := twistedHtFibreRing M v w
  let : Algebra O₀ (J ⊗[𝓞 H] R.obj) := instAlgebraHtTwistedAlgebra M v w R.obj
  obtain ⟨P, u, hp, hu⟩ := twistedData M R.obj v f₀ (toHtFibreRing_divisionFactor M v w)
    J (twistedHtFibreRingEquiv M v w) (twistedHtFibreRing_algebraMap_B M v w) (fun _ => rfl)
  obtain ⟨z, hz, -⟩ := htEdges M v R
  obtain ⟨c₀, hc⟩ := chartOfPowers Ad f₀ P _ (toHtFibreRing_divisionFactor M v w)
    (power M R.obj v) z hz u hu
  exact ⟨P, c₀, hp, fun x => by rw [hc]; exact hu x⟩

/-- Paper: Complete III.4.4.1.1, pp. 336–338. The intrinsic vertex presentation,
retaining the ring maps before passing to cochains. The comparison reads the
reduction of every Adams element as a pure tensor, and the chart action is
specified on all vertex powers. -/
theorem htAdams_reduced_presentation (hw : w.asIdeal.LiesOver v.asIdeal) (l : ℕ)
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj) (et : frame.toRingHom.Etale)
    (U : HodgeTateBar O₀ (htFibreUniformizer M v w) v.asIdeal.absNorm l) :
    let T := htTwistedAlgebra M v w R.obj
    let C := (adamsComplexExtFunctor M).obj R.obj
    ∃ (Y : SimplexCategory ⥤ CommAlgCat.{0} T) (η : U.bar ⋙ htAlgebraBaseChange O₀ T ⟶ Y)
      (cmp : Y ⋙ RelativeAlgebra.underlying T ⋙ ModuleCat.restrictScalars (algebraMap O₀ T) ≅
        Ad ⋙ RelativeAlgebra.underlying Sdisc ⋙ ModuleCat.extendScalars f₀)
      (ρ : ∀ n : ℕ, (Ad).obj ⦋n⦌ →+* Y.obj ⦋n⦌),
      (∀ (n : ℕ) x, cmp.hom.app ⦋n⦌ (ρ n x) = (1 : O₀) ⊗ₜ[Sdisc,f₀] x) ∧
      (∀ x : R.obj, ρ 0 ((htAdamsTermIso M R.obj 0).hom (vertexPower M v R.obj x)) =
        algebraMap T (Y.obj ⦋0⦌) (htTwistedAlgebra.coord M v w x)) ∧
      Module.FaithfullyFlat T (Y.obj ⦋0⦌) ∧
      (∀ n, Nonempty (IsColimit (htVertexCofan η (Y.obj ⦋0⦌)
        (fun m k => Y.map (SimplexCategory.const ⦋0⦌ m k)) n))) ∧
      ∀ (i : Fin l) (b : C.X 1) (u : U.bar.obj ⦋1⦌),
        C.d 0 1 (vertexPower M v R.obj (frame (MvPolynomial.X i))) = M.divisionFactor v 1 • b →
        U.embed ⦋1⦌ u = MvPolynomial.X (0,i) →
        ρ 1 ((htAdamsTermIso M R.obj 1).hom b) = (η.app ⦋1⦌).hom ((1 : T) ⊗ₜ[O₀] u) := by
  obtain ⟨s⟩ := localGround_nonempty g hw
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  obtain ⟨P, c₀, hp, hc⟩ := htChartData M v w R
  obtain ⟨z, hz, hz'⟩ := htEdges M v R
  obtain ⟨fr, hfr, he⟩ := htTwistedAlgebra_frame_etale M v w hw R l frame et
  let a := fun i => frame (MvPolynomial.X i)
  let z' : R.obj → c₀.diagram.obj ⦋1⦌ := fun x => red f₀ Ad ⦋1⦌ (z x)
  obtain ⟨hV, hpoints⟩ := ofFiniteStages M R.obj v f₀ R.property
    (htFibreUniformizer M v w) (qFactorialVal v.asIdeal.absNorm)
    (by simp only [qFactorialVal, Nat.zero_div, Finset.sum_const_zero]) (sw340_n05_binom M v w)
    (htTwistedAlgebra.coord M v w) a fr he hfr c₀ (fun x => (hp x) ▸ hc x) z hz
    (htIntrinsicRegular M v R 1) (htFiniteStage M v w R hw s ϖ hϖ)
  have hd : qFactorialVal v.asIdeal.absNorm 1 = 0 := by
    simp only [qFactorialVal, Finset.Icc_self, Finset.sum_singleton, pow_one,
      Nat.div_eq_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v)]
  obtain ⟨η, hη, hu⟩ := presentation c₀.diagram (fun i => z' (a i)) fr he hd
    (reducedRegular M v R.obj R.property f₀ (toHtFibreRing_divisionFactor M v w)
      (sw340_n05_flatFibre M v w) c₀) hV.toFlat hpoints
    (fun θ j i => reducedSubdivision Ad f₀ c₀ _ (power M R.obj v)
      z hz (htIntrinsicRegular M v R) θ j (a i)) U.bar U.embed U.inj U.lattice U.subdivision
  refine ⟨c₀.diagram, η, comparison f₀ Ad c₀, fun n => red f₀ Ad ⦋n⦌,
    fun n => comparison_red f₀ Ad c₀ ⦋n⦌, ?_, hV, hη, ?_⟩
  · intro x
    rw [htPowerRead, c₀.action_zero, ← hp x]
    exact (hc x).symm
  · intro i b u hb hemb
    rw [hu i u hemb]
    exact congrArg (red f₀ Ad ⦋1⦌) (hz' (a i) b hb).symm

end VertexAlgebras


/-- Paper: Complete Theorem III.4.4.1.1 (proof), pp. 336–338, especially the
groupoid calculation on p. 337. The reduced Adams presentation over the twisted
chart is the bar algebra with one copy of a faithfully flat vertex algebra in
each vertex position. The maps of the presentation reindex these copies along
simplex maps. The linear identification with the intrinsic Adams terms carries
the frame coordinates and divided edges in the two displayed simplex degrees.

The algebraic input is the ramified Witt description of relation lifts, the
identification of the annihilator of τ(t) with the divided group, and the
normal-direction splitting furnished by the étale frame. Taking cochains of
this presentation and descending along the cover are separate arguments. -/
theorem adamsComplex_integralHodgeTate_vertex_presentation (hw : w.asIdeal.LiesOver v.asIdeal)
    (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ)
    (R : (smoothBAlgebras H).FullSubcategory) (l : ℕ)
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj) (et : frame.toRingHom.Etale) :
    ∃ U : HodgeTateBar (htFibreRing M v w) (htFibreUniformizer M v w) v.asIdeal.absNorm l,
      let O := htFibreRing M v w
      let T := htTwistedAlgebra M v w R.obj
      let j := algebraMap O T
      let f := toHtFibreRing M v w
      let C := (adamsComplexExtFunctor M).obj R.obj
      let N := (RelativeAlgebra.cochains O).obj U.bar
      let inc := (RelativeTotal.inclusion O).app ((RelativeAlgebra.modules O).obj U.bar)
      ∃ (Y : SimplexCategory ⥤ CommAlgCat.{0} T)
        (η : U.bar ⋙ htAlgebraBaseChange O T ⟶ Y)
        (V : CommAlgCat.{0} T)
        (vertex : ∀ n : SimplexCategory, Fin (n.len+1) → (V ⟶ Y.obj n))
        (cmp : Y ⋙ RelativeAlgebra.underlying T ⋙ ModuleCat.restrictScalars j ≅
          (adamsCosimplicialFunctor M).obj R.obj ⋙ RelativeAlgebra.underlying Sdisc ⋙ ModuleCat.extendScalars f),
        Module.FaithfullyFlat T V ∧
        (∀ n, Nonempty (IsColimit (htVertexCofan η V vertex n))) ∧
        (∀ {n m : SimplexCategory} (θ : n ⟶ m) (k : Fin (n.len+1)),
          vertex n k ≫ Y.map θ = vertex m (θ.toOrderHom k)) ∧
        ∀ i : Fin l,
          let x := frame (MvPolynomial.X i)
          let a := vertexPower M v R.obj x
          ∀ (b : C.X 1) (u : N.X 0) (z : N.X 1),
            C.d 0 1 a = M.divisionFactor v 1 • b →
            U.embed ⦋0⦌ (inc.f 0 u) = 1 →
            U.embed ⦋1⦌ (inc.f 1 z) = MvPolynomial.X (0,i) →
            cmp.hom.app ⦋0⦌ ((η.app ⦋0⦌).hom (htTwistedAlgebra.coord M v w x ⊗ₜ[O] inc.f 0 u)) =
              (1 : O) ⊗ₜ[Sdisc,f] (htAdamsTermIso M R.obj 0).hom a ∧
            cmp.hom.app ⦋1⦌ ((η.app ⦋1⦌).hom ((1 : T) ⊗ₜ[O] inc.f 1 z)) =
              (1 : O) ⊗ₜ[Sdisc,f] (htAdamsTermIso M R.obj 1).hom b := by
  obtain ⟨P, c₀, hp, hc⟩ := htChartData M v w R
  obtain ⟨z, hz, hz'⟩ := htEdges M v R
  obtain ⟨fr, hfr, he⟩ := htTwistedAlgebra_frame_etale M v w hw R l frame et
  obtain ⟨U⟩ := exists_hodgeTateBar M v hw l
  let X := (adamsCosimplicialFunctor M).obj R.obj
  let f := toHtFibreRing M v w
  let a := fun i => frame (MvPolynomial.X i)
  let z' : R.obj → c₀.diagram.obj ⦋1⦌ := fun x => HTPresentation.red f X ⦋1⦌ (z x)
  obtain ⟨hV, hpoints⟩ := HTPresentation.ofFiniteStages M R.obj v f R.property
    (htFibreUniformizer M v w) (qFactorialVal v.asIdeal.absNorm)
    (by simp only [qFactorialVal, Nat.zero_div, Finset.sum_const_zero]) (sw340_n05_binom M v w)
    (htTwistedAlgebra.coord M v w) a fr he hfr c₀ (fun x => (hp x) ▸ hc x) z hz
    (htIntrinsicRegular M v R 1) (htFiniteStage M v w R hw s ϖ hϖ)
  have hd : qFactorialVal v.asIdeal.absNorm 1 = 0 := by
    simp only [qFactorialVal, Finset.Icc_self, Finset.sum_singleton, pow_one,
      Nat.div_eq_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v)]
  obtain ⟨η, hη, hw'⟩ := HTPresentation.presentation c₀.diagram (fun i => z' (a i)) fr he hd
    (HTPresentation.reducedRegular M v R.obj R.property f (toHtFibreRing_divisionFactor M v w)
      (sw340_n05_flatFibre M v w) c₀) hV.toFlat hpoints
    (fun θ j i => HTPresentation.reducedSubdivision X f c₀ _ (HTPresentation.power M R.obj v)
      z hz (htIntrinsicRegular M v R) θ j (a i)) U.bar U.embed U.inj U.lattice U.subdivision
  refine ⟨U, c₀.diagram, η, _, HTPresentation.vertex c₀.diagram,
    HTPresentation.comparison f X c₀, hV, hη, fun θ k => (c₀.diagram.map_comp _ _).symm, ?_⟩
  intro i x p b u t hb hu ht
  constructor
  · have hu' : ((RelativeTotal.inclusion (htFibreRing M v w)).app
        ((RelativeAlgebra.modules (htFibreRing M v w)).obj U.bar)).f 0 u = (1 : U.bar.obj ⦋0⦌) :=
      U.inj _ (hu.trans (map_one _).symm)
    rw [hu', ← hp x]
    have h : (η.app ⦋0⦌).hom (P.val x ⊗ₜ[htFibreRing M v w] (1 : U.bar.obj ⦋0⦌)) =
        HTPresentation.red f X ⦋0⦌ (HTPresentation.power M R.obj v x) :=
      ((η.app ⦋0⦌).hom.commutes (P.val x)).trans ((c₀.action_zero _).trans (hc x))
    rw [h]
    exact (HTPresentation.comparison_red f X c₀ _ _).trans
      (congrArg (fun y => (1 : htFibreRing M v w) ⊗ₜ[Sdisc,f] y) (htPowerRead M v R x).symm)
  · rw [hw' i _ ht]
    have h : z' (a i) = HTPresentation.red f X ⦋1⦌ ((htAdamsTermIso M R.obj 1).hom b) :=
      congrArg (HTPresentation.red f X ⦋1⦌) (hz' x b hb)
    rw [h]
    exact HTPresentation.comparison_red f X c₀ _ _

/-- Paper: Complete Theorem III.4.4.1.1, pp. 336, 338. Compatibility of the comparison with the
Bockstein for `t`: there is a bar model `U` such that the derived comparison map
`C_Ad(R) ⊗ᴸ_S O → C_Ad(R) ⊗_S O` is an isomorphism (`t` acts through the divided boundary only)
and an equivalence `α` of the extended Adams complex with the bar complex over the twisted chart
which, for each frame coordinate `x_i`, carries the class of the vertex power `x_i^Q` (whose
divided boundary `b` is the Bockstein representative, `C.d a = d_{v,1} · b`) to the class of the
coordinate `x_i ∈ R'`, and the class of `b` to the class of the primitive coordinate `z_i`
(`U.embed [1] z = X_{(0,i)}`). Together with `htTwistedAlgebra_frame_etale` this is the assertion
that the Bockstein of the frame coordinate represented by `X_i^Q` is the primitive coordinate
`z_i` of the `i`-th copy of `𝒰`, with sign fixed by `Y₁^Q - Y₀^Q = t Z`.

Deviation: only the classes of the frame generators and of their Bockstein boundaries are
asserted to be matched (the identification of the whole Bockstein complex with the bar cochains
is false: in local degree one the former is the de Rham complex of `O[x]`, see
`adamsComplex_integralHodgeTate_degreeOne_bockstein`). -/
theorem adamsComplex_integralHodgeTate_bockstein (hw : w.asIdeal.LiesOver v.asIdeal)
    (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ)
    (R : (smoothBAlgebras H).FullSubcategory) (l : ℕ)
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj) (et : frame.toRingHom.Etale) :
    ∃ U : HodgeTateBar (htFibreRing M v w) (htFibreUniformizer M v w) v.asIdeal.absNorm l,
      let O := htFibreRing M v w
      let f := toHtFibreRing M v w
      let C := (adamsComplexExtFunctor M).obj R.obj
      let D := derivedExtensionScalarsGeneral.{0,0,0} f
      let A := ((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj C
      let B := htBarChartComplex M v w U R.obj
      let T := htTwistedAlgebra M v w R.obj
      let j := algebraMap O T
      let N := (RelativeAlgebra.cochains O).obj U.bar
      let inc := (RelativeTotal.inclusion O).app ((RelativeAlgebra.modules O).obj U.bar)
      let e := fun n => N.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
      IsIso (D.comparison.app C) ∧
      ∃ α : DerivedCategory.Q.obj A ≅ DerivedCategory.Q.obj B, ∀ i : Fin l,
        let x := frame (MvPolynomial.X i)
        let a := vertexPower M v R.obj x
        ∃ (b : C.X 1) (u : N.X 0) (z : N.X 1),
          C.d 0 1 a = M.divisionFactor v 1 • b ∧
          U.embed ⦋0⦌ (inc.f 0 u) = 1 ∧
          U.embed ⦋1⦌ (inc.f 1 z) = MvPolynomial.X (0,i) ∧
          transportsClass α 0 ((1 : O) ⊗ₜ[Sdisc,f] a)
            (htTwistedAlgebra.coord M v w x ⊗ₜ[O,j] (e 0).inv u) ∧
          transportsClass α 1 ((1 : O) ⊗ₜ[Sdisc,f] b)
            ((1 : T) ⊗ₜ[O,j] (e 1).inv z) := by
  obtain ⟨U, Y, η, V, vertex, cmp, hV, hc, hn, htrack⟩ :=
    adamsComplex_integralHodgeTate_vertex_presentation M v w hw s ϖ hϖ R l frame et
  let q := htChartAlternatingMap U.bar η ≫ (htReducedAdamsChartIso M v w R.obj Y cmp).hom
  have hq₀ := htVertexCoproduct_quasiIso η V vertex hV hc hn
  have hflat : Module.Flat (htFibreRing M v w) (htTwistedAlgebra M v w R.obj) := by
    let O := htFibreRing M v w
    let T := htTwistedAlgebra M v w R.obj
    obtain ⟨fr, _, he⟩ := htTwistedAlgebra_frame_etale M v w hw R l frame et
    let : Algebra (MvPolynomial (Fin l) O) T := fr.toRingHom.toAlgebra
    have : IsScalarTower O (MvPolynomial (Fin l) O) T :=
      IsScalarTower.of_algebraMap_eq fun a => (fr.commutes a).symm
    have hf : Module.Flat (MvPolynomial (Fin l) O) T :=
      RingHom.flat_algebraMap_iff.mp (RingHom.Etale.iff_flat_and_formallyUnramified.mp he).1
    exact Module.Flat.trans O (MvPolynomial (Fin l) O) T
  have hq₁ := htChartAlternatingMap_quasiIso U.bar η hflat hq₀
  have hq : QuasiIso q := quasiIso_comp _ _ (hφ := hq₁)
  let α := (@asIso _ _ _ _ (DerivedCategory.Q.map q)
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq)).symm
  refine ⟨U, htComparison M v w R.obj, α, ?_⟩
  intro i
  let x := frame (MvPolynomial.X i)
  obtain ⟨b, hb⟩ := htVertexBoundary M v R.obj x
  obtain ⟨u, z, hu, hz⟩ := htBarRepresentatives U i
  obtain ⟨ha, hz'⟩ := htrack i b u z hb hu hz
  have ha' := htAdamsChartCoordinate_eq M v w R.obj U.bar Y η cmp 0
    (htTwistedAlgebra.coord M v w x) u (vertexPower M v R.obj x) ha
  have hb' := htAdamsChartCoordinate_eq M v w R.obj U.bar Y η cmp 1
    (1 : htTwistedAlgebra M v w R.obj) z b hz'
  let N := (RelativeAlgebra.cochains (htFibreRing M v w)).obj U.bar
  let Y₀ := (RelativeAlgebra.modules (htFibreRing M v w)).obj U.bar
  have huv : U.embed ⦋0⦌ u.val = 1 :=
    (congrArg (U.embed ⦋0⦌) (RelativeTotal.inclusion_val Y₀ 0 u)).symm.trans hu
  have hzv : U.embed ⦋1⦌ z.val = MvPolynomial.X (0,i) :=
    (congrArg (U.embed ⦋1⦌) (RelativeTotal.inclusion_val Y₀ 1 z)).symm.trans hz
  have hu₀ : N.d 0 1 u = 0 := htBarUnit_cycle U u huv
  have hz₀ : N.d 1 2 z = 0 := htBarPrimitive_cycle U i z hzv
  have hu₁ := htTensorCycle N 0 u hu₀ (htTwistedAlgebra.coord M v w x)
  have hz₁ := htTensorCycle N 1 z hz₀ (1 : htTwistedAlgebra M v w R.obj)
  exact ⟨b, u, z, hb, hu, hz, htTransports_of_qi q hq 0 _ _ hu₁ ha',
    htTransports_of_qi q hq 1 _ _ hz₁ hb'⟩

end PresentationComparison

end BocksteinClasses

/-- Paper: Complete Theorem III.4.4.1.1, (III.4.4.1.3), p. 336. For a smooth `R` with an étale
frame of dimension `l` we have, in this frame, an equivalence

`C_Ad(R) ⊗ᴸ_S O ≃ R' ⊗_O RΓ(B𝒰^l, 𝒪)`,

with `𝒰` the group of (III.4.4.1.2) formed with `Q = Q_v = |A/𝔭_v|` and the divided scalars
`π_v^{w_Q(n)}` of `htFibreUniformizer`. -/
theorem adamsComplex_integralHodgeTate (hw : w.asIdeal.LiesOver v.asIdeal)
    (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ)
    (R : (smoothBAlgebras H).FullSubcategory) (l : ℕ)
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj) (et : frame.toRingHom.Etale) :
    ∃ U : HodgeTateBar (htFibreRing M v w) (htFibreUniformizer M v w) v.asIdeal.absNorm l,
      Nonempty ((bch (toHtFibreRing M v w)).obj ((adamsDerivedFunctor M).obj R.obj) ≅
        htBarChart M v w U R.obj) := by
  obtain ⟨U, h, α, _⟩ :=
    adamsComplex_integralHodgeTate_bockstein M v w hw s ϖ hϖ R l frame et
  let D := CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0}
    (toHtFibreRing M v w)
  exact ⟨U, ⟨@asIso _ _ _ _ (D.comparison.app ((adamsComplexExtFunctor M).obj R.obj)) h ≪≫ α⟩⟩

section sw340_n05_specialization

open CochainComplex.DerivedExtensionScalars Masullo.ADII.Hab

private theorem sw340_n05_terms {S T : Type} [CommRing S] [CommRing T]
    (t : S) (C : CochainComplex (ModuleCat.{0} S) ℤ) (hC : ∀ i, IsSMulRegular (C.X i) t)
    (f : S →+* T) (hf : ∃ g : (S ⧸ Ideal.span {t}) →+* T, g.Flat ∧
      g.comp (Ideal.Quotient.mk _) = f)
    (h : IsIso ((derivedExtensionScalarsGeneral.{0,0,0} f).comparison.app C))
    (Ω : CochainComplex (ModuleCat.{0} T) ℕ)
    (e : ((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (bockstein t C hC) ≅ Ω.extend ComplexShape.embeddingUpNat) (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{0} T) i).obj
      ((bch f).obj (DerivedCategory.Q.obj C)) ≅ (Ω.extend ComplexShape.embeddingUpNat).X i) := by
  obtain ⟨ρ, _⟩ := bockstein_flat_specialization t C hC f hf i
  let D := derivedExtensionScalarsGeneral.{0,0,0} f
  let A := ((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj C
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} T) i
  exact ⟨H.mapIso (@asIso _ _ _ _ (D.comparison.app C) h) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} T) i).app A ≪≫ ρ.symm ≪≫
      (HomologicalComplex.eval _ _ i).mapIso e⟩

end sw340_n05_specialization

section HTCompletion

open CochainComplex CochainComplex.DerivedExtensionScalars

variable {S T : Type} [CommRing S] [CommRing T]
local notation "ChMap(" G ")" => CategoryTheory.Functor.mapHomologicalComplex G (ComplexShape.up ℤ)

-- A regular element on each term stays regular on the cones and countable products
-- used to compute derived completion.
private theorem htConeRegular (t : S) {K : CochainComplex (ModuleCat.{0} S) ℤ} (d : K ⟶ K)
    (h : ∀ i, IsSMulRegular (K.X i) t) (i : ℤ) :
    IsSMulRegular ((mappingCone d).X i) t := by
  let e := (HomologicalComplex.homotopyCofiber.XIsoBiprod d i (i + 1) rfl ≪≫
    ModuleCat.biprodIsoProd _ _).toLinearEquiv
  refine IsSMulRegular.of_injective e e.injective ?_
  intro x y hxy
  exact Prod.ext (h (i + 1) (congrArg Prod.fst hxy)) (h i (congrArg Prod.snd hxy))

private theorem htCompleteRegular (t a : S) (K : CochainComplex (ModuleCat.{0} S) ℤ) (h : ∀ i, IsSMulRegular (K.X i) t)
    (i : ℤ) : IsSMulRegular ((derivedElemCompletion a K).X i) t := by
  refine htConeRegular t (derivedElemOneMinusShift a K) ?_ (i + -1)
  intro j
  let e := (PreservesProduct.iso (HomologicalComplex.eval _ _ j) (derivedElemStage a K) ≪≫
    ModuleCat.piIsoPi _).toLinearEquiv
  exact IsSMulRegular.of_injective e e.injective
    (IsSMulRegular.pi (f := fun n : ℕ => (derivedElemStage a K n).X j)
      (fun n => htConeRegular t ((a ^ (n + 1)) • 𝟙 K) h j))

-- A finite quotient of a Noetherian ring is finitely presented as a module.
-- Consequently ordinary extension of scalars commutes with countable products.
private theorem htProducts [IsNoetherianRing S] (f : S →+* T) (hf : Function.Surjective f) :
    PreservesLimitsOfShape (Discrete ℕ) (ModuleCat.extendScalars.{0,0,0} f) := by
  let := f.toAlgebra
  have : Module.Finite S T := RingHom.Finite.of_surjective f hf
  have := Module.finitePresentation_of_finite S T
  let G := ModuleCat.extendScalars.{0,0,0} f
  suffices ∀ X : ℕ → ModuleCat.{0} S, IsIso (piComparison G X) by
    let : ∀ X : ℕ → ModuleCat.{0} S, PreservesLimit (Discrete.functor X) G :=
      fun X => PreservesProduct.of_iso_comparison G X
    exact preservesLimitsOfShape_of_discrete _
  intro X
  let Y := fun n => G.obj (X n)
  let p₀ := ModuleCat.ofHom (TensorProduct.piRightHom S T T (fun n => X n))
  let p : G.obj (ModuleCat.of S (∀ n, X n)) ⟶ ModuleCat.of T (∀ n, Y n) := p₀
  have hp : IsIso p := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact TensorProduct.piRightHom_bijective_of_finitePresentation
      (R := S) (N := T) (M := fun n => X n) T
  have he : piComparison G X = G.map (ModuleCat.piIsoPi X).hom ≫ p ≫
      (ModuleCat.piIsoPi Y).inv := by
    apply Pi.hom_ext
    intro n
    rw [piComparison_comp_π, Category.assoc, Category.assoc, ModuleCat.piIsoPi_inv_kernel_ι]
    have hproj : p ≫ ModuleCat.ofHom (LinearMap.proj n) =
        G.map (ModuleCat.ofHom (LinearMap.proj (φ := fun n => X n) n)) := by
      apply ModuleCat.ExtendScalars.hom_ext
      intro x
      rfl
    rw [hproj, ← G.map_comp, ModuleCat.piIsoPi_hom_ker_subtype]
  rw [he]
  infer_instance

private theorem htMapScalar (f : S →+* T) (K : CochainComplex (ModuleCat.{0} S) ℤ) (a : S) :
    (ChMap(ModuleCat.extendScalars f)).map (a • 𝟙 K) =
      f a • 𝟙 ((ChMap(ModuleCat.extendScalars f)).obj K) := by
  let := f.toAlgebra
  ext i : 1
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  exact (TensorProduct.smul_tmul (R := S) a (1 : T) x).symm

private theorem htConeQuasi {K L : CochainComplex (ModuleCat.{0} T) ℤ} (d : K ⟶ K) (d' : L ⟶ L)
    (u : K ⟶ L) (h : d ≫ u = u ≫ d') (hu : QuasiIso u) :
    QuasiIso (mappingCone.map d d' u u h) := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  let m := DerivedCategory.Q.mapTriangle.map (mappingCone.triangleMap d d' u u h)
  have e : IsIso (DerivedCategory.Q.map u) := inferInstance
  exact Pretriangulated.isIso₃_of_isIso₁₂ m
    (DerivedCategory.mappingCone_triangle_distinguished d)
    (DerivedCategory.mappingCone_triangle_distinguished d') e e

-- Naturality of the comparison between the image of a cone and the cone of the image.
private theorem htConeNaturality {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (H : C ⥤ D) [H.Additive] {F₁ G₁ F₂ G₂ : CochainComplex C ℤ}
    (φ₁ : F₁ ⟶ G₁) (φ₂ : F₂ ⟶ G₂) (f : F₁ ⟶ F₂) (g : G₁ ⟶ G₂) (hf : φ₁ ≫ g = f ≫ φ₂)
    (hf' : (H.mapHomologicalComplex (.up ℤ)).map φ₁ ≫ (H.mapHomologicalComplex (.up ℤ)).map g =
      (H.mapHomologicalComplex (.up ℤ)).map f ≫ (H.mapHomologicalComplex (.up ℤ)).map φ₂) :
    mappingCone.map _ _ ((H.mapHomologicalComplex (.up ℤ)).map f)
        ((H.mapHomologicalComplex (.up ℤ)).map g) hf' ≫
        (mappingCone.mapHomologicalComplexIso φ₂ H).inv =
      (mappingCone.mapHomologicalComplexIso φ₁ H).inv ≫
        (H.mapHomologicalComplex (.up ℤ)).map (mappingCone.map φ₁ φ₂ f g hf) := by
  ext n
  dsimp [mappingCone.mapHomologicalComplexIso]
  rw [mappingCone.mapHomologicalComplexXIso_eq φ₂ H n (n + 1) rfl,
    mappingCone.mapHomologicalComplexXIso_eq φ₁ H n (n + 1) rfl]
  rw [mappingCone.ext_from_iff _ (n + 1) n rfl]
  constructor
  · simp [mappingCone.map]
    rw [← H.map_comp, ← H.map_comp]
    congr 1
    simp
  · simp [mappingCone.map]
    rw [← H.map_comp, ← H.map_comp]
    congr 1
    simp

variable (G : ModuleCat.{0} S ⥤ ModuleCat.{0} T) [G.Additive]
    (a : S) (b : T) (K : CochainComplex (ModuleCat.{0} S) ℤ) (L : CochainComplex (ModuleCat.{0} T) ℤ)

-- Compare each power cone, retaining compatibility with the transition maps.
private theorem htStageMaps (hs : ∀ n : ℕ, (ChMap(G)).map (a ^ n • 𝟙 K) =
      b ^ n • 𝟙 ((ChMap(G)).obj K))
    (u : (ChMap(G)).obj K ⟶ L) (hu : QuasiIso u) :
    ∃ p : ∀ n, (ChMap(G)).obj (derivedElemStage a K n) ⟶ derivedElemStage b L n,
      (∀ n, QuasiIso (p n)) ∧ ∀ n, (ChMap(G)).map (derivedElemStep a K n) ≫ p n =
        p (n + 1) ≫ derivedElemStep b L n := by
  let F := ChMap(G)
  let d := fun n : ℕ => a ^ (n + 1) • 𝟙 K
  let d' := fun n : ℕ => b ^ (n + 1) • 𝟙 L
  have sq (n : ℕ) : F.map (d n) ≫ u = u ≫ d' n := by
    simp only [F, d, d', hs, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]
  let e := fun n => mappingCone.mapHomologicalComplexIso (d n) G
  let v := fun n => mappingCone.map _ _ u u (sq n)
  refine ⟨fun n => (e n).hom ≫ v n, fun n =>
    quasiIso_comp (e n).hom (v n) (hφ' := htConeQuasi _ _ u (sq n) hu), ?_⟩
  intro n
  have h : d (n + 1) ≫ 𝟙 K = (a • 𝟙 K) ≫ d n := by
    simp only [d, Category.comp_id, Linear.comp_smul, smul_smul, pow_succ a (n + 1)]
  have h' : F.map (d (n + 1)) ≫ F.map (𝟙 K) = F.map (a • 𝟙 K) ≫ F.map (d n) := by
    rw [← F.map_comp, h, F.map_comp]
  have ht : F.map (a • 𝟙 K) = b • 𝟙 (F.obj K) := by simpa only [pow_one] using hs 1
  have hb : d' (n + 1) ≫ 𝟙 L = (b • 𝟙 L) ≫ d' n := by
    simp only [d', Category.comp_id, Linear.comp_smul, smul_smul, pow_succ b (n + 1)]
  let A := mappingCone.map _ _ (a • 𝟙 K) (𝟙 K) h
  let B := mappingCone.map _ _ (F.map (a • 𝟙 K)) (F.map (𝟙 K)) h'
  let C := mappingCone.map _ _ (b • 𝟙 L) (𝟙 L) hb
  have hnat : F.map A ≫ (e n).hom = (e (n + 1)).hom ≫ B := by
    apply (e n).eq_comp_inv.mp
    rw [Category.assoc]
    exact (e (n + 1)).inv_comp_eq.mp (htConeNaturality G _ _ _ _ h h').symm
  have hsquare : B ≫ v n = v (n + 1) ≫ C := by
    dsimp only [B, v, C]
    rw [← mappingCone.map_comp, ← mappingCone.map_comp]
    congr 1 <;> simp only [ht, F.map_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]
  have hstep : F.map A ≫ (e n).hom ≫ v n = ((e (n + 1)).hom ≫ v (n + 1)) ≫ C := by
    rw [← Category.assoc, hnat, Category.assoc, hsquare, Category.assoc]
  rw [derivedElemStep_def, derivedElemStep_def]
  exact hstep

-- The product comparison intertwines the two one-minus-shift operators.
private theorem htMilnorMap [PreservesLimitsOfShape (Discrete ℕ) G]
    (p : ∀ n, (ChMap(G)).obj (derivedElemStage a K n) ⟶ derivedElemStage b L n)
    (hp : ∀ n, QuasiIso (p n))
    (hs : ∀ n, (ChMap(G)).map (derivedElemStep a K n) ≫ p n = p (n + 1) ≫ derivedElemStep b L n) :
    ∃ q : (ChMap(G)).obj (∏ᶜ derivedElemStage a K) ⟶ ∏ᶜ derivedElemStage b L,
      QuasiIso q ∧ (ChMap(G)).map (derivedElemOneMinusShift a K) ≫ q =
        q ≫ derivedElemOneMinusShift b L := by
  let F := ChMap(G)
  let q := piComparison F (derivedElemStage a K) ≫ Limits.Pi.map p
  have hq (n : ℕ) : q ≫ Pi.π (derivedElemStage b L) n =
      F.map (Pi.π (derivedElemStage a K) n) ≫ p n := by
    dsimp only [q]
    rw [Category.assoc, Pi.map_π, ← Category.assoc, piComparison_comp_π]
  refine ⟨q, ?_, ?_⟩
  · have : QuasiIso (Limits.Pi.map p) := by
      have := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape
        (A := ModuleCat.{0} T) (I := ℕ)
      let τ : Discrete.functor (fun n => F.obj (derivedElemStage a K n)) ⟶
          Discrete.functor (derivedElemStage b L) := Discrete.natTrans fun n => p n.as
      exact MorphismProperty.limMap (W := HomologicalComplex.quasiIso _ (.up ℤ)) τ
        fun n => (HomologicalComplex.mem_quasiIso_iff _).mpr (hp n.as)
    exact quasiIso_comp (piComparison F (derivedElemStage a K)) (Limits.Pi.map p)
  · apply Pi.hom_ext
    intro n
    rw [Category.assoc, hq, ← F.map_comp_assoc, derivedElemOneMinusShift_π, F.map_sub,
      F.map_comp, Preadditive.sub_comp, Category.assoc, hs, Category.assoc q,
      derivedElemOneMinusShift_π, Preadditive.comp_sub, hq, ← Category.assoc q, hq, Category.assoc]

private theorem htMilnorQuasi [PreservesLimitsOfShape (Discrete ℕ) G]
    (hs : ∀ n : ℕ, (ChMap(G)).map (a ^ n • 𝟙 K) = b ^ n • 𝟙 ((ChMap(G)).obj K))
    (u : (ChMap(G)).obj K ⟶ L) (hu : QuasiIso u) :
    Nonempty (DerivedCategory.Q.obj ((ChMap(G)).obj (derivedElemCompletion a K)) ≅
      DerivedCategory.Q.obj (derivedElemCompletion b L)) := by
  obtain ⟨p, hp, hs'⟩ := htStageMaps G a b K L hs u hu
  obtain ⟨q, hq, he⟩ := htMilnorMap G a b K L p hp hs'
  let d := derivedElemOneMinusShift a K
  let v := mappingCone.map _ _ q q he
  have hv := (CochainComplex.quasiIso_shift_iff v (-1)).mpr (htConeQuasi _ _ q he hq)
  let e := ((ChMap(G)).commShiftIso (-1 : ℤ)).app (mappingCone d) ≪≫
    (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso (mappingCone.mapHomologicalComplexIso d G)
  exact ⟨DerivedCategory.Q.mapIso e ≪≫ @asIso _ _ _ _ (DerivedCategory.Q.map (v⟦(-1 : ℤ)⟧'))
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hv)⟩

-- Represent the given derived isomorphism by two quasi-isomorphisms into Z.
-- Complete both legs, using scalar extension on the first and the identity on the second.
private theorem htCompletionIso [IsNoetherianRing S] (f : S →+* T) (hf : Function.Surjective f)
    (α : DerivedCategory.Q.obj ((ChMap(ModuleCat.extendScalars f)).obj K) ≅
      DerivedCategory.Q.obj L) :
    Nonempty (DerivedCategory.Q.obj
      ((ChMap(ModuleCat.extendScalars f)).obj (derivedElemCompletion a K)) ≅
        DerivedCategory.Q.obj (derivedElemCompletion (f a) L)) := by
  obtain ⟨Z, u, s, hs, he⟩ := DerivedCategory.left_fac α.hom
  have hu : IsIso (DerivedCategory.Q.map u) := by
    have h : DerivedCategory.Q.map u = α.hom ≫ DerivedCategory.Q.map s := by
      rw [he, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [h]
    infer_instance
  have : (ModuleCat.extendScalars.{0,0,0} f).Additive := by
    have : (ModuleCat.extendScalars.{0,0,0} f).IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj f).isLeftAdjoint
    have : PreservesBinaryBiproducts (ModuleCat.extendScalars.{0,0,0} f) :=
      preservesBinaryBiproducts_of_preservesBinaryCoproducts _
    exact CategoryTheory.Functor.additive_of_preservesBinaryBiproducts _
  have := htProducts f hf
  obtain ⟨e⟩ := htMilnorQuasi (ModuleCat.extendScalars f) a (f a) K Z
    (fun n => by rw [htMapScalar, map_pow]) u ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hu)
  obtain ⟨e'⟩ := htMilnorQuasi (𝟭 (ModuleCat.{0} T)) (f a) (f a) L Z
    (fun _ => rfl) s ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hs)
  exact ⟨e ≪≫ e'.symm⟩

end HTCompletion

section HTFibreCompletion

open CochainComplex.DerivedExtensionScalars Masullo.ADII.Hab

private theorem htCompletedComparison (R : CommAlgCat.{0} (𝓞 H)) :
    IsIso ((derivedExtensionScalarsGeneral.{0,0,0} (toHtFibreRing M v w)).comparison.app
      (derivedElemCompletion (PowerSeries.X : Sdisc) ((adamsComplexExtFunctor M).obj R))) := by
  obtain ⟨φ, hφ, e⟩ := sw340_n05_flatFibre M v w
  rw [← e]
  exact isIso_baseChange_comparison_comp_flat _ φ hφ _
    (Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl
      (IsRegular.of_ne_zero (htFactorNe M v)) _
      (htCompleteRegular _ _ _ (adamsComplexExt_divisionFactor_regular M R v 1)))

end HTFibreCompletion

/-- Paper: Complete Theorem III.4.4.1.1, p. 336. For `GΩ_R`, the derived `h`-adic completion of
`C_Ad(R)` of (III.4.2.4.5), the right side of (III.4.4.1.3) is derived `h`-completed over `O`.
Here `O` is a direct summand of `S/t`, hence perfect over `S`. -/
theorem deformedDeRham_integralHodgeTate_completed (hw : w.asIdeal.LiesOver v.asIdeal)
    (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ)
    (R : (smoothBAlgebras H).FullSubcategory) (l : ℕ)
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj) (et : frame.toRingHom.Etale) :
    ∃ U : HodgeTateBar (htFibreRing M v w) (htFibreUniformizer M v w) v.asIdeal.absNorm l,
      Nonempty ((bch (toHtFibreRing M v w)).obj
          (DerivedCategory.Q.obj (derivedElemCompletion (PowerSeries.X : Sdisc)
            ((adamsComplexExtFunctor M).obj R.obj))) ≅
        DerivedCategory.Q.obj (derivedElemCompletion (toHtFibreRing M v w PowerSeries.X)
          (htBarChartComplex M v w U R.obj))) := by
  obtain ⟨U, _, α, _⟩ :=
    adamsComplex_integralHodgeTate_bockstein M v w hw s ϖ hϖ R l frame et
  obtain ⟨e⟩ := htCompletionIso (PowerSeries.X : Sdisc) _ _ (toHtFibreRing M v w)
    (htFibreSurjective M v w hw s ϖ hϖ) α
  have hc := htCompletedComparison M v w R.obj
  let D := CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0}
    (toHtFibreRing M v w)
  exact ⟨U, ⟨@asIso _ _ _ _ (D.comparison.app (derivedElemCompletion (PowerSeries.X : Sdisc)
    ((adamsComplexExtFunctor M).obj R.obj))) hc ≪≫ e⟩⟩

/-- Paper: Complete Theorem III.4.4.1.1, p. 336. In the case `[F_v : ℚ_p] = 1` the Bockstein of
the comparison is the de Rham differential, in the trivialization of the conormal line by `t`:
the divided basis `z^n/n!` gives the cut complex over `O` itself, only the linear generator
survives in positive degree for one direction, and the exterior products give the forms. -/
theorem adamsComplex_integralHodgeTate_degreeOne_bockstein
    (hw : w.asIdeal.LiesOver v.asIdeal) (s : LocalGround g v w)
    (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ)
    (hram : v.asIdeal.ramificationIdx ℤ = 1) (hdeg : v.asIdeal.absNorm = residueChar v)
    (R : (smoothBAlgebras H).FullSubcategory) (l : ℕ)
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj) (et : frame.toRingHom.Etale) :
    Nonempty ((((ModuleCat.extendScalars (toHtFibreRing M v w)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj ((adamsBocksteinFunctor M v 1).obj R)) ≅
      (KaehlerDifferential.deRhamComplex (htFibreRing M v w)
        (htTwistedAlgebra M v w R.obj)).extend ComplexShape.embeddingUpNat) := by sorry

/-- Paper: Complete Theorem III.4.4.1.1, p. 336. When `[F_v : ℚ_p] = 1` — that is, `v` is
unramified over `ℚ` with residue degree one, so that `ϖ^{w_Q(n)}` differs from `n!` by a unit —
the cohomology in (III.4.4.1.3) is `Ω^i_{R'/O}` in degree `i`, and vanishes in negative
degrees. -/
theorem adamsComplex_integralHodgeTate_degreeOne (hw : w.asIdeal.LiesOver v.asIdeal)
    (s : LocalGround g v w) (ϖ : v.adicCompletionIntegers F) (hϖ : Irreducible ϖ)
    (hram : v.asIdeal.ramificationIdx ℤ = 1) (hdeg : v.asIdeal.absNorm = residueChar v)
    (R : (smoothBAlgebras H).FullSubcategory) (l : ℕ)
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj) (et : frame.toRingHom.Etale) :
    (∀ i : ℕ, Nonempty ((DerivedCategory.homologyFunctor
          (ModuleCat.{0} (htFibreRing M v w)) (i : ℤ)).obj
        ((bch (toHtFibreRing M v w)).obj ((adamsDerivedFunctor M).obj R.obj)) ≅
      (KaehlerDifferential.deRhamComplex (htFibreRing M v w)
        (htTwistedAlgebra M v w R.obj)).X i)) ∧
      ∀ i : ℤ, i < 0 → IsZero ((DerivedCategory.homologyFunctor
        (ModuleCat.{0} (htFibreRing M v w)) i).obj
        ((bch (toHtFibreRing M v w)).obj ((adamsDerivedFunctor M).obj R.obj))) := by
  obtain ⟨_, h, _⟩ := adamsComplex_integralHodgeTate_bockstein M v w hw s ϖ hϖ R l frame et
  obtain ⟨e⟩ := adamsComplex_integralHodgeTate_degreeOne_bockstein M v w hw s ϖ hϖ hram hdeg
    R l frame et
  rw [adamsBocksteinFunctor_obj] at e
  let Ω := KaehlerDifferential.deRhamComplex (htFibreRing M v w) (htTwistedAlgebra M v w R.obj)
  have hterm := sw340_n05_terms (M.divisionFactor v 1) ((adamsComplexExtFunctor M).obj R.obj)
    (adamsComplexExt_divisionFactor_regular M R.obj v 1) (toHtFibreRing M v w)
    (sw340_n05_flatFibre M v w) h Ω e
  constructor
  · intro i
    obtain ⟨ei⟩ := hterm (i : ℤ)
    exact ⟨ei ≪≫ Ω.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f i)⟩
  · intro i hi
    obtain ⟨ei⟩ := hterm i
    exact (Ω.isZero_extend_X ComplexShape.embeddingUpNat i (fun j => by
      simp only [ComplexShape.embeddingUpNat_f]
      omega)).of_iso ei

end Comparison

end IntegralHodgeTateFibre

end Masullo.ADIII
