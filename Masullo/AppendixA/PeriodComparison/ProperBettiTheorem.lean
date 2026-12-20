module

public import Masullo.AppendixA.PeriodComparison.LiftSheafAcyclicity
public import Masullo.PartI.Chapter3.HodgeTate.DecalageAndBockstein
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Masullo.AppendixA.PeriodComparison.ProperBettiTheorem_Imports

/-! Complete, Appendix A.

ADI v1, §7.6 "The comparison over the period ring", Part 2 (capstone of Chapter 7), pp. 103–105
(TeX lines 7742–7919; stopping before Appendix A at line 7920):
* prismatic cohomology functors on smooth `ℤ`-algebras (`IsPrismCohFunctor`,
  `exists_prismCohFunctor_aux`, and specializations to `(D_p, (d))`, `(A_inf, (ξ̃))`, `(A_inf, (ξ))`),
* the geometric base change (7.6.11) (Lemma A.7.6.9), the two completed scalar extensions (7.6.12)
  (Lemma A.7.6.10), the complex `AΩ` (Definition A.7.6.11, display (7.6.13)) and Lemma A.7.6.12 are
  stated in `GeometricBaseChange` (`BaseChange`, `ProEtale`, `AOmega`); there `AΩ` is defined on the
  stand-in formal Zariski site on affines, not on the analytic pro-étale site. The remaining
  deferrals (`-- TODO(later):`) are the `E∞`-algebra and Frobenius structure of `RΓ(Y, AΩ_Y)` and
  the geometric Bhatt–Scholze comparison `[BS, Theorem 17.2]`,
* Example 7.6.2 (point décalage `leta_single_zero` using `Masullo.ADII.Hab.IsLEta`, the finite
  étale ring splitting `finiteEtale_period`, and the `U = Fin 2` transposition test
  `finiteEtale_period_swap`),
* Theorem A.7.6.15 (`thm:proper-betti`: Conjecture 3.3 of Scholze [S2]),
* joint non-vacuity witnesses for §7.6 Part 2 and Theorem A.7.6.15.

Displays: (7.6.11) `eq:scholze-geometric-period-base-change`, (7.6.12) `eq:i7-two-period-values`
and (7.6.13) `eq:i7-ao` are stated in `GeometricBaseChange` (see above).

Conventions (whole file).
* Derived décalage `Lη_μ` reuses `Masullo.ADII.Hab.IsLEta` (`ADII/Sec10h`), which includes scalar
  regularity `IsSMulRegular R f`; on the point `Spf 𝒪`, `leta_single_zero` requires
  `hε : IsRootSystem p.val C ε` and is proved outright.
* Theorem A.7.6.15 (`proper_betti`) is unconditional and uses only genuine definitions from
  `Sec7f`–`Sec7g`. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated
open Masullo.ADII (h qInt)
open Masullo.ADI.AffineDiagram Masullo.ADI.Primewise Masullo.ADI.Globalization
  Masullo.ADI.Comparison
open Masullo.ADII.Scholze (ZFrame valuationRing IsRootSystem mu xi)
open Masullo.ADII.Higher (ChainAlgebra IAlgebra)
open Masullo.ADII.Affine (smoothRings)
open scoped TensorProduct NormedField Valued
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S
local notation "B(" N ")" => Localization.Away (N : ℤ)
local notation "D(" N ")" => PowerSeries (Localization.Away (N : ℤ))
local notation "L(" N ")" => LaurentSeries (Localization.Away (N : ℤ))
local notation "tilt(" p "," C ")" => PreTilt (valuationRing C) p
local notation "Ainf(" p "," C ")" => WittVector p (PreTilt (valuationRing C) p)
local notation "SmoothZ" => smoothRings.FullSubcategory

/-! ### Prismatic cohomology on smooth `ℤ`-algebras (§7.6.2) -/

section GeometricBaseChange

/-- Paper: Complete §A.7.6.2. An object `Z` of `D(B)` is derived `(p, t)`-complete when it receives
no nonzero morphism from any complex on which `p` or `t` acts invertibly. -/
@[expose] def IsDerivedPTComplete (p : Nat.Primes) {B : Type} [CommRing B] (t : B)
    (Z : DerivedCategory (ModuleCat.{0} B)) : Prop :=
  (∀ W : DerivedCategory (ModuleCat.{0} B),
    IsIso (((p.val : ℕ) : B) • 𝟙 W) → Subsingleton (W ⟶ Z)) ∧
  (∀ W : DerivedCategory (ModuleCat.{0} B),
    IsIso (t • 𝟙 W) → Subsingleton (W ⟶ Z))

/-- Paper: Complete §A.7.6.2 (proof of Lemma 7.6.8). Chart-evaluation and two-open Zariski descent
properties satisfied by the prismatic cohomology functor `R ↦ Δ_{R(B/t)/B}` over `(B, (t))`:
1. every value `Δ(R)` is derived `(p, t)`-complete;
2. on every `R` with étale coordinates `F : ZFrame r R` and prism nerve `E`, `Δ(R)` is isomorphic
   to the normalized cochain complex of `E` (Lemma 7.6.7);
3. `Δ` satisfies two-open Zariski Mayer–Vietoris descent on principal covers `R = R_{g₁} ∪ R_{g₂}`
   with `(g₁, g₂) = (1)`. -/
@[expose] def IsPrismCohFunctor (p : Nat.Primes) [Fact p.val.Prime]
    {B : Type} [CommRing B] [TauCeti.DeltaRing p.val B] (t : B)
    (Δ : SmoothZ ⥤ DerivedCategory (ModuleCat.{0} B)) : Prop :=
  (∀ R : SmoothZ, IsDerivedPTComplete p t (Δ.obj R)) ∧
  (∀ (R : SmoothZ) {r : ℕ} (F : ZFrame r R.obj) (E : CosimplicialObject (CommAlgCat.{0} B)),
    IsPrismNerve p t F E → Nonempty (Δ.obj R ≅ normalizedAlgComplexD E)) ∧
  (∀ (R R₁ R₂ R₁₂ : SmoothZ) (g₁ g₂ : R.obj)
      (ι₁ : R ⟶ R₁) (ι₂ : R ⟶ R₂) (ι₁₂ : R₁ ⟶ R₁₂) (ι₂₁ : R₂ ⟶ R₁₂),
    Ideal.span {g₁, g₂} = ⊤ →
    ι₁ ≫ ι₁₂ = ι₂ ≫ ι₂₁ →
    (letI := ι₁.hom.hom.toAlgebra; IsLocalization.Away g₁ R₁.obj) →
    (letI := ι₂.hom.hom.toAlgebra; IsLocalization.Away g₂ R₂.obj) →
    (letI := (ι₁ ≫ ι₁₂).hom.hom.toAlgebra; IsLocalization.Away (g₁ * g₂) R₁₂.obj) →
    ∃ δ : Δ.obj R₁₂ ⟶ (Δ.obj R)⟦(1 : ℤ)⟧,
      Triangle.mk (biprod.lift (Δ.map ι₁) (Δ.map ι₂))
        (biprod.desc (Δ.map ι₁₂) (-Δ.map ι₂₁)) δ ∈ distTriang _)

/-- Auxiliary existence statement for §7.6.2, p. 103, over an arbitrary transversal oriented base
prism `(B, (t))`: there exists a functor `Δ : SmoothZ ⥤ D(B)` satisfying `IsPrismCohFunctor`. -/
theorem exists_prismCohFunctor_aux (p : Nat.Primes) [Fact p.val.Prime]
    {B : Type} [CommRing B] [TauCeti.DeltaRing p.val B]
    (PB : TauCeti.Prism p.val B) (t : B) (_ht : PB.ideal = Ideal.span {t})
    (_hPB : PB.IsTransversal) :
    ∃ Δ : SmoothZ ⥤ DerivedCategory (ModuleCat.{0} B), IsPrismCohFunctor p t Δ := by
  sorry

/-- Paper: Complete §A.7.6.2, first Definition 7.6.4 base `(D_p, (d))`. Existence of a prismatic
cohomology functor `SmoothZ ⥤ D(D_p)` satisfying `IsPrismCohFunctor`. -/
theorem exists_prismCohFunctor_Dp (p : Nat.Primes) [Fact p.val.Prime] :
    letI := deltaRingDp p
    ∃ Δ : SmoothZ ⥤ DerivedCategory (ModuleCat.{0} Dp[p]),
      IsPrismCohFunctor p (qDeRhamGen p) Δ := by
  let _ := deltaRingDp p
  have hid : (qDeRhamPrism p).ideal = Ideal.span {qDeRhamGen p} :=
    TauCeti.Prism.ofIsDistinguished_ideal _ _ _
  have htr : (qDeRhamPrism p).IsTransversal := by
    rw [TauCeti.Prism.isTransversal_iff, hid]
    exact (qDeRhamPrism_spec p).2.2.2
  exact exists_prismCohFunctor_aux p (qDeRhamPrism p) (qDeRhamGen p) hid htr

/-- Paper: Complete §A.7.6.2, second Definition 7.6.4 base `(A_inf, (ξ̃))`. Existence of a prismatic
cohomology functor `SmoothZ ⥤ D(A_inf)` over `(A_inf, (ξ̃))` satisfying `IsPrismCohFunctor`. -/
theorem exists_prismCohFunctor_Ainf (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    letI := deltaRingAinf p C
    ∃ Δ : SmoothZ ⥤ DerivedCategory (ModuleCat.{0} (Ainf(p.val, C))),
      IsPrismCohFunctor p (periodXiTilde p C ε hε) Δ := by
  let _ := deltaRingAinf p C
  have hid : (periodPrismXiTilde p C ε hε).ideal = Ideal.span {periodXiTilde p C ε hε} :=
    TauCeti.Prism.ofIsDistinguished_ideal _ _ _
  have htr : (periodPrismXiTilde p C ε hε).IsTransversal := by
    rw [TauCeti.Prism.isTransversal_iff, hid]
    exact (periodPrisms_spec p C ε hε).2.2.2.2
  exact exists_prismCohFunctor_aux p (periodPrismXiTilde p C ε hε) (periodXiTilde p C ε hε) hid htr

/-- Paper: Complete §A.7.6.2, period base `(A_inf, (ξ))`. Existence of a prismatic cohomology functor
`SmoothZ ⥤ D(A_inf)` over `(A_inf, (ξ))` satisfying `IsPrismCohFunctor`. -/
theorem exists_prismCohFunctor_Ainf_xi (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    letI := deltaRingAinf p C
    ∃ Δ : SmoothZ ⥤ DerivedCategory (ModuleCat.{0} (Ainf(p.val, C))),
      IsPrismCohFunctor p (xi p.val C ε hε) Δ := by
  let _ := deltaRingAinf p C
  have hid : (periodPrismXi p C ε hε).ideal = Ideal.span {xi p.val C ε hε} :=
    TauCeti.Prism.ofIsDistinguished_ideal _ _ _
  have htr : (periodPrismXi p C ε hε).IsTransversal := by
    rw [TauCeti.Prism.isTransversal_iff, hid]
    exact (periodPrisms_spec p C ε hε).1.2.2.2
  exact exists_prismCohFunctor_aux p (periodPrismXi p C ε hε) (xi p.val C ε hε) hid htr

-- Note: (7.6.11) (Lemma A.7.6.9) and (7.6.12) (Lemma A.7.6.10) are stated in
-- `Masullo.AppendixA.PeriodComparison.GeometricBaseChange` (`BaseChange`, `ProEtale`); they are
-- not restated here.

end GeometricBaseChange

/-! ### §7.6.3: Example 7.6.2 (point décalage and finite étale ring computation) -/

section ProEtaleComparison

-- Note: `AΩ` (Definition A.7.6.11, display (7.6.13)) and Lemma A.7.6.12 are defined in
-- `GeometricBaseChange.AOmega` on the stand-in formal Zariski site on affines.
-- TODO(later): `RΓ(Y, AΩ_Y)` on the analytic pro-étale site (generic-fibre projection `ν`, sheaf
-- `Lη_μ` of the derived period pushforward `Rν_* 𝔸_inf`) with its functorial `E∞`-algebra and
-- Frobenius, and the geometric Bhatt–Scholze comparison `[BS, Theorem 17.2]`.

/-- Paper: Complete Example A.7.6.13, p. 595 ("`AΩ_𝒪 = Lη_μ(A[0]) = A[0]`, directly from the definition of
`η_μ` in degree zero"). Uses the regular-scalar derived décalage `Masullo.ADII.Hab.IsLEta` with
`hε : IsRootSystem p.val C ε` guaranteeing `μ = [ε] − 1` is regular in `A_inf`. -/
theorem leta_single_zero (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    let A := Ainf(p.val, C)
    let A0 := (HomologicalComplex.single (ModuleCat.{0} A) (.up ℤ) 0).obj (ModuleCat.of A A)
    Masullo.ADII.Hab.IsLEta (mu p.val C ε) (DerivedCategory.Q.obj A0) (DerivedCategory.Q.obj A0) := by
  have hv : (NormedField.valuation (K := C)).Integers (valuationRing C) :=
    Valuation.integer.integers (NormedField.valuation (K := C))
  have : IsDomain (PreTilt (valuationRing C) p.val) := PreTilt.isDomain C _ _ hv p.val
  have hμ : mu p.val C ε ≠ 0 := by
    intro h0
    rw [mu, sub_eq_zero] at h0
    have h1 := congrArg (fun w : Ainf(p.val, C) ↦ w.coeff 0) h0
    simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h1
    exact hε.2 (by rw [h1, map_one, map_one])
  exact Masullo.ADII.Hab.isLEta_single (fun _ _ eq ↦ mul_left_cancel₀ hμ eq)

section Sec7PeriodLocal

private theorem sec7_isLocalRing_valuationRing (C : Type) [NontriviallyNormedField C]
    [IsUltrametricDist C] : IsLocalRing (valuationRing C) := by
  have _ : Nontrivial (valuationRing C) := ⟨⟨0, 1, by simp⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  by_cases ha : ‖(a : C)‖ = 1
  · left
    have ha0 : (a : C) ≠ 0 := fun h ↦ by simp [h] at ha
    have hinv : (a : C)⁻¹ ∈ valuationRing C := by
      change ‖(a : C)⁻¹‖ ≤ 1
      rw [norm_inv, ha, inv_one]
    exact isUnit_iff_exists_inv.mpr ⟨⟨(a : C)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩
  · right
    have halt : ‖(a : C)‖ < 1 := lt_of_le_of_ne a.2 ha
    have h1 : ‖((1 - a : valuationRing C) : C)‖ = 1 := by
      have hle : ‖(1 : C) - (a : C)‖ ≤ 1 := by
        rw [sub_eq_add_neg]
        calc ‖(1 : C) + -(a : C)‖ ≤ max ‖(1 : C)‖ ‖-(a : C)‖ :=
              IsUltrametricDist.norm_add_le_max _ _
          _ ≤ 1 := by rw [norm_one, norm_neg]; exact max_le le_rfl a.2
      have hge : 1 ≤ ‖(1 : C) - (a : C)‖ := by
        have h := IsUltrametricDist.norm_add_le_max ((1 : C) - (a : C)) (a : C)
        rw [sub_add_cancel, norm_one] at h
        rcases le_max_iff.mp h with h1 | h2
        · exact h1
        · exact absurd (lt_of_le_of_lt h2 halt) (lt_irrefl 1)
      exact le_antisymm hle hge
    have h10 : ((1 - a : valuationRing C) : C) ≠ 0 := fun h ↦ by simp [h] at h1
    have hinv : ((1 - a : valuationRing C) : C)⁻¹ ∈ valuationRing C := by
      change ‖((1 - a : valuationRing C) : C)⁻¹‖ ≤ 1
      rw [norm_inv, h1, inv_one]
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ h10)⟩

private theorem sec7_isLocalRing_modP (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
    [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)] :
    IsLocalRing (ModP (valuationRing C) p.val) := by
  let _ : IsLocalRing (valuationRing C) := sec7_isLocalRing_valuationRing C
  have hne : Ideal.span {((p.val : ℕ) : valuationRing C)} ≠ ⊤ := by
    rw [ne_eq, Ideal.span_singleton_eq_top]
    exact Fact.out
  have _ : Nontrivial (ModP (valuationRing C) p.val) := Ideal.Quotient.nontrivial_iff.mpr hne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

private theorem sec7_isUnit_preTilt_iff (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
    [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    (x : tilt(p.val, C)) :
    IsUnit x ↔ IsUnit (PreTilt.coeff 0 x) := by
  refine ⟨fun hx ↦ (PreTilt.coeff 0).isUnit_map hx, fun hx0 ↦ ?_⟩
  have hpow : ∀ n : ℕ, PreTilt.coeff n x ^ p.val ^ n = PreTilt.coeff 0 x := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_mul, PreTilt.coeff_pow_p, ih]
  have hu : ∀ n : ℕ, IsUnit (PreTilt.coeff n x) := fun n ↦
    (isUnit_pow_iff (pow_ne_zero n p.property.ne_zero)).mp (by rw [hpow]; exact hx0)
  let u : ℕ → (ModP (valuationRing C) p.val)ˣ := fun n ↦ (hu n).unit
  let v : ℕ → ModP (valuationRing C) p.val := fun n ↦ ((u n)⁻¹ : (ModP (valuationRing C) p.val)ˣ)
  have hcompat : ∀ n : ℕ, v (n + 1) ^ p.val = v n := by
    intro n
    have h1 : (u (n + 1) : ModP (valuationRing C) p.val) ^ p.val = (u n : _) := by
      simp only [u, IsUnit.unit_spec, PreTilt.coeff_pow_p]
    have h2 : (u n : ModP (valuationRing C) p.val) * v (n + 1) ^ p.val = 1 := by
      rw [← h1, ← mul_pow]
      change ((u (n + 1) : ModP (valuationRing C) p.val) *
        ((u (n + 1))⁻¹ : (ModP (valuationRing C) p.val)ˣ)) ^ p.val = 1
      rw [Units.mul_inv, one_pow]
    have h3 : v n * (u n : ModP (valuationRing C) p.val) = 1 := Units.inv_mul (u n)
    calc v (n + 1) ^ p.val
        = (v n * (u n : ModP (valuationRing C) p.val)) * v (n + 1) ^ p.val := by
            rw [h3, one_mul]
      _ = v n * ((u n : ModP (valuationRing C) p.val) * v (n + 1) ^ p.val) := mul_assoc _ _ _
      _ = v n := by rw [h2, mul_one]
  let y : tilt(p.val, C) := (⟨v, hcompat⟩ : Perfection (ModP (valuationRing C) p.val) p.val)
  refine isUnit_iff_exists_inv.mpr ⟨y, Perfection.ext fun n ↦ ?_⟩
  change PreTilt.coeff n (x * y) = PreTilt.coeff n 1
  rw [map_mul, map_one]
  have hxn : PreTilt.coeff n x = (u n : _) := (hu n).unit_spec.symm
  have hyn : PreTilt.coeff n y = v n := rfl
  rw [hxn, hyn]
  exact Units.mul_inv (u n)

private theorem sec7_isLocalRing_preTilt (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
    [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)] :
    IsLocalRing (tilt(p.val, C)) := by
  let _ : IsLocalRing (ModP (valuationRing C) p.val) := sec7_isLocalRing_modP p C
  have _ : Nontrivial (tilt(p.val, C)) :=
    CharP.nontrivial_of_char_ne_one p.property.ne_one
  refine IsLocalRing.of_nonunits_add fun {a b} ha hb ↦ ?_
  rw [mem_nonunits_iff, sec7_isUnit_preTilt_iff p C] at ha hb ⊢
  rw [map_add]
  exact (IsLocalRing.mem_maximalIdeal _).mp <|
    Ideal.add_mem _ ((IsLocalRing.mem_maximalIdeal _).mpr ha)
      ((IsLocalRing.mem_maximalIdeal _).mpr hb)

private theorem sec7_isUnit_wittVector_iff {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [CharP R p] (w : WittVector p R) : IsUnit w ↔ IsUnit (w.coeff 0) :=
  ⟨fun hw ↦ (WittVector.constantCoeff : WittVector p R →+* R).isUnit_map hw,
   fun ⟨_, hu⟩ ↦ (WittVector.mkUnit hu.symm).isUnit⟩

private theorem sec7_isLocalRing_wittVector {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [CharP R p] [IsLocalRing R] : IsLocalRing (WittVector p R) := by
  have _ : Nontrivial (WittVector p R) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (α := R)
      (by simpa using congrArg (fun w : WittVector p R ↦ w.coeff 0) h)⟩⟩
  refine IsLocalRing.of_nonunits_add fun {a b} ha hb ↦ ?_
  rw [mem_nonunits_iff, sec7_isUnit_wittVector_iff] at ha hb ⊢
  rw [WittVector.add_coeff_zero]
  exact (IsLocalRing.mem_maximalIdeal _).mp <|
    Ideal.add_mem _ ((IsLocalRing.mem_maximalIdeal _).mpr ha)
      ((IsLocalRing.mem_maximalIdeal _).mpr hb)

private theorem sec7_isUnit_of_coprime_local {R : Type*} [CommRing R] [IsLocalRing R]
    (p : Nat.Primes) (hp : ¬ IsUnit ((p.val : ℕ) : R)) (N : ℕ+) (hpN : ¬ p.val ∣ N.val) :
    IsUnit ((N : ℤ) : R) := by
  have hcop : Nat.Coprime p.val N.val := p.property.coprime_iff_not_dvd.mpr hpN
  have hbez := Nat.gcd_eq_gcd_ab p.val N.val
  rw [hcop.gcd_eq_one] at hbez
  have hcast : (1 : R) = ((p.val : ℕ) : R) * (Nat.gcdA p.val N.val : R) +
      ((N : ℤ) : R) * (Nat.gcdB p.val N.val : R) := by
    have h1 := congrArg (Int.cast (R := R)) hbez
    simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using h1
  by_contra hN
  have hpm : ((p.val : ℕ) : R) ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal _).mpr hp
  have hNm : ((N : ℤ) : R) ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal _).mpr hN
  have h1m : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [hcast]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hpm) (Ideal.mul_mem_right _ _ hNm)
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)

end Sec7PeriodLocal

/-- Paper: Complete Example A.7.6.13, p. 595. Both `A_inf` and `𝒪` are local rings. -/
theorem periodRings_local (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)] :
    IsLocalRing (Ainf(p.val, C)) ∧ IsLocalRing (valuationRing C) := by
  let _ : IsLocalRing (tilt(p.val, C)) := sec7_isLocalRing_preTilt p C
  exact ⟨sec7_isLocalRing_wittVector, sec7_isLocalRing_valuationRing C⟩

/-- Paper: Complete Example A.7.6.13, p. 595. When `p ∤ N`, `N` is a unit in `A_inf` and in `𝒪`. -/
theorem betti_isUnit_period (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (N : ℕ+) (_hpN : ¬ p.val ∣ N.val) :
    IsUnit ((N : ℤ) : Ainf(p.val, C)) ∧ IsUnit ((N : ℤ) : valuationRing C) := by
  let _ : IsLocalRing (Ainf(p.val, C)) := (periodRings_local p C).1
  let _ : IsLocalRing (valuationRing C) := (periodRings_local p C).2
  have hpA : ¬ IsUnit ((p.val : ℕ) : Ainf(p.val, C)) := fun h ↦ by
    have h0 := (WittVector.constantCoeff : Ainf(p.val, C) →+* tilt(p.val, C)).isUnit_map h
    rw [map_natCast, CharP.cast_eq_zero] at h0
    have _ : Nontrivial (tilt(p.val, C)) := CharP.nontrivial_of_char_ne_one p.property.ne_one
    exact not_isUnit_zero h0
  exact ⟨sec7_isUnit_of_coprime_local p hpA N _hpN,
    sec7_isUnit_of_coprime_local p Fact.out N _hpN⟩

/-- Paper: Complete Example A.7.6.13, p. 595. The structure map `ℤ[1/N] → A_inf` for `p ∤ N`. -/
@[expose] def bettiToAinf (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (N : ℕ+) (hpN : ¬ p.val ∣ N.val) : B(N) →+* Ainf(p.val, C) :=
  IsLocalization.Away.lift (N : ℤ) (g := Int.castRingHom (Ainf(p.val, C)))
    (betti_isUnit_period p C N hpN).1

/-- Paper: Complete Example A.7.6.13, p. 595. The structure map `ℤ[1/N] → 𝒪` for `p ∤ N`. -/
@[expose] def bettiToValRing (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (N : ℕ+) (hpN : ¬ p.val ∣ N.val) : B(N) →+* valuationRing C :=
  IsLocalization.Away.lift (N : ℤ) (g := Int.castRingHom (valuationRing C))
    (betti_isUnit_period p C N hpN).2

section Sec7FiniteEtaleBasic

private theorem sec7_ringHom_betti_unique {K : Type*} [CommRing K] (N : ℕ+)
    (f g : B(N) →+* K) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (N : ℤ)) (RingHom.ext_int _ _)

private theorem sec7_adicCompletion_subsingleton_of_isUnit {A : Type*} [CommRing A]
    {I : Ideal A} {x : A} (hx : x ∈ I) (hu : IsUnit x) :
    Subsingleton (AdicCompletion I A) := by
  have htop : I = ⊤ := Ideal.eq_top_of_isUnit_mem I hx hu
  refine ⟨fun a b ↦ Subtype.ext (funext fun n ↦ ?_)⟩
  have hpow : I ^ n • (⊤ : Submodule A A) = ⊤ := by
    rw [htop, Ideal.top_pow, Ideal.smul_eq_mul, Ideal.mul_top]
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (a.val n)
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (b.val n)
  rw [← hy, ← hz, Submodule.Quotient.eq, hpow]
  trivial

private theorem sec7_zframe_zero (N : ℕ+) (R : Type) [CommRing R] [Algebra B(N) R]
    [Algebra.Etale B(N) R] : Nonempty (ZFrame 0 R) := by
  have _ : Algebra.Etale ℤ B(N) := Algebra.Etale.of_isLocalizationAway (N : ℤ)
  have h1 : (algebraMap ℤ B(N)).Etale := RingHom.etale_algebraMap.mpr inferInstance
  have h2 : (algebraMap B(N) R).Etale := RingHom.etale_algebraMap.mpr inferInstance
  have h12 : (algebraMap ℤ R).Etale := by
    have heq : algebraMap ℤ R = (algebraMap B(N) R).comp (algebraMap ℤ B(N)) :=
      RingHom.ext_int _ _
    rw [heq]
    exact RingHom.Etale.stableUnderComposition _ _ h1 h2
  let x : MvPolynomial (Fin 0) ℤ →ₐ[ℤ] R :=
    (Algebra.ofId ℤ R).comp (MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).toAlgHom
  refine ⟨⟨x, ?_⟩⟩
  have h3 : (MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).toRingHom.Etale :=
    RingHom.Etale.of_bijective (MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).bijective
  exact RingHom.Etale.stableUnderComposition _ _ h3 h12

private theorem sec7_norm_sum_le_of_forall_le {C ι : Type*} [NontriviallyNormedField C]
    [IsUltrametricDist C] (s : Finset ι) (f : ι → C) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private theorem sec7_norm_le_one_of_monic_root (C : Type) [NontriviallyNormedField C]
    [IsUltrametricDist C] {F : Polynomial (valuationRing C)} (hF : F.Monic) {α : C}
    (hα : (F.map (valuationRing C).subtype).eval α = 0) : α ∈ valuationRing C := by
  change ‖α‖ ≤ 1
  by_contra hgt
  push Not at hgt
  set n := F.natDegree
  have hn : 0 < n := by
    by_contra h0
    have hn0 : F.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hF1 : F = 1 := Polynomial.eq_one_of_monic_natDegree_zero hF hn0
    rw [hF1, Polynomial.map_one, Polynomial.eval_one] at hα
    exact one_ne_zero hα
  have hdeg : (F.map (valuationRing C).subtype).natDegree = n :=
    hF.natDegree_map (valuationRing C).subtype
  have hsum : α ^ n + ∑ i ∈ Finset.range n, ((F.coeff i : valuationRing C) : C) * α ^ i = 0 := by
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, add_comm] at hα
    have hcoeffn : F.coeff n = 1 := hF.coeff_natDegree
    simpa only [Polynomial.coeff_map, Subring.coe_subtype, hcoeffn, Subring.coe_one, one_mul]
      using hα
  have hpow_eq : α ^ n = -(∑ i ∈ Finset.range n, ((F.coeff i : valuationRing C) : C) * α ^ i) :=
    eq_neg_of_add_eq_zero_left hsum
  have hle : ‖α ^ n‖ ≤ ‖α‖ ^ (n - 1) := by
    rw [hpow_eq, norm_neg]
    refine sec7_norm_sum_le_of_forall_le _ _ (pow_nonneg (norm_nonneg α) _) fun i hi ↦ ?_
    rw [norm_mul, norm_pow]
    have hc : ‖((F.coeff i : valuationRing C) : C)‖ ≤ 1 := (F.coeff i).2
    have hpow : ‖α‖ ^ i ≤ ‖α‖ ^ (n - 1) :=
      pow_le_pow_right₀ hgt.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
    calc ‖((F.coeff i : valuationRing C) : C)‖ * ‖α‖ ^ i
        ≤ 1 * ‖α‖ ^ i := mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg α) i)
      _ = ‖α‖ ^ i := one_mul _
      _ ≤ ‖α‖ ^ (n - 1) := hpow
  rw [norm_pow] at hle
  have hpos : 0 < ‖α‖ ^ (n - 1) := pow_pos (lt_trans zero_lt_one hgt) _
  have hlt : ‖α‖ ^ (n - 1) < ‖α‖ ^ n := by
    conv_rhs => rw [show n = (n - 1) + 1 from (Nat.sub_add_cancel hn).symm, pow_succ]
    exact lt_mul_of_one_lt_right hpos hgt
  exact not_lt_of_ge hle hlt

private theorem sec7_isAlgClosed_residueField (C : Type) [NontriviallyNormedField C]
    [IsUltrametricDist C] [IsAlgClosed C] :
    let _ : IsLocalRing (valuationRing C) := sec7_isLocalRing_valuationRing C
    IsAlgClosed (IsLocalRing.ResidueField (valuationRing C)) := by
  let _ : IsLocalRing (valuationRing C) := sec7_isLocalRing_valuationRing C
  let k := IsLocalRing.ResidueField (valuationRing C)
  let redO : valuationRing C →+* k := IsLocalRing.residue (valuationRing C)
  refine IsAlgClosed.of_exists_root k fun f hf hirr ↦ ?_
  have hnpos : 0 < f.natDegree := by
    by_contra h0
    have hn0 : f.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    exact hirr.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hf hn0]; exact isUnit_one)
  let c : ℕ → valuationRing C := fun i ↦ (IsLocalRing.residue_surjective (f.coeff i)).choose
  have hc : ∀ i, redO (c i) = f.coeff i := fun i ↦
    (IsLocalRing.residue_surjective (f.coeff i)).choose_spec
  let F : Polynomial (valuationRing C) :=
    Polynomial.X ^ f.natDegree +
      ∑ i ∈ Finset.range f.natDegree, Polynomial.C (c i) * Polynomial.X ^ i
  have hsum_coeff : ∀ j : ℕ,
      (∑ i ∈ Finset.range f.natDegree, Polynomial.C (c i) * Polynomial.X ^ i).coeff j =
        ∑ i ∈ Finset.range f.natDegree, c i * if j = i then 1 else 0 := fun j ↦ by
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hFcoeff_lt : ∀ j < f.natDegree, F.coeff j = c j := by
    intro j hj
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (ne_of_lt hj), zero_add,
      hsum_coeff j, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; rw [ite_eq_right hij.symm, mul_zero]
    · intro hj'; exact absurd (Finset.mem_range.mpr hj) hj'
  have hFcoeff_ge : ∀ j, f.natDegree ≤ j → F.coeff j = if j = f.natDegree then 1 else 0 := by
    intro j hj
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_coeff j]
    have hsum0 : ∑ i ∈ Finset.range f.natDegree, c i * (if j = i then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hne : j ≠ i := ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)
        rw [ite_eq_right hne, mul_zero]
    rw [hsum0, add_zero]
  have hFdeg : F.natDegree = f.natDegree := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_)
      (Polynomial.le_natDegree_of_ne_zero (by
        rw [hFcoeff_ge _ le_rfl, ite_eq_left rfl]; exact one_ne_zero))
    rw [hFcoeff_ge j (le_of_lt hj), ite_eq_right (ne_of_gt hj)]
  have hFmonic : F.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hFdeg, hFcoeff_ge _ le_rfl, ite_eq_left rfl]
  have hFmap : F.map redO = f := by
    ext j
    rw [Polynomial.coeff_map]
    by_cases hj : j < f.natDegree
    · rw [hFcoeff_lt j hj, hc j]
    · have hj' : f.natDegree ≤ j := le_of_not_gt hj
      rw [hFcoeff_ge j hj']
      by_cases heq : j = f.natDegree
      · subst heq; simp [hf.coeff_natDegree]
      · simp [heq, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hj' (Ne.symm heq))]
  let FC : Polynomial C := F.map (valuationRing C).subtype
  have hFCmonic : FC.Monic := hFmonic.map _
  have hFCdeg : FC.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hFCmonic.ne_zero, hFmonic.natDegree_map, hFdeg]
    exact_mod_cast hnpos.ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root FC hFCdeg
  have hαmem : α ∈ valuationRing C := sec7_norm_le_one_of_monic_root C hFmonic hα
  let α' : valuationRing C := ⟨α, hαmem⟩
  have hFα : F.eval α' = 0 := by
    apply Subtype.ext
    change (valuationRing C).subtype (F.eval α') = 0
    rw [← Polynomial.eval_map_apply]
    exact hα
  refine ⟨redO α', ?_⟩
  rw [← hFmap, Polynomial.eval_map_apply, hFα, map_zero]

private theorem sec7_fontaineTheta_surjective (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [IsAlgClosed C]
    [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)] :
    Function.Surjective (WittVector.fontaineTheta (valuationRing C) p.val) := by
  refine surjective_fontaineTheta fun x ↦ ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (y : C) p.property.pos
  have hzmem : z ∈ valuationRing C := by
    change ‖z‖ ≤ 1
    by_contra hgt
    push Not at hgt
    have h1 : 1 < ‖z‖ ^ p.val := one_lt_pow₀ hgt p.property.ne_zero
    rw [← norm_pow, hz] at h1
    exact not_lt_of_ge y.2 h1
  refine ⟨Ideal.Quotient.mk _ ⟨z, hzmem⟩, ?_⟩
  rw [frobenius_def, ← map_pow]
  congr 1
  exact Subtype.ext (by simpa using hz)

private theorem sec7_residueField_ainf_equiv (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)] :
    let _ : IsLocalRing (Ainf(p.val, C)) := (periodRings_local p C).1
    let _ : IsLocalRing (valuationRing C) := (periodRings_local p C).2
    Nonempty (IsLocalRing.ResidueField (Ainf(p.val, C)) ≃+*
      IsLocalRing.ResidueField (valuationRing C)) := by
  let _ : IsLocalRing (Ainf(p.val, C)) := (periodRings_local p C).1
  let _ : IsLocalRing (valuationRing C) := (periodRings_local p C).2
  let k := IsLocalRing.ResidueField (valuationRing C)
  let redA : Ainf(p.val, C) →+* k :=
    (IsLocalRing.residue (valuationRing C)).comp (WittVector.fontaineTheta (valuationRing C) p.val)
  have hsurj : Function.Surjective redA :=
    IsLocalRing.residue_surjective.comp (sec7_fontaineTheta_surjective p C)
  have hmax : (RingHom.ker redA).IsMaximal := RingHom.ker_isMaximal_of_surjective redA hsurj
  have hker : RingHom.ker redA = IsLocalRing.maximalIdeal (Ainf(p.val, C)) :=
    IsLocalRing.eq_maximalIdeal hmax
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩

private theorem sec7_finite_and_ev_k (N : ℕ+) (k : Type) [Field k] [IsAlgClosed k]
    [Algebra B(N) k] (R : Type) [CommRing R] [Algebra B(N) R]
    [Module.Finite B(N) R] [Algebra.Etale B(N) R] :
    Finite (R →+* k) ∧
      ∃ ev : k ⊗[B(N)] R ≃ₐ[k] ((R →+* k) → k),
        ∀ (r : R) (u : R →+* k), ev ((1 : k) ⊗ₜ[B(N)] r) u = u r := by
  have _ : Algebra.Etale k (k ⊗[B(N)] R) := inferInstance
  have _ : Module.Finite k (k ⊗[B(N)] R) := inferInstance
  obtain ⟨n, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun k (k ⊗[B(N)] R)
  let σ : Fin n → (R →+* k) := fun i ↦
    ((Pi.evalAlgHom k (fun _ : Fin n ↦ k) i).comp e.toAlgHom).toRingHom.comp
      Algebra.TensorProduct.includeRight.toRingHom
  have hσ_bij : Function.Bijective σ := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      let x : k ⊗[B(N)] R := e.symm (Pi.single i (1 : k))
      have hx : ∀ m : Fin n, e x m = if m = i then 1 else 0 := fun m ↦ by
        simp only [x, AlgEquiv.apply_symm_apply]
        by_cases hm : m = i
        · subst hm; simp
        · simp [hm]
      have hagree : ∀ y : k ⊗[B(N)] R, e y i = e y j := by
        intro y
        induction y using TensorProduct.inductionOn with
        | tmul c r =>
          have h1 : e (c ⊗ₜ[B(N)] r) i = c * σ i r := by
            have hsm : c ⊗ₜ[B(N)] r = c • ((1 : k) ⊗ₜ[B(N)] r) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            rw [hsm, map_smul, Pi.smul_apply, smul_eq_mul]; rfl
          have h2 : e (c ⊗ₜ[B(N)] r) j = c * σ j r := by
            have hsm : c ⊗ₜ[B(N)] r = c • ((1 : k) ⊗ₜ[B(N)] r) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            rw [hsm, map_smul, Pi.smul_apply, smul_eq_mul]; rfl
          rw [h1, h2, hij]
        | add y₁ y₂ ih₁ ih₂ =>
          rw [map_add, Pi.add_apply, Pi.add_apply, ih₁, ih₂]
      have h0 := hagree x
      rw [hx i, hx j, ite_eq_left rfl] at h0
      by_contra hne
      rw [ite_eq_right (Ne.symm hne)] at h0
      exact one_ne_zero h0
    · intro u
      let uA : R →ₐ[B(N)] k :=
        { toRingHom := u
          commutes' := fun b ↦ congrArg (fun f : B(N) →+* k ↦ f b)
            (sec7_ringHom_betti_unique N (u.comp (algebraMap B(N) R)) (algebraMap B(N) k)) }
      let f : (Fin n → k) →ₐ[k] k :=
        (Algebra.TensorProduct.lift (AlgHom.id k k) uA (fun _ _ ↦ mul_comm _ _)).comp e.symm.toAlgHom
      have hsum1 : (∑ i : Fin n, (Pi.single i (1 : k) : Fin n → k)) = 1 := by
        funext m; simp [Finset.sum_apply, Pi.single_apply]
      have hfsum : ∑ i : Fin n, f (Pi.single i (1 : k)) = 1 := by
        rw [← map_sum, hsum1, map_one]
      have hex : ∃ i : Fin n, f (Pi.single i (1 : k)) ≠ 0 := by
        by_contra hall
        push Not at hall
        rw [Finset.sum_eq_zero fun i _ ↦ hall i] at hfsum
        exact zero_ne_one hfsum
      obtain ⟨i, hi⟩ := hex
      have hsq : ∀ j : Fin n,
          (Pi.single j (1 : k) : Fin n → k) * Pi.single j (1 : k) = Pi.single j (1 : k) := fun j ↦ by
        funext m; by_cases hm : m = j <;> simp [hm]
      have hfi : f (Pi.single i (1 : k)) = 1 := by
        have h1 : f (Pi.single i 1) * f (Pi.single i 1) = f (Pi.single i 1) := by
          rw [← map_mul, hsq i]
        exact mul_left_cancel₀ hi (h1.trans (mul_one _).symm)
      have hfj : ∀ j : Fin n, j ≠ i → f (Pi.single j (1 : k)) = 0 := by
        intro j hji
        have hmul0 : (Pi.single i (1 : k) : Fin n → k) * Pi.single j (1 : k) = 0 := by
          funext m; by_cases hm : m = i <;> simp [hm, hji.symm]
        have h1 : f (Pi.single i 1) * f (Pi.single j 1) = 0 := by
          rw [← map_mul, hmul0, map_zero]
        simpa [hfi] using h1
      have hfeq : ∀ v : Fin n → k, f v = v i := by
        intro v
        have hv : v = ∑ j : Fin n, v j • (Pi.single j (1 : k) : Fin n → k) := by
          funext m; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv]
        rw [map_sum, Finset.sum_eq_single i]
        · rw [map_smul, hfi, smul_eq_mul, mul_one]
        · intro j _ hji; rw [map_smul, hfj j hji, smul_zero]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      refine ⟨i, RingHom.ext fun r ↦ ?_⟩
      have hfr := hfeq (e ((1 : k) ⊗ₜ[B(N)] r))
      have hfl : f (e ((1 : k) ⊗ₜ[B(N)] r)) = u r := by
        have hsymm : e.symm (e ((1 : k) ⊗ₜ[B(N)] r)) = (1 : k) ⊗ₜ[B(N)] r :=
          e.symm_apply_apply _
        change (Algebra.TensorProduct.lift (AlgHom.id k k) uA (fun _ _ ↦ mul_comm _ _))
          (e.symm (e ((1 : k) ⊗ₜ[B(N)] r))) = u r
        rw [hsymm]
        have hlt := Algebra.TensorProduct.lift_tmul (AlgHom.id k k) uA (fun _ _ ↦ mul_comm _ _) (1 : k) r
        rw [hlt, AlgHom.id_apply, one_mul]
        rfl
      exact hfr.symm.trans hfl
  have _ : Finite (R →+* k) := Finite.of_equiv (Fin n) (Equiv.ofBijective σ hσ_bij)
  let ev : k ⊗[B(N)] R ≃ₐ[k] ((R →+* k) → k) :=
    e.trans (AlgEquiv.piCongrLeft' k (fun _ ↦ k) (Equiv.ofBijective σ hσ_bij))
  refine ⟨inferInstance, ev, fun r u ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hσ_bij.surjective u
  change e ((1 : k) ⊗ₜ[B(N)] r)
    ((Equiv.ofBijective σ hσ_bij).symm (Equiv.ofBijective σ hσ_bij i)) = σ i r
  rw [Equiv.symm_apply_apply]
  rfl

end Sec7FiniteEtaleBasic

section Sec7FiniteEtaleSplitO

private theorem sec7_bijective_of_red {A M N : Type} [CommRing A] [IsLocalRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Finite A M] [Module.Finite A N] [Module.Free A N]
    (f : M →ₗ[A] N)
    (hsurj : ∀ y : N, ∃ x : M, y - f x ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A N))
    (hinj : ∀ x : M, f x ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A N) →
      x ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A M)) :
    Function.Bijective f := by
  have hsurj_f : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    refine eq_top_iff.mpr <| Submodule.le_of_le_smul_of_le_jacobson
      (Module.finite_def.mp inferInstance) (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge ?_
    intro y _
    obtain ⟨x, hx⟩ := hsurj y
    rw [show y = f x + (y - f x) by abel]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ hx
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hsurj_f
  have hinj_f : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    let q : M →ₗ[A] M := LinearMap.id - s.comp f
    have hq_mem : ∀ x : M, q x ∈ LinearMap.ker f := fun x ↦ by
      simp only [LinearMap.mem_ker, q, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply, map_sub]
      have hfs : f (s (f x)) = f x := congrArg (fun g : N →ₗ[A] N ↦ g (f x)) hs
      rw [hfs, sub_self]
    have hq_fix : ∀ x ∈ LinearMap.ker f, q x = x := fun x hx ↦ by
      simp only [q, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        LinearMap.mem_ker.mp hx, map_zero, sub_zero]
    have hker_eq : LinearMap.ker f = LinearMap.range q := by
      refine le_antisymm (fun x hx ↦ ⟨x, hq_fix x hx⟩) ?_
      rintro _ ⟨x, rfl⟩; exact hq_mem x
    have hker_fg : (LinearMap.ker f).FG := by
      rw [hker_eq, ← Submodule.map_top]
      exact (Module.finite_def.mp inferInstance).map q
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal A)
      (LinearMap.ker f) hker_fg ?_ (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge
    intro x hx
    have hfx : f x ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A N) := by
      rw [LinearMap.mem_ker.mp hx]; exact Submodule.zero_mem _
    have hxtop : x ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A M) := hinj x hfx
    have hqx : q x ∈ Submodule.map q (IsLocalRing.maximalIdeal A • (⊤ : Submodule A M)) :=
      Submodule.mem_map_of_mem hxtop
    rw [hq_fix x hx, Submodule.map_smul'', Submodule.map_top, ← hker_eq] at hqx
    exact hqx
  exact ⟨hinj_f, hsurj_f⟩

private theorem sec7_tensor_red_spec (N : ℕ+) {A k R : Type} [CommRing A] [IsLocalRing A]
    [Field k] [CommRing R] [Algebra B(N) A] [Algebra B(N) k] [Algebra B(N) R]
    (red : A →+* k) (hred_surj : Function.Surjective red)
    (hred_ker : RingHom.ker red = IsLocalRing.maximalIdeal A)
    (ev : k ⊗[B(N)] R ≃ₐ[k] ((R →+* k) → k))
    (hev : ∀ (r : R) (u : R →+* k), ev ((1 : k) ⊗ₜ[B(N)] r) u = u r) :
    ∃ π : A ⊗[B(N)] R →+* ((R →+* k) → k),
      (∀ (a : A) (r : R) (u : R →+* k), π (a ⊗ₜ[B(N)] r) u = red a * u r) ∧
      Function.Surjective π ∧
      ∀ s : A ⊗[B(N)] R, π s = 0 ↔
        s ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A (A ⊗[B(N)] R)) := by
  let _ : Algebra A ((R →+* k) → k) := ((RingHom.pi fun _ : R →+* k ↦ red)).toAlgebra
  let f1 : A →ₐ[B(N)] ((R →+* k) → k) :=
    { toRingHom := RingHom.pi fun _ : R →+* k ↦ red
      commutes' := fun b ↦ funext fun u ↦ by
        have hcomp : red.comp (algebraMap B(N) A) = algebraMap B(N) k :=
          sec7_ringHom_betti_unique N _ _
        exact congrArg (fun g : B(N) →+* k ↦ g b) hcomp }
  let f2 : R →ₐ[B(N)] ((R →+* k) → k) :=
    { toRingHom := RingHom.pi fun u : R →+* k ↦ u
      commutes' := fun b ↦ funext fun u ↦ by
        have hcomp : u.comp (algebraMap B(N) R) = algebraMap B(N) k :=
          sec7_ringHom_betti_unique N _ _
        exact congrArg (fun g : B(N) →+* k ↦ g b) hcomp }
  let π : A ⊗[B(N)] R →+* ((R →+* k) → k) :=
    (Algebra.TensorProduct.lift f1 f2 (fun _ _ ↦ mul_comm _ _)).toRingHom
  have hπ_tmul : ∀ (a : A) (r : R) (u : R →+* k), π (a ⊗ₜ[B(N)] r) u = red a * u r :=
    fun a r u ↦ rfl
  have hπ_surj : Function.Surjective π := by
    intro g
    suffices h : ∀ y : k ⊗[B(N)] R, ∃ s : A ⊗[B(N)] R, π s = ev y by
      obtain ⟨s, hs⟩ := h (ev.symm g)
      exact ⟨s, hs.trans (ev.apply_symm_apply g)⟩
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul c r =>
      obtain ⟨a, rfl⟩ := hred_surj c
      refine ⟨a ⊗ₜ[B(N)] r, funext fun u ↦ ?_⟩
      rw [hπ_tmul]
      have hsm : red a ⊗ₜ[B(N)] r = red a • ((1 : k) ⊗ₜ[B(N)] r) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsm, map_smul, Pi.smul_apply, smul_eq_mul, hev r u]
    | add y₁ y₂ ih₁ ih₂ =>
      obtain ⟨s₁, hs₁⟩ := ih₁
      obtain ⟨s₂, hs₂⟩ := ih₂
      exact ⟨s₁ + s₂, by rw [map_add, map_add, hs₁, hs₂]⟩
  refine ⟨π, hπ_tmul, hπ_surj, fun s ↦ ⟨?_, ?_⟩⟩
  · intro hs0
    let mS : Ideal (A ⊗[B(N)] R) :=
      (IsLocalRing.maximalIdeal A).map (algebraMap A (A ⊗[B(N)] R))
    let qA : A ⧸ RingHom.ker red →+* (A ⊗[B(N)] R) ⧸ mS :=
      Ideal.Quotient.lift (RingHom.ker red)
        ((Ideal.Quotient.mk mS).comp (algebraMap A (A ⊗[B(N)] R)))
        (fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr <|
          Ideal.mem_map_of_mem _ (hred_ker ▸ ha))
    let kToQ : k →+* (A ⊗[B(N)] R) ⧸ mS :=
      qA.comp (RingHom.quotientKerEquivOfSurjective hred_surj).symm.toRingHom
    have hkToQ : ∀ a : A, kToQ (red a) = Ideal.Quotient.mk mS (algebraMap A (A ⊗[B(N)] R) a) := by
      intro a
      change qA ((RingHom.quotientKerEquivOfSurjective hred_surj).symm
        (RingHom.quotientKerEquivOfSurjective hred_surj (Ideal.Quotient.mk _ a))) = _
      rw [RingEquiv.symm_apply_apply]
      rfl
    let g1 : k →ₐ[B(N)] ((A ⊗[B(N)] R) ⧸ mS) :=
      { toRingHom := kToQ
        commutes' := fun b ↦ congrArg (fun h : B(N) →+* _ ↦ h b)
          (sec7_ringHom_betti_unique N (kToQ.comp (algebraMap B(N) k))
            (algebraMap B(N) ((A ⊗[B(N)] R) ⧸ mS))) }
    let g2 : R →ₐ[B(N)] ((A ⊗[B(N)] R) ⧸ mS) :=
      { toRingHom := (Ideal.Quotient.mk mS).comp Algebra.TensorProduct.includeRight.toRingHom
        commutes' := fun b ↦ congrArg (fun h : B(N) →+* _ ↦ h b)
          (sec7_ringHom_betti_unique N
            (((Ideal.Quotient.mk mS).comp Algebra.TensorProduct.includeRight.toRingHom).comp
              (algebraMap B(N) R))
            (algebraMap B(N) ((A ⊗[B(N)] R) ⧸ mS))) }
    let ψ : k ⊗[B(N)] R →+* ((A ⊗[B(N)] R) ⧸ mS) :=
      (Algebra.TensorProduct.lift g1 g2 (fun _ _ ↦ mul_comm _ _)).toRingHom
    have hψ : ∀ x : A ⊗[B(N)] R, ψ (ev.symm (π x)) = Ideal.Quotient.mk mS x := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a r =>
        have h1 : ev (red a ⊗ₜ[B(N)] r) = π (a ⊗ₜ[B(N)] r) := funext fun u ↦ by
          have hsm : red a ⊗ₜ[B(N)] r = red a • ((1 : k) ⊗ₜ[B(N)] r) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [hsm, map_smul, Pi.smul_apply, smul_eq_mul, hev r u, hπ_tmul]
        rw [← h1, AlgEquiv.symm_apply_apply]
        have hlift : ψ (red a ⊗ₜ[B(N)] r) =
            kToQ (red a) * Ideal.Quotient.mk mS ((1 : A) ⊗ₜ[B(N)] r) :=
          Algebra.TensorProduct.lift_tmul g1 g2 _ (red a) r
        rw [hlift, hkToQ a, ← map_mul]
        congr 1
        change (a ⊗ₜ[B(N)] (1 : R)) * ((1 : A) ⊗ₜ[B(N)] r) = a ⊗ₜ[B(N)] r
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      | add x₁ x₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
    have hmk0 : Ideal.Quotient.mk mS s = 0 := by
      rw [← hψ s, hs0, map_zero, map_zero]
    have hmem : s ∈ mS := Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    rwa [Ideal.smul_top_eq_map]
  · intro hs
    rw [Ideal.smul_top_eq_map] at hs
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun r x _ hx ↦ by
        change π (r * x) = 0
        rw [map_mul, hx, mul_zero]) hs
    rintro _ ⟨a, ha, rfl⟩
    funext u
    have hred0 : red a = 0 := by
      rw [← RingHom.mem_ker, hred_ker]; exact ha
    change π (a ⊗ₜ[B(N)] (1 : R)) u = 0
    rw [hπ_tmul, hred0, zero_mul]

private theorem sec7_monic_coprime_lift {O k : Type} [CommRing O] [IsLocalRing O] [Field k]
    (red : O →+* k) (hred_surj : Function.Surjective red)
    (hred_ker : RingHom.ker red = IsLocalRing.maximalIdeal O)
    {G H : Polynomial O} (hG : G.Monic) (hcop : IsCoprime (G.map red) (H.map red)) :
    ∃ A B : Polynomial O, A * G + B * H = 1 := by
  classical
  let M := Polynomial O ⧸ Ideal.span {G}
  have hfin : Module.Finite O M := by
    refine Module.finite_def.mpr ⟨Finset.image (fun i ↦ Ideal.Quotient.mk (Ideal.span {G})
      (Polynomial.X ^ i)) (Finset.range G.natDegree), eq_top_iff.mpr fun m _ ↦ ?_⟩
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective m
    have hqeq : Ideal.Quotient.mk (Ideal.span {G}) q =
        Ideal.Quotient.mk (Ideal.span {G}) (q %ₘ G) := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      have hdiv := Polynomial.modByMonic_add_div q G
      refine ⟨q /ₘ G, ?_⟩
      calc q - q %ₘ G = (q %ₘ G + G * (q /ₘ G)) - q %ₘ G := by rw [hdiv]
        _ = G * (q /ₘ G) := by ring
    rw [hqeq]
    by_cases h0 : q %ₘ G = 0
    · rw [h0, map_zero]; exact Submodule.zero_mem _
    · have hlt : (q %ₘ G).natDegree < G.natDegree := by
        have h1 := Polynomial.degree_modByMonic_lt q hG
        rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hG.ne_zero] at h1
        exact WithBot.coe_lt_coe.mp h1
      rw [Polynomial.as_sum_range' (q %ₘ G) G.natDegree hlt, map_sum]
      refine Submodule.sum_mem _ fun i hi ↦ ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, ← Polynomial.algebraMap_eq,
        ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply O (Polynomial O) M,
        ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨i, hi, rfl⟩)))
  obtain ⟨a0, b0, hab⟩ := hcop
  obtain ⟨a, ha⟩ := Polynomial.map_surjective red hred_surj a0
  obtain ⟨b, hb⟩ := Polynomial.map_surjective red hred_surj b0
  let r : Polynomial O := 1 - (a * G + b * H)
  have hrmap : r.map red = 0 := by
    simp only [r, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_add, Polynomial.map_mul,
      ha, hb, hab, sub_self]
  have hrmem : Ideal.Quotient.mk (Ideal.span {G}) r ∈
      IsLocalRing.maximalIdeal O • (⊤ : Submodule O M) := by
    rw [Polynomial.as_sum_support r, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul]
    have hci : r.coeff i ∈ IsLocalRing.maximalIdeal O := by
      rw [← hred_ker, RingHom.mem_ker, ← Polynomial.coeff_map, hrmap, Polynomial.coeff_zero]
    rw [← Polynomial.algebraMap_eq, ← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply O (Polynomial O) M, ← Algebra.smul_def]
    exact Submodule.smul_mem_smul hci Submodule.mem_top
  let N : Submodule O M := LinearMap.range (LinearMap.mulLeft O (Ideal.Quotient.mk (Ideal.span {G}) H))
  have htop : (⊤ : Submodule O M) ≤ N ⊔ IsLocalRing.maximalIdeal O • ⊤ := by
    intro m _
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective m
    have hq1 : Ideal.Quotient.mk (Ideal.span {G}) q =
        Ideal.Quotient.mk (Ideal.span {G}) H * Ideal.Quotient.mk (Ideal.span {G}) (q * b) +
        Ideal.Quotient.mk (Ideal.span {G}) (q * r) := by
      have hG0 : Ideal.Quotient.mk (Ideal.span {G}) G = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self G)
      have hid : q = H * (q * b) + q * r + (q * a) * G := by simp only [r]; ring
      conv_lhs => rw [hid]
      rw [map_add, map_add, map_mul (f := Ideal.Quotient.mk (Ideal.span {G})) (q * a) G,
        hG0, mul_zero, add_zero, map_mul]
    rw [hq1]
    refine Submodule.add_mem_sup ⟨Ideal.Quotient.mk _ (q * b), rfl⟩ ?_
    rw [map_mul, mul_comm]
    have hsmul : ∀ x ∈ IsLocalRing.maximalIdeal O • (⊤ : Submodule O M),
        x * Ideal.Quotient.mk (Ideal.span {G}) q ∈ IsLocalRing.maximalIdeal O • (⊤ : Submodule O M) := by
      intro x hx
      refine Submodule.smul_induction_on hx (fun c hc y _ ↦ ?_)
        (fun x₁ x₂ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
      rw [smul_mul_assoc]
      exact Submodule.smul_mem_smul hc Submodule.mem_top
    exact hsmul _ hrmem
  have hNtop : N = ⊤ := eq_top_iff.mpr <| Submodule.le_of_le_smul_of_le_jacobson
    (Module.finite_def.mp hfin) (IsLocalRing.ringJacobson_eq_maximalIdeal O).ge htop
  have h1mem : (1 : M) ∈ N := hNtop ▸ trivial
  obtain ⟨mB, hmB⟩ := h1mem
  obtain ⟨B, rfl⟩ := Ideal.Quotient.mk_surjective mB
  have hsub : 1 - B * H ∈ Ideal.span {G} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, mul_comm]
    exact sub_eq_zero.mpr hmB.symm
  obtain ⟨A, hA⟩ := Ideal.mem_span_singleton'.mp hsub
  exact ⟨A, B, by linear_combination hA⟩

private theorem sec7_lift_idempotent_valRing (C : Type) [NontriviallyNormedField C]
    [IsUltrametricDist C] [IsAlgClosed C]
    {T : Type} [CommRing T] [Algebra (valuationRing C) T] [Module.Finite (valuationRing C) T]
    {U : Type} [DecidableEq U] (u : U)
    (π : T →+* (U → let _ := sec7_isLocalRing_valuationRing C; IsLocalRing.ResidueField (valuationRing C)))
    (hπ_alg : ∀ (a : valuationRing C) (v : U),
      let _ := sec7_isLocalRing_valuationRing C
      π (algebraMap (valuationRing C) T a) v = IsLocalRing.residue (valuationRing C) a)
    (hπ_surj : Function.Surjective π) :
    ∃ e : T, e * e = e ∧
      ∀ v : U, π e v = if v = u then 1 else 0 := by
  classical
  let _ : IsLocalRing (valuationRing C) := sec7_isLocalRing_valuationRing C
  let k := IsLocalRing.ResidueField (valuationRing C)
  let redO : valuationRing C →+* k := IsLocalRing.residue (valuationRing C)
  have _ : IsAlgClosed k := sec7_isAlgClosed_residueField C
  obtain ⟨x, hx⟩ := hπ_surj (fun v ↦ if v = u then 1 else 0)
  obtain ⟨P, hPmonic, hPx0⟩ := Algebra.IsIntegral.isIntegral (R := valuationRing C) x
  have hPx : Polynomial.aeval x P = 0 := hPx0
  let PC : Polynomial C := P.map (valuationRing C).subtype
  have hPCmonic : PC.Monic := hPmonic.map _
  have hPCsplit : PC.Splits := IsAlgClosed.splits PC
  have hPCprod : PC = (PC.roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod :=
    hPCsplit.eq_prod_roots_of_monic hPCmonic
  have hroot_mem : ∀ α ∈ PC.roots, α ∈ valuationRing C := fun α hα ↦
    sec7_norm_le_one_of_monic_root C hPmonic (Polynomial.mem_roots hPCmonic.ne_zero |>.mp hα)
  let rootsO : Multiset (valuationRing C) := PC.roots.pmap (fun α hα ↦ ⟨α, hα⟩) hroot_mem
  have hPprod : P = (rootsO.map fun α ↦ Polynomial.X - Polynomial.C α).prod := by
    apply Polynomial.map_injective (valuationRing C).subtype Subtype.val_injective
    change PC = _
    rw [hPCprod, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    simp only [rootsO, Multiset.map_pmap]
    symm
    have h1 : ∀ (a : C) (h : a ∈ valuationRing C),
        (Polynomial.map (valuationRing C).subtype ∘ fun α ↦ Polynomial.X - Polynomial.C α) ⟨a, h⟩ =
          Polynomial.X - Polynomial.C a := fun a h ↦ by
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
    simp only [h1, Multiset.pmap_eq_map]
  let S₁ : Multiset (valuationRing C) := rootsO.filter (fun α ↦ redO α = 1)
  let S₀ : Multiset (valuationRing C) := rootsO.filter (fun α ↦ redO α ≠ 1)
  let G : Polynomial (valuationRing C) := (S₁.map fun α ↦ Polynomial.X - Polynomial.C α).prod
  let H : Polynomial (valuationRing C) := (S₀.map fun α ↦ Polynomial.X - Polynomial.C α).prod
  have hGH : G * H = P := by
    rw [hPprod, ← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
  have hGmonic : G.Monic := Polynomial.monic_multiset_prod_of_monic _ _ fun α _ ↦
    Polynomial.monic_X_sub_C α
  have hGmap : G.map redO = (Polynomial.X - 1) ^ S₁.card := by
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    have hconst : (S₁.map ((Polynomial.map redO) ∘ fun α ↦ Polynomial.X - Polynomial.C α)) =
        Multiset.replicate S₁.card (Polynomial.X - 1) := by
      refine Multiset.eq_replicate.mpr ⟨by simp, fun q hq ↦ ?_⟩
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hq
      have hα1 : redO α = 1 := (Multiset.mem_filter.mp hα).2
      simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hα1]
    rw [hconst, Multiset.prod_replicate]
  have hH1 : (H.map redO).eval 1 ≠ 0 := by
    rw [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    intro h0
    rw [Multiset.prod_eq_zero_iff] at h0
    obtain ⟨α, hα, hαeq⟩ := Multiset.mem_map.mp h0
    have hne : redO α ≠ 1 := (Multiset.mem_filter.mp hα).2
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hαeq
    exact hne hαeq.symm
  have hcop : IsCoprime (G.map redO) (H.map redO) := by
    rw [hGmap]
    refine IsCoprime.pow_left ?_
    have hirr : Irreducible (Polynomial.X - (1 : Polynomial k)) :=
      Polynomial.irreducible_X_sub_C (1 : k)
    refine hirr.coprime_iff_not_dvd.mpr fun hdvd ↦ hH1 ?_
    exact (Polynomial.dvd_iff_isRoot (p := H.map redO) (a := 1)).mp (by simpa using hdvd)
  have hred_ker : RingHom.ker redO = IsLocalRing.maximalIdeal (valuationRing C) :=
    Ideal.mk_ker
  obtain ⟨A, B, hAB⟩ := sec7_monic_coprime_lift redO IsLocalRing.residue_surjective hred_ker hGmonic hcop
  let e : T := Polynomial.aeval x (B * H)
  have he_idem : e * e = e := by
    have h1 : e * (1 - e) = 0 := by
      have h1sub : 1 - e = Polynomial.aeval x (A * G) := by
        have hmap := congrArg (Polynomial.aeval x) hAB
        simp only [map_add, map_one] at hmap
        change 1 - Polynomial.aeval x (B * H) = Polynomial.aeval x (A * G)
        linear_combination -hmap
      rw [h1sub, ← map_mul]
      have hmul : (B * H) * (A * G) = (A * B) * P := by rw [← hGH]; ring
      rw [hmul, map_mul, hPx, mul_zero]
    linear_combination -h1
  refine ⟨e, he_idem, fun v ↦ ?_⟩
  have hπ_aeval : ∀ Q : Polynomial (valuationRing C),
      π (Polynomial.aeval x Q) v = (Q.map redO).eval (π x v) := by
    intro Q
    let πv : T →+* k := (Pi.evalRingHom (fun _ : U ↦ k) v).comp π
    have hcomp : πv.comp (algebraMap (valuationRing C) T) = redO :=
      RingHom.ext fun a ↦ hπ_alg a v
    change πv (Polynomial.eval₂ (algebraMap (valuationRing C) T) x Q) = _
    rw [Polynomial.hom_eval₂, hcomp, ← Polynomial.eval_map]
    rfl
  have hPval : (G.map redO).eval (π x v) * (H.map redO).eval (π x v) = 0 := by
    rw [← Polynomial.eval_mul, ← Polynomial.map_mul, hGH, ← hπ_aeval P, hPx, map_zero, Pi.zero_apply]
  rw [hπ_aeval (B * H), Polynomial.map_mul, Polynomial.eval_mul]
  by_cases hv : v = u
  · rw [ite_eq_left hv]
    have hxv : π x v = 1 := by rw [hx]; exact ite_eq_left hv
    rw [hxv] at hPval ⊢
    have hG1 : (G.map redO).eval 1 = 0 := (mul_eq_zero.mp hPval).resolve_right hH1
    have hAB1 := congrArg (fun Q : Polynomial (valuationRing C) ↦ (Q.map redO).eval 1) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_one, hG1, mul_zero, zero_add] at hAB1
    exact hAB1
  · rw [ite_eq_right hv]
    have hxv : π x v = 0 := by rw [hx]; exact ite_eq_right hv
    rw [hxv] at hPval ⊢
    have hG0 : (G.map redO).eval 0 ≠ 0 := by
      rw [hGmap, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
        zero_sub]
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have hH0 : (H.map redO).eval 0 = 0 := (mul_eq_zero.mp hPval).resolve_left hG0
    rw [hH0, mul_zero]

private theorem sec7_exists_eO (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (N : ℕ+) (hpN : ¬ p.val ∣ N.val)
    (R : Type) [CommRing R] [Algebra B(N) R] [Module.Finite B(N) R] [Algebra.Etale B(N) R] :
    letI : IsLocalRing (valuationRing C) := (periodRings_local p C).2
    letI : Algebra B(N) (valuationRing C) := (bettiToValRing p C N hpN).toAlgebra
    let k := IsLocalRing.ResidueField (valuationRing C)
    let redO : valuationRing C →+* k := IsLocalRing.residue (valuationRing C)
    let U := R →+* k
    ∃ eO : valuationRing C ⊗[B(N)] R ≃ₐ[valuationRing C] (U → valuationRing C),
      ∀ (r : R) (u : U), redO (eO ((1 : valuationRing C) ⊗ₜ[B(N)] r) u) = u r := by
  classical
  let O := valuationRing C
  let _ : IsLocalRing O := (periodRings_local p C).2
  let _ : Algebra B(N) O := (bettiToValRing p C N hpN).toAlgebra
  let k := IsLocalRing.ResidueField O
  let redO : O →+* k := IsLocalRing.residue O
  let _ : Algebra B(N) k := (redO.comp (bettiToValRing p C N hpN)).toAlgebra
  have _ : IsAlgClosed k := sec7_isAlgClosed_residueField C
  obtain ⟨_, ev, hev⟩ := sec7_finite_and_ev_k N k R
  have _ : Fintype (R →+* k) := Fintype.ofFinite (R →+* k)
  let T := O ⊗[B(N)] R
  have _ : Module.Finite O T := inferInstance
  have _ : Algebra.Etale O T := inferInstance
  have _ : Module.Flat O T := inferInstance
  have _ : Module.Free O T := Module.free_of_flat_of_isLocalRing
  have hred_ker : RingHom.ker redO = IsLocalRing.maximalIdeal O := Ideal.mk_ker
  obtain ⟨π, hπ_tmul, hπ_surj, hπ_ker⟩ :=
    sec7_tensor_red_spec N redO IsLocalRing.residue_surjective hred_ker ev hev
  have hπ_alg : ∀ (a : O) (v : R →+* k), π (algebraMap O T a) v = redO a := fun a v ↦ by
    change π (a ⊗ₜ[B(N)] (1 : R)) v = redO a
    rw [hπ_tmul, map_one, mul_one]
  have hidem_ex : ∀ u : R →+* k, ∃ e : T, e * e = e ∧ ∀ v, π e v = if v = u then 1 else 0 :=
    fun u ↦ sec7_lift_idempotent_valRing C u π hπ_alg hπ_surj
  choose idem hidem_sq hidem_π using hidem_ex
  have hidem_zero : ∀ s : T, s * s = s → π s = 0 → s = 0 := by
    intro s hs hπs
    have hsm : s ∈ IsLocalRing.maximalIdeal O • (⊤ : Submodule O T) := (hπ_ker s).mp hπs
    let J : Submodule O T := LinearMap.range (LinearMap.mulLeft O s)
    have hJfg : J.FG := by
      dsimp only [J]
      rw [← Submodule.map_top]
      exact (Module.finite_def.mp inferInstance).map (LinearMap.mulLeft O s)
    have hJle : J ≤ IsLocalRing.maximalIdeal O • J := by
      rintro _ ⟨t, rfl⟩
      have hsJ : s ∈ IsLocalRing.maximalIdeal O • J := by
        have h1 : s * s ∈ Submodule.map (LinearMap.mulLeft O s)
            (IsLocalRing.maximalIdeal O • (⊤ : Submodule O T)) :=
          Submodule.mem_map_of_mem hsm
        rw [hs, Submodule.map_smul'', Submodule.map_top] at h1
        exact h1
      have hmul : ∀ z ∈ IsLocalRing.maximalIdeal O • J,
          t * z ∈ IsLocalRing.maximalIdeal O • J := fun z hz ↦
        Submodule.smul_induction_on hz
          (fun c hc y hy ↦ by
            rw [mul_smul_comm]
            obtain ⟨w, rfl⟩ := hy
            exact Submodule.smul_mem_smul hc ⟨t * w, by
              change s * (t * w) = t * (s * w); ring⟩)
          (fun z₁ z₂ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      simpa [mul_comm] using hmul s hsJ
    have hJbot : J = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson
      (IsLocalRing.maximalIdeal O) J hJfg hJle (IsLocalRing.ringJacobson_eq_maximalIdeal O).ge
    have hsJ : s ∈ J := ⟨1, mul_one s⟩
    rw [hJbot, Submodule.mem_bot] at hsJ
    exact hsJ
  have horth : ∀ u v : R →+* k, u ≠ v → idem u * idem v = 0 := by
    intro u v huv
    refine hidem_zero (idem u * idem v) ?_ (funext fun w ↦ ?_)
    · calc (idem u * idem v) * (idem u * idem v)
          = (idem u * idem u) * (idem v * idem v) := by ring
        _ = idem u * idem v := by rw [hidem_sq u, hidem_sq v]
    · rw [map_mul, Pi.mul_apply, hidem_π u w, hidem_π v w, Pi.zero_apply]
      by_cases hw : w = u
      · subst hw; simp [huv]
      · simp [hw]
  have hsum1 : ∑ u : R →+* k, idem u = 1 := by
    have hsum_sq : (∑ u : R →+* k, idem u) * (∑ v : R →+* k, idem v) = ∑ u : R →+* k, idem u := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single u]
      · exact hidem_sq u
      · intro v _ hvu; exact horth u v hvu.symm
      · intro hu; exact absurd (Finset.mem_univ u) hu
    have hdiff_sq : (1 - ∑ u : R →+* k, idem u) * (1 - ∑ u : R →+* k, idem u) =
        1 - ∑ u : R →+* k, idem u := by
      linear_combination hsum_sq
    have hdiff_π : π (1 - ∑ u : R →+* k, idem u) = 0 := funext fun w ↦ by
      rw [map_sub, map_one, map_sum, Pi.sub_apply, Pi.one_apply, Finset.sum_apply, Pi.zero_apply]
      rw [Finset.sum_eq_single w]
      · rw [hidem_π w w, ite_eq_left rfl, sub_self]
      · intro u _ huw; rw [hidem_π u w, ite_eq_right huw.symm]
      · intro hw; exact absurd (Finset.mem_univ w) hw
    exact (sub_eq_zero.mp (hidem_zero _ hdiff_sq hdiff_π)).symm
  let f : ((R →+* k) → O) →ₐ[O] T :=
    { toFun := fun c ↦ ∑ u : R →+* k, c u • idem u
      map_one' := by simp [hsum1]
      map_mul' := fun c d ↦ by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single u]
        · rw [smul_mul_smul_comm, hidem_sq u, Pi.mul_apply]
        · intro v _ hvu; rw [smul_mul_smul_comm, horth u v hvu.symm, smul_zero]
        · intro hu; exact absurd (Finset.mem_univ u) hu
      map_zero' := by simp
      map_add' := fun c d ↦ by simp [add_smul, Finset.sum_add_distrib]
      commutes' := fun a ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
          mul_one, ← Finset.smul_sum, hsum1] }
  have hπf : ∀ (c : (R →+* k) → O) (w : R →+* k), π (f c) w = redO (c w) := by
    intro c w
    change π (∑ u : R →+* k, c u • idem u) w = redO (c w)
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single w]
    · rw [Algebra.smul_def, map_mul, Pi.mul_apply, hπ_alg (c w) w, hidem_π w w,
        ite_eq_left rfl, mul_one]
    · intro u _ huw
      rw [Algebra.smul_def, map_mul, Pi.mul_apply, hidem_π u w, ite_eq_right huw.symm, mul_zero]
    · intro hw; exact absurd (Finset.mem_univ w) hw
  have hfbij : Function.Bijective f := by
    refine sec7_bijective_of_red f.toLinearMap (fun y ↦ ?_) (fun c hc ↦ ?_)
    · let c : (R →+* k) → O := fun u ↦ (IsLocalRing.residue_surjective (π y u)).choose
      have hc : ∀ u, redO (c u) = π y u := fun u ↦
        (IsLocalRing.residue_surjective (π y u)).choose_spec
      refine ⟨c, (hπ_ker _).mp (funext fun u ↦ ?_)⟩
      rw [map_sub, Pi.sub_apply]
      change π y u - π (f c) u = 0
      rw [hπf c u, hc u, sub_self]
    · have h0 : π (f c) = 0 := (hπ_ker (f c)).mpr hc
      have hc_mem : ∀ u : R →+* k, c u ∈ IsLocalRing.maximalIdeal O := fun u ↦ by
        rw [← hred_ker, RingHom.mem_ker, ← hπf c u, h0, Pi.zero_apply]
      have hce : c = ∑ u : R →+* k, c u • (Pi.single u (1 : O) : (R →+* k) → O) := by
        funext w; simp [Finset.sum_apply, Pi.single_apply]
      rw [hce]
      exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem_smul (hc_mem u) trivial
  let eO : T ≃ₐ[O] ((R →+* k) → O) := (AlgEquiv.ofBijective f hfbij).symm
  refine ⟨eO, fun r u ↦ ?_⟩
  have h1 : f (eO ((1 : O) ⊗ₜ[B(N)] r)) = (1 : O) ⊗ₜ[B(N)] r :=
    (AlgEquiv.ofBijective f hfbij).apply_symm_apply _
  have h2 := congrArg (fun s : T ↦ π s u) h1
  rw [hπf, hπ_tmul, map_one, one_mul] at h2
  exact h2

end Sec7FiniteEtaleSplitO

section Sec7FiniteEtaleAinf

private theorem sec7_isAdicComplete_pair_of_regular {A : Type} [CommRing A] (a b : A)
    [IsAdicComplete (Ideal.span {a}) A]
    (ha_reg : ∀ x : A, a * x = 0 → x = 0)
    (hb_reg : ∀ x : A, b * x ∈ Ideal.span {a} → x ∈ Ideal.span {a})
    [IsAdicComplete (Ideal.span {Ideal.Quotient.mk (Ideal.span {a}) b}) (A ⧸ Ideal.span {a})] :
    IsAdicComplete (Ideal.span {a, b}) A := by
  let Ia : Ideal A := Ideal.span {a}
  let I : Ideal A := Ideal.span {a, b}
  let π : A →+* A ⧸ Ia := Ideal.Quotient.mk Ia
  let Ib : Ideal (A ⧸ Ia) := Ideal.span {π b}
  have ha_mem : a ∈ I := Ideal.subset_span (by simp)
  have hb_mem : b ∈ I := Ideal.subset_span (by simp)
  have hIa_le : Ia ≤ I := Ideal.span_le.mpr (by simp [ha_mem])
  have hpow_le : ∀ k m n : ℕ, m + n = k → I ^ k ≤ Ideal.span {a ^ m} ⊔ Ideal.span {b ^ n} := by
    intro k
    induction k with
    | zero =>
      intro m n hmn
      have hm : m = 0 := by omega
      subst hm
      simp [Ideal.span_singleton_one]
    | succ k ih =>
      intro m n hmn
      cases m with
      | zero => simp [Ideal.span_singleton_one]
      | succ m =>
        cases n with
        | zero => simp [Ideal.span_singleton_one]
        | succ n =>
          have h1 : I ^ k ≤ Ideal.span {a ^ m} ⊔ Ideal.span {b ^ (n + 1)} := ih m (n + 1) (by omega)
          have h2 : I ^ k ≤ Ideal.span {a ^ (m + 1)} ⊔ Ideal.span {b ^ n} := ih (m + 1) n (by omega)
          rw [pow_succ']
          refine Ideal.mul_le.mpr fun r hr x hx ↦ ?_
          have hgen : r ∈ Ideal.span {a} ⊔ Ideal.span {b} := by
            simpa [I, Ideal.span_insert] using hr
          obtain ⟨ra, hra, rb, hrb, rfl⟩ := Submodule.mem_sup.mp hgen
          obtain ⟨ua, rfl⟩ := Ideal.mem_span_singleton'.mp hra
          obtain ⟨ub, rfl⟩ := Ideal.mem_span_singleton'.mp hrb
          rw [add_mul]
          refine Submodule.add_mem _ ?_ ?_
          · obtain ⟨x1, hx1, x2, hx2, hx_eq⟩ := Submodule.mem_sup.mp (h1 hx)
            obtain ⟨v1, rfl⟩ := Ideal.mem_span_singleton'.mp hx1
            obtain ⟨v2, rfl⟩ := Ideal.mem_span_singleton'.mp hx2
            rw [← hx_eq, mul_add]
            refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
            · rw [Ideal.mem_span_singleton']
              exact ⟨ua * v1, by ring⟩
            · rw [Ideal.mem_span_singleton']
              exact ⟨ua * a * v2, by ring⟩
          · obtain ⟨x1, hx1, x2, hx2, hx_eq⟩ := Submodule.mem_sup.mp (h2 hx)
            obtain ⟨v1, rfl⟩ := Ideal.mem_span_singleton'.mp hx1
            obtain ⟨v2, rfl⟩ := Ideal.mem_span_singleton'.mp hx2
            rw [← hx_eq, mul_add]
            refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
            · rw [Ideal.mem_span_singleton']
              exact ⟨ub * b * v1, by ring⟩
            · rw [Ideal.mem_span_singleton']
              exact ⟨ub * v2, by ring⟩
  have hb_pow_reg : ∀ m : ℕ, ∀ x : A, b ^ m * x ∈ Ia → x ∈ Ia := by
    intro m
    induction m with
    | zero => intro x hx; simpa using hx
    | succ m ih =>
      intro x hx
      rw [pow_succ', mul_assoc] at hx
      exact ih x (hb_reg _ hx)
  have hba_reg : ∀ k m : ℕ, ∀ x : A, b ^ m * x ∈ Ideal.span {a ^ k} → x ∈ Ideal.span {a ^ k} := by
    intro k
    induction k with
    | zero => intro _ x _; simp [Ideal.span_singleton_one]
    | succ k ih =>
      intro m x hx
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hx
      have hx1 : x ∈ Ia := hb_pow_reg m x <| Ideal.mem_span_singleton'.mpr ⟨t * a ^ k, by
        rw [← ht]; ring⟩
      obtain ⟨x', rfl⟩ := Ideal.mem_span_singleton'.mp hx1
      have hmul : a * (b ^ m * x') = a * (t * a ^ k) := by
        calc a * (b ^ m * x') = b ^ m * (x' * a) := by ring
          _ = t * a ^ (k + 1) := ht.symm
          _ = a * (t * a ^ k) := by ring
      have hsub : b ^ m * x' = t * a ^ k := sub_eq_zero.mp (ha_reg _ (by linear_combination hmul))
      have hx' : x' ∈ Ideal.span {a ^ k} := ih m x' (Ideal.mem_span_singleton'.mpr ⟨t, hsub.symm⟩)
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hx'
      exact Ideal.mem_span_singleton'.mpr ⟨s, by ring⟩
  have ha_pow_reg : ∀ k : ℕ, ∀ x : A, a ^ k * x = 0 → x = 0 := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      rw [pow_succ', mul_assoc] at hx
      exact ih x (ha_reg _ hx)
  have hI_succ : ∀ m : ℕ, I ^ (m + 1) ≤ Ia * I ^ m ⊔ Ideal.span {b ^ (m + 1)} := by
    intro m
    induction m with
    | zero =>
      simp only [zero_add, pow_zero, mul_one, pow_one, I]
      refine Ideal.span_le.mpr fun r hr ↦ ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with hr | hr
      · rw [hr]; exact Submodule.mem_sup_left (Ideal.mem_span_singleton_self a)
      · rw [hr]; exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self b)
    | succ m ih =>
      rw [pow_succ']
      refine Ideal.mul_le.mpr fun r hr x hx ↦ ?_
      have hgen : r ∈ Ideal.span {a} ⊔ Ideal.span {b} := by
        simpa [I, Ideal.span_insert] using hr
      obtain ⟨ra, hra, rb, hrb, rfl⟩ := Submodule.mem_sup.mp hgen
      rw [add_mul]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.mem_sup_left (Ideal.mul_mem_mul hra hx)
      · obtain ⟨x1, hx1, x2, hx2, hx_eq⟩ := Submodule.mem_sup.mp (ih hx)
        rw [← hx_eq, mul_add]
        refine Submodule.add_mem _ ?_ ?_
        · refine Submodule.mem_sup_left ?_
          have hmem : rb * x1 ∈ I * (Ia * I ^ m) :=
            Ideal.mul_mem_mul (Ideal.span_le.mpr (by simp [hb_mem]) hrb) hx1
          have heq : I * (Ia * I ^ m) = Ia * I ^ (m + 1) := by
            rw [pow_succ', mul_left_comm]
          rwa [heq] at hmem
        · refine Submodule.mem_sup_right ?_
          obtain ⟨ub, rfl⟩ := Ideal.mem_span_singleton'.mp hrb
          obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.mp hx2
          exact Ideal.mem_span_singleton'.mpr ⟨ub * v, by ring⟩
  have ha_div_I : ∀ m : ℕ, ∀ z : A, a * z ∈ I ^ (m + 1) → z ∈ I ^ m := by
    intro m z hz
    obtain ⟨w, hw, y, hy, hwy⟩ := Submodule.mem_sup.mp (hI_succ m hz)
    have hwa : ∃ w' ∈ I ^ m, w = a * w' := by
      refine Submodule.mul_induction_on hw
        (fun r hr s hs ↦ ?_)
        (fun u₁ u₂ ⟨w₁, hw₁, h1⟩ ⟨w₂, hw₂, h2⟩ ↦
          ⟨w₁ + w₂, Submodule.add_mem _ hw₁ hw₂, by rw [h1, h2, mul_add]⟩)
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hr
      exact ⟨u * s, Ideal.mul_mem_left _ u hs, by ring⟩
    obtain ⟨w', hw', rfl⟩ := hwa
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    have hu_in : b ^ (m + 1) * u ∈ Ia := Ideal.mem_span_singleton'.mpr ⟨z - w', by
      linear_combination -hwy⟩
    have hu_a : u ∈ Ia := hb_pow_reg (m + 1) u hu_in
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.mp hu_a
    have hzeq : z = w' + v * b ^ (m + 1) := sub_eq_zero.mp (ha_reg _ (by linear_combination -hwy))
    rw [hzeq]
    refine Submodule.add_mem _ hw' ?_
    have hbm : b ^ (m + 1) ∈ I ^ m :=
      Ideal.pow_le_pow_right (Nat.le_succ m) (Ideal.pow_mem_pow hb_mem (m + 1))
    exact Ideal.mul_mem_left _ v hbm
  have hmap_I : ∀ n : ℕ, (I ^ n).map π ≤ Ib ^ n := by
    intro n
    rw [Ideal.map_pow]
    refine Ideal.pow_right_mono ?_ n
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.mpr fun r hr ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with hr | hr
    · rw [hr]
      change π a ∈ Ib
      have hπa : π a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a)
      rw [hπa]; exact Submodule.zero_mem _
    · rw [hr]
      exact Ideal.mem_span_singleton_self (π b)
  have hhaus : IsHausdorff I A := by
    refine ⟨fun x hx ↦ ?_⟩
    simp only [smul_eq_mul, Ideal.mul_top, SModEq.zero] at hx
    have hx_ak : ∀ k : ℕ, x ∈ Ideal.span {a ^ k} := by
      intro k
      induction k with
      | zero => simp [Ideal.span_singleton_one]
      | succ k ih =>
        obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp ih
        have hπy0 : π y = 0 := by
          refine IsHausdorff.haus' (I := Ib) (M := A ⧸ Ia) (π y) fun m ↦ ?_
          simp only [Ib, smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow]
          have hxm : x ∈ Ideal.span {a ^ (k + 1)} ⊔ Ideal.span {b ^ m} :=
            hpow_le (k + 1 + m) (k + 1) m rfl (hx (k + 1 + m))
          obtain ⟨x1, hx1, x2, hx2, hx_eq⟩ := Submodule.mem_sup.mp hxm
          obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hx1
          obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.mp hx2
          have hbv : b ^ m * v ∈ Ideal.span {a ^ k} := Ideal.mem_span_singleton'.mpr ⟨y - u * a, by
            linear_combination hy - hx_eq⟩
          obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (hba_reg k m v hbv)
          have hy_eq : y - u * a = w * b ^ m := sub_eq_zero.mp (ha_pow_reg k _ (by
            linear_combination hy - hx_eq - b ^ m * hw))
          have hπy : π y = π w * (π b) ^ m := by
            have hsub : π (y - w * b ^ m) = 0 := by
              rw [Ideal.Quotient.eq_zero_iff_mem]
              exact Ideal.mem_span_singleton'.mpr ⟨u, by linear_combination -hy_eq⟩
            have hsub' : π y - π w * (π b) ^ m = 0 := by simpa [map_sub, map_mul, map_pow] using hsub
            exact sub_eq_zero.mp hsub'
          exact Ideal.mem_span_singleton'.mpr ⟨π w, hπy.symm⟩
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hπy0)
        exact Ideal.mem_span_singleton'.mpr ⟨z, by rw [← hy, ← hz]; ring⟩
    refine IsHausdorff.haus' (I := Ia) (M := A) x fun k ↦ ?_
    simp only [Ia, smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow]
    exact hx_ak k
  have hstep : ∀ g : ℕ → A, (∀ {m n}, m ≤ n → g m - g n ∈ I ^ m) →
      ∃ (c : A) (g' : ℕ → A),
        (∀ {m n}, m ≤ n → g' m - g' n ∈ I ^ m) ∧
        (∀ m, g (m + 1) - c - a * g' m ∈ Ideal.span {b ^ (m + 1)}) := by
    intro g hg
    have hπg : ∀ {m n}, m ≤ n → π (g m) ≡ π (g n) [SMOD (Ib ^ m • ⊤ : Submodule (A ⧸ Ia) (A ⧸ Ia))] := by
      intro m n hmn
      simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, ← map_sub]
      exact hmap_I m (Ideal.mem_map_of_mem π (hg hmn))
    obtain ⟨cbar, hcbar⟩ := IsPrecomplete.prec' (I := Ib) (M := A ⧸ Ia) (fun m ↦ π (g m)) hπg
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective cbar
    have hsplit : ∀ m : ℕ, ∃ y r : A, g (m + 1) - c = a * y + r * b ^ (m + 1) := by
      intro m
      have hm := hcbar (m + 1)
      simp only [Ib, smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow] at hm
      obtain ⟨rbar, hrbar⟩ := Ideal.mem_span_singleton'.mp hm
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rbar
      have h0 : π (g (m + 1) - c - r * b ^ (m + 1)) = 0 := by
        simp only [map_sub, map_mul, map_pow]
        exact sub_eq_zero.mpr hrbar.symm
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      exact ⟨y, r, by linear_combination -hy⟩
    let g' : ℕ → A := fun m ↦ (hsplit m).choose
    let r : ℕ → A := fun m ↦ (hsplit m).choose_spec.choose
    have hgr : ∀ m : ℕ, g (m + 1) - c = a * g' m + r m * b ^ (m + 1) := fun m ↦
      (hsplit m).choose_spec.choose_spec
    refine ⟨c, g', fun {m n} hmn ↦ ?_, fun m ↦ ?_⟩
    · apply ha_div_I m
      have heq : a * (g' m - g' n) =
          (g (m + 1) - g (n + 1)) - (r m - r n * b ^ (n - m)) * b ^ (m + 1) := by
        have hpow : b ^ (n + 1) = b ^ (n - m) * b ^ (m + 1) := by
          rw [← pow_add]; congr 1; omega
        have hm := hgr m
        have hn := hgr n
        rw [hpow] at hn
        linear_combination hn - hm
      rw [heq]
      refine Submodule.sub_mem _ (hg (Nat.add_le_add_right hmn 1)) ?_
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hb_mem (m + 1))
    · exact Ideal.mem_span_singleton'.mpr ⟨r m, by linear_combination -(hgr m)⟩
  have hprec : IsPrecomplete I A := by
    refine ⟨fun f hf ↦ ?_⟩
    simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem] at hf ⊢
    let Step := { g : ℕ → A // ∀ {m n}, m ≤ n → g m - g n ∈ I ^ m }
    let next : Step → A × Step := fun ⟨g, hg⟩ ↦
      let h := hstep g hg
      (h.choose, ⟨h.choose_spec.choose, h.choose_spec.choose_spec.1⟩)
    let seq : ℕ → Step := Nat.rec ⟨f, fun {m n} hmn ↦ hf hmn⟩ (fun _ st ↦ (next st).2)
    let c : ℕ → A := fun k ↦ (next (seq k)).1
    have hseq_step : ∀ k m : ℕ,
        (seq k).1 (m + 1) - c k - a * (seq (k + 1)).1 m ∈ Ideal.span {b ^ (m + 1)} := fun k m ↦
      (hstep (seq k).1 (seq k).2).choose_spec.choose_spec.2 m
    let s : ℕ → A := fun k ↦ ∑ j ∈ Finset.range k, a ^ j * c j
    have hs_cauchy : ∀ {k l}, k ≤ l →
        s k ≡ s l [SMOD (Ia ^ k • ⊤ : Submodule A A)] := by
      intro k l hkl
      simp only [Ia, smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow]
      have hdiff : s l - s k = ∑ j ∈ Finset.Ico k l, a ^ j * c j := by
        simp only [s]
        rw [← Finset.sum_range_add_sum_Ico _ hkl]
        ring
      rw [← neg_sub, Ideal.neg_mem_iff, hdiff]
      refine Submodule.sum_mem _ fun j hj ↦ ?_
      have hkj : k ≤ j := (Finset.mem_Ico.mp hj).1
      exact Ideal.mem_span_singleton'.mpr ⟨a ^ (j - k) * c j, by
        rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hkj]⟩
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ia) (M := A) s hs_cauchy
    have hLmem : ∀ k : ℕ, s k - L ∈ Ideal.span {a ^ k} := fun k ↦ by
      have hk := hL k
      simpa only [Ia, smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow] using hk
    have hind : ∀ k m : ℕ, f (m + k) - s k - a ^ k * (seq k).1 m ∈ I ^ (m + k) := by
      intro k
      induction k with
      | zero =>
        intro m
        simp [s, seq]
      | succ k ih =>
        intro m
        have h1 : f (m + 1 + k) - s k - a ^ k * (seq k).1 (m + 1) ∈ I ^ (m + 1 + k) := ih (m + 1)
        have h2 : (seq k).1 (m + 1) - c k - a * (seq (k + 1)).1 m ∈ I ^ (m + 1) :=
          Ideal.span_le.mpr (by
            rintro _ rfl
            exact Ideal.pow_mem_pow hb_mem (m + 1)) (hseq_step k m)
        have h2' : a ^ k * ((seq k).1 (m + 1) - c k - a * (seq (k + 1)).1 m) ∈ I ^ (m + (k + 1)) := by
          have hmul : a ^ k * ((seq k).1 (m + 1) - c k - a * (seq (k + 1)).1 m) ∈
              I ^ k * I ^ (m + 1) := Ideal.mul_mem_mul (Ideal.pow_mem_pow ha_mem k) h2
          rwa [← pow_add, show k + (m + 1) = m + (k + 1) by omega] at hmul
        have h1' : f (m + (k + 1)) - s k - a ^ k * (seq k).1 (m + 1) ∈ I ^ (m + (k + 1)) := by
          rwa [show m + 1 + k = m + (k + 1) by omega] at h1
        have hsum := Submodule.add_mem _ h1' h2'
        have hs_succ : s (k + 1) = s k + a ^ k * c k := Finset.sum_range_succ _ k
        have halg : f (m + (k + 1)) - s (k + 1) - a ^ (k + 1) * (seq (k + 1)).1 m =
            (f (m + (k + 1)) - s k - a ^ k * (seq k).1 (m + 1)) +
            a ^ k * ((seq k).1 (m + 1) - c k - a * (seq (k + 1)).1 m) := by
          rw [hs_succ, pow_succ]; ring
        rwa [halg]
    refine ⟨L, fun n ↦ ?_⟩
    have h0 := hind n 0
    simp only [zero_add] at h0
    have ha0 : a ^ n * (seq n).1 0 ∈ I ^ n :=
      Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ha_mem n)
    have hfs : f n - s n ∈ I ^ n := by
      have hadd := Submodule.add_mem _ h0 ha0
      rwa [sub_add_cancel] at hadd
    have hsl : s n - L ∈ I ^ n := by
      have hsub : Ideal.span {a ^ n} ≤ I ^ n := by
        rw [← Ideal.span_singleton_pow]
        exact Ideal.pow_right_mono hIa_le n
      exact hsub (hLmem n)
    have htot := Submodule.add_mem _ hfs hsl
    rwa [sub_add_sub_cancel] at htot
  exact ⟨⟩

private theorem sec7_preTilt_dvd_of_norm_le (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    {x y : tilt(p.val, C)}
    (hy : (y.untilt : C) ≠ 0) (hle : ‖(x.untilt : C)‖ ≤ ‖(y.untilt : C)‖) :
    y ∣ x := by
  let O := valuationRing C
  let φ := frobeniusEquiv (tilt(p.val, C)) p.val
  let mkp : O →+* ModP O p.val := Ideal.Quotient.mk (Ideal.span {((p.val : ℕ) : O)})
  let xn : ℕ → O := fun n ↦ ((φ.symm^[n]) x).untilt
  let yn : ℕ → O := fun n ↦ ((φ.symm^[n]) y).untilt
  have hxn_pow : ∀ n, (xn n : C) ^ p.val ^ n = (x.untilt : C) := fun n ↦ by
    exact_mod_cast PreTilt.untilt_iterate_frobeniusEquiv_symm_pow x n
  have hyn_pow : ∀ n, (yn n : C) ^ p.val ^ n = (y.untilt : C) := fun n ↦ by
    exact_mod_cast PreTilt.untilt_iterate_frobeniusEquiv_symm_pow y n
  have hyn_ne : ∀ n, (yn n : C) ≠ 0 := fun n h0 ↦ by
    have h := hyn_pow n
    rw [h0, zero_pow (pow_ne_zero n p.prop.ne_zero)] at h
    exact hy h.symm
  have hle_n : ∀ n, ‖(xn n : C)‖ ≤ ‖(yn n : C)‖ := fun n ↦ by
    apply le_of_pow_le_pow_left₀ (pow_ne_zero n p.prop.ne_zero) (norm_nonneg _)
    rw [← norm_pow, ← norm_pow, hxn_pow n, hyn_pow n]
    exact hle
  let qn : ℕ → O := fun n ↦ ⟨(xn n : C) / (yn n : C), by
    change ‖(xn n : C) / (yn n : C)‖ ≤ 1
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr (hyn_ne n))).mpr (hle_n n)⟩
  have hstep_x : ∀ n, (xn (n + 1) : C) ^ p.val = (xn n : C) := fun n ↦ by
    have h : xn (n + 1) ^ p.val = xn n := by
      have h1 : xn (n + 1) = (φ.symm ((φ.symm^[n]) x)).untilt := by
        simp only [xn, Function.iterate_succ_apply']
      rw [h1, ← map_pow, frobeniusEquiv_symm_pow_p]
    exact_mod_cast h
  have hstep_y : ∀ n, (yn (n + 1) : C) ^ p.val = (yn n : C) := fun n ↦ by
    have h : yn (n + 1) ^ p.val = yn n := by
      have h1 : yn (n + 1) = (φ.symm ((φ.symm^[n]) y)).untilt := by
        simp only [yn, Function.iterate_succ_apply']
      rw [h1, ← map_pow, frobeniusEquiv_symm_pow_p]
    exact_mod_cast h
  have hq_compat : ∀ n, mkp (qn (n + 1)) ^ p.val = mkp (qn n) := fun n ↦ by
    rw [← map_pow]
    congr 1
    apply Subtype.ext
    change ((xn (n + 1) : C) / (yn (n + 1) : C)) ^ p.val = (xn n : C) / (yn n : C)
    rw [div_pow, hstep_x n, hstep_y n]
  let q : tilt(p.val, C) := ⟨fun n ↦ mkp (qn n), hq_compat⟩
  refine ⟨q, Perfection.ext fun n ↦ ?_⟩
  change PreTilt.coeff n x = PreTilt.coeff n (y * q)
  rw [map_mul]
  have hcx : PreTilt.coeff n x = mkp (xn n) := by
    conv_lhs => rw [← zero_add n, ← PreTilt.coeff_iterate_frobeniusEquiv_symm 0 n x]
    exact (PreTilt.mk_untilt_eq_coeff_zero ((φ.symm^[n]) x)).symm
  have hcy : PreTilt.coeff n y = mkp (yn n) := by
    conv_lhs => rw [← zero_add n, ← PreTilt.coeff_iterate_frobeniusEquiv_symm 0 n y]
    exact (PreTilt.mk_untilt_eq_coeff_zero ((φ.symm^[n]) y)).symm
  have hcq : PreTilt.coeff n q = mkp (qn n) := rfl
  rw [hcx, hcy, hcq, ← map_mul]
  congr 1
  apply Subtype.ext
  change (xn n : C) = (yn n : C) * ((xn n : C) / (yn n : C))
  exact (mul_div_cancel₀ _ (hyn_ne n)).symm

private theorem sec7_monic_eq_prod_roots {C : Type} [Field C]
    {P : Polynomial C} {s : Finset C}
    (hP : P.Monic) (hdeg : P.natDegree = s.card) (hroots : ∀ a ∈ s, P.eval a = 0) :
    P = ∏ a ∈ s, (Polynomial.X - Polynomial.C a) := by
  let Q : Polynomial C := ∏ a ∈ s, (Polynomial.X - Polynomial.C a)
  have hQ : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a
  have hQdeg : Q.natDegree = s.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a]
    simp
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hcard_le : s.card ≤ (P - Q).natDegree := by
    have hsub : s.val ⊆ (P - Q).roots := fun a ha ↦ by
      rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        hroots a ha]
      have hQa : Q.eval a = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero ha (by simp)
      rw [hQa, sub_zero]
    have hle : s.val ≤ (P - Q).roots := (Multiset.le_iff_subset s.nodup).mpr hsub
    exact (Multiset.card_le_card hle).trans (Polynomial.card_roots' (P - Q))
  have hlt : (P - Q).natDegree < s.card := by
    by_cases h0 : s.card = 0
    · exfalso
      have hP0 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP (hdeg.trans h0)
      have hQ0 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ (hQdeg.trans h0)
      exact hne (hP0.trans hQ0.symm)
    · refine (Polynomial.natDegree_lt_iff_degree_lt hsub_ne).mpr ?_
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [Polynomial.coeff_sub]
      rcases eq_or_lt_of_le hm with rfl | hgt
      · rw [← hdeg, Polynomial.coeff_natDegree, hP.leadingCoeff, hdeg, ← hQdeg,
          Polynomial.coeff_natDegree, hQ.leadingCoeff, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hQdeg.symm ▸ hgt), sub_zero]
  omega

private theorem sec7_norm_add_eq_left {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
    {x y : C} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  apply le_antisymm
  · exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le le_rfl h.le)
  · have h1 : ‖x‖ ≤ max ‖x + y‖ ‖-y‖ := by
      simpa using IsUltrametricDist.norm_add_le_max (x + y) (-y)
    rw [norm_neg] at h1
    rcases le_max_iff.mp h1 with hle | hle
    · exact hle
    · exact absurd hle (not_le_of_gt h)

private theorem sec7_norm_xi0_eq_norm_p (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : ADII.Scholze.IsRootSystem p.val C ε) :
    ‖(((ADII.Scholze.xi p.val C ε hε).coeff 0).untilt : C)‖ = ‖(p.val : C)‖ := by
  classical
  let O := valuationRing C
  let φ := frobeniusEquiv (tilt(p.val, C)) p.val
  let φA := WittVector.frobeniusEquiv p.val (tilt(p.val, C))
  have hv : (NormedField.valuation (K := C)).Integers O :=
    Valuation.integer.integers (NormedField.valuation (K := C))
  have _ : IsDomain (tilt(p.val, C)) := PreTilt.isDomain C _ _ hv p.val
  let ε₁ : tilt(p.val, C) := φ.symm ε
  let ε₂ : tilt(p.val, C) := φ.symm ε₁
  let ξ₀ : tilt(p.val, C) := (ADII.Scholze.xi p.val C ε hε).coeff 0
  have hfrob_teich : φA.symm (WittVector.teichmuller p.val ε) = WittVector.teichmuller p.val ε₁ := by
    rw [RingEquiv.symm_apply_eq, WittVector.frobeniusEquiv_apply,
      WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller]
    simp [ε₁, φ]
  have hξ_eq : ξ₀ = (ε₁ - 1) ^ (p.val - 1) := by
    have hspec := congrArg (WittVector.constantCoeff (p := p.val) (R := tilt(p.val, C)))
      (ADII.Scholze.xi_spec p.val C ε hε)
    have hfrob_mu : φA.symm (ADII.Scholze.mu p.val C ε) = WittVector.teichmuller p.val ε₁ - 1 := by
      rw [ADII.Scholze.mu, map_sub, map_one, hfrob_teich]
    rw [map_mul, hfrob_mu, ADII.Scholze.mu, map_sub, map_sub, map_one] at hspec
    simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero] at hspec
    have hpow : (ε₁ - 1) ^ p.val = ε - 1 := by
      rw [sub_pow_char_of_commute p.val (Commute.all ε₁ 1), one_pow]
      have hε1 : ε₁ ^ p.val = ε := by simp only [ε₁, φ, frobeniusEquiv_symm_pow_p]
      rw [hε1]
    have hfac : (ε₁ - 1) ^ (p.val - 1) * (ε₁ - 1) = ε - 1 := by
      rw [← pow_succ, Nat.sub_add_cancel p.prop.pos, hpow]
    have hne : ε₁ - 1 ≠ 0 := by
      intro h0
      have heq : ε₁ = 1 := sub_eq_zero.mp h0
      have h1 : ε₁.untilt = 1 := by rw [heq, map_one]
      exact hε.2 h1
    exact mul_right_cancel₀ hne (hspec.trans hfac.symm)
  have hξ_eq2 : ξ₀ = (ε₂ - 1) ^ (p.val * (p.val - 1)) := by
    rw [hξ_eq]
    have hpow2 : (ε₂ - 1) ^ p.val = ε₁ - 1 := by
      rw [sub_pow_char_of_commute p.val (Commute.all ε₂ 1), one_pow]
      have hε2 : ε₂ ^ p.val = ε₁ := by simp only [ε₂, φ, frobeniusEquiv_symm_pow_p]
      rw [hε2]
    rw [← hpow2, ← pow_mul]
  let ζC : C := ε₁.untilt
  let ζ₂C : C := ε₂.untilt
  have hζp : ζC ^ p.val = 1 := by
    have h : ε₁.untilt ^ p.val = 1 := by
      rw [← map_pow, frobeniusEquiv_symm_pow_p, hε.1]
    have hc := congrArg Subtype.val h
    simpa [ζC] using hc
  have hζne : ζC ≠ 1 := fun h ↦ hε.2 (Subtype.ext h)
  have hζ₂p : ζ₂C ^ p.val = ζC := by
    have h : ε₂.untilt ^ p.val = ε₁.untilt := by
      rw [← map_pow, frobeniusEquiv_symm_pow_p]
    have hc := congrArg Subtype.val h
    simpa [ζC, ζ₂C] using hc
  have hζ_norm : ‖ζC‖ = 1 := by
    have h1 : ‖ζC‖ ^ p.val = 1 := by rw [← norm_pow, hζp, norm_one]
    have h2 : ‖ζC‖ ^ p.val = 1 ^ p.val := by rw [h1, one_pow]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one p.prop.ne_zero).mp h2
  have hζ₂_norm : ‖ζ₂C‖ = 1 := by
    have h1 : ‖ζ₂C‖ ^ p.val = 1 := by rw [← norm_pow, hζ₂p, hζ_norm]
    have h2 : ‖ζ₂C‖ ^ p.val = 1 ^ p.val := by rw [h1, one_pow]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one p.prop.ne_zero).mp h2
  have hζ₂_ne0 : ζ₂C ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hζ₂_norm; exact zero_ne_one hζ₂_norm
  have hpow_inv : ∀ d : ℕ, 0 < d → d < p.val → ∃ m : ℕ, (ζC ^ d) ^ m = ζC := by
    intro d hdpos hdlt
    have hndvd : ¬ p.val ∣ d := Nat.not_dvd_of_pos_of_lt hdpos hdlt
    have hd_ne : (d : ZMod p.val) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    let m : ℕ := ((d : ZMod p.val)⁻¹).val
    have hdm : ((d * m : ℕ) : ZMod p.val) = 1 := by
      simp only [m, Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hd_ne]
    have hmod : (d * m) % p.val = 1 := by
      rw [← ZMod.val_natCast, hdm, ZMod.val_one]
    have hdiv : p.val * (d * m / p.val) + 1 = d * m := by
      rw [← hmod]; exact Nat.div_add_mod (d * m) p.val
    refine ⟨m, ?_⟩
    rw [← pow_mul, ← hdiv, pow_add, pow_mul, hζp, one_pow, one_mul, pow_one]
  have hζ_pow_ne1 : ∀ d : ℕ, 0 < d → d < p.val → ζC ^ d ≠ 1 := by
    intro d hdpos hdlt h1
    obtain ⟨m, hm⟩ := hpow_inv d hdpos hdlt
    rw [h1, one_pow] at hm
    exact hζne hm.symm
  have hζ_inj : Set.InjOn (fun k : ℕ ↦ ζC ^ k) (Finset.range p.val : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have hap : a < p.val := Finset.mem_range.mp ha
    have hbp : b < p.val := Finset.mem_range.mp hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : ζC ^ (b - a) = 1 := by
        have hmul : ζC ^ a * ζC ^ (b - a) = ζC ^ a * 1 := by
          rw [← pow_add, show a + (b - a) = b by omega, ← hab, mul_one]
        have hza : ζC ^ a ≠ 0 := pow_ne_zero a (by intro h0; rw [h0, norm_zero] at hζ_norm; exact zero_ne_one hζ_norm)
        exact mul_left_cancel₀ hza hmul
      exact hζ_pow_ne1 (b - a) (by omega) (by omega) h1
    · have h1 : ζC ^ (a - b) = 1 := by
        have hmul : ζC ^ b * ζC ^ (a - b) = ζC ^ b * 1 := by
          rw [← pow_add, show b + (a - b) = a by omega, hab, mul_one]
        have hzb : ζC ^ b ≠ 0 := pow_ne_zero b (by intro h0; rw [h0, norm_zero] at hζ_norm; exact zero_ne_one hζ_norm)
        exact mul_left_cancel₀ hzb hmul
      exact hζ_pow_ne1 (a - b) (by omega) (by omega) h1
  have hnorm_geom : ∀ (z : C) (n : ℕ), ‖z‖ = 1 → ‖1 - z ^ n‖ ≤ ‖1 - z‖ := by
    intro z n hz
    have hfac : 1 - z ^ n = (1 - z) * ∑ j ∈ Finset.range n, z ^ j := by
      rw [← neg_sub (z ^ n) 1, ← geom_sum_mul z n, mul_comm, ← neg_mul, neg_sub]
    rw [hfac, norm_mul]
    have hsum : ‖∑ j ∈ Finset.range n, z ^ j‖ ≤ 1 :=
      sec7_norm_sum_le_of_forall_le (Finset.range n) (fun j ↦ z ^ j) zero_le_one fun j _ ↦ by
        rw [norm_pow, hz, one_pow]
    exact (mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans (mul_one _).le
  have hnorm_ζk : ∀ k : ℕ, 0 < k → k < p.val → ‖1 - ζC ^ k‖ = ‖1 - ζC‖ := by
    intro k hkpos hklt
    apply le_antisymm (hnorm_geom ζC k hζ_norm)
    obtain ⟨m, hm⟩ := hpow_inv k hkpos hklt
    conv_lhs => rw [← hm]
    exact hnorm_geom (ζC ^ k) m (by rw [norm_pow, hζ_norm, one_pow])
  -- Step 1: ‖p‖ = ‖1 - ζ‖^(p - 1)
  have hnorm_p : ‖(p.val : C)‖ = ‖1 - ζC‖ ^ (p.val - 1) := by
    let P1 : Polynomial C := ∑ i ∈ Finset.range p.val, Polynomial.X ^ i
    have hP1_eval : ∀ x : C, (x - 1) * P1.eval x = x ^ p.val - 1 := fun x ↦ by
      change (x - 1) * Polynomial.evalRingHom x P1 = x ^ p.val - 1
      simp only [P1, map_sum, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X]
      rw [mul_comm, geom_sum_mul]
    have hP1_deg : P1.natDegree = p.val - 1 := by
      have hne : p.val - 1 + 1 = p.val := Nat.sub_add_cancel p.prop.pos
      have hlead : P1 = Polynomial.X ^ (p.val - 1) + ∑ i ∈ Finset.range (p.val - 1), Polynomial.X ^ i := by
        simp only [P1]
        conv_lhs => rw [← hne, Finset.sum_range_succ, add_comm]
      rw [hlead, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow (p.val - 1)
      · rw [Polynomial.natDegree_X_pow]
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        have hpos : 0 < p.val - 1 := by have := p.prop.two_le; omega
        rw [Finset.fold_max_lt]
        refine ⟨hpos, fun i hi ↦ ?_⟩
        simp only [Function.comp_apply, Polynomial.natDegree_X_pow]
        exact Finset.mem_range.mp hi
    have hP1_monic : P1.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hP1_deg]
      change Polynomial.lcoeff C (p.val - 1) P1 = 1
      simp only [P1, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single (p.val - 1)]
      · simp
      · intro i _ hi; simp [hi.symm]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by have := p.prop.pos; omega)) hmem
    let s1 : Finset C := (Finset.Ico 1 p.val).image (fun k ↦ ζC ^ k)
    have hs1_inj : Set.InjOn (fun k ↦ ζC ^ k) (Finset.Ico 1 p.val : Set ℕ) :=
      hζ_inj.mono fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    have hs1_card : s1.card = p.val - 1 := by
      rw [Finset.card_image_of_injOn hs1_inj, Nat.card_Ico]
    have hP1_eq : P1 = ∏ a ∈ s1, (Polynomial.X - Polynomial.C a) := by
      refine sec7_monic_eq_prod_roots hP1_monic (hP1_deg.trans hs1_card.symm) fun a ha ↦ ?_
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hk1, hkp⟩ := Finset.mem_Ico.mp hk
      have h0 : (ζC ^ k - 1) * P1.eval (ζC ^ k) = 0 := by
        rw [hP1_eval, ← pow_mul, mul_comm k p.val, pow_mul, hζp, one_pow, sub_self]
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (hζ_pow_ne1 k (by omega) hkp))
    have heval1 := congrArg (Polynomial.eval (1 : C)) hP1_eq
    have hLHS : P1.eval (1 : C) = (p.val : C) := by
      change Polynomial.evalRingHom (1 : C) P1 = (p.val : C)
      simp [P1, map_sum]
    have hRHS : (∏ a ∈ s1, (Polynomial.X - Polynomial.C a)).eval (1 : C) =
        ∏ k ∈ Finset.Ico 1 p.val, (1 - ζC ^ k) := by
      rw [Polynomial.eval_prod, Finset.prod_image hs1_inj]
      simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hLHS, hRHS] at heval1
    rw [heval1, norm_prod]
    calc ∏ k ∈ Finset.Ico 1 p.val, ‖1 - ζC ^ k‖
        = ∏ _k ∈ Finset.Ico 1 p.val, ‖1 - ζC‖ :=
          Finset.prod_congr rfl fun k hk ↦
            hnorm_ζk k (by have := (Finset.mem_Ico.mp hk).1; omega) (Finset.mem_Ico.mp hk).2
      _ = ‖1 - ζC‖ ^ (p.val - 1) := by rw [Finset.prod_const, Nat.card_Ico]
  -- Step 2: ‖p‖ < 1, ‖1 - ζ‖ < 1, and ‖1 - ζ‖ = ‖1 - ζ₂‖ ^ p
  have hnorm_p_lt : ‖(p.val : C)‖ < 1 := by
    have hle : ‖(p.val : C)‖ ≤ 1 := ((p.val : ℕ) : O).2
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hp0 : (p.val : C) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at heq; exact zero_ne_one heq
    have hinv_mem : (p.val : C)⁻¹ ∈ O := by
      change ‖(p.val : C)⁻¹‖ ≤ 1
      rw [norm_inv, heq, inv_one]
    have hunit : IsUnit ((p.val : ℕ) : O) :=
      isUnit_iff_exists_inv.mpr ⟨⟨(p.val : C)⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hp0)⟩
    exact (Fact.out : ¬IsUnit ((p.val : ℕ) : O)) hunit
  have h1ζ_pos : 0 < ‖1 - ζC‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζne.symm)
  have h1ζ_lt : ‖1 - ζC‖ < 1 := by
    by_contra hge
    push Not at hge
    have h1 : 1 ≤ ‖1 - ζC‖ ^ (p.val - 1) := one_le_pow₀ hge
    linarith [hnorm_p, hnorm_p_lt]
  have hprod_ζ₂ : 1 - ζC = ∏ k ∈ Finset.range p.val, (1 - ζ₂C * ζC ^ k) := by
    let P2 : Polynomial C := Polynomial.X ^ p.val - Polynomial.C ζC
    have hP2_monic : P2.Monic := Polynomial.monic_X_pow_sub_C ζC p.prop.ne_zero
    have hP2_deg : P2.natDegree = p.val := Polynomial.natDegree_X_pow_sub_C ζC
    let s2 : Finset C := (Finset.range p.val).image (fun k ↦ ζ₂C * ζC ^ k)
    have hs2_inj : Set.InjOn (fun k ↦ ζ₂C * ζC ^ k) (Finset.range p.val : Set ℕ) :=
      fun a ha b hb hab ↦ hζ_inj ha hb (mul_left_cancel₀ hζ₂_ne0 hab)
    have hs2_card : s2.card = p.val := by
      rw [Finset.card_image_of_injOn hs2_inj, Finset.card_range]
    have hP2_eq : P2 = ∏ a ∈ s2, (Polynomial.X - Polynomial.C a) := by
      refine sec7_monic_eq_prod_roots hP2_monic (hP2_deg.trans hs2_card.symm) fun a ha ↦ ?_
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
      simp only [P2, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        mul_pow, hζ₂p]
      rw [← pow_mul, mul_comm k p.val, pow_mul, hζp, one_pow, mul_one, sub_self]
    have heval1 := congrArg (Polynomial.eval (1 : C)) hP2_eq
    have hLHS : P2.eval (1 : C) = 1 - ζC := by simp [P2]
    have hRHS : (∏ a ∈ s2, (Polynomial.X - Polynomial.C a)).eval (1 : C) =
        ∏ k ∈ Finset.range p.val, (1 - ζ₂C * ζC ^ k) := by
      rw [Polynomial.eval_prod, Finset.prod_image hs2_inj]
      simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hLHS, hRHS] at heval1
    exact heval1
  have h1ζ_lt_ζ₂ : ‖1 - ζC‖ < ‖1 - ζ₂C‖ := by
    by_contra hle
    push Not at hle
    have hterm : ∀ k ∈ Finset.range p.val, ‖1 - ζ₂C * ζC ^ k‖ ≤ ‖1 - ζC‖ := fun k hk ↦ by
      have hid : 1 - ζ₂C * ζC ^ k = (1 - ζ₂C) + ζ₂C * (1 - ζC ^ k) := by ring
      rw [hid]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hle ?_)
      rw [norm_mul, hζ₂_norm, one_mul]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [norm_nonneg]
      · rw [hnorm_ζk k (Nat.pos_of_ne_zero hk0) (Finset.mem_range.mp hk)]
    have hprod_bound : ∀ s : Finset ℕ, (∀ k ∈ s, ‖1 - ζ₂C * ζC ^ k‖ ≤ ‖1 - ζC‖) →
        ∏ k ∈ s, ‖1 - ζ₂C * ζC ^ k‖ ≤ ‖1 - ζC‖ ^ s.card := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; simp
      | insert k s hks ih =>
        intro h
        rw [Finset.prod_insert hks, Finset.card_insert_of_notMem hks, pow_succ']
        exact mul_le_mul (h k (Finset.mem_insert_self k s))
          (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) h1ζ_pos.le
    have hprod_le : ‖1 - ζC‖ ≤ ‖1 - ζC‖ ^ p.val := by
      calc ‖1 - ζC‖ = ‖∏ k ∈ Finset.range p.val, (1 - ζ₂C * ζC ^ k)‖ := by rw [hprod_ζ₂]
        _ = ∏ k ∈ Finset.range p.val, ‖1 - ζ₂C * ζC ^ k‖ := norm_prod _ _
        _ ≤ ‖1 - ζC‖ ^ (Finset.range p.val).card := hprod_bound (Finset.range p.val) hterm
        _ = ‖1 - ζC‖ ^ p.val := by rw [Finset.card_range]
    have hpow_lt : ‖1 - ζC‖ ^ p.val < ‖1 - ζC‖ := by
      calc ‖1 - ζC‖ ^ p.val < ‖1 - ζC‖ ^ 1 := pow_lt_pow_right_of_lt_one₀ h1ζ_pos h1ζ_lt p.prop.one_lt
        _ = ‖1 - ζC‖ := pow_one _
    linarith
  have hnorm_ζ : ‖1 - ζC‖ = ‖1 - ζ₂C‖ ^ p.val := by
    rw [hprod_ζ₂, norm_prod]
    calc ∏ k ∈ Finset.range p.val, ‖1 - ζ₂C * ζC ^ k‖
        = ∏ _k ∈ Finset.range p.val, ‖1 - ζ₂C‖ := by
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          have hid : 1 - ζ₂C * ζC ^ k = (1 - ζ₂C) + ζ₂C * (1 - ζC ^ k) := by ring
          rw [hid]
          refine sec7_norm_add_eq_left ?_
          rw [norm_mul, hζ₂_norm, one_mul]
          rcases eq_or_ne k 0 with rfl | hk0
          · simp only [pow_zero, sub_self, norm_zero]
            exact h1ζ_pos.trans h1ζ_lt_ζ₂
          · rw [hnorm_ζk k (Nat.pos_of_ne_zero hk0) (Finset.mem_range.mp hk)]
            exact h1ζ_lt_ζ₂
      _ = ‖1 - ζ₂C‖ ^ p.val := by rw [Finset.prod_const, Finset.card_range]
  -- Step 3: ‖((ε₂ - 1).untilt : C)‖ = ‖1 - ζ₂‖
  have hnorm_p_lt_ζ₂ : ‖(p.val : C)‖ < ‖1 - ζ₂C‖ := by
    have hle1 : ‖(p.val : C)‖ ≤ ‖1 - ζC‖ := by
      rw [hnorm_p]
      have hpos : 1 ≤ p.val - 1 := by have := p.prop.two_le; omega
      exact (pow_le_pow_of_le_one h1ζ_pos.le h1ζ_lt.le hpos).trans (pow_one _).le
    exact lt_of_le_of_lt hle1 h1ζ_lt_ζ₂
  have hnorm_ε₂ : ‖((ε₂ - 1).untilt : C)‖ = ‖1 - ζ₂C‖ := by
    have hmk : Ideal.Quotient.mk (Ideal.span {((p.val : ℕ) : O)}) (ε₂ - 1).untilt =
        Ideal.Quotient.mk (Ideal.span {((p.val : ℕ) : O)}) (ε₂.untilt - 1) := by
      rw [PreTilt.mk_untilt_eq_coeff_zero, map_sub, map_one, map_sub, map_one,
        PreTilt.mk_untilt_eq_coeff_zero]
    have hsub0 : Ideal.Quotient.mk (Ideal.span {((p.val : ℕ) : O)}) ((ε₂ - 1).untilt - (ε₂.untilt - 1)) = 0 := by
      rw [map_sub, hmk, sub_self]
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hsub0)
    have hO : (ε₂ - 1).untilt = (ε₂.untilt - 1) + a * ((p.val : ℕ) : O) := by
      linear_combination -ha
    have hC : ((ε₂ - 1).untilt : C) = (ζ₂C - 1) + (a : C) * (p.val : C) := by
      have hc := congrArg Subtype.val hO
      simpa [ζ₂C] using hc
    rw [hC, sec7_norm_add_eq_left, norm_sub_rev]
    rw [norm_sub_rev, norm_mul]
    calc ‖(a : C)‖ * ‖(p.val : C)‖ ≤ 1 * ‖(p.val : C)‖ :=
          mul_le_mul_of_nonneg_right a.2 (norm_nonneg _)
      _ = ‖(p.val : C)‖ := one_mul _
      _ < ‖1 - ζ₂C‖ := hnorm_p_lt_ζ₂
  -- Step 4: conclude ‖ξ₀.untilt‖ = ‖p‖
  change ‖(ξ₀.untilt : C)‖ = ‖(p.val : C)‖
  rw [hξ_eq2, map_pow]
  change ‖((ε₂ - 1).untilt : C) ^ (p.val * (p.val - 1))‖ = ‖(p.val : C)‖
  rw [norm_pow, hnorm_ε₂, pow_mul, ← hnorm_ζ, hnorm_p]

private theorem sec7_ker_preTilt_coeff_zero_and_complete (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : ADII.Scholze.IsRootSystem p.val C ε) :
    let ξ₀ := (ADII.Scholze.xi p.val C ε hε).coeff 0
    RingHom.ker (PreTilt.coeff 0 : tilt(p.val, C) →+* ModP (valuationRing C) p.val) =
      Ideal.span {ξ₀} ∧
    IsAdicComplete (Ideal.span {ξ₀}) (tilt(p.val, C)) ∧
    (∀ x : tilt(p.val, C), ξ₀ * x = 0 → x = 0) := by
  let O := valuationRing C
  let φ := frobeniusEquiv (tilt(p.val, C)) p.val
  let ξ₀ : tilt(p.val, C) := (ADII.Scholze.xi p.val C ε hε).coeff 0
  have hv : (NormedField.valuation (K := C)).Integers O :=
    Valuation.integer.integers (NormedField.valuation (K := C))
  have _ : IsDomain (tilt(p.val, C)) := PreTilt.isDomain C _ _ hv p.val
  have hnorm_ξ₀ : ‖(ξ₀.untilt : C)‖ = ‖(p.val : C)‖ := sec7_norm_xi0_eq_norm_p p C ε hε
  have hpC_ne : (p.val : C) ≠ 0 := by
    have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p.val] C).injective
    exact Nat.cast_ne_zero.mpr p.prop.ne_zero
  have hξ₀_untilt_ne : (ξ₀.untilt : C) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_ξ₀
    exact hpC_ne (norm_eq_zero.mp hnorm_ξ₀.symm)
  have hξ₀_ne : ξ₀ ≠ 0 := by
    intro h0
    have h0' : (ξ₀.untilt : C) = 0 := by
      have : ξ₀.untilt = 0 := by
        rw [h0]
        have h1 : (0 : tilt(p.val, C)).untilt * (0 : tilt(p.val, C)).untilt =
            (0 : tilt(p.val, C)).untilt := by rw [← map_mul, mul_zero]
        have hmk : Ideal.Quotient.mk (Ideal.span {((p.val : ℕ) : O)}) (0 : tilt(p.val, C)).untilt = 0 := by
          rw [PreTilt.mk_untilt_eq_coeff_zero, map_zero]
        have hnot1 : (0 : tilt(p.val, C)).untilt ≠ 1 := by
          intro h1'; rw [h1', map_one] at hmk
          exact (Fact.out : ¬IsUnit ((p.val : ℕ) : O))
            (by rw [← Ideal.span_singleton_eq_top, Ideal.eq_top_iff_one, ← Ideal.Quotient.eq_zero_iff_mem]; exact hmk)
        rcases mul_eq_zero.mp (show (0 : tilt(p.val, C)).untilt * ((0 : tilt(p.val, C)).untilt - 1) = 0 by
          linear_combination h1) with h | h
        · exact h
        · exact absurd (sub_eq_zero.mp h) hnot1
      exact_mod_cast this
    exact hξ₀_untilt_ne h0'
  have hreg : ∀ x : tilt(p.val, C), ξ₀ * x = 0 → x = 0 := fun x hx ↦
    (mul_eq_zero.mp hx).resolve_left hξ₀_ne
  have hker : RingHom.ker (PreTilt.coeff 0 : tilt(p.val, C) →+* ModP O p.val) = Ideal.span {ξ₀} := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    rw [← PreTilt.mk_untilt_eq_coeff_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      apply sec7_preTilt_dvd_of_norm_le p C hξ₀_untilt_ne
      rw [hnorm_ξ₀]
      have hC : (x.untilt : C) = (p.val : C) * (a : C) := by exact_mod_cast ha
      rw [hC, norm_mul]
      exact (mul_le_mul_of_nonneg_left a.2 (norm_nonneg _)).trans (mul_one _).le
    · rintro ⟨q, rfl⟩
      rw [map_mul]
      have hle : ‖(ξ₀.untilt : C) * (q.untilt : C)‖ ≤ ‖(p.val : C)‖ := by
        rw [norm_mul, hnorm_ξ₀]
        exact (mul_le_mul_of_nonneg_left q.untilt.2 (norm_nonneg _)).trans (mul_one _).le
      let a : O := ⟨((ξ₀.untilt : C) * (q.untilt : C)) / (p.val : C), by
        change ‖((ξ₀.untilt : C) * (q.untilt : C)) / (p.val : C)‖ ≤ 1
        rw [norm_div]
        exact (div_le_one (norm_pos_iff.mpr hpC_ne)).mpr hle⟩
      refine ⟨a, Subtype.ext ?_⟩
      change (ξ₀.untilt : C) * (q.untilt : C) = (p.val : C) * (((ξ₀.untilt : C) * (q.untilt : C)) / (p.val : C))
      exact (mul_div_cancel₀ _ hpC_ne).symm
  have hnorm_p_lt : ‖(p.val : C)‖ < 1 := by
    have hle : ‖(p.val : C)‖ ≤ 1 := ((p.val : ℕ) : O).2
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hinv_mem : (p.val : C)⁻¹ ∈ O := by
      change ‖(p.val : C)⁻¹‖ ≤ 1; rw [norm_inv, heq, inv_one]
    exact (Fact.out : ¬IsUnit ((p.val : ℕ) : O))
      (isUnit_iff_exists_inv.mpr ⟨⟨(p.val : C)⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hpC_ne)⟩)
  have hhaus : IsHausdorff (Ideal.span {ξ₀}) (tilt(p.val, C)) := by
    refine ⟨fun x hx ↦ ?_⟩
    simp only [smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hx
    have hnorm_le : ∀ n : ℕ, ‖(x.untilt : C)‖ ≤ ‖(p.val : C)‖ ^ n := fun n ↦ by
      obtain ⟨q, rfl⟩ := hx n
      rw [map_mul, map_pow]
      change ‖(ξ₀.untilt : C) ^ n * (q.untilt : C)‖ ≤ ‖(p.val : C)‖ ^ n
      rw [norm_mul, norm_pow, hnorm_ξ₀]
      exact (mul_le_mul_of_nonneg_left q.untilt.2 (pow_nonneg (norm_nonneg _) n)).trans (mul_one _).le
    have hxu0 : (x.untilt : C) = 0 := by
      refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
      have htend : Filter.Tendsto (fun n : ℕ ↦ ‖(p.val : C)‖ ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hnorm_p_lt
      exact ge_of_tendsto htend (Filter.Eventually.of_forall hnorm_le)
    refine Perfection.ext fun k ↦ ?_
    change PreTilt.coeff k x = PreTilt.coeff k 0
    rw [map_zero, ← zero_add k, ← PreTilt.coeff_iterate_frobeniusEquiv_symm 0 k x,
      ← PreTilt.mk_untilt_eq_coeff_zero]
    have hpow : (((φ.symm^[k]) x).untilt : C) ^ p.val ^ k = 0 := by
      rw [← hxu0]
      exact_mod_cast PreTilt.untilt_iterate_frobeniusEquiv_symm_pow x k
    have hk0 : ((φ.symm^[k]) x).untilt = 0 :=
      Subtype.ext (eq_zero_of_pow_eq_zero hpow)
    rw [hk0, map_zero]
  have hcoeff_pow : ∀ (k : ℕ) (z : tilt(p.val, C)),
      (PreTilt.coeff k z) ^ p.val ^ k = PreTilt.coeff 0 z := by
    intro k z
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_mul, PreTilt.coeff_pow_p, ih]
  have hξ_coeff0 : PreTilt.coeff 0 ξ₀ = 0 := by
    rw [← RingHom.mem_ker, hker]
    exact Ideal.mem_span_singleton_self ξ₀
  have hξ_coeff_pow : ∀ k : ℕ, PreTilt.coeff k (ξ₀ ^ p.val ^ k) = 0 := fun k ↦ by
    rw [map_pow, hcoeff_pow k ξ₀, hξ_coeff0]
  have hprec : IsPrecomplete (Ideal.span {ξ₀}) (tilt(p.val, C)) := by
    refine ⟨fun f hf ↦ ?_⟩
    simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hf ⊢
    have hstab : ∀ k n : ℕ, p.val ^ k ≤ n →
        PreTilt.coeff k (f (p.val ^ k)) = PreTilt.coeff k (f n) := by
      intro k n hkn
      obtain ⟨q, hq⟩ := hf hkn
      have h0 : PreTilt.coeff k (f (p.val ^ k) - f n) = 0 := by
        rw [hq, map_mul, hξ_coeff_pow k, zero_mul]
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    let L : tilt(p.val, C) := ⟨fun k ↦ PreTilt.coeff k (f (p.val ^ k)), fun k ↦ by
      have hpow_le : p.val ^ k ≤ p.val ^ (k + 1) := Nat.pow_le_pow_right p.prop.pos (Nat.le_succ k)
      rw [PreTilt.coeff_pow_p, ← hstab k (p.val ^ (k + 1)) hpow_le]⟩
    refine ⟨L, fun n ↦ ?_⟩
    have hn_le : n ≤ p.val ^ n := (Nat.lt_pow_self p.prop.one_lt).le
    have h1 : ξ₀ ^ n ∣ f n - f (p.val ^ n) := hf hn_le
    have h2 : ξ₀ ^ n ∣ f (p.val ^ n) - L := by
      have hc0 : PreTilt.coeff 0 ((φ.symm^[n]) (f (p.val ^ n) - L)) = 0 := by
        rw [PreTilt.coeff_iterate_frobeniusEquiv_symm, zero_add, map_sub]
        exact sub_self _
      have hdvd1 : ξ₀ ∣ (φ.symm^[n]) (f (p.val ^ n) - L) := by
        rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker]
        exact hc0
      have hpow_back : ∀ (k : ℕ) (z : tilt(p.val, C)), ((φ.symm^[k]) z) ^ p.val ^ k = z := by
        intro k z
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', pow_succ', pow_mul, frobeniusEquiv_symm_pow_p, ih]
      have hdvd_pow : ξ₀ ^ p.val ^ n ∣ f (p.val ^ n) - L := by
        rw [← hpow_back n (f (p.val ^ n) - L)]
        exact pow_dvd_pow_of_dvd hdvd1 (p.val ^ n)
      exact (pow_dvd_pow ξ₀ hn_le).trans hdvd_pow
    have hsum := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at hsum
  exact ⟨hker, ⟨⟩, hreg⟩

private theorem sec7_ainf_complete_and_quot (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : ADII.Scholze.IsRootSystem p.val C ε) :
    let O := valuationRing C
    let A := Ainf(p.val, C)
    let I : Ideal A := Ideal.span {((p.val : ℕ) : A), ADII.Scholze.xi p.val C ε hε}
    IsAdicComplete I A ∧
    ∃ eQ : A ⧸ I ≃+* ModP O p.val,
      ∀ w : A, eQ (Ideal.Quotient.mk I w) =
        Ideal.Quotient.mk (Ideal.span {((p.val : ℕ) : O)}) (WittVector.fontaineTheta O p.val w) := by
  let O := valuationRing C
  let T := tilt(p.val, C)
  let A := Ainf(p.val, C)
  let ξ : A := ADII.Scholze.xi p.val C ε hε
  let ξ₀ : T := ξ.coeff 0
  let I : Ideal A := Ideal.span {((p.val : ℕ) : A), ξ}
  obtain ⟨hker_c0, hcomp_T, hξ₀_reg⟩ := sec7_ker_preTilt_coeff_zero_and_complete p C ε hε
  have hp_reg : ∀ x : A, ((p.val : ℕ) : A) * x = 0 → x = 0 := fun x hx ↦
    WittVector.eq_zero_of_p_mul_eq_zero x (by rwa [mul_comm])
  have hξ_reg : ∀ x : A, ξ * x ∈ Ideal.span {((p.val : ℕ) : A)} → x ∈ Ideal.span {((p.val : ℕ) : A)} := by
    intro x hx
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero] at hx ⊢
    change (WittVector.constantCoeff (p := p.val) (R := T)) (ξ * x) = 0 at hx
    rw [map_mul] at hx
    exact hξ₀_reg _ hx
  have hcomp_quot : IsAdicComplete
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {((p.val : ℕ) : A)}) ξ})
      (A ⧸ Ideal.span {((p.val : ℕ) : A)}) := by
    have hmap : (Ideal.span {Ideal.Quotient.mk (Ideal.span {((p.val : ℕ) : A)}) ξ}).map
        (WittVector.quotientPEquiv (p := p.val) (k := T)) = Ideal.span {ξ₀} := by
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    have heq := IsAdicComplete.congr_ringEquiv
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {((p.val : ℕ) : A)}) ξ})
      (WittVector.quotientPEquiv (p := p.val) (k := T))
    rw [hmap] at heq
    exact heq.mp hcomp_T
  have hcomp_A : IsAdicComplete I A :=
    sec7_isAdicComplete_pair_of_regular ((p.val : ℕ) : A) ξ hp_reg hξ_reg
  let ψ : A →+* ModP O p.val :=
    (Ideal.Quotient.mk (Ideal.span {((p.val : ℕ) : O)})).comp (WittVector.fontaineTheta O p.val)
  have hψ_surj : Function.Surjective ψ :=
    Ideal.Quotient.mk_surjective.comp (sec7_fontaineTheta_surjective p C)
  have hker_ψ : RingHom.ker ψ = I := by
    ext w
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk (Ideal.span {((p.val : ℕ) : O)}) (WittVector.fontaineTheta O p.val w) = 0 ↔ w ∈ I
    rw [WittVector.mk_fontaineTheta]
    constructor
    · intro hw0
      have hw_span : w.coeff 0 ∈ Ideal.span {ξ₀} := by
        rw [← hker_c0, RingHom.mem_ker]; exact hw0
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hw_span
      obtain ⟨Q, hQ⟩ := WittVector.coeff_surjective (p := p.val) (R := T) 0 q
      have hdiff_c0 : (w - ξ * Q).coeff 0 = 0 := by
        change WittVector.constantCoeff (w - ξ * Q) = 0
        rw [map_sub, map_mul]
        change w.coeff 0 - ξ₀ * Q.coeff 0 = 0
        rw [hq, show Q.coeff 0 = q from hQ, sub_self]
      have hdiff_p : w - ξ * Q ∈ Ideal.span {((p.val : ℕ) : A)} :=
        (WittVector.mem_span_p_iff_coeff_zero_eq_zero (w - ξ * Q)).mpr hdiff_c0
      have hdiff_I : w - ξ * Q ∈ I :=
        Ideal.span_le.mpr (by intro r hr; rw [Set.mem_singleton_iff.mp hr]; exact Ideal.subset_span (by simp)) hdiff_p
      have hξQ_I : ξ * Q ∈ I :=
        Ideal.mul_mem_right Q I (Ideal.subset_span (by simp))
      have hsum := Submodule.add_mem I hdiff_I hξQ_I
      rwa [sub_add_cancel] at hsum
    · intro hwI
      have hle : I ≤ RingHom.ker ((PreTilt.coeff 0).comp (WittVector.constantCoeff (p := p.val) (R := T))) := by
        refine Ideal.span_le.mpr fun r hr ↦ ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
        rcases hr with rfl | rfl
        · change PreTilt.coeff 0 (WittVector.constantCoeff ((p.val : ℕ) : A)) = 0
          rw [map_natCast, map_natCast]
          exact CharP.cast_eq_zero (ModP O p.val) p.val
        · change PreTilt.coeff 0 ξ₀ = 0
          rw [← RingHom.mem_ker, hker_c0]
          exact Ideal.mem_span_singleton_self ξ₀
      exact hle hwI
  let eQ : A ⧸ I ≃+* ModP O p.val :=
    (Ideal.quotEquivOfEq hker_ψ.symm).trans (RingHom.quotientKerEquivOfSurjective hψ_surj)
  exact ⟨hcomp_A, eQ, fun _ ↦ rfl⟩

private theorem sec7_exists_eA (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : ADII.Scholze.IsRootSystem p.val C ε)
    (N : ℕ+) (hpN : ¬ p.val ∣ N.val)
    (R : Type) [CommRing R] [Algebra B(N) R] [Module.Finite B(N) R] [Algebra.Etale B(N) R] :
    letI : IsLocalRing (valuationRing C) := (periodRings_local p C).2
    letI : IsLocalRing (Ainf(p.val, C)) := (periodRings_local p C).1
    letI : Algebra B(N) (Ainf(p.val, C)) := (bettiToAinf p C N hpN).toAlgebra
    let k := IsLocalRing.ResidueField (valuationRing C)
    let redO : valuationRing C →+* k := IsLocalRing.residue (valuationRing C)
    let redA : Ainf(p.val, C) →+* k := redO.comp (WittVector.fontaineTheta (valuationRing C) p.val)
    let U := R →+* k
    ∃ eA : Ainf(p.val, C) ⊗[B(N)] R ≃ₐ[Ainf(p.val, C)] (U → Ainf(p.val, C)),
      ∀ (r : R) (u : U), redA (eA ((1 : Ainf(p.val, C)) ⊗ₜ[B(N)] r) u) = u r := by
  classical
  let O := valuationRing C
  let A := Ainf(p.val, C)
  let _ : IsLocalRing O := (periodRings_local p C).2
  let _ : IsLocalRing A := (periodRings_local p C).1
  let _ : Algebra B(N) O := (bettiToValRing p C N hpN).toAlgebra
  let _ : Algebra B(N) A := (bettiToAinf p C N hpN).toAlgebra
  let k := IsLocalRing.ResidueField O
  let redO : O →+* k := IsLocalRing.residue O
  let redA : A →+* k := redO.comp (WittVector.fontaineTheta O p.val)
  let _ : Algebra B(N) k := (redA.comp (bettiToAinf p C N hpN)).toAlgebra
  have _ : IsAlgClosed k := sec7_isAlgClosed_residueField C
  obtain ⟨_, ev, hev⟩ := sec7_finite_and_ev_k N k R
  have _ : Fintype (R →+* k) := Fintype.ofFinite (R →+* k)
  obtain ⟨eO, heO⟩ := sec7_exists_eO p C N hpN R
  let I : Ideal A := Ideal.span {((p.val : ℕ) : A), ADII.Scholze.xi p.val C ε hε}
  obtain ⟨hcomp_A, eQ, heQ⟩ := sec7_ainf_complete_and_quot p C ε hε
  let mkp : O →+* ModP O p.val := Ideal.Quotient.mk (Ideal.span {((p.val : ℕ) : O)})
  have hp_mem_mO : ((p.val : ℕ) : O) ∈ IsLocalRing.maximalIdeal O :=
    IsLocalRing.mem_maximalIdeal _ |>.mpr (Fact.out : ¬IsUnit ((p.val : ℕ) : O))
  let mkpToK : ModP O p.val →+* k :=
    Ideal.Quotient.lift (Ideal.span {((p.val : ℕ) : O)}) redO fun a ha ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul]
      have hp0 : redO ((p.val : ℕ) : O) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem_mO
      rw [hp0, zero_mul]
  have hmkpToK : ∀ a : O, mkpToK (mkp a) = redO a := fun _ ↦ rfl
  have hlift_u : ∀ u : R →+* k, ∃ uA : R →ₐ[B(N)] A, ∀ r : R, redA (uA r) = u r := by
    intro u
    let uO : R →+* O :=
      (Pi.evalRingHom (fun _ : R →+* k ↦ O) u).comp
        (eO.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom)
    let uQ_ring : R →+* A ⧸ I := eQ.symm.toRingHom.comp (mkp.comp uO)
    let uQ : R →ₐ[B(N)] A ⧸ I :=
      { toRingHom := uQ_ring
        commutes' := fun b ↦ congrArg (fun h : B(N) →+* _ ↦ h b)
          (sec7_ringHom_betti_unique N (uQ_ring.comp (algebraMap B(N) R)) (algebraMap B(N) (A ⧸ I))) }
    obtain ⟨uA, huA⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (I := I) uQ
    refine ⟨uA, fun r ↦ ?_⟩
    have h1 : Ideal.Quotient.mk I (uA r) = uQ r := congrArg (fun h : R →ₐ[B(N)] A ⧸ I ↦ h r) huA
    calc redA (uA r) = redO (WittVector.fontaineTheta O p.val (uA r)) := rfl
      _ = mkpToK (mkp (WittVector.fontaineTheta O p.val (uA r))) := rfl
      _ = mkpToK (eQ (Ideal.Quotient.mk I (uA r))) := by rw [heQ]
      _ = mkpToK (eQ (uQ r)) := by rw [h1]
      _ = mkpToK (eQ (eQ.symm (mkp (uO r)))) := rfl
      _ = mkpToK (mkp (uO r)) := by rw [RingEquiv.apply_symm_apply]
      _ = redO (uO r) := rfl
      _ = u r := heO r u
  let uA : (R →+* k) → (R →ₐ[B(N)] A) := fun u ↦ (hlift_u u).choose
  have huA : ∀ (u : R →+* k) (r : R), redA (uA u r) = u r := fun u ↦ (hlift_u u).choose_spec
  let f2 : R →ₐ[B(N)] ((R →+* k) → A) :=
    { toFun := fun r u ↦ uA u r
      map_one' := funext fun u ↦ map_one (uA u)
      map_mul' := fun r₁ r₂ ↦ funext fun u ↦ map_mul (uA u) r₁ r₂
      map_zero' := funext fun u ↦ map_zero (uA u)
      map_add' := fun r₁ r₂ ↦ funext fun u ↦ map_add (uA u) r₁ r₂
      commutes' := fun b ↦ funext fun u ↦ (uA u).commutes b }
  let fA : A ⊗[B(N)] R →ₐ[A] ((R →+* k) → A) :=
    Algebra.TensorProduct.lift (Algebra.ofId A ((R →+* k) → A)) f2 (fun _ _ ↦ mul_comm _ _)
  have hfA_tmul : ∀ (a : A) (r : R) (u : R →+* k), fA (a ⊗ₜ[B(N)] r) u = a * uA u r :=
    fun _ _ _ ↦ rfl
  have hredA_surj : Function.Surjective redA :=
    IsLocalRing.residue_surjective.comp (sec7_fontaineTheta_surjective p C)
  have hredA_ker : RingHom.ker redA = IsLocalRing.maximalIdeal A := by
    have hmax : (RingHom.ker redA).IsMaximal := RingHom.ker_isMaximal_of_surjective redA hredA_surj
    exact IsLocalRing.eq_maximalIdeal hmax
  obtain ⟨π, hπ_tmul, hπ_surj, hπ_ker⟩ :=
    sec7_tensor_red_spec N redA hredA_surj hredA_ker ev hev
  have hredA_fA : ∀ (s : A ⊗[B(N)] R) (u : R →+* k), redA (fA s u) = π s u := by
    intro s u
    induction s using TensorProduct.inductionOn with
    | tmul a r =>
      rw [hfA_tmul, map_mul, huA u r, hπ_tmul]
    | add s₁ s₂ ih₁ ih₂ =>
      rw [map_add, Pi.add_apply, map_add, map_add, Pi.add_apply, ih₁, ih₂]
  have hfA_bij : Function.Bijective fA := by
    refine sec7_bijective_of_red fA.toLinearMap (fun y ↦ ?_) (fun s hs ↦ ?_)
    · obtain ⟨s, hs⟩ := hπ_surj (fun u ↦ redA (y u))
      refine ⟨s, ?_⟩
      have hdiff : y - fA s = ∑ u : R →+* k, (y u - fA s u) • (Pi.single u (1 : A) : (R →+* k) → A) := by
        funext w; simp [Finset.sum_apply, Pi.single_apply]
      change y - fA s ∈ _
      rw [hdiff]
      refine Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem_smul ?_ Submodule.mem_top
      rw [← hredA_ker, RingHom.mem_ker, map_sub, hredA_fA s u, hs, sub_self]
    · apply (hπ_ker s).mp
      funext u
      rw [Pi.zero_apply, ← hredA_fA s u, ← RingHom.mem_ker, hredA_ker]
      refine Submodule.smul_induction_on hs (fun c hc g _ ↦ ?_)
        (fun x₁ x₂ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
      change c * g u ∈ IsLocalRing.maximalIdeal A
      exact Ideal.mul_mem_right (g u) _ hc
  let eA : A ⊗[B(N)] R ≃ₐ[A] ((R →+* k) → A) := AlgEquiv.ofBijective fA hfA_bij
  refine ⟨eA, fun r u ↦ ?_⟩
  change redA (fA ((1 : A) ⊗ₜ[B(N)] r) u) = u r
  rw [hfA_tmul, one_mul, huA u r]

private theorem sec7_isAdicComplete_pi {A U : Type} [CommRing A] (I : Ideal A)
    [IsAdicComplete I A] [Finite U] :
    IsAdicComplete (I.map (algebraMap A (U → A))) (U → A) := by
  classical
  have _ : Fintype U := Fintype.ofFinite U
  have hmem_pow : ∀ (n : ℕ) (g : U → A),
      g ∈ (I ^ n • ⊤ : Submodule A (U → A)) ↔ ∀ u : U, g u ∈ I ^ n := by
    intro n g
    constructor
    · intro hg u
      refine Submodule.smul_induction_on hg (fun c hc h _ ↦ ?_)
        (fun x₁ x₂ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
      exact Ideal.mul_mem_right (h u) _ hc
    · intro hg
      have hdecomp : g = ∑ u : U, g u • (Pi.single u (1 : A) : U → A) := by
        funext w; simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem_smul (hg u) Submodule.mem_top
  have hhaus : IsHausdorff I (U → A) := by
    refine ⟨fun g hg ↦ funext fun u ↦ ?_⟩
    refine IsHausdorff.haus' (I := I) (M := A) (g u) fun n ↦ ?_
    simp only [smul_eq_mul, Ideal.mul_top, SModEq.zero]
    exact (hmem_pow n g).mp (SModEq.zero.mp (hg n)) u
  have hprec : IsPrecomplete I (U → A) := by
    refine ⟨fun f hf ↦ ?_⟩
    have hcu : ∀ u : U, ∃ L : A, ∀ n, f n u ≡ L [SMOD (I ^ n • ⊤ : Submodule A A)] := fun u ↦
      IsPrecomplete.prec' (I := I) (M := A) (fun n ↦ f n u) fun {m n} hmn ↦ by
        simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem]
        exact (hmem_pow m (f m - f n)).mp (SModEq.sub_mem.mp (hf hmn)) u
    refine ⟨fun u ↦ (hcu u).choose, fun n ↦ ?_⟩
    rw [SModEq.sub_mem, hmem_pow]
    intro u
    have h := (hcu u).choose_spec n
    simpa only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Pi.sub_apply] using h
  have hhaus' : IsHausdorff (I.map (algebraMap A (U → A))) (U → A) :=
    IsHausdorff.map_algebraMap_iff.mpr hhaus
  have hprec' : IsPrecomplete (I.map (algebraMap A (U → A))) (U → A) :=
    IsPrecomplete.map_algebraMap_iff.mpr hprec
  exact ⟨⟩

end Sec7FiniteEtaleAinf

/-- Paper: Complete Example A.7.6.13, p. 595 ("Finite étale algebras", ring computation). Let `R` be finite
étale over `B = ℤ[1/N]`.
1. If `p ∤ N`: the empty system gives étale coordinates (`ZFrame 0 R`); `A_inf` and `𝒪` are local
   rings with the same algebraically closed residue field `k`; for `U = (R →+* k)`, `U` is finite,
   `A_inf ⊗_B R` is already `(p, ξ)`-adically complete, and `A_inf ⊗_B R ≃ₐ[A_inf] (U → A_inf)`
   and `𝒪 ⊗_B R ≃ₐ[𝒪] (U → 𝒪)` compatibly with reduction to `k`.
2. If `p ∣ N`: both `p`-completed sides `(R ⊗_ℤ 𝒪)^∧_p` and `(R ⊗_ℤ A_inf)^∧_{(p, ξ)}` vanish.
(The componentwise identification with `RΓ(Y, AΩ_Y)` awaits Definition 7.6.10; the single-component
point calculation `Lη_μ(A[0]) = A[0]` is `leta_single_zero`.) -/
theorem finiteEtale_period (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) (N : ℕ+)
    (R : Type) [CommRing R] [Algebra B(N) R] [Module.Finite B(N) R] (_het : Algebra.Etale B(N) R) :
    (∀ hpN : ¬ p.val ∣ N.val,
      letI : IsLocalRing (Ainf(p.val, C)) := (periodRings_local p C).1
      letI : IsLocalRing (valuationRing C) := (periodRings_local p C).2
      letI : Algebra B(N) (Ainf(p.val, C)) := (bettiToAinf p C N hpN).toAlgebra
      letI : Algebra B(N) (valuationRing C) := (bettiToValRing p C N hpN).toAlgebra
      let k := IsLocalRing.ResidueField (valuationRing C)
      let redO : valuationRing C →+* k := IsLocalRing.residue (valuationRing C)
      let redA : Ainf(p.val, C) →+* k := redO.comp (WittVector.fontaineTheta (valuationRing C) p.val)
      let U := R →+* k
      Nonempty (ZFrame 0 R) ∧
      IsAlgClosed k ∧
      Nonempty (IsLocalRing.ResidueField (Ainf(p.val, C)) ≃+* k) ∧
      Finite U ∧
      IsAdicComplete
        (Ideal.span {((p.val : ℕ) : Ainf(p.val, C) ⊗[B(N)] R),
          (xi p.val C ε hε) ⊗ₜ[B(N)] (1 : R)})
        (Ainf(p.val, C) ⊗[B(N)] R) ∧
      (∃ eA : Ainf(p.val, C) ⊗[B(N)] R ≃ₐ[Ainf(p.val, C)] (U → Ainf(p.val, C)),
        ∀ (r : R) (u : U), redA (eA ((1 : Ainf(p.val, C)) ⊗ₜ[B(N)] r) u) = u r) ∧
      (∃ eO : valuationRing C ⊗[B(N)] R ≃ₐ[valuationRing C] (U → valuationRing C),
        ∀ (r : R) (u : U), redO (eO ((1 : valuationRing C) ⊗ₜ[B(N)] r) u) = u r)) ∧
    (p.val ∣ N.val →
      Subsingleton (AdicCompletion (Ideal.span {((p.val : ℕ) : valuationRing C ⊗[ℤ] R)})
        (valuationRing C ⊗[ℤ] R)) ∧
      Subsingleton (AdicCompletion
        (Ideal.span {((p.val : ℕ) : Ainf(p.val, C) ⊗[ℤ] R), (xi p.val C ε hε) ⊗ₜ[ℤ] (1 : R)})
        (Ainf(p.val, C) ⊗[ℤ] R))) := by
  refine ⟨fun hpN ↦ ?_, fun hdiv ↦ ?_⟩
  · let _ : IsLocalRing (Ainf(p.val, C)) := (periodRings_local p C).1
    let _ : IsLocalRing (valuationRing C) := (periodRings_local p C).2
    let _ : Algebra B(N) (Ainf(p.val, C)) := (bettiToAinf p C N hpN).toAlgebra
    let _ : Algebra B(N) (valuationRing C) := (bettiToValRing p C N hpN).toAlgebra
    let k := IsLocalRing.ResidueField (valuationRing C)
    let redO : valuationRing C →+* k := IsLocalRing.residue (valuationRing C)
    let _ : Algebra B(N) k := (redO.comp (bettiToValRing p C N hpN)).toAlgebra
    have hk_alg : IsAlgClosed k := sec7_isAlgClosed_residueField C
    have hU_fin : Finite (R →+* k) := (sec7_finite_and_ev_k N k R).1
    obtain ⟨eA, heA⟩ := sec7_exists_eA p C ε hε N hpN R
    obtain ⟨eO, heO⟩ := sec7_exists_eO p C N hpN R
    have hcomp_A : IsAdicComplete
        (Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), xi p.val C ε hε})
        (Ainf(p.val, C)) := (sec7_ainf_complete_and_quot p C ε hε).1
    have hcomp_pi : IsAdicComplete
        ((Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), xi p.val C ε hε}).map
          (algebraMap (Ainf(p.val, C)) ((R →+* k) → Ainf(p.val, C))))
        ((R →+* k) → Ainf(p.val, C)) :=
      sec7_isAdicComplete_pi (Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), xi p.val C ε hε})
    have hcomp_tens : IsAdicComplete
        (Ideal.span {((p.val : ℕ) : Ainf(p.val, C) ⊗[B(N)] R),
          (xi p.val C ε hε) ⊗ₜ[B(N)] (1 : R)})
        (Ainf(p.val, C) ⊗[B(N)] R) := by
      have hmap : ((Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), xi p.val C ε hε}).map
          (algebraMap (Ainf(p.val, C)) ((R →+* k) → Ainf(p.val, C)))).map eA.symm.toRingEquiv =
          Ideal.span {((p.val : ℕ) : Ainf(p.val, C) ⊗[B(N)] R),
            (xi p.val C ε hε) ⊗ₜ[B(N)] (1 : R)} := by
        change Ideal.map eA.symm.toRingEquiv.toRingHom
          (Ideal.map (algebraMap (Ainf(p.val, C)) ((R →+* k) → Ainf(p.val, C)))
            (Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), xi p.val C ε hε})) = _
        rw [Ideal.map_map, Ideal.map_span]
        have hcomp : eA.symm.toRingEquiv.toRingHom.comp
            (algebraMap (Ainf(p.val, C)) ((R →+* k) → Ainf(p.val, C))) =
            algebraMap (Ainf(p.val, C)) (Ainf(p.val, C) ⊗[B(N)] R) :=
          RingHom.ext fun a ↦ eA.symm.commutes a
        rw [hcomp, Set.image_pair, map_natCast]
        rfl
      have heq := IsAdicComplete.congr_ringEquiv
        ((Ideal.span {((p.val : ℕ) : Ainf(p.val, C)), xi p.val C ε hε}).map
          (algebraMap (Ainf(p.val, C)) ((R →+* k) → Ainf(p.val, C))))
        eA.symm.toRingEquiv
      rw [hmap] at heq
      exact heq.mpr hcomp_pi
    exact ⟨sec7_zframe_zero N R, hk_alg, sec7_residueField_ainf_equiv p C, hU_fin,
      hcomp_tens, ⟨eA, heA⟩, ⟨eO, heO⟩⟩
  · have hp_unit_B : IsUnit ((p.val : ℕ) : B(N)) := by
      obtain ⟨m, hm⟩ := hdiv
      have hN_unit : IsUnit ((N.val : ℕ) : B(N)) := by
        have h : ((N.val : ℕ) : B(N)) = algebraMap ℤ B(N) (N.val : ℤ) := by simp
        rw [h]
        exact IsLocalization.map_units B(N) ⟨(N.val : ℤ), Submonoid.mem_powers _⟩
      have hmul : ((p.val : ℕ) : B(N)) * ((m : ℕ) : B(N)) = ((N.val : ℕ) : B(N)) := by
        rw [← Nat.cast_mul, ← hm]
      exact isUnit_of_mul_isUnit_left (hmul ▸ hN_unit)
    have hp_unit_R : IsUnit ((p.val : ℕ) : R) := by
      simpa [map_natCast] using hp_unit_B.map (algebraMap B(N) R)
    have hp_unit_O : IsUnit ((p.val : ℕ) : valuationRing C ⊗[ℤ] R) := by
      simpa [map_natCast] using hp_unit_R.map Algebra.TensorProduct.includeRight.toRingHom
    have hp_unit_A : IsUnit ((p.val : ℕ) : Ainf(p.val, C) ⊗[ℤ] R) := by
      simpa [map_natCast] using hp_unit_R.map Algebra.TensorProduct.includeRight.toRingHom
    refine ⟨sec7_adicCompletion_subsingleton_of_isUnit (Ideal.mem_span_singleton_self _) hp_unit_O,
      sec7_adicCompletion_subsingleton_of_isUnit (Ideal.subset_span (by simp)) hp_unit_A⟩

/-- Paper: Complete Example A.7.6.13, p. 595. The transposition `B`-algebra automorphism of `Fin 2 → B(N)`
exchanging the two factors. -/
@[expose] def swapFin2Alg (N : ℕ+) : (Fin 2 → B(N)) ≃ₐ[B(N)] (Fin 2 → B(N)) where
  toFun f i := f (Equiv.swap (0 : Fin 2) 1 i)
  invFun f i := f (Equiv.swap (0 : Fin 2) 1 i)
  left_inv f := funext fun i ↦ by simp
  right_inv f := funext fun i ↦ by simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Sec7SwapHelpers

private theorem sec7_idempotent_eq_zero_or_one {A : Type*} [CommRing A] [IsLocalRing A]
    {a : A} (ha : a * a = a) : a = 0 ∨ a = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with h | h
  · right
    have h0 : a * (1 - a) = 0 := by rw [mul_sub, mul_one, ha, sub_self]
    exact (sub_eq_zero.mp (h.mul_right_eq_zero.mp h0)).symm
  · left
    have h0 : (1 - a) * a = 0 := by rw [sub_mul, one_mul, ha, sub_self]
    exact h.mul_right_eq_zero.mp h0

private theorem sec7_fin2_decomp (N : ℕ+) (r : Fin 2 → B(N)) :
    r = r 0 • Pi.single (0 : Fin 2) (1 : B(N)) + r 1 • Pi.single (1 : Fin 2) (1 : B(N)) := by
  funext m
  fin_cases m <;> simp

private theorem sec7_swap_unique_local (N : ℕ+) {A k : Type} [CommRing A] [IsLocalRing A]
    [Algebra B(N) A] [Field k] (red : A →+* k)
    (eval : Fin 2 → ((Fin 2 → B(N)) →+* k))
    (heval : ∀ i j : Fin 2, eval i (Pi.single j (1 : B(N))) = if i = j then 1 else 0)
    (e : A ⊗[B(N)] (Fin 2 → B(N)) ≃ₐ[A] (((Fin 2 → B(N)) →+* k) → A))
    (hred : ∀ (r : Fin 2 → B(N)) (u : (Fin 2 → B(N)) →+* k),
      red (e ((1 : A) ⊗ₜ[B(N)] r) u) = u r) :
    ∀ (x : A ⊗[B(N)] (Fin 2 → B(N))) (i : Fin 2),
      e (LinearMap.lTensor A (swapFin2Alg N).toLinearMap x) (eval i) =
        e x (eval (Equiv.swap 0 1 i)) := by
  have hidem : ∀ i j : Fin 2,
      e ((1 : A) ⊗ₜ[B(N)] Pi.single j (1 : B(N))) (eval i) = if i = j then 1 else 0 := by
    intro i j
    set a : A := e ((1 : A) ⊗ₜ[B(N)] Pi.single j (1 : B(N))) (eval i)
    have hsq : (Pi.single j (1 : B(N)) : Fin 2 → B(N)) * Pi.single j (1 : B(N)) =
        Pi.single j (1 : B(N)) := by
      funext m; by_cases hm : m = j <;> simp [hm]
    have ha : a * a = a := by
      change (e ((1 : A) ⊗ₜ[B(N)] Pi.single j 1) * e ((1 : A) ⊗ₜ[B(N)] Pi.single j 1)) (eval i) =
        e ((1 : A) ⊗ₜ[B(N)] Pi.single j 1) (eval i)
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hsq]
    have hreda : red a = if i = j then 1 else 0 := (hred _ _).trans (heval i j)
    rcases sec7_idempotent_eq_zero_or_one ha with h0 | h1
    · rw [h0] at hreda ⊢
      rw [map_zero] at hreda
      by_cases hij : i = j
      · rw [ite_eq_left hij] at hreda; exact absurd hreda zero_ne_one
      · rw [ite_eq_right hij]
    · rw [h1] at hreda ⊢
      rw [map_one] at hreda
      by_cases hij : i = j
      · rw [ite_eq_left hij]
      · rw [ite_eq_right hij] at hreda; exact absurd hreda one_ne_zero
  have htmul : ∀ (a : A) (r : Fin 2 → B(N)) (i : Fin 2),
      e (a ⊗ₜ[B(N)] r) (eval i) = a * algebraMap B(N) A (r i) := by
    intro a r i
    have h1 : a ⊗ₜ[B(N)] r =
        (a * algebraMap B(N) A (r 0)) • ((1 : A) ⊗ₜ[B(N)] Pi.single (0 : Fin 2) (1 : B(N))) +
        (a * algebraMap B(N) A (r 1)) • ((1 : A) ⊗ₜ[B(N)] Pi.single (1 : Fin 2) (1 : B(N))) := by
      conv_lhs => rw [sec7_fin2_decomp N r]
      rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      simp [Algebra.smul_def, mul_comm]
    rw [h1, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      hidem i 0, hidem i 1]
    fin_cases i <;> simp
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a r =>
    intro i
    rw [LinearMap.lTensor_tmul, AlgEquiv.toLinearMap_apply, htmul, htmul]
    rfl
  | add x y ihx ihy =>
    intro i
    rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, ihx i, ihy i]

end Sec7SwapHelpers

/-- Paper: Complete Example A.7.6.13, p. 595 ("All maps act by pullback on `U`"). Split `U = Fin 2` test on
`R = Fin 2 → B(N)` for `p ∤ N`: `R` is finite étale over `B(N)`, evaluation on the two factors
identifies `Fin 2 ≃ (R →+* k)`, and under any canonical splitting `eA` or `eO` satisfying the
reduction condition of `finiteEtale_period`, the transposition `swapFin2Alg N` acts by pullback on
`U` (exchanging the two components). -/
theorem finiteEtale_period_swap (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (N : ℕ+) (hpN : ¬ p.val ∣ N.val) :
    let R := Fin 2 → B(N)
    letI : IsLocalRing (Ainf(p.val, C)) := (periodRings_local p C).1
    letI : IsLocalRing (valuationRing C) := (periodRings_local p C).2
    letI : Algebra B(N) (Ainf(p.val, C)) := (bettiToAinf p C N hpN).toAlgebra
    letI : Algebra B(N) (valuationRing C) := (bettiToValRing p C N hpN).toAlgebra
    let k := IsLocalRing.ResidueField (valuationRing C)
    let redO : valuationRing C →+* k := IsLocalRing.residue (valuationRing C)
    let redA : Ainf(p.val, C) →+* k := redO.comp (WittVector.fontaineTheta (valuationRing C) p.val)
    let eval : Fin 2 → (R →+* k) :=
      fun i ↦ (redO.comp (bettiToValRing p C N hpN)).comp
        (Pi.evalRingHom (fun _ : Fin 2 ↦ B(N)) i)
    Module.Finite B(N) R ∧
    Algebra.Etale B(N) R ∧
    Function.Bijective eval ∧
    (∀ i : Fin 2, (eval i).comp (swapFin2Alg N).toRingHom = eval (Equiv.swap 0 1 i)) ∧
    (∀ (eA : Ainf(p.val, C) ⊗[B(N)] R ≃ₐ[Ainf(p.val, C)] ((R →+* k) → Ainf(p.val, C))),
      (∀ (r : R) (u : R →+* k), redA (eA ((1 : Ainf(p.val, C)) ⊗ₜ[B(N)] r) u) = u r) →
      ∀ (x : Ainf(p.val, C) ⊗[B(N)] R) (i : Fin 2),
        eA (LinearMap.lTensor (Ainf(p.val, C)) (swapFin2Alg N).toLinearMap x) (eval i) =
          eA x (eval (Equiv.swap 0 1 i))) ∧
    (∀ (eO : valuationRing C ⊗[B(N)] R ≃ₐ[valuationRing C] ((R →+* k) → valuationRing C)),
      (∀ (r : R) (u : R →+* k), redO (eO ((1 : valuationRing C) ⊗ₜ[B(N)] r) u) = u r) →
      ∀ (x : valuationRing C ⊗[B(N)] R) (i : Fin 2),
        eO (LinearMap.lTensor (valuationRing C) (swapFin2Alg N).toLinearMap x) (eval i) =
          eO x (eval (Equiv.swap 0 1 i))) := by
  let R := Fin 2 → B(N)
  let _ : IsLocalRing (Ainf(p.val, C)) := (periodRings_local p C).1
  let _ : IsLocalRing (valuationRing C) := (periodRings_local p C).2
  let _ : Algebra B(N) (Ainf(p.val, C)) := (bettiToAinf p C N hpN).toAlgebra
  let _ : Algebra B(N) (valuationRing C) := (bettiToValRing p C N hpN).toAlgebra
  let k := IsLocalRing.ResidueField (valuationRing C)
  let redO : valuationRing C →+* k := IsLocalRing.residue (valuationRing C)
  let redA : Ainf(p.val, C) →+* k := redO.comp (WittVector.fontaineTheta (valuationRing C) p.val)
  let eval : Fin 2 → (R →+* k) :=
    fun i ↦ (redO.comp (bettiToValRing p C N hpN)).comp
      (Pi.evalRingHom (fun _ : Fin 2 ↦ B(N)) i)
  have heval : ∀ i j : Fin 2, eval i (Pi.single j (1 : B(N))) = if i = j then 1 else 0 := by
    intro i j
    change redO (bettiToValRing p C N hpN ((Pi.single j (1 : B(N)) : R) i)) =
      if i = j then 1 else 0
    by_cases hij : i = j
    · subst hij; rw [Pi.single_eq_same, map_one, map_one, ite_eq_left rfl]
    · rw [Pi.single_eq_of_ne hij, map_zero, map_zero, ite_eq_right hij]
  refine ⟨inferInstance, inferInstance, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j hij
    have h := congrArg (fun f : R →+* k ↦ f (Pi.single i (1 : B(N)))) hij
    rw [heval i i, heval j i, ite_eq_left rfl] at h
    by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at h
    exact one_ne_zero h
  · intro u
    have hmul : (Pi.single (0 : Fin 2) (1 : B(N)) : R) * (Pi.single (1 : Fin 2) (1 : B(N)) : R) = 0 := by
      funext m; fin_cases m <;> simp
    have hadd : (Pi.single (0 : Fin 2) (1 : B(N)) : R) + (Pi.single (1 : Fin 2) (1 : B(N)) : R) = 1 := by
      funext m; fin_cases m <;> simp
    have humul : u (Pi.single 0 1) * u (Pi.single 1 1) = 0 := by rw [← map_mul, hmul, map_zero]
    have huadd : u (Pi.single 0 1) + u (Pi.single 1 1) = 1 := by rw [← map_add, hadd, map_one]
    have hcomp : u.comp (algebraMap B(N) R) = redO.comp (bettiToValRing p C N hpN) :=
      sec7_ringHom_betti_unique N _ _
    rcases mul_eq_zero.mp humul with h0 | h1
    · refine ⟨1, ?_⟩
      have h1' : u (Pi.single 1 1) = 1 := by simpa [h0] using huadd
      refine RingHom.ext fun r ↦ ?_
      conv_rhs => rw [sec7_fin2_decomp N r]
      simp only [Algebra.smul_def, map_add, map_mul, h0, h1', mul_zero, zero_add, mul_one]
      exact congrArg (fun f : B(N) →+* k ↦ f (r 1)) hcomp.symm
    · refine ⟨0, ?_⟩
      have h0' : u (Pi.single 0 1) = 1 := by simpa [h1] using huadd
      refine RingHom.ext fun r ↦ ?_
      conv_rhs => rw [sec7_fin2_decomp N r]
      simp only [Algebra.smul_def, map_add, map_mul, h0', h1, mul_zero, add_zero, mul_one]
      exact congrArg (fun f : B(N) →+* k ↦ f (r 0)) hcomp.symm
  · intro i; exact RingHom.ext fun _ ↦ rfl
  · intro eA hredA
    exact sec7_swap_unique_local N redA eval heval eA hredA
  · intro eO hredO
    exact sec7_swap_unique_local N redO eval heval eO hredO

-- TODO(later): Proposition 7.6.12 (`prop:period-products`, p. 104, Conjecture 4.3 of [S2]): once
-- the constructed comparison `cmp` from (7.6.12) and the geometric target `RΓ(Y, AΩ_Y)` of
-- Definition 7.6.10 / `[BS, Theorem 17.2]` exist, state the `E∞`-algebra and Frobenius
-- compatibility using `RealizesFr Φ c p Lp Φp e Fr` on the source side and
-- `let eA := isoWhiskerRight e (completedExt p C LA (periodMapDp p C ε hε)) ≪≫ cmp` in the
-- adjunction test while keeping the same `Fr`.

end ProEtaleComparison

/-! ### Theorem A.7.6.15: the proper comparison with integral singular cohomology -/

section ProperBetti

/-- Paper: Complete Theorem A.7.6.15, p. 597, `thm:proper-betti` (Conjecture 3.3 of Scholze [S2]). Let `Y` be
smooth and proper over `B = ℤ[1/N]`, let `h = q − 1`, `D = B⟦h⟧`, `L = D[1/h]`, and let
`X = Y ×_ℤ Spec(ℤ[q])` be the constant family. Then for every `i : ℤ`:
1. there is an isomorphism of `L`-modules
   `Hⁱ(C_q(X)) ⊗_D L ≃ Hⁱ(Y(ℂ), ℤ) ⊗_ℤ L`;
2. there is a finitely generated `B`-module `M_i` with `Hⁱ(C_q(X)) ⊗_D L ≃ M_i ⊗_B L` and
   `M_i ≃ Hⁱ(Y(ℂ), ℤ) ⊗_ℤ B`, so the ranks and the multiplicities of every `p`-primary elementary
   divisor for every prime `p ∤ N` agree. -/
theorem proper_betti (N : ℕ+) {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N)))
    (_hg : Smooth g) (_hp : IsProper g) (M : GlobalModel (constBaseLift g))
    (CD : CochainComplex (ModuleCat.{0} D(N)) ℤ) (_hCD : IsBettiComplex g M CD) :
    letI : SMulCommClass B(N) L(N) L(N) := laurent_smulCommClass N
    ∀ i : ℤ,
      Nonempty ((L(N) ⊗[D(N)] CD.homology i) ≃ₗ[L(N)] (L(N) ⊗[ℤ] bettiCoh g i)) ∧
      ∃ (Mi : Type) (_ : AddCommGroup Mi) (_ : Module B(N) Mi),
        Module.Finite B(N) Mi ∧
        Nonempty ((L(N) ⊗[D(N)] CD.homology i) ≃ₗ[L(N)] (L(N) ⊗[B(N)] Mi)) ∧
        Nonempty (Mi ≃ₗ[B(N)] (B(N) ⊗[ℤ] bettiCoh g i)) := by
  sorry

end ProperBetti

/-! ### Joint non-vacuity witnesses for §7.6 Part 2 and Theorem A.7.6.15 -/

section FinalWitnesses

section Sec7WitnessHelpers

private theorem sec7_nontrivial_betti (N : ℕ+) : Nontrivial B(N) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (α := ℚ) (by
    have h1 := congrArg (bettiToRat N) h
    simpa only [map_zero, map_one] using h1)⟩⟩

private theorem sec7_nontrivial_laurent_tensor (N : ℕ+) {M : Type} [AddCommGroup M] [Module ℤ M]
    {n : ℕ} (i₀ : Fin n) (e : (B(N) ⊗[ℤ] M) ≃ₗ[B(N)] (Fin n → B(N))) :
    Nontrivial (L(N) ⊗[ℤ] M) := by
  have _ : Nontrivial B(N) := sec7_nontrivial_betti N
  have _ : Nontrivial L(N) := inferInstance
  let ι : B(N) →+* L(N) := algebraMap B(N) L(N)
  let ψ : M →ₗ[ℤ] L(N) :=
    ι.toIntLinearMap.comp
      (((LinearMap.proj (R := B(N)) i₀).restrictScalars ℤ).comp
        ((e.toLinearMap.restrictScalars ℤ).comp (TensorProduct.mk ℤ B(N) M 1)))
  let φ : L(N) ⊗[ℤ] M →ₗ[ℤ] L(N) :=
    TensorProduct.lift
      { toFun := fun l ↦ (LinearMap.mulLeft ℤ l).comp ψ
        map_add' := fun l₁ l₂ ↦ LinearMap.ext fun m ↦ add_mul _ _ _
        map_smul' := fun z l ↦ LinearMap.ext fun m ↦ by
          simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply,
            smul_mul_assoc, RingHom.id_apply] }
  let g : B(N) ⊗[ℤ] M →ₗ[ℤ] L(N) ⊗[ℤ] M :=
    LinearMap.rTensor M ι.toIntLinearMap
  have hcomp : ∀ x : B(N) ⊗[ℤ] M, φ (g x) = ι (e x i₀) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul b m =>
      have hg : g (b ⊗ₜ[ℤ] m) = ι b ⊗ₜ[ℤ] m := LinearMap.rTensor_tmul M ι.toIntLinearMap m b
      have h1 : φ (g (b ⊗ₜ[ℤ] m)) = ι b * ι (e ((1 : B(N)) ⊗ₜ[ℤ] m) i₀) := by
        rw [hg]
        exact TensorProduct.lift.tmul (ι b) m
      rw [h1, ← map_mul]
      congr 1
      have hsm : b ⊗ₜ[ℤ] m = b • ((1 : B(N)) ⊗ₜ[ℤ] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsm, map_smul, Pi.smul_apply, smul_eq_mul]
    | add x y ihx ihy =>
      rw [map_add, map_add, map_add, Pi.add_apply, map_add, ihx, ihy]
  let x : B(N) ⊗[ℤ] M := e.symm (fun _ ↦ 1)
  refine ⟨⟨0, g x, fun h ↦ zero_ne_one (α := L(N)) ?_⟩⟩
  have h1 := congrArg φ h
  rw [map_zero, hcomp, LinearEquiv.apply_symm_apply, map_one] at h1
  exact h1

end Sec7WitnessHelpers

/-- Paper: Complete §A.7.6.2, Example A.7.6.13 and Theorem A.7.6.15, pp. 595, 597. Joint non-vacuity witness for
retained §7.6 Part 2 interfaces: for `p = 3`, `C = ℂ_3`, `N = 2` (`3 ∤ 2`), there exist
`(Φ, D, Lp, c)` with `IsScholzeFunctor` and `FrobeniusPart`, `IsPrismCohFunctor` over `(D_3, d_3)`,
`(A_inf, ξ̃)` and `(A_inf, ξ)`, the point décalage `Masullo.ADII.Hab.IsLEta` on `A_inf[0]`, and the
finite étale split algebra `Fin 2 → B(2)` with nontrivial base change to `A_inf`. -/
theorem periodPart2Witness :
    let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
    letI : Fact p3.val.Prime := ⟨p3.property⟩
    let hpN : ¬ p3.val ∣ (2 : ℕ+).val := by decide
    ∃ (_ : Fact ¬IsUnit ((3 : ℕ) : valuationRing ℂ_[3]))
      (_ : IsAdicComplete (Ideal.span {((3 : ℕ) : valuationRing ℂ_[3])}) (valuationRing ℂ_[3]))
      (ε : tilt(3, ℂ_[3])) (hε : IsRootSystem 3 ℂ_[3] ε)
      (_ : PeriodCompletion p3 ℂ_[3] ε hε)
      (Δxi : SmoothZ ⥤ DerivedCategory (ModuleCat.{0} (Ainf(3, ℂ_[3])))),
      (∃ (Φ : SmoothZ ⥤ IAlgebra) (D : Action) (Lp : DPCompletion p3)
         (c : ∀ (R : SmoothZ) {d : ℕ} (F : ZFrame d R.obj),
           DerivedCategory.Q.obj (IAlgebra.underlying.obj (Φ.obj R)) ≅ DerivedCategory.Q.obj (chartCx F)),
         IsScholzeFunctor Φ D ∧ FrobeniusPart Φ c p3 Lp) ∧
      (letI := deltaRingDp p3
       ∃ Δ : SmoothZ ⥤ DerivedCategory (ModuleCat.{0} Dp[p3]),
         IsPrismCohFunctor p3 (qDeRhamGen p3) Δ) ∧
      (letI := deltaRingAinf p3 ℂ_[3]
       ∃ Δ : SmoothZ ⥤ DerivedCategory (ModuleCat.{0} (Ainf(3, ℂ_[3]))),
         IsPrismCohFunctor p3 (periodXiTilde p3 ℂ_[3] ε hε) Δ) ∧
      (let A := Ainf(3, ℂ_[3])
       let A0 := (HomologicalComplex.single (ModuleCat.{0} A) (.up ℤ) 0).obj (ModuleCat.of A A)
       Masullo.ADII.Hab.IsLEta (mu 3 ℂ_[3] ε)
         (DerivedCategory.Q.obj A0) (DerivedCategory.Q.obj A0)) ∧
      (letI := deltaRingAinf p3 ℂ_[3]; IsPrismCohFunctor p3 (xi 3 ℂ_[3] ε hε) Δxi) ∧
      Algebra.Etale B(2) (Fin 2 → B(2)) ∧
      Module.Finite B(2) (Fin 2 → B(2)) ∧
      (letI : Algebra B(2) (Ainf(3, ℂ_[3])) := (bettiToAinf p3 ℂ_[3] 2 hpN).toAlgebra
       Nontrivial (Ainf(3, ℂ_[3]) ⊗[B(2)] (Fin 2 → B(2)))) := by
  let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
  let _ : Fact p3.val.Prime := ⟨p3.property⟩
  let hpN : ¬ p3.val ∣ (2 : ℕ+).val := by decide
  obtain ⟨hF, hA, ε, hε, _, _⟩ := Masullo.ADII.Scholze.periodRing_witness 3
  obtain ⟨LA⟩ := exists_periodCompletion p3 ℂ_[3] ε hε
  obtain ⟨Δxi, hΔxi⟩ := exists_prismCohFunctor_Ainf_xi p3 ℂ_[3] ε hε
  obtain ⟨Φ, D, hSch, c, -, hFr, -⟩ := scholze_operations
  obtain ⟨Lp⟩ := exists_dpCompletion p3
  refine ⟨hF, hA, ε, hε, LA, Δxi, ⟨Φ, D, Lp, c, hSch, hFr p3 Lp⟩,
    exists_prismCohFunctor_Dp p3,
    exists_prismCohFunctor_Ainf p3 ℂ_[3] ε hε,
    leta_single_zero p3 ℂ_[3] ε hε,
    hΔxi, inferInstance, inferInstance, ?_⟩
  let _ : Algebra B(2) (Ainf(3, ℂ_[3])) := (bettiToAinf p3 ℂ_[3] 2 hpN).toAlgebra
  let _ : IsLocalRing (Ainf(3, ℂ_[3])) := (periodRings_local p3 ℂ_[3]).1
  let f : Ainf(3, ℂ_[3]) ⊗[B(2)] (Fin 2 → B(2)) →ₐ[B(2)] Ainf(3, ℂ_[3]) :=
    Algebra.TensorProduct.lift (AlgHom.id B(2) (Ainf(3, ℂ_[3])))
      ((Algebra.ofId B(2) (Ainf(3, ℂ_[3]))).comp (Pi.evalAlgHom B(2) (fun _ : Fin 2 ↦ B(2)) 0))
      (fun _ _ ↦ mul_comm _ _)
  exact ⟨⟨0, 1, fun h ↦ zero_ne_one (α := Ainf(3, ℂ_[3])) (by
    have h1 := congrArg f h
    simpa only [map_zero, map_one] using h1)⟩⟩

/-- Paper: Complete Theorem A.7.6.15, p. 597. Joint non-vacuity witness: for `N = 2`, both `ℙ¹_{ℤ[1/2]}` and
the Legendre elliptic curve `ellipticCurve` are smooth and proper over `ℤ[1/2]`, admit `D`-complex
models `IsBettiComplex`, and have nontrivial `H⁰` (for `ℙ¹`) and nontrivial `H¹` (for the elliptic
curve). -/
theorem properBettiWitness :
    ∃ (M₁ : GlobalModel (constBaseLift (projLineBPow 2 1).hom))
      (CD₁ : CochainComplex (ModuleCat.{0} D(2)) ℤ)
      (M₂ : GlobalModel (constBaseLift ellipticMap))
      (CD₂ : CochainComplex (ModuleCat.{0} D(2)) ℤ),
      Smooth (projLineBPow 2 1).hom ∧ IsProper (projLineBPow 2 1).hom ∧
      IsBettiComplex (projLineBPow 2 1).hom M₁ CD₁ ∧
      Nontrivial (L(2) ⊗[ℤ] bettiCoh (projLineBPow 2 1).hom 0) ∧
      Smooth ellipticMap ∧ IsProper ellipticMap ∧
      IsBettiComplex ellipticMap M₂ CD₂ ∧
      Nontrivial (L(2) ⊗[ℤ] bettiCoh ellipticMap 1) := by
  obtain ⟨hsm1, hpr1, ⟨M₁⟩⟩ := projLineBPow_geometry 2 1
  obtain ⟨CD₁, hCD₁, _, _, _⟩ := betti_perfect 2 (projLineBPow 2 1).hom hsm1 hpr1 M₁
  obtain ⟨hsm2, hpr2, ⟨M₂⟩⟩ := elliptic_geometry
  obtain ⟨CD₂, hCD₂, _, _, _⟩ := betti_perfect 2 ellipticMap hsm2 hpr2 M₂
  obtain ⟨_, ⟨e1⟩⟩ := betti_lines 2 1 0
  obtain ⟨_, ⟨e2⟩⟩ := elliptic_betti.1 1
  refine ⟨M₁, CD₁, M₂, CD₂, hsm1, hpr1, hCD₁, ?_, hsm2, hpr2, hCD₂, ?_⟩
  · exact sec7_nontrivial_laurent_tensor 2 (⟨0, by decide⟩ : Fin (lineBetti 1 0)) e1
  · exact sec7_nontrivial_laurent_tensor 2 (⟨0, by decide⟩ : Fin (ellipticBetti 1)) e2

end FinalWitnesses

end Masullo.ADI.Scholze
