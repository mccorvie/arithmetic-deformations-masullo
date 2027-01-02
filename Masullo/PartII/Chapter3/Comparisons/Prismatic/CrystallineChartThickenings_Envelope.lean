module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartThickenings_Transport
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedCrystallineTower_Quotients
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineForms.Envelope
import StacksFrontier.AlgebraicGeometry.Crystalline.AffineSite.Completed.Envelope
import TauCeti.Algebra.Regular.NatCast
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# The ordinary PD envelope and the envelope of the special fibre

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `C` be a diagonal chart with functions `R`. Its ordinary PD envelope `Dᵃ` over `A/I` has zero
divided powers on the base. The tensor-power envelope `Eᵃ` of the special fibre is taken over
`(S, pS, γ)` and its divided power ideal is the whole kernel of `Eᵃ → R/p`, which contains `p`.

We construct the divided power map `Dᵃ → Eᵃ` which extends reduction of coefficients. It is an
isomorphism modulo every power of `p`, and the inverse image of the ideal of `Eᵃ` is
`K + pDᵃ`, where `K` is the ideal of `Dᵃ`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening

open CategoryTheory AlgebraicGeometry Crystalline
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G)
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (algebraMap A B) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}

attribute [local instance] crystallineBaseFactPrime

/-- The evaluation of polynomials at the generators of the chart, for every vertex. -/
@[expose] def evaluation (C : DiagonalChart f) (n : ℕ) :
    MvPolynomial (Fin (n+1) × C.V) A₀ →+* Finite.sections C :=
  MvPolynomial.eval₂Hom (openScalars f C.U) (fun v => v.2.val)

theorem evaluation_surjective (C : DiagonalChart f) (n : ℕ) :
    Function.Surjective (evaluation C n) := by
  intro y
  obtain ⟨z, rfl⟩ := C.generates y
  exact ⟨MvPolynomial.rename (fun t => ((0 : Fin (n+1)), t)) z, MvPolynomial.eval₂Hom_rename _ _ _ _⟩

/-- The tensor-power envelope of the special fibre of the chart over `(S, pS, γ)`. -/
@[expose] def fibreEnvelope (C : DiagonalChart f) (n : ℕ) :=
  tensorPowerEnvelope (CrystallineFibre.situation N (Finite.fibre p N C))
    (CrystallineFibre.presentation N (Finite.fibre p N C) (Finite.chart N C)) n

variable (C : DiagonalChart f) (n : ℕ)

local notation "D" => DividedPowerEnvelope.object (DiagonalChart.pdEnvelope C n)
local notation "E" => DividedPowerEnvelope.object (fibreEnvelope p N C n)
local notation "W" => Finite.fibre p N C
local notation "s₀" => CrystallineFibre.situation N W
local notation "ε" => CrystallineFibre.presentation N W (Finite.chart N C)
local notation "ΔC" => CrystallineFibre.diagram N W (Finite.chart N C)

/-- The polynomial presentation of the special fibre is the reduction of the evaluation. -/
theorem fibrePresentation_map (x : MvPolynomial (Fin (n+1) × C.V) A₀) :
    tensorPowerPresentation s₀ ε n (MvPolynomial.map ρ x) =
      Ideal.Quotient.mk (pI (Finite.sections C)) (evaluation C n x) := by
  let l : MvPolynomial (Fin (n+1) × C.V) A₀ →+* Finite.sections C ⧸ pI (Finite.sections C) :=
    (tensorPowerPresentation s₀ ε n).toRingHom.comp (MvPolynomial.map ρ)
  let r := (Ideal.Quotient.mk (pI (Finite.sections C))).comp (evaluation C n)
  suffices l = r from RingHom.congr_fun this x
  apply MvPolynomial.ringHom_ext
  · intro b
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine (congrArg (tensorPowerPresentation s₀ ε n) (MvPolynomial.map_C _ _)).trans ?_
    refine ((tensorPowerPresentation s₀ ε n).commutes _).trans (((W).residue_coeff b).trans ?_)
    exact congrArg (Ideal.Quotient.mk (pI (Finite.sections C))) (MvPolynomial.eval₂Hom_C _ _ _).symm
  · intro i
    refine (congrArg (tensorPowerPresentation s₀ ε n) (MvPolynomial.map_X _ _)).trans ?_
    change (ε) (MvPolynomial.rename Prod.snd (MvPolynomial.X i)) = _
    erw [MvPolynomial.rename_X]
    exact (MvPolynomial.aeval_X (R := (s₀).A) (S₁ := (s₀).C)
      (fun t : C.V => Ideal.Quotient.mk (pI (Finite.sections C)) t.val) i.2).trans
      (congrArg (Ideal.Quotient.mk (pI (Finite.sections C)))
        (MvPolynomial.eval₂Hom_X' (openScalars f C.U) (fun z : Fin (n+1) × C.V => z.2.val) i).symm)

private theorem toFibre_exists : ∃ g : D →+* E,
    (D).dividedPowers.IsDPMorphism (E).dividedPowers g ∧
      g.comp (C.pdEnvelope n).algebraMap.toRingHom =
        (fibreEnvelope p N C n).algebraMap.toRingHom.comp (MvPolynomial.map ρ) := by
  refine envelope_lift_exists (C.pdEnvelope n) E _ ?_ ?_
  · refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
    refine (fibreEnvelope p N C n).algebraMap.ideal_comp (Ideal.mem_map_of_mem _ ?_)
    change tensorPowerPresentation s₀ ε n (MvPolynomial.map ρ x) = 0
    refine (fibrePresentation_map p N C n x).trans ?_
    exact (congrArg _ (show evaluation C n x = 0 from hx)).trans (map_zero _)
  · refine DividedPowers.IsDPMorphism.on_span _ _ (Ideal.span_empty (α := A₀)).symm ?_ ?_
    · intro x hx
      exact hx.elim
    · intro k x hx
      exact hx.elim

/-- The divided power map from the ordinary envelope over `A/I` to the envelope of the special
fibre over `S`, extending reduction of coefficients. -/
def toFibre : D →+* E := (toFibre_exists p N C n).choose

/-- It respects divided powers. -/
theorem toFibre_isDPMorphism : (D).dividedPowers.IsDPMorphism (E).dividedPowers (toFibre p N C n) :=
  (toFibre_exists p N C n).choose_spec.1

/-- It is reduction of coefficients on polynomials. -/
theorem toFibre_polynomial (x : MvPolynomial (Fin (n+1) × C.V) A₀) :
    toFibre p N C n ((C.pdEnvelope n).algebraMap.toRingHom x) =
      (fibreEnvelope p N C n).algebraMap.toRingHom (MvPolynomial.map ρ x) :=
  RingHom.congr_fun (toFibre_exists p N C n).choose_spec.2 x

/-- On scalars it is the structural map of the envelope over `S`. -/
theorem toFibre_scalar (b : A₀) :
    toFibre p N C n ((C.pdEnvelope n).structureMap.toRingHom b) =
      (fibreEnvelope p N C n).structureMap.toRingHom (ρ b) := by
  rw [← (C.pdEnvelope n).algebraMap_comp]
  refine (toFibre_polynomial p N C n (MvPolynomial.C b)).trans ?_
  refine (congrArg _ (MvPolynomial.map_C _ _)).trans ?_
  exact RingHom.congr_fun (fibreEnvelope p N C n).algebraMap_comp (ρ b)

section Precision

/-- The completion of the envelope of the special fibre. -/
local notation "compl" => algebraMap E (AdicCompletion (pI E) E)

/-- After completion the map to the envelope of the special fibre is `Finite.toEnvelope`. -/
theorem completion_toFibre (x : D) :
    (compl (toFibre p N C n x) : (ΔC).obj (SimplexCategory.mk n)) = toEnvelope p N C n x := by
  let l : D →+* (ΔC).obj (SimplexCategory.mk n) := RingHom.comp compl (toFibre p N C n)
  let r : D →+* (ΔC).obj (SimplexCategory.mk n) := toEnvelope p N C n
  have h : l.comp (C.pdEnvelope n).algebraMap.toRingHom =
      r.comp (C.pdEnvelope n).algebraMap.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro b
      have hb := RingHom.congr_fun (C.pdEnvelope n).algebraMap_comp b
      refine (congrArg l hb).trans (Eq.trans ?_ (congrArg r hb).symm)
      exact (congrArg compl (toFibre_scalar p N C n b)).trans (toEnvelope_scalar p N C n b).symm
    · intro i
      refine (congrArg compl ((toFibre_polynomial p N C n (MvPolynomial.X i)).trans
        (congrArg _ (MvPolynomial.map_X _ _)))).trans ?_
      exact (toEnvelope_variable p N C n i).symm
  obtain ⟨k, hk, z, hz⟩ := crystallineEnvelope_multiple (C.pdEnvelope n) x
  have ht : IsSMulRegular ((ΔC).obj (SimplexCategory.mk n)) (k : S) := by
    have hp := (isSMulRegular_algebraMap_iff ((ΔC).obj (SimplexCategory.mk n))).mpr
      (terms p N C (SimplexCategory.mk n)).2
    rw [map_natCast] at hp
    rw [← isSMulRegular_algebraMap_iff ((ΔC).obj (SimplexCategory.mk n)), map_natCast]
    refine hp.natCast_of_coprime_isUnit (fun t hcop => ?_) hk
    rw [← map_natCast (algebraMap S ((ΔC).obj (SimplexCategory.mk n)))]
    exact (crystallineBase_isUnit p N t hcop).map _
  apply ht
  change (k : S) • l x = (k : S) • r x
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  refine (map_nsmul l k x).symm.trans (Eq.trans ?_ (map_nsmul r k x))
  exact (congrArg l hz.symm).trans ((RingHom.congr_fun h z).trans (congrArg r hz))

theorem prime_mem_fibre : (p.val : E) ∈ (E).ideal := by
  have h := (fibreEnvelope p N C n).structureMap.ideal_comp
    (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self (p.val : S)))
  exact (map_natCast (fibreEnvelope p N C n).structureMap.toRingHom p.val) ▸ h

/-- On multiples of `p` the divided powers of the envelope come from the base `S`. -/
theorem fibre_dpow_prime (k : ℕ) : (E).dividedPowers.dpow k (p.val : E) =
    (fibreEnvelope p N C n).structureMap.toRingHom ((W).powers.dpow k (p.val : S)) := by
  have h := (fibreEnvelope p N C n).structureMap.dpow_comp (n := k) (p.val : S)
    (Ideal.mem_span_singleton_self (p.val : S))
  refine Eq.trans ?_ h
  exact congrArg ((E).dividedPowers.dpow k)
    (map_natCast (fibreEnvelope p N C n).structureMap.toRingHom p.val).symm

/-- Every positive power of `p` is a divided power level of the envelope of the special fibre. -/
theorem fibre_level (m : ℕ) : IsPAdicLevel (E).ideal (E).dividedPowers p.val (m+1) := by
  refine level_succ (E).dividedPowers p.val (prime_mem_fibre p N C n) (fun k hk => ?_) m
  rw [fibre_dpow_prime]
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp
    ((W).powers.dpow_mem hk (Ideal.mem_span_singleton_self (p.val : S)))
  let t := (fibreEnvelope p N C n).structureMap.toRingHom
  refine Ideal.mem_span_singleton.mpr ⟨t a, (congrArg t ha).trans ?_⟩
  exact (map_mul t _ _).trans (congrArg (· * t a) (map_natCast t p.val))

theorem toFibre_le (m : ℕ) : pI D ^ m ≤ (pI E ^ m).comap (toFibre p N C n) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast]

/-- The two envelopes agree modulo each power of `p`. -/
theorem toFibre_bijective (m : ℕ) : Function.Bijective
    (Ideal.quotientMap (pI E ^ m) (toFibre p N C n) (toFibre_le p N C n m)) := by
  let L := (pI E).map compl
  have hL : pI (AdicCompletion (pI E) E) ^ m = L ^ m := by
    dsimp only [L]
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hj : pI E ^ m ≤ (L ^ m).comap compl := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  have hc := AdicCompletion.quotientMap_algebraMap_bijective
    (I := pI E) (Submodule.fg_span_singleton _) m (H := hj)
  let c := Ideal.quotientMap (L ^ m) compl hj
  obtain ⟨e, he⟩ := quotient_equiv p N C n m
  let d := Ideal.quotEquivOfEq hL
  let t := Ideal.quotientMap (pI E ^ m) (toFibre p N C n) (toFibre_le p N C n m)
  have h : (c : _ → _) ∘ t = d ∘ e := by
    funext z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine Eq.trans ?_ (congrArg d (he x)).symm
    exact congrArg (Ideal.Quotient.mk (L ^ m)) (completion_toFibre p N C n x)
  exact (Function.Bijective.of_comp_iff' (f := c) hc t).mp (h ▸ d.bijective.comp e.bijective)

end Precision

section Residue

/-- The augmentation of the ordinary PD envelope, with values in the functions on the chart. -/
theorem augmentation_exists : ∃ g : D →+* Finite.sections C, RingHom.ker g = (D).ideal ∧
    g.comp (C.pdEnvelope n).algebraMap.toRingHom = evaluation C n := by
  let e : ((D : Type u) ⧸ (D).ideal) ≃+*
      (MvPolynomial (Fin (n+1) × C.V) A₀ ⧸ RingHom.ker (evaluation C n)) :=
    (envelopeQuotientEquiv _ _ _ (C.pdEnvelope n)).val
  let q := RingHom.quotientKerEquivOfSurjective (evaluation_surjective C n)
  refine ⟨((q.toRingHom.comp e.toRingHom).comp (Ideal.Quotient.mk (D).ideal)), ?_, ?_⟩
  · ext x
    rw [RingHom.mem_ker]
    change q (e (Ideal.Quotient.mk _ x)) = 0 ↔ _
    rw [map_eq_zero_iff q q.injective, map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]
  · refine RingHom.ext fun x => ?_
    exact (congrArg q ((envelopeQuotientEquiv _ _ _ (C.pdEnvelope n)).property x)).trans
      (RingHom.quotientKerEquivOfSurjective_apply_mk (evaluation_surjective C n) x)

/-- The augmentation of the ordinary PD envelope. Its kernel is the divided power ideal. -/
def augmentation : D →+* Finite.sections C := (augmentation_exists C n).choose

theorem ker_augmentation : RingHom.ker (augmentation C n) = (D).ideal :=
  (augmentation_exists C n).choose_spec.1

theorem augmentation_eq_zero_iff {x : D} : augmentation C n x = 0 ↔ x ∈ (D).ideal :=
  (ker_augmentation C n) ▸ RingHom.mem_ker.symm

/-- The augmentation evaluates polynomials at the generators. -/
theorem augmentation_polynomial (x : MvPolynomial (Fin (n+1) × C.V) A₀) :
    augmentation C n ((C.pdEnvelope n).algebraMap.toRingHom x) = evaluation C n x :=
  RingHom.congr_fun (augmentation_exists C n).choose_spec.2 x

theorem augmentation_surjective : Function.Surjective (augmentation C n) := by
  intro y
  obtain ⟨x, rfl⟩ := evaluation_surjective C n y
  exact ⟨_, augmentation_polynomial C n x⟩

/-- Each element of the envelope is a polynomial up to the divided power ideal. -/
theorem polynomial_add_ideal (x : D) : ∃ z : MvPolynomial (Fin (n+1) × C.V) A₀,
    x - (C.pdEnvelope n).algebraMap.toRingHom z ∈ (D).ideal := by
  obtain ⟨z, hz⟩ := evaluation_surjective C n (augmentation C n x)
  refine ⟨z, ?_⟩
  rw [← augmentation_eq_zero_iff, map_sub, augmentation_polynomial, hz, sub_self]

/-- The inverse image of the divided power ideal of the special fibre is `K + pD`. -/
theorem comap_toFibre : (E).ideal.comap (toFibre p N C n) ≤ (D).ideal ⊔ pI D := by
  intro x hx
  obtain ⟨z, hz⟩ := polynomial_add_ideal C n x
  let g := (fibreEnvelope p N C n).algebraMap.toRingHom
  have h₁ : toFibre p N C n ((C.pdEnvelope n).algebraMap.toRingHom z) ∈ (E).ideal := by
    have h := (E).ideal.sub_mem hx
      ((toFibre_isDPMorphism p N C n).ideal_comp (Ideal.mem_map_of_mem _ hz))
    rwa [map_sub, sub_sub_cancel] at h
  rw [toFibre_polynomial] at h₁
  have h₂ : tensorPowerPresentation s₀ ε n (MvPolynomial.map ρ z) = 0 := by
    let e := envelopeQuotientEquiv _ _ _ (fibreEnvelope p N C n)
    have h := (e.property (MvPolynomial.map ρ z)).symm.trans
      ((congrArg e.val (Ideal.Quotient.eq_zero_iff_mem.mpr h₁)).trans (map_zero e.val))
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  rw [fibrePresentation_map] at h₂
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h₂)
  obtain ⟨w, rfl⟩ := augmentation_surjective C n y
  have h₃ : (C.pdEnvelope n).algebraMap.toRingHom z - p.val * w ∈ (D).ideal := by
    rw [← augmentation_eq_zero_iff, map_sub, augmentation_polynomial, hy, map_mul,
      map_natCast, sub_self]
  have h₄ : _ ∈ (D).ideal ⊔ pI D := Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.add_mem _ hz h₃))
    (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨w, rfl⟩))
  have e₀ : x - (C.pdEnvelope n).algebraMap.toRingHom z +
      ((C.pdEnvelope n).algebraMap.toRingHom z - p.val * w) + p.val * w = x := by ring
  rwa [e₀] at h₄

end Residue

end Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening
