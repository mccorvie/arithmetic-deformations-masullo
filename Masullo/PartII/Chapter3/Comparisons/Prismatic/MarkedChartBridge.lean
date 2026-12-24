module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCupUncompleted
public import Masullo.PartII.Chapter2.Globalisation.Restriction

import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedChartBridge_Imports

/-!
# Bridge from uncompleted marked charts to `PrimeComparison.MarkedDiagram` (A1b)

Complete, Lemma II.3.7.1.1, p. 201 (TeX 16635–16644) and Theorem II.3.7.1.2, pp. 202–204
(TeX 16697–16762).

Transports every affine étale chart `v : Chart f` of a smooth `A₀`-scheme to a
`PrimeComparison.Chart L.prism (etaleAlgebra f v.U)` over the completed base `L := jointOfBridge N`,
and relates the cosimplicial slice `a ↦ (markedCharts f N k p L).test.obj (v, a)` to an
`IsAdamsDiagonal` `MarkedDiagram N' (chartOverHat v) p`, compatibly with `algebras`, `δ`, `mark`,
and the designated generator lifts `D.lift` / `poly`.
-/

noncomputable section

namespace Masullo.ADIV.PrimeComparison.Prismatic

open AlgebraicGeometry CategoryTheory
open Masullo.PartII.Chapter2 (etaleAlgebra)
open Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimeComparison
open Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.PrimeComparison.Uncompleted (jointOfBridge residueAlgebra)

universe u

public section ChartBridge

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime]

/-- Paper: Complete Definition II.1.6.1.1, p. 155; Lemma II.3.7.1.1, p. 201 (TeX 16635–16644);
Theorem II.3.7.1.2, pp. 202–204 (TeX 16697–16762). Every affine étale chart
`v : Masullo.PartII.Chapter2.Chart f` yields a `PrimeComparison.Chart` over the completed prism
`(jointOfBridge N).prism` on the coordinate ring `etaleAlgebra f v.U` with the exact same
generating set `v.V`. -/
theorem chartOverHat_exists [Smooth f] (v : Masullo.PartII.Chapter2.Chart f) :
    let L := jointOfBridge N
    letI : Algebra (AdicCompletion G.I A ⧸ L.prism.I) (etaleAlgebra f v.U) :=
      residueAlgebra N (etaleAlgebra f v.U)
    ∃ c : PrimeComparison.Chart L.prism (etaleAlgebra f v.U), c.generators = v.V := by
  intro L
  let inst : Algebra (AdicCompletion G.I A ⧸ L.prism.I) (etaleAlgebra f v.U) :=
    residueAlgebra N (etaleAlgebra f v.U)
  let e := CompletionBridge.completedSpecialFibreEquiv N
  have hs : (algebraMap (A ⧸ G.I) (etaleAlgebra f v.U)).Smooth :=
    Masullo.PartII.Chapter2.etaleAlgebra_smooth f v.U
  have hs' : Algebra.Smooth (AdicCompletion G.I A ⧸ L.prism.I) (etaleAlgebra f v.U) :=
    (RingHom.Smooth.of_bijective (f := e.toRingHom) e.bijective).comp hs
  refine chart_exists L.normalization hs' v.V ?_
  let V : Finset (etaleAlgebra f v.U) := v.V
  rw [← Subtype.range_val (s := (V : Set (etaleAlgebra f v.U))),
    Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
  intro y
  obtain ⟨x, hx⟩ := v.generates y
  refine ⟨MvPolynomial.map e.symm.toRingHom x, ?_⟩
  let b := algebraMap (AdicCompletion G.I A ⧸ L.prism.I) (etaleAlgebra f v.U)
  have hb : b.comp e.symm.toRingHom = Masullo.PartII.Chapter2.chartScalars f v.U :=
    RingHom.ext fun a => congrArg (algebraMap (A ⧸ G.I) (etaleAlgebra f v.U))
      (e.apply_symm_apply a)
  exact (MvPolynomial.eval₂Hom_map_hom e.symm.toRingHom
    (Subtype.val : v.V → v.U.left.unop) b x).trans
    ((congrArg (fun t => MvPolynomial.eval₂Hom t (Subtype.val : v.V → v.U.left.unop) x)
      hb).trans hx)

end ChartBridge

section Fractions

open AllOrders

-- Both localizations invert the same elements, even when their chosen generators differ.
private theorem locEquiv {R : Type u} [CommRing R] (S T : Submonoid R)
    (hs : ∀ s : S, IsUnit (algebraMap R (Localization T) s.val))
    (ht : ∀ t : T, IsUnit (algebraMap R (Localization S) t.val)) :
    Nonempty (Localization S ≃ₐ[R] Localization T) := by
  let g : Localization S →ₐ[R] Localization T :=
    IsLocalization.liftAlgHom (M := S) (f := Algebra.ofId R _) hs
  let h : Localization T →ₐ[R] Localization S :=
    IsLocalization.liftAlgHom (M := T) (f := Algebra.ofId R _) ht
  have hg : h.comp g = AlgHom.id R _ := by
    apply IsLocalization.algHom_ext S
    exact AlgHom.ext fun x => (congrArg h (g.commutes x)).trans (h.commutes x)
  have gh : g.comp h = AlgHom.id R _ := by
    apply IsLocalization.algHom_ext T
    exact AlgHom.ext fun x => (congrArg g (h.commutes x)).trans (g.commutes x)
  exact ⟨AlgEquiv.ofAlgHom g h gh hg⟩

variable {S : Type u} [CommRing S] {G₁ : AllOrders.Prism S} {G₂ : GlobalPrism S}
  (M : Normalized G₁) (Q : Normalization G₂) (σ : Type u)

local notation "P" => MvPolynomial σ S
local notation "W(" p ")" => Algebra.algebraMapSubmonoid P (M.primeDenoms p)
local notation "W₀" => Algebra.algebraMapSubmonoid P M.denoms
local notation "V(" p ")" => Q.primeDenoms P p
local notation "V₀" => Q.allDenoms P

private theorem primeLoc (hd : ∀ (p : Nat.Primes) (j : ℕ), Ideal.span {M.d (p.val ^ (j+1))} =
    Ideal.span {Q.denom p j}) (p : Nat.Primes) :
    Nonempty (Localization W(p) ≃ₐ[P] Localization V(p)) := by
  apply locEquiv
  · rintro ⟨_, a, ha, rfl⟩
    let g := (algebraMap P (Localization V(p))).comp (algebraMap S P)
    have h : M.primeDenoms p ≤ (IsUnit.submonoid _).comap g := by
      apply Submonoid.closure_le.mpr
      rintro _ (rfl | ⟨j,rfl⟩)
      · change IsUnit (g _)
        rw [RingHom.comp_apply, map_natCast]
        exact IsLocalization.map_units _ (⟨_, (le_sup_left : Submonoid.powers _ ≤ V(p))
          (Submonoid.mem_powers _)⟩ : V(p))
      · have hdiv : M.d (p.val ^ (j+1)) ∣ Q.denom p j := by
          rw [← Ideal.mem_span_singleton, hd]
          exact Ideal.mem_span_singleton_self _
        exact isUnit_of_dvd_unit (map_dvd g hdiv) (IsLocalization.map_units _
          (⟨_, (le_sup_right : Submonoid.closure _ ≤ V(p)) (Submonoid.subset_closure ⟨j, rfl⟩)⟩ : V(p)))
    exact h ha
  · let g := algebraMap P (Localization W(p))
    have h : V(p) ≤ (IsUnit.submonoid _).comap g := by
      refine sup_le (Submonoid.powers_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
      · exact IsLocalization.map_units _ (⟨_, (p.val : S), Submonoid.subset_closure
          (Or.inl rfl), map_natCast _ _⟩ : W(p))
      rintro _ ⟨j,rfl⟩
      have hdiv : Q.denom p j ∣ M.d (p.val ^ (j+1)) := by
        rw [← Ideal.mem_span_singleton, ← hd]
        exact Ideal.mem_span_singleton_self _
      exact isUnit_of_dvd_unit (map_dvd g (map_dvd (algebraMap S P) hdiv))
        (IsLocalization.map_units _ (⟨_, _, Submonoid.subset_closure
          (Or.inr ⟨j,rfl⟩), rfl⟩ : W(p)))
    exact fun t => h t.property

open scoped nonZeroDivisors

-- At mixed orders the generator is 1 modulo I, hence already a unit.
private theorem globalLoc [IsAdicComplete G₁.I S]
    (hd : ∀ (p : Nat.Primes) (j : ℕ), Ideal.span {M.d (p.val ^ (j+1))} =
      Ideal.span {Q.denom p j}) : Nonempty (Localization W₀ ≃ₐ[P] Localization V₀) := by
  apply locEquiv
  · rintro ⟨_, a, ha, rfl⟩
    let g := (algebraMap P (Localization V₀)).comp (algebraMap S P)
    have h : M.denoms ≤ (IsUnit.submonoid _).comap g := by
      apply Submonoid.closure_le.mpr
      rintro _ (⟨k,hk,rfl⟩ | ⟨n,hn,rfl⟩)
      · exact IsLocalization.map_units _ (⟨_, _, (le_sup_left : _ ≤ Q.denoms)
          ⟨k, mem_nonZeroDivisors_of_ne_zero hk, rfl⟩, rfl⟩ : V₀)
      by_cases ht : IsPrimePow n
      · obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff n).mp ht
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
        let q : Nat.Primes := ⟨p,hp⟩
        have hdiv : M.d (q.val ^ (j+1)) ∣ Q.denom q j := by
          rw [← Ideal.mem_span_singleton, hd]
          exact Ideal.mem_span_singleton_self _
        exact isUnit_of_dvd_unit (map_dvd g hdiv) (IsLocalization.map_units _
          (⟨_, _, (le_sup_right : Submonoid.closure _ ≤ Q.denoms)
            (Submonoid.subset_closure ⟨(q,j),rfl⟩),rfl⟩ : V₀))
      exact (Ideal.isUnit_of_sub_one_mem_jacobson _ (IsAdicComplete.le_jacobson G₁.I
        (Ideal.Quotient.eq.mp ((M.residue_mixed n ⟨hn,ht⟩).trans (map_one _).symm)))).map g
    exact h ha
  · let g := (algebraMap P (Localization W₀)).comp (algebraMap S P)
    have h : Q.denoms ≤ (IsUnit.submonoid _).comap g := by
      refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
      · rintro _ ⟨z,hz,rfl⟩
        exact IsLocalization.map_units _ (⟨_, _, Submonoid.subset_closure
          (Or.inl ⟨z, nonZeroDivisors.ne_zero hz, rfl⟩), rfl⟩ : W₀)
      rintro _ ⟨⟨p,j⟩,rfl⟩
      have hdiv : Q.denom p j ∣ M.d (p.val ^ (j+1)) := by
        rw [← Ideal.mem_span_singleton, ← hd]
        exact Ideal.mem_span_singleton_self _
      exact isUnit_of_dvd_unit (map_dvd g hdiv) (IsLocalization.map_units _
        (⟨_, _, Submonoid.subset_closure
          (Or.inr ⟨_, Nat.one_lt_pow j.succ_ne_zero p.property.one_lt,rfl⟩), rfl⟩ : W₀))
    rintro ⟨_,a,ha,rfl⟩
    exact h ha

variable (p : Nat.Primes)

private theorem chartPrime (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩
attribute [local instance] chartPrime

-- Clear dₚ to compare fractions and cancel p to compare the two δ-operations.
private theorem primeTransport (L : LambdaAlgebra G₂ P) (e : Localization W(p) ≃ₐ[P] Localization V(p))
    (hd : M.d p.val = Q.d p)
    (hφ : ∀ x : P, polyPsi G₁ σ p.val p.property.ne_zero x = L.lambda.adams p.val x) :
    (∀ x : P, e (primeFraction M σ p x) = Q.fraction L p x) ∧
    ∀ z, e (primeDelta M σ p z) = (Q.localizedDelta L p).delta (e z) := by
  let := Q.localizedDelta L p
  have h (x : P) : TauCeti.DeltaRing.frobenius p.val (Localization V(p))
      (algebraMap P _ x) = algebraMap P _ (L.lambda.adams p.val x) := by
    rw [TauCeti.DeltaRing.frobenius_apply]
    exact ((Q.existsUnique_localizedDelta L p).exists.choose_spec x).symm
  have he : e.toRingHom.comp (primePhi M σ p) =
      (TauCeti.DeltaRing.frobenius p.val _).comp e.toRingHom := by
    apply IsLocalization.ringHom_ext W(p)
    refine RingHom.ext fun x => ?_
    change e (primePhi M σ p (algebraMap P _ x)) =
      TauCeti.DeltaRing.frobenius p.val _ (e (algebraMap P _ x))
    rw [primePhi_algebraMap, e.commutes, e.commutes, h, hφ]
  constructor
  · intro x
    have hu := (IsLocalization.map_units (Localization W(p))
      (⟨_, primeDenom_mem M σ p⟩ : W(p))).map e
    change IsUnit (e (algebraMap P _ (algebraMap S P (M.d p.val)))) at hu
    apply hu.isRegular.left
    dsimp only
    rw [← map_mul, mul_primeFraction, e.commutes, e.commutes, hd, hφ,
      Normalization.fraction, Localization.mk_eq_mk']
    exact (IsLocalization.mk'_spec' _ _ _).symm
  · intro z
    have hu : IsUnit (p.val : Localization V(p)) := by
      rw [← map_natCast (algebraMap P (Localization V(p)))]
      exact IsLocalization.map_units _ (⟨_, (le_sup_left : Submonoid.powers _ ≤ V(p))
        (Submonoid.mem_powers _)⟩ : V(p))
    have hf := RingHom.congr_fun he z
    change e (primePhi M σ p z) = TauCeti.DeltaRing.frobenius p.val _ (e z) at hf
    rw [primePhi_eq, map_add, map_pow, map_mul, map_natCast,
      TauCeti.DeltaRing.frobenius_apply] at hf
    exact hu.isRegular.left (add_left_cancel hf)

private theorem primeSubalgebra (L : LambdaAlgebra G₂ P) (K : Ideal P)
    (e : Localization W(p) ≃ₐ[P] Localization V(p))
    (hd : M.d p.val = Q.d p)
    (hφ : ∀ x : P, polyPsi G₁ σ p.val p.property.ne_zero x = L.lambda.adams p.val x) :
    (primeFractions M σ p K).map e.toAlgHom = Q.primeFractions L K p := by
  obtain ⟨hf,hδ⟩ := primeTransport M Q σ p L e hd hφ
  rw [primeFractions, Normalization.primeFractions]
  apply le_antisymm
  · refine le_sInf fun B ⟨hB,hB'⟩ => ?_
    rw [Subalgebra.map_le]
    refine sInf_le ⟨fun x hx => ?_, fun z hz => ?_⟩
    · rw [Subalgebra.mem_comap, AlgEquiv.toAlgHom_apply, hf]
      exact hB x hx
    · rw [Subalgebra.mem_comap, AlgEquiv.toAlgHom_apply, hδ]
      exact hB' _ hz
  · apply sInf_le
    constructor
    · intro x hx
      exact ⟨_, Algebra.mem_sInf.mpr fun _ h => h.1 x hx, hf x⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨_, Algebra.mem_sInf.mpr fun B h => h.2 z ((sInf_le h) hz), hδ z⟩

private theorem fractionEquiv (L : LambdaAlgebra G₂ P) [IsAdicComplete G₁.I S]
    (hd : ∀ (p : Nat.Primes) (j : ℕ), Ideal.span {M.d (p.val ^ (j+1))} =
      Ideal.span {Q.denom p j})
    (hd₀ : ∀ p : Nat.Primes, M.d p.val = Q.d p)
    (hφ : ∀ (p : Nat.Primes) (x : P), polyPsi G₁ σ p.val p.property.ne_zero x =
      L.lambda.adams p.val x) (K : Ideal P) :
    Nonempty (fractions M σ K ≃ₐ[P] Q.fractions L K) := by
  obtain ⟨e⟩ := globalLoc M Q σ hd
  refine ⟨(e.subalgebraMap _).trans (Subalgebra.equivOfEq _ _ ?_)⟩
  rw [fractions, Normalization.fractions, AlgHom.map_adjoin, Set.image_iUnion]
  apply congrArg (Algebra.adjoin P)
  refine congrArg Set.iUnion (funext fun q => ?_)
  obtain ⟨w⟩ := primeLoc M Q σ hd q
  have hc : e.toRingHom.comp (primeInclude M σ q).toRingHom =
      (Q.includeLocalization q).comp w.toRingHom := by
    apply IsLocalization.ringHom_ext W(q)
    refine RingHom.ext fun x => ?_
    change e (primeInclude M σ q (algebraMap P _ x)) = Q.includeLocalization q (w (algebraMap P _ x))
    rw [AlgHom.commutes, e.commutes, w.commutes]
    exact (IsLocalization.map_eq (g := RingHom.id P) (Q.primeDenoms_le q) x).symm
  rw [← primeSubalgebra M Q σ q L K w (hd₀ q) (hφ q), Subalgebra.coe_map,
    Set.image_image, Set.image_image]
  exact congrArg (fun g => g '' (primeFractions M σ q K : Set _))
    (funext fun z => RingHom.congr_fun hc z)

end Fractions

section Completion

-- A comparison modulo I descends to any larger extended ideal.
private theorem enlargeIdeal {R T : Type u} [CommRing R] [CommRing T] (g : R →+* T)
    {I K : Ideal R} {I' K' : Ideal T} (h : I ≤ K) (h' : I' ≤ K')
    (hK : K.map g = K') (e : R ⧸ I ≃+* T ⧸ I')
    (he : ∀ x, e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (g x)) (hk : K ≤ K'.comap g) :
    Function.Bijective (Ideal.quotientMap K' g hk) := by
  let t := ((Ideal.Quotient.factor h).comp e.symm.toRingHom).comp (Ideal.Quotient.mk I')
  have ht (x : R) : t (g x) = Ideal.Quotient.mk K x := by
    dsimp only [t, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← he, e.symm_apply_apply, Ideal.Quotient.factor_mk]
  have hker : K' ≤ RingHom.ker t := by
    rw [← hK, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, ht, Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact (ht x).symm.trans (hker (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  · intro z
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨w,hw⟩ := e.surjective (Ideal.Quotient.mk _ y)
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective w
    exact ⟨Ideal.Quotient.mk _ x, congrArg (Ideal.Quotient.factor h') ((he x).symm.trans hw)⟩

private theorem completeEquiv {R T : Type u} [CommRing R] [CommRing T]
    (e : R ≃+* T) {I : Ideal R} {J : Ideal T} (h : I.map e.toRingHom = J) :
    ∃ w : AdicCompletion I R ≃+* AdicCompletion J T, ∀ x,
      w (algebraMap R _ x) = algebraMap T _ (e x) := by
  let g := e.toRingHom.toIntAlgHom
  have ht : I ≤ J.comap g := Ideal.map_le_iff_le_comap.mp h.le
  let w := RingEquiv.ofBijective _ (AdicCompletion.mapₐ_bijective g ht fun n =>
    (Ideal.quotientEquiv (I ^ n) (J ^ n) e
      (by rw [Ideal.map_pow]; exact congrArg (· ^ n) h.symm)).bijective)
  exact ⟨w, fun x => AdicCompletion.mapₐ_of g ht x⟩

open AllOrders
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {R : Type u} [CommRing R]
  [Algebra (A ⧸ G.I) R] {σ : Type u} (U : Presentation G R σ)
  (N : Normalized G) (k : Choice) (p : Nat.Primes)

local notation "Â" => AdicCompletion G.I A
local notation "F" => adams N σ k U.K
local notation "E" => U.adicEnvelope N
local notation "H" => Ideal.span {(p.val : A)} ⊔ G.I
local notation "HF" => Ideal.map (algebraMap A F) (H)
local notation "HE" => Ideal.map (algebraMap A E) (H)

-- Apply the finite comparison modulo I^(n+1) to (p,I)^n, including n = 0.
private theorem jointEquiv :
    ∃ w : AdicCompletion HF F ≃+* AdicCompletion HE E, ∀ x,
      w (algebraMap F _ x) = algebraMap E _ (U.toAdicEnvelope N k x) := by
  let g := U.toAdicEnvelope N k
  have hg : (HF).map g.toRingHom = HE := by
    rw [Ideal.map_map]
    exact congrArg (Ideal.map · (H)) g.comp_algebraMap
  have hle : HF ≤ (HE).comap g := Ideal.map_le_iff_le_comap.mp hg.le
  refine ⟨RingEquiv.ofBijective _ (AdicCompletion.mapₐ_bijective g hle ?_),
    fun x => AdicCompletion.mapₐ_of g hle x⟩
  intro n
  let m : ℕ+ := ⟨n+1, Nat.succ_pos _⟩
  have := U.isIso_adicModPowMap N k m
  let e := CommAlgCat.algEquivOfIso (asIso (CommAlgCat.ofHom (U.adicModPowMap N k m)))
  have hpow : G.I ^ m.val ≤ (H) ^ n :=
    (Ideal.pow_le_pow_right (Nat.le_succ n)).trans (Ideal.pow_right_mono le_sup_right n)
  refine enlargeIdeal g.toRingHom (I := (G.I ^ m.val).map (algebraMap A F))
      (I' := (G.I ^ m.val).map (algebraMap A E)) ?_ ?_ ?_ e.toRingEquiv (U.adicModPowMap_mk N k m)
      ((Ideal.pow_right_mono hle n).trans (Ideal.le_comap_pow _ n))
  · rw [← Ideal.map_pow]
    exact Ideal.map_mono hpow
  · rw [← Ideal.map_pow]
    exact Ideal.map_mono hpow
  · rw [Ideal.map_pow, hg]

end Completion

section Base

open AllOrders CompletionBridge

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : Normalized G)
local notation "Â" => AdicCompletion G.I A
local notation "ι" => algebraMap A Â
local notation "G₁" => N.adicBase.prism
local notation "G₂" => completedGlobalPrism N
local notation "M" => N.adicBase.normalization
local notation "Q" => completedNormalization N

-- The two constructions of the completed prism extend the same operations on A.
private theorem samePhi (p : Nat.Primes) : (G₁).psi p.val p.property.ne_zero = (G₂).phi p := by
  have := completed_isAdicComplete N
  have h₁ := (M).psi_I p.val p.property.ne_zero
  have h₂ := (Q).adams_I _ p.property.ne_zero
  rw [N.adicBase.ideal_eq] at h₁
  apply AdicCompletion.ringHom_ext (J := G.I.map ι) G.locallyPrincipal.fg
    (Ideal.map_le_iff_le_comap.mp h₁) (Ideal.map_le_iff_le_comap.mp h₂)
  exact RingHom.ext fun x => (N.adicBase.psi_apply _ p.property.ne_zero x).trans
    (completed_psi_of N _ p.property.ne_zero x).symm

private theorem sameDenom (p : Nat.Primes) (j : ℕ) :
    Ideal.span {(M).d (p.val ^ (j+1))} = Ideal.span {(Q).denom p j} := by
  rw [(M).generates _ (Nat.one_lt_pow j.succ_ne_zero p.property.one_lt),
    ← (M).span_adamsDenom, Normalized.adamsDenom_def, samePhi N p,
    N.adicBase.denom_eq _ p.property.one_lt]
  rfl

variable {σ : Type u}
local notation "P" => MvPolynomial σ Â

private theorem samePsi (L : LambdaAlgebra G₂ P)
    (hX : ∀ (q : Nat.Primes) (i : σ), L.lambda.adams q.val (MvPolynomial.X i) =
      MvPolynomial.X i ^ q.val) (q : Nat.Primes) (x : P) :
    polyPsi G₁ σ q.val q.property.ne_zero x = L.lambda.adams q.val x := by
  let t : TauCeti.PreLambdaHom (completedGlobalPrism N).lambda L.lambda :=
    { toRingHom := algebraMap Â P, map_lambda' := fun n y => (L.map_lambda n y).symm }
  rw [← L.special.coe_adamsRingHom q.property.ne_zero]
  refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_) x
  · rw [L.special.coe_adamsRingHom, ← MvPolynomial.algebraMap_eq, polyPsi_C,
      samePhi N q, GlobalPrism.phi, TauCeti.PreLambdaStructure.IsSpecial.coe_adamsRingHom]
    exact t.map_adams q.val a
  · rw [L.special.coe_adamsRingHom, polyPsi_X, hX]

variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] (U : Presentation G R σ)

local notation "P₀" => MvPolynomial σ A
local notation "F₁" => U.adicAdams N Choice.primePower
local notation "E₁" => U.adicEnvelope N
local notation "ιP" => Presentation.adicPolynomialMap G σ

-- Lift the reduction of a polynomial over Â to one over A. Their difference
-- has coefficients in IÂ and thus lies in both diagonal ideals.
private theorem kernelBaseChange (ε : P →+* R)
    (hε : ∀ x, ε (ιP x) = U.eval x) (hI : (G₂).I.map (algebraMap Â P) ≤ RingHom.ker ε) :
    U.adicKernel = RingHom.ker ε := by
  have hle : U.adicKernel ≤ RingHom.ker ε := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
    exact (hε x).trans hx
  have hb : (G₂).I.map (algebraMap Â P) ≤ U.adicKernel := by
    refine le_trans ?_ (Ideal.map_mono (f := (ιP).toRingHom) U.base_le_K)
    rw [completedGlobalPrism_I, Ideal.map_map, Ideal.map_map]
    exact le_of_eq (congrArg (Ideal.map · G.I) (RingHom.ext fun a =>
      (MvPolynomial.map_C ι a).symm))
  let q := MvPolynomial.map (σ := σ) (AdicCompletion.evalOneₐ G.I).toRingHom
  have hq : RingHom.ker q = (G₂).I.map (algebraMap Â P) := by
    rw [MvPolynomial.ker_map, AdicCompletion.ker_evalOneₐ_eq_map G.I G.locallyPrincipal.fg]
    rfl
  refine le_antisymm hle fun x hx => ?_
  obtain ⟨y,hy⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk G.I)
    Ideal.Quotient.mk_surjective (q x)
  have hy' : q (ιP y) = q x := by
    change MvPolynomial.map (AdicCompletion.evalOneₐ G.I).toRingHom
      (MvPolynomial.map ι y) = q x
    rw [MvPolynomial.map_map]
    exact hy
  have ht : x - ιP y ∈ (G₂).I.map (algebraMap Â P) := by
    rw [← hq, RingHom.mem_ker, map_sub, hy', sub_self]
  have hyK : y ∈ U.K := by
    rw [Presentation.K, RingHom.mem_ker, ← hε]
    simpa only [map_sub, RingHom.mem_ker.mp hx, zero_sub, neg_eq_zero] using
      RingHom.mem_ker.mp (hI ht)
  exact (Submodule.sub_mem_iff_left _ (Ideal.mem_map_of_mem (ιP).toRingHom hyK)).mp (hb ht)

variable (L : LambdaAlgebra (completedGlobalPrism N) (MvPolynomial σ (AdicCompletion G.I A)))
  (K : Ideal (MvPolynomial σ (AdicCompletion G.I A)))
local notation "E₂" => Normalization.envelope Q L K
local notation "j₁" => RingHom.comp
  (algebraMap F₁ (AdicCompletion (G.I.map (algebraMap A F₁)) F₁)) (algebraMap P F₁)
local notation "j₂" => algebraMap P E₂

private theorem envelopeEquiv (hK : U.adicKernel = K)
    (hX : ∀ (q : Nat.Primes) (i : σ), L.lambda.adams q.val (MvPolynomial.X i) =
      MvPolynomial.X i ^ q.val) :
    ∃ e : E₁ ≃+* E₂, ∀ x : P, e (j₁ x) = j₂ x := by
  subst K
  have : IsAdicComplete (G₁).I Â := by
    rw [N.adicBase.ideal_eq]
    exact completed_isAdicComplete N
  obtain ⟨b₀⟩ := fractionEquiv (M) (Q) σ L (sameDenom N)
    (fun q => N.adicBase.denom_eq q.val q.property.one_lt) (samePsi N L hX) U.adicKernel
  let D := (Q).fractions L U.adicKernel
  let b : F₁ ≃ₐ[P] D := b₀
  let J := (Q).fractionIdeal L U.adicKernel
  have h : (G.I.map (algebraMap A F₁)).map b.toRingEquiv.toRingHom = J := by
    rw [U.adicAdams_baseIdeal N, N.adicBase.ideal_eq, IsScalarTower.algebraMap_eq Â P F₁,
      ← Ideal.map_map, Ideal.map_map (algebraMap P F₁)]
    exact congrArg (Ideal.map · ((G₂).I.map (algebraMap Â P))) b.toAlgHom.comp_algebraMap
  obtain ⟨e, he⟩ := completeEquiv b.toRingEquiv h
  refine ⟨e, fun x => (he (algebraMap P F₁ x)).trans ?_⟩
  exact (congrArg (algebraMap D (AdicCompletion J D)) (b.commutes x)).trans
    (IsScalarTower.algebraMap_apply P D (AdicCompletion J D) x).symm

variable (k : Choice) (p : Nat.Primes)
local notation "H" => (Ideal.span {(p.val : A)} ⊔ G.I)
local notation "H₂" => (Ideal.span {(p.val : Â)} ⊔ GlobalPrism.I G₂)
local notation "F" => adams N σ k U.K
local notation "W" => AdicCompletion (Ideal.map (algebraMap A F) H) F
local notation "W₁" => AdicCompletion (Ideal.map (algebraMap A E₁) H) E₁
local notation "HE₂" => Ideal.map j₂ (Ideal.map (algebraMap Â P) H₂)
local notation "W₂" => AdicCompletion HE₂ E₂

private theorem jointIdeal (e : E₁ ≃+* E₂) (he : ∀ x : P, e (j₁ x) = j₂ x) :
    (Ideal.map (algebraMap A E₁) H).map e.toRingHom = HE₂ := by
  have hb : H₂ = (H).map ι := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
    rfl
  rw [hb, Ideal.map_map, Ideal.map_map, Ideal.map_map]
  refine congrArg (Ideal.map · H) (RingHom.ext fun a => ?_)
  have h : algebraMap A F₁ a = algebraMap P F₁ (algebraMap Â P (ι a)) := by
    rw [IsScalarTower.algebraMap_apply A Â F₁, IsScalarTower.algebraMap_apply Â P F₁]
  exact (congrArg e (congrArg (algebraMap F₁
    (AdicCompletion (G.I.map (algebraMap A F₁)) F₁)) h)).trans (he _)

-- Compose the two comparisons while retaining the formula on the original polynomials.
private theorem jointPolynomial (hK : U.adicKernel = K)
    (hX : ∀ (q : Nat.Primes) (i : σ), L.lambda.adams q.val (MvPolynomial.X i) =
      MvPolynomial.X i ^ q.val) :
    ∃ w : W ≃+* W₂, ∀ x : P₀, w (algebraMap F W (algebraMap P₀ F x)) =
      algebraMap E₂ W₂ (j₂ (ιP x)) := by
  obtain ⟨e,he⟩ := envelopeEquiv N U L K hK hX
  obtain ⟨w,hw⟩ := completeEquiv e (jointIdeal N U L K p e he)
  obtain ⟨t,ht⟩ := jointEquiv U N k p
  refine ⟨t.trans w, fun x => ?_⟩
  have h : U.toAdicAdams N k (algebraMap P₀ F x) = algebraMap P F₁ (ιP x) := by
    apply Subtype.ext
    rw [U.toAdicAdams_val]
    exact Presentation.adicLocalizationMap_algebraMap N x
  have hx : U.toAdicEnvelope N k (algebraMap P₀ F x) = j₁ (ιP x) :=
    congrArg (algebraMap F₁ (AdicCompletion (G.I.map (algebraMap A F₁)) F₁)) h
  exact (congrArg w ((ht _).trans (congrArg (algebraMap E₁ W₁) hx))).trans
    ((hw _).trans (congrArg (algebraMap E₂ W₂) (he _)))

end Base

section Slice

open Masullo.PartII.Chapter2.Basis (chartPresentation)
open AllOrders (polyPsi)
open TauCeti (DeltaRing)

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime]
  (v : Masullo.PartII.Chapter2.Chart f)

local notation "Â" => AdicCompletion G.I A
local notation "ι" => algebraMap A Â
local notation "L" => jointOfBridge N
local notation "Ĝ" => JointCompletion.prism L
local notation "Q" => JointCompletion.normalization L
local notation "B" => CompletedBase Ĝ p
local notation "R" => etaleAlgebra f v.U
local notation "V(" a ")" => Masullo.PartII.Chapter2.Chart.Variables v (SimplexCategory.len a)
local notation "P(" a ")" => MvPolynomial V(a) A
local notation "P'(" a ")" => MvPolynomial V(a) Â
local notation "t(" a ")" => AllOrders.Presentation.adicPolynomialMap G V(a)
local notation "F(" a ")" => AllOrders.adams N V(a) k
  (Masullo.PartII.Chapter2.Chart.kernel v (SimplexCategory.len a))
local notation "W(" a ")" => AdicCompletion
  (Ideal.map (algebraMap A F(a)) (Ideal.span {(p.val : A)} ⊔ G.I)) F(a)
local notation "poly(" a ")" => RingHom.comp (algebraMap F(a) W(a)) (algebraMap P(a) F(a))
local notation "base(" a ")" => RingHom.comp (poly(a)) (algebraMap A P(a))

local instance sliceAlgebra : Algebra (Â ⧸ GlobalPrism.I Ĝ) R := residueAlgebra N R

private theorem evalHat (a : SimplexCategory)
    (ε : P'(a) →+* R)
    (hC : ∀ y : Â, ε (MvPolynomial.C y) = algebraMap (Â ⧸ GlobalPrism.I Ĝ) R
      (Ideal.Quotient.mk _ y))
    (hX : ∀ i : V(a), ε (MvPolynomial.X i) = i.2.val) :
    (∀ x, ε (t(a) x) = v.evaluation a.len x) ∧
    (chartPresentation f v a.len).adicKernel = RingHom.ker ε := by
  have he : ε.comp (t(a)).toRingHom = v.evaluation a.len := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change ε (MvPolynomial.map ι (MvPolynomial.C x)) = _
      rw [MvPolynomial.map_C, hC]
      exact (congrArg (algebraMap (A ⧸ G.I) R)
        (CompletionBridge.completedSpecialFibreEquiv_of N x)).trans
        (MvPolynomial.eval₂Hom_C
          ((Masullo.PartII.Chapter2.chartScalars f v.U).comp (Ideal.Quotient.mk G.I))
          (fun i : V(a) => i.2.val) x).symm
    · intro i
      change ε (MvPolynomial.map ι (MvPolynomial.X i)) = _
      rw [MvPolynomial.map_X, hX]
      exact (MvPolynomial.eval₂Hom_X'
        ((Masullo.PartII.Chapter2.chartScalars f v.U).comp (Ideal.Quotient.mk G.I))
        (fun i : V(a) => i.2.val) i).symm
  refine ⟨RingHom.congr_fun he,
    kernelBaseChange N (chartPresentation f v a.len) ε (RingHom.congr_fun he) ?_⟩
  refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
  change ε (MvPolynomial.C x) = 0
  have hm : Ideal.Quotient.mk (GlobalPrism.I Ĝ) x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  rw [hC, hm, map_zero]

private theorem psiHat (a : SimplexCategory) (T : LambdaAlgebra Ĝ P'(a))
    (hX : ∀ i : V(a), T.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val)
    (x : P(a)) :
    T.special.adamsRingHom p.property.ne_zero (t(a) x) =
      t(a) (polyPsi G V(a) p.val p.property.ne_zero x) := by
  let g : TauCeti.PreLambdaHom (L).prism.lambda T.lambda :=
    { toRingHom := algebraMap Â P'(a), map_lambda' := fun n y => (T.map_lambda n y).symm }
  have he : (T.special.adamsRingHom p.property.ne_zero).comp (t(a)).toRingHom =
      (t(a)).toRingHom.comp (polyPsi G V(a) p.val p.property.ne_zero) := by
    apply MvPolynomial.ringHom_ext
    · intro y
      change T.special.adamsRingHom p.property.ne_zero (MvPolynomial.map ι (MvPolynomial.C y)) =
        MvPolynomial.map ι (polyPsi G _ _ _ (MvPolynomial.C y))
      rw [MvPolynomial.map_C, T.special.coe_adamsRingHom, ← MvPolynomial.algebraMap_eq,
        ← MvPolynomial.algebraMap_eq, AllOrders.polyPsi_C]
      simp only [MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
      exact (g.map_adams _ _).symm.trans (congrArg (algebraMap Â P'(a))
        ((L).adams _ p.property.ne_zero y |>.trans (congrArg ι (G.psi_apply _ _ y).symm)))
    · intro i
      change T.special.adamsRingHom p.property.ne_zero (MvPolynomial.map ι (MvPolynomial.X i)) =
        MvPolynomial.map ι (polyPsi G _ _ _ (MvPolynomial.X i))
      rw [MvPolynomial.map_X, T.special.coe_adamsRingHom, hX, AllOrders.polyPsi_X, map_pow,
        MvPolynomial.map_X]
  exact RingHom.congr_fun he x

variable (c : PrimeComparison.Chart (jointOfBridge N).prism (etaleAlgebra f v.U))
  (D : MarkedDiagram (jointOfBridge N).normalization c p)

local notation "μ(" a ")" => Marking.mark (MarkedDiagram.point D a)
local notation "r₀" => pullbackCoordinate Ĝ R p
local notation "φ(" a ")" => polyPsi G V(a) p.val p.property.ne_zero

-- Express the diagonal in the coordinates of the original chart. The map u
-- goes from the original joint completion to the chosen Adams resolution.
private structure SliceData (hc : c.generators = v.V) where
  u (a : SimplexCategory) : W(a) ≃+* (D.algebras.obj a)
  base (a : SimplexCategory) (x : A) :
    u a (base(a) x) = algebraMap B (D.algebras.obj a) (toCompletedBase Ĝ p (ι x))
  subst {a b : SimplexCategory} (θ : a ⟶ b) (i : V(a)) :
    (D.algebras.map θ).hom (u a (poly(a) (MvPolynomial.X i))) =
      u b (poly(b) (MvPolynomial.X (Masullo.PartII.Chapter2.Chart.substitute (𝟙 v) θ i)))
  residue (a : SimplexCategory) (x : P(a)) :
    μ(a) (r₀ (v.evaluation a.len x)) = Ideal.Quotient.mk _ (u a (poly(a) (φ(a) x)))
  frob (a : SimplexCategory) (x : P(a)) :
    u a (poly(a) (φ(a) x)) = (u a (poly(a) x)) ^ p.val +
      p.val * (D.point a).delta.delta (u a (poly(a) x))
  lift (a : SimplexCategory) (j : Fin (a.len + 1)) (x : v.V) :
    D.lift a (j, ⟨x.val, hc.symm ▸ x.property⟩) = u a (poly(a) (MvPolynomial.X (j,x) ^ p.val))

private theorem mappedAdams {P T : Type u} [CommRing P] [CommRing T]
    (Λ : TauCeti.PreLambdaStructure P) (hΛ : Λ.IsSpecial) (g : P →+* T)
    (x : P) : g (hΛ.adamsRingHom p.property.ne_zero x) =
      g x ^ p.val + p.val * g (canonicalDelta Λ p x) := by
  rw [hΛ.coe_adamsRingHom, adams_eq_pow_add_delta Λ hΛ p, map_add, map_pow, map_mul, map_natCast]

private theorem sliceData_nonempty (hc : c.generators = v.V) (hd : D.IsAdamsDiagonal) :
    Nonempty (SliceData f N k p v c D hc) := by
  obtain ⟨hs, V, hV, T, ht⟩ := c
  change V = (v.V : Finset v.U.left.unop) at hc
  subst V
  let C : PrimeComparison.Chart Ĝ R := ⟨hs, v.V, hV, T, ht⟩
  let ε (a : SimplexCategory) : P'(a) →+* R := C.augmentation a.len
  have hev (a : SimplexCategory) := evalHat f N v a (ε a)
    (fun y => MvPolynomial.eval₂Hom_C _ _ y) (fun i => MvPolynomial.eval₂Hom_X' _ _ i)
  have hX (a : SimplexCategory) (q : Nat.Primes) (i : V(a)) :
      (T a.len).lambda.adams q.val (MvPolynomial.X i) = MvPolynomial.X i ^ q.val :=
    ht a.len q.val q.property.ne_zero i
  choose w hw using fun a : SimplexCategory =>
    jointPolynomial N (chartPresentation f v a.len) (T a.len) (RingHom.ker (ε a)) k p
      (hev a).2 (hX a)
  let u (a : SimplexCategory) : W(a) ≃+* D.algebras.obj a := (w a).trans (hd.choose a)
  let g (a : SimplexCategory) : P'(a) →+* D.algebras.obj a := D.polynomialMap hd a
  have hu (a : SimplexCategory) (x : P(a)) :
      u a (poly(a) x) = g a (t(a) x) := congrArg (hd.choose a) (hw a x)
  have huX (a : SimplexCategory) (i : V(a)) :
      u a (poly(a) (MvPolynomial.X i)) = g a (MvPolynomial.X i) :=
    (hu a _).trans (congrArg (g a) (MvPolynomial.map_X ι i))
  obtain ⟨hb,hδ,hr,hl,hm⟩ := hd.choose_spec
  refine ⟨⟨u, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a x
    exact (hu a _).trans ((congrArg (g a) (MvPolynomial.map_C ι x)).trans (hb a (ι x)))
  · intro a b θ i
    rw [huX, huX]
    exact hm θ i
  · intro a x
    rw [← (hev a).1 x, hu, ← psiHat f N p v a (T a.len) (hX a p)]
    exact hr a (t(a) x)
  · intro a x
    rw [hu, hu, ← psiHat f N p v a (T a.len) (hX a p)]
    have he : (D.point a).delta.delta (g a (t(a) x)) =
        g a (canonicalDelta (T a.len).lambda p (t(a) x)) := hδ a _
    rw [he]
    exact mappedAdams p _ (T a.len).special (g a) _
  · intro a j x
    let i : V(a) := (j,x)
    exact (hl a i).trans ((hu a (MvPolynomial.X i ^ p.val)).trans
      (congrArg (g a) (show t(a) (MvPolynomial.X i ^ p.val) = MvPolynomial.X i ^ p.val from
        (map_pow (t(a)) _ _).trans (congrArg (· ^ p.val) (MvPolynomial.map_X ι i))))).symm

variable {c} {D}
  (M : MarkedCharts f N k p (jointOfBridge N))

local notation "Z(" a ")" => PrismTest.ring (Functor.obj (MarkedCharts.test M) (v,a))

private theorem sliceIso {hc : c.generators = v.V} (d : SliceData f N k p v c D hc)
    (a : SimplexCategory) :
    ∃ e : (D.algebras.obj a) ≅ Z(a), ∀ z : W(a), e.hom.hom (d.u a z) = M.ring (v,a) z := by
  let t := (d.u a).symm.trans (M.ring (v,a))
  have he : (d.u a).symm.toRingHom.comp (algebraMap B (D.algebras.obj a)) =
      (M.ring (v,a)).symm.toRingHom.comp (algebraMap B Z(a)) := by
    apply jointAdams_base_ext f N k p (L) (v,a)
    · intro x
      exact (d.u a).symm_apply_eq.mpr (d.base a x).symm
    · intro x
      apply (M.ring (v,a)).symm_apply_eq.mpr
      exact (M.base (v,a) x).symm.trans (M.poly_eq (v,a) _)
  have hb (x : B) : t (algebraMap B (D.algebras.obj a) x) = algebraMap B Z(a) x :=
    (congrArg (M.ring (v,a)) (RingHom.congr_fun he x)).trans
      ((M.ring (v,a)).apply_symm_apply _)
  exact ⟨CommAlgCat.isoMk (AlgEquiv.ofCommutes t hb), fun z =>
    congrArg (M.ring (v,a)) ((d.u a).symm_apply_apply z)⟩

-- Use the same uniqueness statement for substitutions and for Frobenius.
private theorem sliceExt (a b : SimplexCategory) (g h : W(a) →+* Z(b))
    (τ : A →+* A) (ht : G.I.map τ ≤ G.I)
    (hbase : ∀ x, h (base(a) x) = M.poly (v,b) (algebraMap A P(b) (τ x)))
    (hpoly : ∀ x, g (poly(a) x) = h (poly(a) x)) : g = h := by
  let i := (M.ring (v,b)).symm
  have he : i.toRingHom.comp g = i.toRingHom.comp h := by
    apply jointAdams_hom_ext f N k p (L) (v.kernel a.len) (v,b) τ ht
    · intro x
      exact (M.ring (v,b)).symm_apply_eq.mpr ((hbase x).trans (M.poly_eq _ _))
    · exact fun x => congrArg i (hpoly x)
  exact RingHom.ext fun z => i.injective (RingHom.congr_fun he z)

private theorem sliceNatural
    (e : ∀ a : SimplexCategory, D.algebras.obj a ≅ (M.test.obj (v,a)).ring)
    {hc : c.generators = v.V} (d : SliceData f N k p v c D hc)
    (he : ∀ a z, (e a).hom.hom (d.u a z) = M.ring (v,a) z)
    {a b : SimplexCategory} (θ : a ⟶ b) :
    D.algebras.map θ ≫ (e b).hom =
      (e a).hom ≫ PrismTest.Hom.ring (M.test.map (𝟙 v, θ)) := by
  let g := D.algebras.map θ ≫ (e b).hom
  let h : D.algebras.obj a ⟶ Z(b) := (e a).hom ≫ PrismTest.Hom.ring (M.test.map (𝟙 v, θ))
  have ha (x : A) : h.hom (d.u a (base(a) x)) = M.poly (v,b) (algebraMap A P(b) x) :=
    (congrArg h.hom (d.base a x)).trans ((h.hom.commutes _).trans (M.base _ _).symm)
  have hh : g.hom.toRingHom.comp (d.u a).toRingHom =
      h.hom.toRingHom.comp (d.u a).toRingHom := by
    apply sliceExt f N k p v M a b _ _ (RingHom.id A) (by rw [Ideal.map_id]) ha
    refine RingHom.congr_fun (f := (g.hom.toRingHom.comp (d.u a).toRingHom).comp (poly(a)))
      (g := (h.hom.toRingHom.comp (d.u a).toRingHom).comp (poly(a)))
      (MvPolynomial.ringHom_ext (fun x => ?_) fun i => ?_)
    · exact (congrArg g.hom (d.base a x)).trans ((g.hom.commutes _).trans
        (((congrArg h.hom (d.base a x)).trans (h.hom.commutes _)).symm))
    · let t : Z(a) ⟶ Z(b) := PrismTest.Hom.ring (M.test.map (𝟙 v, θ))
      change (e b).hom.hom ((D.algebras.map θ).hom (d.u a (poly(a) (MvPolynomial.X i)))) =
        t.hom ((e a).hom.hom (d.u a (poly(a) (MvPolynomial.X i))))
      rw [d.subst, he, he]
      exact (M.poly_eq (v,b) _).symm.trans ((congrArg (M.poly (v,b))
        (MvPolynomial.rename_X (Masullo.PartII.Chapter2.Chart.substitute (𝟙 v) θ) i).symm).trans
          ((M.substitution (i := (v,a)) (j := (v,b)) (𝟙 v, θ) (MvPolynomial.X i)).symm.trans
          (congrArg t.hom (M.poly_eq _ _))))
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  obtain ⟨z,rfl⟩ := (d.u a).surjective x
  exact RingHom.congr_fun hh z

private theorem mapResidue {S : Type u} [CommRing S] {U V : CommAlgCat.{u} S}
    (I : Ideal S) (g : U ⟶ V) {x y : U}
    (h : Ideal.Quotient.mk (I.map (algebraMap S U)) x = Ideal.Quotient.mk _ y) :
    Ideal.Quotient.mk (I.map (algebraMap S V)) (g.hom x) = Ideal.Quotient.mk _ (g.hom y) := by
  have hle : (I.map (algebraMap S U)).map g.hom.toRingHom = I.map (algebraMap S V) := by
    rw [Ideal.map_map]
    exact congrArg (Ideal.map · I) g.hom.comp_algebraMap
  exact congrArg (Ideal.quotientMap _ g.hom.toRingHom
    (Ideal.map_le_iff_le_comap.mp hle.le)) h

private theorem sliceMark
    (e : ∀ a : SimplexCategory, D.algebras.obj a ≅ (M.test.obj (v,a)).ring)
    {hc : c.generators = v.V} (d : SliceData f N k p v c D hc)
    (he : ∀ a z, (e a).hom.hom (d.u a z) = M.ring (v,a) z)
    (a : SimplexCategory) (r : R) (s : D.algebras.obj a)
    (hs : μ(a) (r₀ r) = Ideal.Quotient.mk _ s) :
    M.mark (v,a) r = Ideal.Quotient.mk _ ((e a).hom.hom s) := by
  obtain ⟨x,rfl⟩ := (chartPresentation f v a.len).eval_surjective r
  have hm := mapResidue _ (e a).hom ((d.residue a x).symm.trans hs)
  rw [he] at hm
  exact (M.residue (v,a) x).trans
    ((congrArg (Ideal.Quotient.mk _) (M.poly_eq (v,a) _)).trans hm)

private theorem sliceDelta
    (e : ∀ a : SimplexCategory, D.algebras.obj a ≅ (M.test.obj (v,a)).ring)
    {hc : c.generators = v.V} (d : SliceData f N k p v c D hc)
    (he : ∀ a z, (e a).hom.hom (d.u a z) = M.ring (v,a) z)
    (a : SimplexCategory) (s : D.algebras.obj a) :
    (e a).hom.hom ((D.point a).delta.delta s) =
      (M.test.obj (v,a)).delta.delta ((e a).hom.hom s) := by
  let := (D.point a).delta
  let := (M.test.obj (v,a)).delta
  let g := (e a).hom.hom.toRingHom
  let φY := DeltaRing.frobenius p.val (D.algebras.obj a)
  let φZ := DeltaRing.frobenius p.val Z(a)
  have hr : IsRegular (p.val : Z(a)) := by
    apply isLeftRegular_iff_isRegular.mp
    intro x y h
    apply (M.ring (v,a)).symm.injective
    apply (jointAdams_regular f N k p (L) (v,a)).left
    simpa only [map_mul, map_natCast] using congrArg (M.ring (v,a)).symm h
  have hφ (x : P(a)) :
      φZ (M.ring (v,a) (poly(a) x)) = M.poly (v,a) (φ(a) x) := by
    exact (congrArg φZ (M.poly_eq (v,a) x).symm).trans
      ((DeltaRing.frobenius_apply _).trans (M.frobenius (v,a) x).symm)
  have eq : g.comp (φY.comp (d.u a).toRingHom) =
      φZ.comp (M.ring (v,a)).toRingHom := by
    apply sliceExt f N k p v M a a _ _ _ (N.psi_I p.val p.property.ne_zero)
    · intro x
      exact (hφ _).trans (congrArg (M.poly (v,a)) (AllOrders.polyPsi_C G V(a) _ _ x))
    · intro x
      have hv : φY (d.u a (poly(a) x)) = d.u a (poly(a) (φ(a) x)) :=
        (DeltaRing.frobenius_apply _).trans (d.frob a x).symm
      exact (congrArg g hv).trans ((he a _).trans
        ((M.poly_eq (v,a) _).symm.trans (hφ x).symm))
  have hδ : DeltaRing.IsDeltaMap p.val g := by
    apply (DeltaRing.isDeltaMap_iff_comp_frobenius hr g).mpr
    apply RingHom.ext
    intro y
    obtain ⟨z,rfl⟩ := (d.u a).surjective y
    exact (RingHom.congr_fun eq z).trans (congrArg φZ (he a z).symm)
  exact hδ.map_delta s

-- Compute evaluation on the Čech generators using the original factorial tower.
-- This also records the regular, complete source of the comparison on the crystalline fibre.
private theorem sliceEvaluation (hc : c.generators = v.V) :
    ∃ (F₀ D : MarkedDiagram Q c p) (d : SliceData f N k p v c D hc)
      (α : F₀.algebras ⟶ D.algebras),
      D.IsAdamsDiagonal ∧ IsEvaluation (F := F₀) (D := D) α ∧
      (∀ (a : SimplexCategory) (j : Fin (a.len+1)) (x : v.V),
        let T := Classical.choice (factorialChartMap_nonempty f N k p (L) M (v,a))
        (α.app a).hom (F₀.lift a (j, ⟨x.val, hc.symm ▸ x.property⟩)) =
          d.u a (T.t (T.S.of (algebraMap P(a) F(a) (MvPolynomial.X (j,x) ^ p.val))))) ∧
      F₀.IsCechAlexander ∧
      ∀ a : SimplexCategory,
        let I := (GlobalPrism.I Ĝ).map (toCompletedBase Ĝ p)
        let S := F₀.algebras.obj a
        let U := S ⧸ I.map (algebraMap B S)
        IsLeftRegular (p.val : U) ∧ IsAdicComplete (Ideal.span {(p.val : U)}) U := by
  obtain ⟨F₀, D, hF, hd⟩ := resolutions_exist (Q) c p
  obtain ⟨d⟩ := sliceData_nonempty f N k p v c D hc hd
  obtain ⟨α,hα,_⟩ := evaluation_existsUnique F₀ D hF
  refine ⟨F₀, D, d, α, hd, hα, ?_, hF, free_mod_IB_regular F₀ hF⟩
  intro a j x T
  exact ((hα a).2 _).trans ((d.lift a j x).trans (congrArg (d.u a) (T.of _).symm))

end Slice

public section ChartBridge

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime]

/-- Paper: Complete Lemma II.3.7.1.1, p. 201 (TeX 16635–16644); Theorem II.3.7.1.2, pp. 202–204
(TeX 16697–16762). For every affine étale chart `v : Masullo.PartII.Chapter2.Chart f`, the slice
`a ↦ (markedCharts f N k p (jointOfBridge N)).test.obj (v, a)` is realized as a `MarkedDiagram`
over `chartOverHat_exists f N v` satisfying `IsAdamsDiagonal`, compatibly with the underlying
`CompletedBase`-algebras, cosimplicial substitutions, `δ`-structures, residue markings `mark`,
and the designated `p`-th power generator lifts `D.lift` / `poly`. -/
theorem diagonal_markedCharts_spec [Smooth f] (v : Masullo.PartII.Chapter2.Chart f) :
    let L := jointOfBridge N
    let N' := L.normalization
    letI : Algebra (AdicCompletion G.I A ⧸ L.prism.I) (etaleAlgebra f v.U) :=
      residueAlgebra N (etaleAlgebra f v.U)
    let c := (chartOverHat_exists f N v).choose
    ∃ (D : MarkedDiagram N' c p)
      (e : ∀ a : SimplexCategory,
        D.algebras.obj a ≅ ((markedCharts f N k p L).test.obj (v, a)).ring),
      D.IsAdamsDiagonal ∧
      (∀ {a b : SimplexCategory} (θ : a ⟶ b),
        D.algebras.map θ ≫ (e b).hom =
          (e a).hom ≫ PrismTest.Hom.ring ((markedCharts f N k p L).test.map (𝟙 v, θ))) ∧
      (∀ (a : SimplexCategory) (s : D.algebras.obj a),
        (e a).hom.hom ((D.point a).delta.delta s) =
          ((markedCharts f N k p L).test.obj (v, a)).delta.delta ((e a).hom.hom s)) ∧
      (∀ (a : SimplexCategory) (r : etaleAlgebra f v.U) (s : D.algebras.obj a),
        (D.point a).mark (pullbackCoordinate L.prism (etaleAlgebra f v.U) p r) =
            Ideal.Quotient.mk _ s →
          (markedCharts f N k p L).mark (v, a) r =
            Ideal.Quotient.mk _ ((e a).hom.hom s)) ∧
      (∀ (a : SimplexCategory) (j : Fin (a.len + 1)) (x : v.V),
        (e a).hom.hom (D.lift a (j, ⟨x.val, (chartOverHat_exists f N v).choose_spec.symm ▸ x.property⟩)) =
          (markedCharts f N k p L).poly (v, a) ((MvPolynomial.X (j, x)) ^ p.val)) := by
  intro L N'
  let inst : Algebra (AdicCompletion G.I A ⧸ L.prism.I) (etaleAlgebra f v.U) :=
    residueAlgebra N (etaleAlgebra f v.U)
  let c := (chartOverHat_exists f N v).choose
  let M := markedCharts f N k p L
  obtain ⟨F, D, d, α, hd, hα, hl, _, _⟩ :=
    sliceEvaluation f N k p v (c := c) M (chartOverHat_exists f N v).choose_spec
  choose e he using sliceIso f N k p v M d
  refine ⟨D, e, hd, sliceNatural f N k p v M e d he, sliceDelta f N k p v M e d he,
    sliceMark f N k p v M e d he, ?_⟩
  intro a j x
  let T := Classical.choice (factorialChartMap_nonempty f N k p L M (v,a))
  have hx := ((hα a).2 (j, ⟨x.val, (chartOverHat_exists f N v).choose_spec.symm ▸ x.property⟩)).symm
  exact (congrArg (e a).hom.hom (hx.trans (hl a j x))).trans
    ((he a _).trans ((congrArg (M.ring (v,a)) (T.of _)).trans (M.poly_eq (v,a) _).symm))

end ChartBridge

end Masullo.ADIV.PrimeComparison.Prismatic

end
