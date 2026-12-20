module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.AffineLine
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Masullo.PartII.Chapter3.Completed.FractionTruncationExact_Imports

/-!
# Finite truncation after completing the base

Complete, §II.3.3.2, pp. 178–179, TeX lines 14708–14770. The Adams algebra of the
base-changed polynomial presentation is formed before taking the inverse limit.
-/

public section
noncomputable section

namespace Masullo.ADIV.AllOrders

open CategoryTheory
open scoped TensorProduct

universe u v w

variable {A : Type u} [CommRing A] {G : Prism A}

local notation "Â" => AdicCompletion G.I A

/-- The all-orders prism on the adic completion, with the extended ideal, Adams operations
and chosen divisor generators of §II.3.3.1. Commutation with the completion map determines the
Adams operations, since they preserve the powers of the extended ideal. -/
structure Normalized.AdicBase (N : Normalized G) where
  prism : Prism Â
  normalization : Normalized prism
  ideal_eq : prism.I = G.I.map (algebraMap A Â)
  psi_apply (n : ℕ) (hn : n ≠ 0) (a : A) :
    prism.psi n hn (algebraMap A Â a) = algebraMap A Â (G.psi n hn a)
  denom_eq (n : ℕ) (hn : 1 < n) : normalization.d n = algebraMap A Â (N.d n)

/-- The construction of the extended normalized base in §II.3.3.1, p. 178. -/
theorem Normalized.exists_adicBase (N : Normalized G) : Nonempty N.AdicBase := by
  let i := algebraMap A Â
  let B := Masullo.ADIV.CompletionBridge.completedGlobalPrism N
  let L := Masullo.ADIV.CompletionBridge.completedLambda N
  let hL := Masullo.ADIV.CompletionBridge.completedSpecial N
  have hmap (n : ℕ) (hn : n ≠ 0) (J : Ideal A) :
      (J.map i).map (hL.adamsRingHom hn) = (J.map (G.psi n hn)).map i := by
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    exact RingHom.ext (Masullo.ADIV.CompletionBridge.completed_psi_of N n hn)
  let G' : Prism Â :=
    { lambda := L
      special := hL
      I := G.I.map i
      J := fun n => (G.J n).map i
      J_one := congrArg (Ideal.map i) G.J_one
      locallyPrincipal := B.locallyPrincipal
      cartier := Masullo.ADIV.CompletionBridge.completed_J_invertible N
      map_I_le := fun n hn => by
        rw [hmap]; exact Ideal.map_mono (G.map_I_le n hn)
      orbit := fun p a => by
        rw [hmap]; exact congrArg (Ideal.map i) (G.orbit p a)
      le_radical := B.le_radical
      prime_mem := B.prime_mem }
  let e : (Â ⧸ G'.I) ≃+* (A ⧸ G.I) :=
    Masullo.ADIV.CompletionBridge.completedSpecialFibreEquiv N
  have hres (a b : A) (h : Ideal.Quotient.mk G.I a = Ideal.Quotient.mk G.I b) :
      Ideal.Quotient.mk G'.I (i a) = Ideal.Quotient.mk G'.I (i b) := by
    rw [Ideal.Quotient.eq, ← map_sub]
    exact Ideal.mem_map_of_mem i (Ideal.Quotient.eq.mp h)
  refine ⟨⟨G', ⟨Masullo.ADIV.CompletionBridge.completed_isNoetherianRing N, ?_, ?_,
    Masullo.ADIV.CompletionBridge.completed_principal N, ?_, fun n => i (N.d n),
    fun n hn => (Masullo.ADIV.CompletionBridge.completed_J_eq N n hn).symm,
    Masullo.ADIV.CompletionBridge.completed_d_regular N, ?_, ?_⟩, rfl,
    Masullo.ADIV.CompletionBridge.completed_psi_of N, fun _ _ => rfl⟩⟩
  · refine ⟨fun m hm x y _ h => AdicCompletion.ext_evalₐ fun k => ?_⟩
    have := Masullo.ADIV.CompletionBridge.quotPow_torsionFree N k
    have hk := congrArg (AdicCompletion.evalₐ G.I k) h
    rw [map_nsmul, map_nsmul] at hk
    exact eq_of_nsmul_eq_nsmul_of_addCommute hm (AddCommute.all _ _) hk
  · have := N.flat
    exact Module.Flat.of_linearEquiv e.toAddEquiv.toIntLinearEquiv
  · intro n hn
    change (G.I.map i).map (hL.adamsRingHom hn) ≤ G.I.map i
    rw [hmap]; exact Ideal.map_mono (N.psi_I n hn)
  · intro p a
    have h := hres _ _ ((N.residue_primePow p a).trans (map_natCast _ _).symm)
    simpa only [map_natCast] using h
  · intro n hn
    have h := hres _ _ ((N.residue_mixed n hn).trans (map_one _).symm)
    simpa only [map_one] using h

/-- The extended normalization used in forming the Adams algebra over Â. -/
@[expose] def Normalized.adicBase (N : Normalized G) : N.AdicBase :=
  Classical.choice (N.exists_adicBase)

namespace Presentation

variable {R : Type v} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type w}
  (U : Presentation G R σ) (N : Normalized G)

local notation "P" => MvPolynomial σ A
local notation "P′" => MvPolynomial σ Â
local notation "N′" => N.adicBase.normalization

/-- The polynomial base change, written by extending coefficients from A to Â. -/
@[expose] def adicPolynomialMap (G : Prism A) (σ : Type w) :
    MvPolynomial σ A →ₐ[A] MvPolynomial σ (AdicCompletion G.I A) :=
  MvPolynomial.mapAlgHom (Algebra.ofId A (AdicCompletion G.I A))

/-- Under the canonical base change equivalence for polynomials, the map is
`x ↦ 1 ⊗ x`, with the completed coefficient ring as the left tensor factor. -/
theorem adicPolynomialMap_eq_tensor (x : P) :
    (MvPolynomial.algebraTensorAlgEquiv A Â).symm (adicPolynomialMap G σ x) = 1 ⊗ₜ[A] x :=
  MvPolynomial.algebraTensorAlgEquiv_symm_map A Â x

/-- The extended ideal K′ = KP′ of §II.3.3.2. -/
@[expose] def adicKernel : Ideal P′ :=
  U.K.map (adicPolynomialMap G σ).toRingHom

local notation "S" => Algebra.algebraMapSubmonoid P N.denoms
local notation "S′" => Algebra.algebraMapSubmonoid P′ (Normalized.denoms N′)
local notation "L" => Localization S
local notation "L′" => Localization S′

/-- Paper: Complete Lemma II.3.3.2.1, p. 179. The Adams algebra of (P′, K′), with the
Adams operations and divisor generators on Â. -/
@[expose] def adicAdams (c : Choice) : Subalgebra P′ L′ :=
  adams N′ σ c U.adicKernel

variable (c : Choice)

local notation "F" => adams N σ c U.K
local notation "F′" => U.adicAdams N Choice.primePower
local notation "IF′" => G.I.map (algebraMap A F′)

/-- Paper: Complete Lemma II.3.3.2.1, p. 179. The coefficient ring E = limₛ F′/IˢF′ is
the ordinary adic completion of the prime-power Adams algebra F′ at the extension of I. -/
@[expose] def adicEnvelope : Type (max u w) := AdicCompletion (IF′) F′

instance instCommRingAdicEnvelope : CommRing (U.adicEnvelope N) :=
  inferInstanceAs (CommRing (AdicCompletion (IF′) F′))

instance instAlgebraAdicEnvelope : Algebra A (U.adicEnvelope N) :=
  inferInstanceAs (Algebra A (AdicCompletion (IF′) F′))

local notation "E" => U.adicEnvelope N

/-- The extended ideal of I in F′ is also the extension of the prism ideal of Â. -/
theorem adicAdams_baseIdeal :
    (IF′) = N.adicBase.prism.I.map (algebraMap Â F′) := by
  rw [N.adicBase.ideal_eq, Ideal.map_map, IsScalarTower.algebraMap_eq A Â F′]

section
private theorem fte338_denoms_map :
    N.denoms.map (algebraMap A Â) = N′.denoms := by
  rw [Normalized.denoms, Normalized.denoms, MonoidHom.map_mclosure]
  congr 1
  ext x
  constructor
  · rintro ⟨_, hx, rfl⟩
    rcases hx with ⟨k, hk, rfl⟩ | ⟨n, hn, rfl⟩
    · exact Or.inl ⟨k, hk, map_intCast _ _⟩
    · exact Or.inr ⟨n, hn, (N.adicBase.denom_eq n hn).symm⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨n, hn, rfl⟩)
    · exact ⟨(k : A), Or.inl ⟨k, hk, rfl⟩, map_intCast _ _⟩
    · exact ⟨N.d n, Or.inr ⟨n, hn, rfl⟩, (N.adicBase.denom_eq n hn).symm⟩

private theorem fte338_polyDenoms_map (M : Submonoid A) :
    (Algebra.algebraMapSubmonoid P M).map (adicPolynomialMap G σ).toRingHom =
      Algebra.algebraMapSubmonoid P′ (M.map (algebraMap A Â)) := by
  change (M.map (algebraMap A P)).map (adicPolynomialMap G σ).toRingHom =
    (M.map (algebraMap A Â)).map (algebraMap Â P′)
  have h (a : A) : adicPolynomialMap G σ (algebraMap A P a) =
      algebraMap Â P′ (algebraMap A Â a) :=
    ((adicPolynomialMap G σ).commutes a).trans (IsScalarTower.algebraMap_apply A Â P′ a)
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨algebraMap A Â a, ⟨a, ha, rfl⟩, (h a).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨algebraMap A P a, ⟨a, ha, rfl⟩, h a⟩

private theorem sw328_48_denom_units (s : S) :
    IsUnit (((IsScalarTower.toAlgHom A P′ L′).comp (adicPolynomialMap G σ)) s.val) := by
  have h : adicPolynomialMap G σ s.val ∈ S′ := by
    rw [← fte338_denoms_map N, ← fte338_polyDenoms_map]
    exact ⟨s.val, s.property, rfl⟩
  exact IsLocalization.map_units L′ ⟨_, h⟩
end

/-- The map S⁻¹P → S⁻¹P′ induced by the coefficient completion map. -/
def adicLocalizationMap (N : Normalized G) (σ : Type w) :
    Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms) →ₐ[A]
      Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ (AdicCompletion G.I A))
        N.adicBase.normalization.denoms) :=
  IsLocalization.liftAlgHom (sw328_48_denom_units N (σ := σ))

/-- On polynomials the localization map extends coefficients from A to Â. -/
theorem adicLocalizationMap_algebraMap (x : P) :
    adicLocalizationMap N σ (algebraMap P L x) =
      algebraMap P′ L′ (adicPolynomialMap G σ x) :=
  IsLocalization.lift_eq (sw328_48_denom_units N (σ := σ)) x

local notation "Sₚ[" p "]" => Algebra.algebraMapSubmonoid P (Normalized.primeDenoms N p)
local notation "Sₚ′[" p "]" => Algebra.algebraMapSubmonoid P′ (Normalized.primeDenoms N′ p)
local notation "Lₚ[" p "]" => Localization (Sₚ[p])
local notation "Lₚ′[" p "]" => Localization (Sₚ′[p])

section
private theorem fte338_primeDenoms_map (p : Nat.Primes) :
    (N.primeDenoms p).map (algebraMap A Â) = N′.primeDenoms p := by
  rw [Normalized.primeDenoms, Normalized.primeDenoms, MonoidHom.map_mclosure,
    Set.image_union, Set.image_singleton, map_natCast]
  have he (a : ℕ) : algebraMap A Â (N.d (p.val ^ (a + 1))) =
      N′.d (p.val ^ (a + 1)) :=
    (N.adicBase.denom_eq _ (Nat.one_lt_pow a.succ_ne_zero p.property.one_lt)).symm
  congr 2
  ext x
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, (he a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, he a⟩

private theorem fte338_primeDenoms_le (p : Nat.Primes) :
    Sₚ[p] ≤ (Sₚ′[p]).comap (adicPolynomialMap G σ).toRingHom := by
  apply Submonoid.map_le_iff_le_comap.mp
  rw [fte338_polyDenoms_map, fte338_primeDenoms_map]

private def fte338_primeLoc (p : Nat.Primes) : Lₚ[p] →+* Lₚ′[p] :=
  IsLocalization.map (Lₚ′[p]) (adicPolynomialMap G σ).toRingHom
    (fte338_primeDenoms_le N p)

private theorem fte338_primeLoc_algebraMap (p : Nat.Primes) (x : P) :
    fte338_primeLoc N p (algebraMap P (Lₚ[p]) x) =
      algebraMap P′ (Lₚ′[p]) (adicPolynomialMap G σ x) :=
  IsLocalization.map_eq (fte338_primeDenoms_le N p) x

private theorem fte338_polyPsi_map (n : ℕ) (hn : n ≠ 0) (x : P) :
    adicPolynomialMap G σ (polyPsi G σ n hn x) =
      polyPsi N.adicBase.prism σ n hn (adicPolynomialMap G σ x) := by
  let f := (adicPolynomialMap G σ).toRingHom
  refine RingHom.congr_fun (f := f.comp (polyPsi G σ n hn))
    (g := (polyPsi N.adicBase.prism σ n hn).comp f)
    (MvPolynomial.ringHom_ext (fun a => ?_) fun j => ?_) x
  · have hf (b : A) : f (MvPolynomial.C b) = MvPolynomial.C (algebraMap A Â b) :=
      MvPolynomial.map_C _ _
    simp only [RingHom.comp_apply, ← MvPolynomial.algebraMap_eq] at hf ⊢
    rw [polyPsi_C, hf, hf, polyPsi_C, N.adicBase.psi_apply]
  · have hf : f (MvPolynomial.X j) = MvPolynomial.X j := MvPolynomial.map_X _ _
    simp only [RingHom.comp_apply, polyPsi_X, map_pow, hf]

private theorem fte338_primeLoc_delta (p : Nat.Primes) (z : Lₚ[p]) :
    fte338_primeLoc N p (primeDelta N σ p z) = primeDelta N′ σ p (fte338_primeLoc N p z) := by
  let f : Lₚ[p] →+* Lₚ′[p] := fte338_primeLoc N p
  have hφ : f.comp (primePhi N σ p) = (primePhi N′ σ p).comp f := by
    refine IsLocalization.ringHom_ext (Sₚ[p]) (RingHom.ext fun x => ?_)
    simp only [RingHom.comp_apply, f, primePhi_algebraMap, fte338_primeLoc_algebraMap]
    exact congrArg (algebraMap P′ (Lₚ′[p])) (fte338_polyPsi_map N p.val p.property.ne_zero x)
  have hp : IsUnit (p.val : Lₚ′[p]) := by
    have h : (p.val : Â) ∈ N′.primeDenoms p := Submonoid.subset_closure (Or.inl rfl)
    simpa only [map_natCast] using IsLocalization.map_units (Lₚ′[p])
      (⟨_, (p.val : Â), h, rfl⟩ : Sₚ′[p])
  have h := congrArg f (primePhi_eq N σ p z)
  rw [map_add, map_mul, map_natCast, map_pow, ← RingHom.comp_apply, hφ, RingHom.comp_apply,
    primePhi_eq] at h
  exact hp.mul_left_cancel (add_left_cancel h.symm)

private theorem fte338_primeLoc_fraction (p : Nat.Primes) (x : P) :
    fte338_primeLoc N p (primeFraction N σ p x) = primeFraction N′ σ p (adicPolynomialMap G σ x) := by
  refine (IsLocalization.map_units (Lₚ′[p]) (⟨_, primeDenom_mem N′ σ p⟩ : Sₚ′[p])).mul_left_cancel ?_
  have hd : adicPolynomialMap G σ (algebraMap A P (N.d p.val)) =
      algebraMap Â P′ (N′.d p.val) := by
    rw [N.adicBase.denom_eq _ p.property.one_lt, (adicPolynomialMap G σ).commutes,
      IsScalarTower.algebraMap_apply A Â P′]
  rw [mul_primeFraction, ← fte338_polyPsi_map, ← fte338_primeLoc_algebraMap,
    ← mul_primeFraction, map_mul, fte338_primeLoc_algebraMap, hd]

private theorem fte338_mapsTo_prime (p : Nat.Primes) :
    Set.MapsTo (fte338_primeLoc N p) (primeFractions N σ p U.K : Set (Lₚ[p]))
      (primeFractions N′ σ p U.adicKernel : Set (Lₚ′[p])) := by
  let D := primeFractions N′ σ p U.adicKernel
  let B : Subalgebra P (Lₚ[p]) :=
    { D.toSubring.comap (fte338_primeLoc N p) with
      algebraMap_mem' := fun x => by
        change fte338_primeLoc N p (algebraMap P (Lₚ[p]) x) ∈ D
        rw [fte338_primeLoc_algebraMap]
        exact D.algebraMap_mem _ }
  have hB : primeFractions N σ p U.K ≤ B := by
    refine sInf_le ⟨fun x hx => ?_, fun z hz => ?_⟩
    · change fte338_primeLoc N p (primeFraction N σ p x) ∈ D
      rw [fte338_primeLoc_fraction]
      exact Algebra.mem_sInf.mpr fun C hC => hC.1 _ (Ideal.mem_map_of_mem _ hx)
    · change fte338_primeLoc N p (primeDelta N σ p z) ∈ D
      rw [fte338_primeLoc_delta]
      exact Algebra.mem_sInf.mpr fun C hC => hC.2 _ (Algebra.mem_sInf.mp hz C hC)
  exact fun z hz => hB hz

private theorem fte338_primeLoc_include (p : Nat.Primes) (z : Lₚ[p]) :
    adicLocalizationMap N σ (primeInclude N σ p z) =
      primeInclude N′ σ p (fte338_primeLoc N p z) := by
  refine RingHom.congr_fun
    (f := (adicLocalizationMap N σ).toRingHom.comp (primeInclude N σ p).toRingHom)
    (g := (primeInclude N′ σ p).toRingHom.comp (fte338_primeLoc N p))
    (IsLocalization.ringHom_ext (Sₚ[p]) (RingHom.ext fun x => ?_)) z
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
    fte338_primeLoc_algebraMap, adicLocalizationMap_algebraMap]

private theorem fte338_mapsTo_all
    (hF : Set.MapsTo (adicLocalizationMap N σ) (fractions N σ U.K : Set L) (F′ : Set L′)) :
    Set.MapsTo (adicLocalizationMap N σ) (allFractions N σ U.K : Set L) (F′ : Set L′) := by
  let f := adicLocalizationMap N σ
  have hrad : N.adicBase.prism.I ≤ Ring.jacobson Â := by
    have := Masullo.ADIV.CompletionBridge.completed_isAdicComplete N
    rw [N.adicBase.ideal_eq]
    exact IsAdicComplete.le_jacobson _
  have hp (n : ℕ) (hn : MixedOrders.IsMixed n) : IsUnit (algebraMap A P′ (N.d n)) := by
    have hu : IsUnit (N′.d n) := Ideal.isUnit_of_sub_one_mem_jacobson _
      (hrad (Ideal.Quotient.eq.mp ((N′.residue_mixed n hn).trans (map_one _).symm)))
    rw [IsScalarTower.algebraMap_apply A Â P′, ← N.adicBase.denom_eq n hn.1]
    exact hu.map _
  have hu (n : ℕ) (hn : MixedOrders.IsMixed n) : IsUnit (algebraMap A L′ (N.d n)) := by
    rw [IsScalarTower.algebraMap_apply A P′ L′]
    exact (hp n hn).map _
  let d' (n : ℕ) : P′ := algebraMap A P′ (N.d n)
  have hu' (n : ℕ) (hn : MixedOrders.IsMixed n) : IsUnit (algebraMap P′ L′ (d' n)) :=
    (hp n hn).map _
  have hEq : MixedOrders.fractions F′ U.adicKernel (psiNat N.adicBase.prism σ) N.d hu = F′ :=
    MixedOrders.fractions_eq_of_units (A := P′) F′ U.adicKernel (psiNat N.adicBase.prism σ) d' hu' hp
  rw [← hEq]
  refine MixedOrders.mapsTo_fractions (mixed_isUnit N σ) hu f (adicPolynomialMap G σ)
    (adicLocalizationMap_algebraMap N) hF Ideal.le_comap_map fun n hn x => ?_
  have hn0 := Nat.ne_zero_of_lt hn.1
  rw [psiNat_of_ne G σ hn0, psiNat_of_ne N.adicBase.prism σ hn0]
  exact fte338_polyPsi_map N n hn0 x

private theorem sw328_48_mapsTo_adicAdams :
    Set.MapsTo (adicLocalizationMap N σ) (F : Set L) (F′ : Set L′) := by
  let f := adicLocalizationMap N σ
  let D := U.adicAdams N .primePower
  let B : Subalgebra P L :=
    { D.toSubring.comap f.toRingHom with
      algebraMap_mem' := fun x => by
        change f (algebraMap P L x) ∈ D
        rw [adicLocalizationMap_algebraMap]
        exact D.algebraMap_mem _ }
  have hF : fractions N σ U.K ≤ B := by
    refine Algebra.adjoin_le (Set.iUnion_subset fun p => ?_)
    rintro _ ⟨z, hz, rfl⟩
    change f (primeInclude N σ p z) ∈ D
    rw [fte338_primeLoc_include]
    exact Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, _, fte338_mapsTo_prime U N p hz, rfl⟩)
  cases c with
  | primePower => exact fun _ hz => hF hz
  | all =>
    exact fte338_mapsTo_all U N (fun _ hz => hF hz)
end

/-- The map F → F′ obtained by restricting the coefficient map on the common localizations. -/
def toAdicAdams : F →ₐ[A] F′ :=
  MixedOrders.restrict (adicLocalizationMap N σ) (sw328_48_mapsTo_adicAdams U N c)

/-- The image of a fraction is its image under the localization map. -/
theorem toAdicAdams_val (x : F) :
    (U.toAdicAdams N c x).val = adicLocalizationMap N σ x.val := by rfl

/-- Paper: Complete Lemma II.3.3.2.1, p. 179. The map F → E of (II.3.3.2.2), for either
choice of fractions in the source. -/
@[expose] def toAdicEnvelope : F →ₐ[A] E :=
  (Algebra.ofId F′ (AdicCompletion (IF′) F′)).restrictScalars A |>.comp (U.toAdicAdams N c)

local notation "jet′" r => ℚ ⊗[ℤ] (P′ ⧸ U.adicKernel ^ r)

/-- The rational jet of the base-changed polynomial ring. -/
@[expose] def adicPolyJet (r : ℕ) : P′ →+* jet′ r :=
  (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := P′ ⧸ U.adicKernel ^ r)).toRingHom.comp
    (Ideal.Quotient.mk (U.adicKernel ^ r))

section
private theorem fte338_adicKernel_base :
    N.adicBase.prism.I.map (algebraMap Â P′) ≤ U.adicKernel := by
  rw [N.adicBase.ideal_eq, Ideal.map_map, ← IsScalarTower.algebraMap_eq A Â P′]
  have h := Ideal.map_mono (f := (adicPolynomialMap G σ).toRingHom) U.base_le_K
  have he : (adicPolynomialMap G σ).toRingHom.comp (algebraMap A P) = algebraMap A P′ :=
    RingHom.ext (adicPolynomialMap G σ).commutes
  rwa [Ideal.map_map, he] at h

private theorem sw328_48_jet_denom_units (r : ℕ) (s : S′) :
    IsUnit (U.adicPolyJet r s.val) := by
  rcases eq_or_ne r 0 with rfl | hr
  · have h : Subsingleton (P′ ⧸ U.adicKernel ^ 0) :=
      Ideal.Quotient.subsingleton_iff.mpr (by rw [pow_zero, Ideal.one_eq_top])
    let f := Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := P′ ⧸ U.adicKernel ^ 0)
    have h01 : (0 : jet′ 0) = 1 := by
      rw [← map_zero f, ← map_one f, Subsingleton.elim (0 : P′ ⧸ U.adicKernel ^ 0) 1]
    have := subsingleton_of_zero_eq_one h01
    exact isUnit_of_subsingleton _
  · exact N′.rationalJet_isUnit (fte338_adicKernel_base U N) ⟨r, Nat.pos_of_ne_zero hr⟩ s
end

/-- Evaluation of fractions over Â in the rational jet (P′/K′ʳ)ℚ. -/
def adicAdamsJet (r : ℕ) : F′ →+* jet′ r :=
  (IsLocalization.lift (sw328_48_jet_denom_units U N r)).comp (Subalgebra.val F′).toRingHom

/-- On polynomials the jet is the quotient by K′ʳ followed by rationalization. -/
theorem adicAdamsJet_algebraMap (r : ℕ) (x : P′) :
    U.adicAdamsJet N r (algebraMap P′ F′ x) =
      U.adicPolyJet r x := by
  let lift : L′ →+* jet′ r := IsLocalization.lift (sw328_48_jet_denom_units U N r)
  have h : (Subalgebra.val F′) (algebraMap P′ F′ x) = algebraMap P′ L′ x :=
    (Subalgebra.val F′).commutes x
  change lift ((Subalgebra.val F′) (algebraMap P′ F′ x)) = _
  exact (congrArg lift h).trans (IsLocalization.lift_eq (sw328_48_jet_denom_units U N r) x)

section
private theorem sw328_48_pow_le_jet_ker (r : ℕ) :
    (IF′) ^ r ≤ RingHom.ker (U.adicAdamsJet N r) := by
  rw [U.adicAdams_baseIdeal N, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]
  intro a ha
  have hx : algebraMap Â P′ a ∈ U.adicKernel ^ r :=
    Ideal.pow_right_mono (fte338_adicKernel_base U N) r
      (Ideal.map_pow (algebraMap Â P′) N.adicBase.prism.I r ▸ Ideal.mem_map_of_mem _ ha)
  rw [Ideal.mem_comap, RingHom.mem_ker, IsScalarTower.algebraMap_apply Â P′ F′,
    U.adicAdamsJet_algebraMap, adicPolyJet, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx,
    map_zero]
end

/-- The completed rational jet, obtained by projecting E to F′/IʳF′ and then evaluating. -/
def adicEnvelopeJet (r : ℕ) : E →+* jet′ r :=
  (Ideal.Quotient.lift ((IF′) ^ r) (U.adicAdamsJet N r)
    (fun _ h => sw328_48_pow_le_jet_ker U N r h)).comp (AdicCompletion.evalₐ (IF′) r).toRingHom

/-- The completed jet is evaluated on any representative of the rth projection. -/
theorem adicEnvelopeJet_apply (r : ℕ) (x : E) (y : F′)
    (hy : AdicCompletion.evalₐ (IF′) r x = Ideal.Quotient.mk _ y) :
    U.adicEnvelopeJet N r x = U.adicAdamsJet N r y := by
  let lift := Ideal.Quotient.lift ((IF′) ^ r) (U.adicAdamsJet N r)
    (fun _ h => sw328_48_pow_le_jet_ker U N r h)
  change lift (AdicCompletion.evalₐ (IF′) r x) = _
  exact congrArg lift hy

/-- Paper: Complete Lemma II.3.3.2.1, p. 179. The ideal Gᵣ(E) of (II.3.3.2.1), using
the original scalar factorial bᵣ. -/
@[expose] def adicEnvelopeWeighted (r : ℕ) : Ideal E :=
  weightedKernel (algebraMap A E (N.b r)) (U.adicEnvelopeJet N r)

section
local notation "jet[" r "]" => ℚ ⊗[ℤ] (P ⧸ U.K ^ r)

private theorem fte338_kernelPow_map (r : ℕ) :
    (U.K ^ r).map (adicPolynomialMap G σ).toRingHom = U.adicKernel ^ r :=
  Ideal.map_pow _ _ _

private def fte338_polyQuotMap (r : ℕ) : (P ⧸ U.K ^ r) →+* (P′ ⧸ U.adicKernel ^ r) :=
  Ideal.quotientMap _ (adicPolynomialMap G σ).toRingHom
    (Ideal.le_comap_of_map_le (fte338_kernelPow_map U r).le)

private def fte338_intAlgHom {B C : Type*} [CommRing B] [CommRing C] [Algebra ℤ B] [Algebra ℤ C]
    (f : B →+* C) : B →ₐ[ℤ] C where
  __ := f
  commutes' z := RingHom.congr_fun
    (Subsingleton.elim (f.comp (algebraMap ℤ B)) (algebraMap ℤ C)) z

private def fte338_jetMap (r : ℕ) : jet[r] →ₐ[ℚ] (jet′ r) :=
  Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) (fte338_intAlgHom (fte338_polyQuotMap U r))

private theorem fte338_polyJet_map (r : ℕ) (x : P) :
    fte338_jetMap U r (U.polyJet r x) = U.adicPolyJet r (adicPolynomialMap G σ x) := by
  change fte338_jetMap U r (1 ⊗ₜ[ℤ] (Ideal.Quotient.mk (U.K ^ r) x)) =
    1 ⊗ₜ[ℤ] (Ideal.Quotient.mk (U.adicKernel ^ r) (adicPolynomialMap G σ x))
  rfl

private theorem fte338_jet_map (r : ℕ) (x : F) :
    U.adicEnvelopeJet N r (U.toAdicEnvelope N c x) = fte338_jetMap U r (U.eta N c r x) := by
  let g : L′ →+* jet′ r := IsLocalization.lift (sw328_48_jet_denom_units U N r)
  have he : g.comp (adicLocalizationMap N σ).toRingHom =
      (fte338_jetMap U r).toRingHom.comp (U.tau N r) := by
    refine IsLocalization.ringHom_ext S (RingHom.ext fun y => ?_)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      adicLocalizationMap_algebraMap, U.tau_algebraMap, fte338_polyJet_map]
    change g (algebraMap P′ L′ (adicPolynomialMap G σ y)) = _
    exact IsLocalization.lift_eq (sw328_48_jet_denom_units U N r) _
  refine (U.adicEnvelopeJet_apply N r _ (U.toAdicAdams N c x) ?_).trans
    (RingHom.congr_fun he x.val)
  exact AdicCompletion.evalₐ_of (IF′) r _

private theorem sw328_48_basePow_le (s : ℕ) :
    (G.I ^ s).map (algebraMap A F) ≤
      ((G.I ^ s).map (algebraMap A E)).comap (U.toAdicEnvelope N c).toRingHom := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
  exact le_of_eq (congrArg (fun f => (G.I ^ s).map f)
    (RingHom.ext (U.toAdicEnvelope N c).commutes))

private theorem sw328_48_precision_le (s r : ℕ) :
    (G.I ^ s).map (algebraMap A F) ⊔ U.weighted N c r ≤
      ((G.I ^ s).map (algebraMap A E) ⊔ U.adicEnvelopeWeighted N r).comap
        (U.toAdicEnvelope N c).toRingHom := by
  apply sup_le ((sw328_48_basePow_le U N c s).trans (Ideal.comap_mono le_sup_left))
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_weightedKernel_iff _ _ x).mp hx
  apply le_sup_right (a := (G.I ^ s).map (algebraMap A E))
  change U.toAdicEnvelope N c (algebraMap A F (N.b r) * y) ∈ U.adicEnvelopeWeighted N r
  rw [map_mul, (U.toAdicEnvelope N c).commutes]
  exact (mem_weightedKernel_iff _ _ _).mpr
    ⟨_, by rw [fte338_jet_map, hy, map_zero], rfl⟩
end

/-- The first map of (II.3.3.2.2), induced by F → E on the quotients modulo Iˢ. -/
def adicModPowMap (s : ℕ+) :
    (F ⧸ (G.I ^ s.val).map (algebraMap A F)) →ₐ[A]
      (E ⧸ (G.I ^ s.val).map (algebraMap A E)) :=
  Ideal.quotientMapₐ _ (U.toAdicEnvelope N c) (sw328_48_basePow_le U N c s.val)

/-- The value of the base-precision map on a fraction. -/
theorem adicModPowMap_mk (s : ℕ+) (x : F) :
    U.adicModPowMap N c s (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (U.toAdicEnvelope N c x) := by rfl

/-- The second map of (II.3.3.2.2), induced by F → E on the quotients by Iˢ and Gᵣ. -/
def adicPrecisionMap (s r : ℕ+) :
    (F ⧸ ((G.I ^ s.val).map (algebraMap A F) ⊔ U.weighted N c r.val)) →ₐ[A]
      (E ⧸ ((G.I ^ s.val).map (algebraMap A E) ⊔ U.adicEnvelopeWeighted N r.val)) :=
  Ideal.quotientMapₐ _ (U.toAdicEnvelope N c) (sw328_48_precision_le U N c s.val r.val)

/-- The value of the two-precision map on a fraction. -/
theorem adicPrecisionMap_mk (s r : ℕ+) (x : F) :
    U.adicPrecisionMap N c s r (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (U.toAdicEnvelope N c x) := by rfl

section

open TauCeti DeltaRing

private def fte338_primeAdjoin (p : Nat.Primes) : Subalgebra P′ (Lₚ′[p]) :=
  Algebra.adjoin P′ (fte338_primeLoc N p '' (primeFractions N σ p U.K : Set (Lₚ[p])))

private theorem fte338_primeAdjoin_delta (p : Nat.Primes) (z : Lₚ′[p])
    (hz : z ∈ fte338_primeAdjoin U N p) : primeDelta N′ σ p z ∈ fte338_primeAdjoin U N p := by
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨D, _, hδ, hpoly⟩ := PrimeReduction.localizedDelta_spec N′ σ p
  let : DeltaRing p.val (Lₚ′[p]) := D
  rw [← hδ]
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    rw [hδ, ← fte338_primeLoc_delta]
    refine Algebra.subset_adjoin ⟨_, Algebra.mem_sInf.mpr fun B hB => ?_, rfl⟩
    exact hB.2 _ (Algebra.mem_sInf.mp hx B hB)
  | algebraMap x =>
    obtain ⟨y, hy⟩ := hpoly x
    rw [hy]
    exact Subalgebra.algebraMap_mem _ _
  | add x y hx hy ihx ihy =>
    rw [delta_add, addCorrection_def]
    exact add_mem (add_mem ihx ihy) (neg_mem (sum_mem fun i _ =>
      mul_mem (mul_mem (pow_mem hx _) (pow_mem hy _)) (natCast_mem _ _)))
  | mul x y hx hy ihx ihy =>
    rw [delta_mul]
    exact add_mem (add_mem (mul_mem (pow_mem hx _) ihy) (mul_mem (pow_mem hy _) ihx))
      (mul_mem (mul_mem (natCast_mem _ _) ihx) ihy)

private theorem fte338_primeAdjoin_fraction (p : Nat.Primes) (x : P′) (hx : x ∈ U.adicKernel) :
    primeFraction N′ σ p x ∈ fte338_primeAdjoin U N p := by
  let g := (algebraMap P′ (Lₚ′[p])).comp (polyPsi N.adicBase.prism σ p.val p.property.ne_zero)
  let d : Sₚ′[p] := ⟨_, primeDenom_mem N′ σ p⟩
  let hu := IsLocalization.map_units (Lₚ′[p]) d
  have hg (y : P′) : primeFraction N′ σ p y = ↑hu.unit⁻¹ * g y := by
    apply hu.mul_left_cancel
    change algebraMap P′ (Lₚ′[p]) (algebraMap Â P′ (N′.d p.val)) * _ = _
    rw [mul_primeFraction, ← mul_assoc, hu.mul_val_inv, one_mul]
    rfl
  have hK : U.adicKernel = Ideal.span ((adicPolynomialMap G σ).toRingHom '' (U.K : Set P)) := by
    rw [← Ideal.map_span, Ideal.span_eq]
    rfl
  rw [hK] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    change primeFraction N′ σ p (adicPolynomialMap G σ a) ∈ fte338_primeAdjoin U N p
    rw [← fte338_primeLoc_fraction N p a]
    exact Algebra.subset_adjoin ⟨_, Algebra.mem_sInf.mpr fun B hB => hB.1 a ha, rfl⟩
  | zero => rw [hg, map_zero, mul_zero]; exact zero_mem _
  | add x y _ _ hx hy =>
    rw [hg, map_add, mul_add, ← hg, ← hg]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, hg, map_mul, mul_left_comm, ← hg]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) hx

private theorem fte338_poly_mem (D : Subalgebra Â L′)
    (h : ∀ x : P, algebraMap P′ L′ (adicPolynomialMap G σ x) ∈ D) (x : P′) :
    algebraMap P′ L′ x ∈ D := by
  induction x using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply Â P′ L′]
    exact D.algebraMap_mem a
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | mul_X x j hx =>
    have hj : adicPolynomialMap G σ (MvPolynomial.X j) = MvPolynomial.X j := MvPolynomial.map_X _ _
    rw [map_mul, ← hj]
    exact mul_mem hx (h _)

private theorem fte338_adams_le (D : Subalgebra Â L′)
    (h : Set.MapsTo (adicLocalizationMap N σ) (F : Set L) (D : Set L′)) :
    F′.restrictScalars Â ≤ D := by
  have hF : fractions N σ U.K ≤ F := by
    cases c
    · exact le_rfl
    · exact MixedOrders.le_fractions _ _ _ _ _
  have hp : ∀ x : P′, algebraMap P′ L′ x ∈ D :=
    fte338_poly_mem N D fun y => by
      rw [← adicLocalizationMap_algebraMap]
      exact h (Subalgebra.algebraMap_mem F y)
  let B : Subalgebra P′ L′ := { D.toSubring with algebraMap_mem' := hp }
  change fractions N′ σ U.adicKernel ≤ B
  refine Algebra.adjoin_le (Set.iUnion_subset fun p => ?_)
  rintro _ ⟨z, hz, rfl⟩
  have hle : primeFractions N′ σ p U.adicKernel ≤ fte338_primeAdjoin U N p :=
    sInf_le ⟨fte338_primeAdjoin_fraction U N p, fte338_primeAdjoin_delta U N p⟩
  have ht : z ∈ Algebra.adjoin P′ (fte338_primeLoc N p '' (primeFractions N σ p U.K : Set (Lₚ[p]))) :=
    hle hz
  clear hz hle
  change primeInclude N′ σ p z ∈ D
  induction ht using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    rw [← fte338_primeLoc_include]
    exact h (hF (Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, x, hx, rfl⟩)))
  | algebraMap x => rw [AlgHom.commutes]; exact hp x
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

private theorem fte338_exists_locEquiv :
    ∃ e : (Â ⊗[A] L) ≃ₐ[Â] L′, ∀ x : L, e (1 ⊗ₜ[A] x) = adicLocalizationMap N σ x := by
  let e : (Â ⊗[A] P) ≃ₐ[Â] P′ := MvPolynomial.algebraTensorAlgEquiv A Â
  have he (x : P) : e (1 ⊗ₜ[A] x) = adicPolynomialMap G σ x := by
    apply e.symm.injective
    exact (e.symm_apply_apply _).trans (adicPolynomialMap_eq_tensor x).symm
  let : Algebra (Â ⊗[A] P) L′ := ((algebraMap P′ L′).comp e.toRingHom).toAlgebra
  let : IsScalarTower Â (Â ⊗[A] P) L′ := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap Â L′ a = algebraMap P′ L′ (e (algebraMap Â (Â ⊗[A] P) a))
    rw [e.commutes, IsScalarTower.algebraMap_apply Â P′ L′]
  let M := (S).map (Algebra.TensorProduct.includeRight (R := A) (A := Â))
  have hM : M.map e.toRingEquiv = S′ := by
    rw [← fte338_denoms_map N, ← fte338_polyDenoms_map]
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (he x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, he x⟩
  have : IsLocalization M L′ :=
    IsLocalization.of_ringEquiv_left e.toRingEquiv hM fun _ => rfl
  let j := IsLocalization.tensorProductEquivOfMapIncludeRight A Â S L L′
  refine ⟨j, fun x => RingHom.congr_fun
    (f := j.toRingHom.comp (Algebra.TensorProduct.includeRight (R := A) (A := Â)).toRingHom)
    (g := (adicLocalizationMap N σ).toRingHom)
    (IsLocalization.ringHom_ext S (RingHom.ext fun y => ?_)) x⟩
  change j (1 ⊗ₜ[A] algebraMap P L y) = adicLocalizationMap N σ (algebraMap P L y)
  rw [adicLocalizationMap_algebraMap, IsLocalization.tensorProductEquivOfMapIncludeRight_tmul]
  exact congrArg (algebraMap P′ L′) (he y)

private theorem fte338_exists_adamsEquiv :
    ∃ e : (Â ⊗[A] F) ≃ₐ[Â] F′, ∀ x : F, e (1 ⊗ₜ[A] x) = U.toAdicAdams N c x := by
  let f := AlgHom.liftEquiv A Â F F′ (U.toAdicAdams N c)
  let i := ((Subalgebra.val F′).restrictScalars Â)
  let j := ((Subalgebra.val F).restrictScalars A)
  obtain ⟨e, he⟩ := fte338_exists_locEquiv N (σ := σ)
  have hf (x : F) : f (1 ⊗ₜ[A] x) = U.toAdicAdams N c x := by
    exact (AlgHom.liftEquiv_tmul _ _ _).trans (one_smul _ _)
  have hz : i.comp f = e.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id Â Â) j) := by
    refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun x => ?_)
    change i (f (1 ⊗ₜ[A] x)) = e (1 ⊗ₜ[A] j x)
    rw [hf, he]
    exact U.toAdicAdams_val N c x
  have hinj : Function.Injective f := by
    have := N.noetherian
    have hflat : Module.Flat A Â := inferInstance
    have hj := Module.Flat.lTensor_preserves_injective_linearMap (M := Â) j.toLinearMap
      (show Function.Injective j from Subtype.val_injective)
    have he' : Function.Injective (e.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id Â Â) j)) :=
      e.injective.comp (show Function.Injective (j.toLinearMap.lTensor Â) from hj)
    rw [← hz] at he'
    exact fun _ _ h => he' (congrArg i h)
  have hsurj : Function.Surjective f := by
    have hD : F′.restrictScalars Â ≤ (i.comp f).range := by
      apply fte338_adams_le U N c
      intro x hx
      let y : F := ⟨x, hx⟩
      exact ⟨1 ⊗ₜ[A] y, (congrArg i (hf y)).trans (U.toAdicAdams_val N c y)⟩
    intro x
    obtain ⟨y, hy⟩ := hD x.property
    exact ⟨y, Subtype.ext hy⟩
  exact ⟨AlgEquiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

private theorem fte338_baseChange_quotPow {B C : Type*} [CommRing B] [CommRing C]
    [Algebra A B] [Algebra Â C] [Algebra A C] [IsScalarTower A Â C]
    (s : ℕ) (fg : G.I.FG) (f : B →ₐ[A] C) (e : (Â ⊗[A] B) ≃ₐ[Â] C)
    (he : ∀ x, e (1 ⊗ₜ[A] x) = f x) :
    ∃ q : (C ⧸ (G.I ^ s).map (algebraMap A C)) ≃+* (B ⧸ (G.I ^ s).map (algebraMap A B)),
      ∀ x, q (Ideal.Quotient.mk _ (f x)) = Ideal.Quotient.mk _ x := by
  let M := (G.I ^ s).map (algebraMap A Â)
  have h : (G.I ^ s).map (algebraMap A C) =
      (M.map (algebraMap Â (Â ⊗[A] B))).map e.toRingHom := by
    have he' : e.toRingHom.comp (algebraMap Â (Â ⊗[A] B)) = algebraMap Â C := RingHom.ext e.commutes
    dsimp only [M]
    rw [Ideal.map_map, he', Ideal.map_map, ← IsScalarTower.algebraMap_eq A Â C]
  let q₁ := Ideal.quotientEquivAlg (M.map (algebraMap Â (Â ⊗[A] B)))
    ((G.I ^ s).map (algebraMap A C)) e h
  let q₂ := Algebra.TensorProduct.quotientTensorEquiv (R := A) A B Â M
  let q₃ := Algebra.TensorProduct.congr (AdicCompletion.quotientMapPowAlgEquiv fg s)
    (AlgEquiv.refl : B ≃ₐ[A] B)
  let q₄ := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (G.I ^ s)
  refine ⟨q₁.symm.toRingEquiv.trans (q₂.symm.toRingEquiv.trans
    (q₃.toRingEquiv.trans q₄.symm.toRingEquiv)), fun x => ?_⟩
  have h₁ : q₁.symm (Ideal.Quotient.mk _ (f x)) = Ideal.Quotient.mk _ ((1 : Â) ⊗ₜ[A] x) := by
    apply q₁.injective
    rw [q₁.apply_symm_apply]
    exact congrArg (Ideal.Quotient.mk _) (he x).symm
  have h₂ : q₂.symm (Ideal.Quotient.mk _ ((1 : Â) ⊗ₜ[A] x)) = (1 : Â ⧸ M) ⊗ₜ[A] x := by
    exact (Algebra.TensorProduct.quotientTensorEquiv_symm_apply_tmul A B Â M 1 x).trans
      (congrArg (fun a => a ⊗ₜ[A] x) (map_one _))
  have h₃ : q₃ ((1 : Â ⧸ M) ⊗ₜ[A] x) = (1 : A ⧸ G.I ^ s) ⊗ₜ[A] x := by
    change (AdicCompletion.quotientMapPowAlgEquiv fg s 1) ⊗ₜ[A] x = _
    rw [map_one]
  simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, h₁, h₂, h₃]
  exact q₄.symm_apply_apply (Ideal.Quotient.mk _ x)

private theorem fte338_eval_ker {B : Type*} [CommRing B] [Algebra A B]
    (fg : G.I.FG) (r : ℕ) :
    let K := G.I.map (algebraMap A B)
    let D := AdicCompletion K B
    RingHom.ker (AdicCompletion.evalₐ K r).toRingHom = (G.I ^ r).map (algebraMap A D) := by
  intro K D
  have hf : K.FG := fg.map _
  refine (AdicCompletion.ker_evalₐ_eq_map_powTC hf r).trans ?_
  change (((G.I.map (algebraMap A B)) ^ r).map (algebraMap B D)) = _
  rw [← Ideal.map_pow, Ideal.map_map, ← IsScalarTower.algebraMap_eq A B D]

private theorem fte338_completion_quotPow {B : Type*} [CommRing B] [Algebra A B]
    (fg : G.I.FG) (s : ℕ) :
    let K := G.I.map (algebraMap A B)
    let D := AdicCompletion K B
    ∃ q : (D ⧸ (G.I ^ s).map (algebraMap A D)) ≃+* (B ⧸ (G.I ^ s).map (algebraMap A B)),
      ∀ x, q (Ideal.Quotient.mk _ (algebraMap B D x)) = Ideal.Quotient.mk _ x := by
  intro K D
  let g : D →+* (B ⧸ K ^ s) := (AdicCompletion.evalₐ K s).toRingHom
  have hg : Function.Surjective g := AdicCompletion.surjective_evalₐ K s
  have hD : (G.I ^ s).map (algebraMap A D) = RingHom.ker g := (fte338_eval_ker fg s).symm
  have hK : K ^ s = (G.I ^ s).map (algebraMap A B) := (Ideal.map_pow _ _ _).symm
  let qD := Ideal.quotEquivOfEq hD
  let qK := RingHom.quotientKerEquivOfSurjective hg
  let qB := Ideal.quotEquivOfEq hK
  refine ⟨qD.trans (qK.trans qB), fun x => ?_⟩
  have hD' := Ideal.quotEquivOfEq_mk hD (algebraMap B D x)
  have hK' := (RingHom.quotientKerEquivOfSurjective_apply_mk hg (algebraMap B D x)).trans
    (AdicCompletion.evalₐ_of K s x)
  exact ((congrArg (fun y => qB (qK y)) hD').trans (congrArg qB hK')).trans
    (Ideal.quotEquivOfEq_mk hK x)

end

/-- Paper: Complete Lemma II.3.3.2.1, p. 179. Clauses c1 and c5. For either choice of fractions
and every positive s, the comparison F/IˢF → E/IˢE is an isomorphism of A-algebras. -/
theorem isIso_adicModPowMap (s : ℕ+) : IsIso (CommAlgCat.ofHom (U.adicModPowMap N c s)) := by
  have := N.noetherian
  have hfg : G.I.FG := G.I.fg_of_isNoetherianRing
  obtain ⟨e, he⟩ := fte338_exists_adamsEquiv U N c
  obtain ⟨q, hq⟩ := fte338_baseChange_quotPow s.val hfg (U.toAdicAdams N c) e he
  obtain ⟨qE, hqE⟩ := fte338_completion_quotPow (B := F′) hfg s.val
  let j := qE.trans q
  have hj : Function.LeftInverse j (U.adicModPowMap N c s) := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [adicModPowMap_mk]
    exact (congrArg q (hqE (U.toAdicAdams N c y))).trans (hq y)
  let f := U.adicModPowMap N c s
  have hbij : Function.Bijective f := ⟨hj.injective, fun x => ⟨j x, j.injective (hj _)⟩⟩
  exact (CommAlgCat.isoMk (AlgEquiv.ofBijective f hbij)).isIso_hom

section

private theorem fte338_polyQuot_split (r : ℕ) :
    ∃ g : (P′ ⧸ U.adicKernel ^ r) →+* (P ⧸ U.K ^ r),
      Function.LeftInverse g (fte338_polyQuotMap U r) := by
  have hi : (G.I ^ r).map (algebraMap A P) ≤ U.K ^ r := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono U.base_le_K r
  let g₀ := Ideal.quotientMap (U.K ^ r) (algebraMap A P) (Ideal.le_comap_of_map_le hi)
  let g := MvPolynomial.eval₂Hom (g₀.comp (AdicCompletion.evalₐ G.I r).toRingHom)
    (fun j : σ => Ideal.Quotient.mk (U.K ^ r) (MvPolynomial.X j))
  have hg : g.comp (adicPolynomialMap G σ).toRingHom = Ideal.Quotient.mk (U.K ^ r) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun j => ?_
    · change g (MvPolynomial.map (algebraMap A Â) (MvPolynomial.C a)) = _
      simp only [MvPolynomial.map_C, g, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
      exact congrArg g₀ (AdicCompletion.evalₐ_of G.I r a)
    · change g (MvPolynomial.map (algebraMap A Â) (MvPolynomial.X j)) = _
      simp only [MvPolynomial.map_X, g, MvPolynomial.eval₂Hom_X']
  have hker : U.adicKernel ^ r ≤ RingHom.ker g := by
    rw [← fte338_kernelPow_map, Ideal.map_le_iff_le_comap, RingHom.comap_ker, hg, Ideal.mk_ker]
  let inv := Ideal.Quotient.lift (U.adicKernel ^ r) g fun _ hx => hker hx
  refine ⟨inv, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact RingHom.congr_fun hg x

private theorem fte338_jetMap_injective (r : ℕ) : Function.Injective (fte338_jetMap U r) := by
  obtain ⟨g, hg⟩ := fte338_polyQuot_split U r
  have hi : (fte338_intAlgHom g).comp (fte338_intAlgHom (fte338_polyQuotMap U r)) = AlgHom.id ℤ _ :=
    AlgHom.ext hg
  let inv := Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) (fte338_intAlgHom g)
  apply Function.LeftInverse.injective (g := inv)
  intro x
  rw [← AlgHom.comp_apply]
  dsimp only [inv]
  rw [fte338_jetMap, ← Algebra.TensorProduct.map_comp, hi,
    AlgHom.id_comp, Algebra.TensorProduct.map_id, AlgHom.id_apply]

private theorem fte338_envelopeJet_kills (r : ℕ) :
    (G.I ^ r).map (algebraMap A E) ≤ RingHom.ker (U.adicEnvelopeJet N r) := by
  have := N.noetherian
  intro x hx
  have h : x ∈ RingHom.ker (AdicCompletion.evalₐ (IF′) r).toRingHom := by
    rw [fte338_eval_ker (B := F′) G.I.fg_of_isNoetherianRing r]
    exact hx
  have he := (RingHom.mem_ker.mp h).trans (map_zero (Ideal.Quotient.mk ((IF′) ^ r))).symm
  rw [RingHom.mem_ker, U.adicEnvelopeJet_apply N r x 0 he, map_zero]

private theorem fte338_modPow_bijective (s : ℕ+) : Function.Bijective (U.adicModPowMap N c s) := by
  have := U.isIso_adicModPowMap N c s
  let i := asIso (CommAlgCat.ofHom (U.adicModPowMap N c s))
  let e := CommAlgCat.algEquivOfIso i
  have he : e.toAlgHom = U.adicModPowMap N c s := by
    change i.hom.hom = _
    simp only [i, asIso_hom, CommAlgCat.hom_ofHom]
  rw [← he]
  exact e.bijective

private theorem fte338_approx (s : ℕ+) (x : E) :
    ∃ y : F, U.toAdicEnvelope N c y - x ∈ (G.I ^ s.val).map (algebraMap A E) := by
  obtain ⟨z, hz⟩ := (fte338_modPow_bijective U N c s).2 (Ideal.Quotient.mk _ x)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨y, Ideal.Quotient.eq.mp hz⟩

private theorem fte338_precision_comap (s r : ℕ+) :
    ((G.I ^ s.val).map (algebraMap A E) ⊔ U.adicEnvelopeWeighted N r.val).comap
        (U.toAdicEnvelope N c).toRingHom ≤
      (G.I ^ s.val).map (algebraMap A F) ⊔ U.weighted N c r.val := by
  let f := U.toAdicEnvelope N c
  intro x hx
  obtain ⟨v, hv, z, hz, heq⟩ := Submodule.mem_sup.mp (Ideal.mem_comap.mp hx)
  obtain ⟨w, hw, rfl⟩ := (mem_weightedKernel_iff _ _ z).mp hz
  let t : ℕ+ := ⟨max s.val r.val, s.pos.trans_le (le_max_left _ _)⟩
  obtain ⟨y, hy⟩ := fte338_approx U N c t w
  have hs := Ideal.map_mono (Ideal.pow_le_pow_right (le_max_left s.val r.val)) hy
  have hr := Ideal.map_mono (Ideal.pow_le_pow_right (le_max_right s.val r.val)) hy
  have hjet := fte338_envelopeJet_kills U N r.val hr
  have hy0 : U.eta N c r.val y = 0 := by
    apply fte338_jetMap_injective U r.val
    rw [map_zero, ← fte338_jet_map]
    rwa [RingHom.mem_ker, map_sub, sub_eq_zero, hw] at hjet
  let b := N.b r.val
  change v + algebraMap A E b * w = f x at heq
  have hd : f (x - algebraMap A F b * y) = v - algebraMap A E b * (f y - w) := by
    rw [map_sub, map_mul, f.commutes, ← heq]
    ring
  have hmem : f (x - algebraMap A F b * y) ∈ (G.I ^ s.val).map (algebraMap A E) := by
    rw [hd]
    exact sub_mem hv (Ideal.mul_mem_left _ _ hs)
  have hsmall : x - algebraMap A F b * y ∈ (G.I ^ s.val).map (algebraMap A F) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply (fte338_modPow_bijective U N c s).1
    rw [adicModPowMap_mk, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  exact Submodule.mem_sup.mpr ⟨_, hsmall, _, (mem_weightedKernel_iff _ _ _).mpr ⟨y, hy0, rfl⟩,
    sub_add_cancel _ _⟩

end

/-- Paper: Complete Lemma II.3.3.2.1, p. 179. Clauses c2 and c5. For either choice of fractions
and independently positive s and r, the comparison modulo Iˢ and Gᵣ is an isomorphism. -/
theorem isIso_adicPrecisionMap (s r : ℕ+) :
    IsIso (CommAlgCat.ofHom (U.adicPrecisionMap N c s r)) := by
  let f := U.adicPrecisionMap N c s r
  have hinj : Function.Injective f :=
    Ideal.quotientMap_injective' (H := sw328_48_precision_le U N c s.val r.val)
      (fte338_precision_comap U N c s r)
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := fte338_approx U N c s x
    exact ⟨Ideal.Quotient.mk _ y, Ideal.Quotient.eq.mpr (Ideal.mem_sup_left hy)⟩
  exact (CommAlgCat.isoMk (AlgEquiv.ofBijective f ⟨hinj, hsurj⟩)).isIso_hom

/-- Paper: Complete Lemma II.3.3.2.1, p. 179. Clauses c3 and c5. For either choice of fractions,
the special fibre F/IF is the ordinary divided power envelope over A₀, via reduction on P. -/
theorem exists_adicSpecialFibre :
    let : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
    ∃ e : (F ⧸ G.I.map (algebraMap A F)) ≃ₐ[A ⧸ G.I] U.pdEnvelope.object,
      ∀ x : P, e (Ideal.Quotient.mk _ (algebraMap P F x)) =
        U.pdEnvelope.algebraMap.toRingHom (MvPolynomial.map (Ideal.Quotient.mk G.I) x) := by
  let : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
  obtain ⟨ρ⟩ := U.exists_reduction N c
  let e := (Ideal.quotEquivOfEq ρ.ker.symm).trans
    (RingHom.quotientKerEquivOfSurjective ρ.surjective)
  refine ⟨AlgEquiv.ofCommutes e ?_, ρ.base⟩
  intro a₀
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a₀
  exact (ρ.base (algebraMap A P a)).trans (by
    exact (congrArg U.pdEnvelope.algebraMap.toRingHom (MvPolynomial.map_C _ _)).trans
      (RingHom.congr_fun U.pdEnvelope.algebraMap_comp (Ideal.Quotient.mk G.I a)))

/-- Paper: Complete Lemma II.3.3.2.1, p. 179. Clauses c4 and c5. The reduction F/IF is
integer-torsion-free for either choice of fractions. -/
theorem adicSpecialFibre_isAddTorsionFree :
    IsAddTorsionFree (F ⧸ G.I.map (algebraMap A F)) := by
  let : Algebra (A ⧸ G.I) U.pdEnvelope.object := U.pdEnvelope.structureMap.toRingHom.toAlgebra
  obtain ⟨e, _⟩ := U.exists_adicSpecialFibre N c
  have : Module.Flat ℤ U.pdEnvelope.object := (PrimeReduction.presentation_flat U N).1
  have : HasUniqueDiv U.pdEnvelope.object := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  exact e.toRingEquiv.injective.isAddTorsionFree e.toRingEquiv.toAddMonoidHom

/-- The mixed denominators become units of Â, so adjoining the extra fractions there
gives the same subalgebra. In particular either choice gives the same E. -/
theorem adicAdams_all_eq_primePower :
    U.adicAdams N .all = U.adicAdams N .primePower := by
  have : IsNoetherianRing A := N.noetherian
  have : IsAdicComplete (G.I.map (algebraMap A Â)) Â :=
    AdicCompletion.isAdicComplete_self G.I G.I.fg_of_isNoetherianRing
  have hrad : N.adicBase.prism.I ≤ Ring.jacobson Â := by
    rw [N.adicBase.ideal_eq]
    exact IsAdicComplete.le_jacobson _
  have hu (n : ℕ) (hn : MixedOrders.IsMixed n) : IsUnit (Normalized.d N′ n) := by
    apply Ideal.isUnit_of_sub_one_mem_jacobson
    apply hrad
    exact Ideal.Quotient.eq.mp ((Normalized.residue_mixed N′ n hn).trans (map_one _).symm)
  exact MixedOrders.fractions_eq_of_units _ _ _ _ (mixed_isUnit N′ σ) hu

end Presentation

/-- The cyclotomic base and the affine-line presentation give a joint witness for both
choices of fractions and all positive precisions. The base ideal is nonzero and the
base is incomplete, and the presentation ideal is nonzero and proper. -/
theorem fractionTruncationExact_cyclotomicWitness :
    ∃ (G : Prism (Polynomial ℤ)) (_ : Normalized G),
      (∀ n, G.J n = Ideal.span {Polynomial.cyclotomic n ℤ}) ∧
      (∀ (n : ℕ) (hn : n ≠ 0), G.psi n hn Polynomial.X = Polynomial.X ^ n) ∧
      G.I = Ideal.span {Polynomial.X - 1} ∧ G.I ≠ ⊥ ∧
      ¬ IsAdicComplete G.I (Polynomial ℤ) ∧
      (linePresentation G).K ≠ ⊥ ∧ (linePresentation G).K ≠ ⊤ := by
  obtain ⟨G, hJ, hψ, ⟨N⟩⟩ := Masullo.PartII.Chapter2.exists_cyclotomicPrism
  have hI : G.I = Ideal.span {Polynomial.X - 1} :=
    G.J_one.symm.trans ((hJ 1).trans (by rw [Polynomial.cyclotomic_one]))
  have hx : Polynomial.X - 1 ∈ G.I := hI.symm ▸ Ideal.mem_span_singleton_self _
  have hx0 : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := by
    intro h
    have hv := congrArg (Polynomial.evalRingHom (0 : ℤ)) h
    simp [Polynomial.coe_evalRingHom] at hv
  refine ⟨G, N, hJ, hψ, hI, fun h => hx0 ((Ideal.mem_bot).mp (h ▸ hx)), ?_, ?_, ?_⟩
  · intro h
    have hmem := IsAdicComplete.le_jacobson G.I hx
    have hu := (Ring.mem_jacobson_iff.mp hmem) 1
    have hp : IsUnit (Polynomial.X : Polynomial ℤ) := by simpa using hu
    have hz := hp.map (Polynomial.evalRingHom (0 : ℤ))
    simp [Polynomial.coe_evalRingHom] at hz
  · intro h
    have hm := (linePresentation G).base_le_K (Ideal.mem_map_of_mem _ hx)
    apply hx0 (MvPolynomial.C_injective (σ := Fin 2) (Polynomial ℤ) _)
    simpa only [map_zero] using (Ideal.mem_bot.mp (h ▸ hm))
  · have hproper : G.I ≠ ⊤ := by
      intro h
      have hle : G.I ≤ RingHom.ker (Polynomial.evalRingHom (1 : ℤ)) := by
        rw [hI, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
        simp
      exact one_ne_zero (by
        have h1 : (1 : Polynomial ℤ) ∈ G.I := h.symm ▸ Submodule.mem_top
        simpa only [RingHom.mem_ker, map_one] using hle h1)
    let : Nontrivial (Polynomial ℤ ⧸ G.I) := Ideal.Quotient.nontrivial_iff.mpr hproper
    intro h
    have hm : (1 : MvPolynomial (Fin 2) (Polynomial ℤ)) ∈ (linePresentation G).K :=
      h.symm ▸ Submodule.mem_top
    exact one_ne_zero (by
      simpa only [Presentation.K, RingHom.mem_ker, map_one] using hm)

end Masullo.ADIV.AllOrders
