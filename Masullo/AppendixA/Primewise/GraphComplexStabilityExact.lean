module

public import Masullo.AppendixA.Primewise.GraphComplex
public import StacksFrontier.AlgebraicGeometry.Crystalline.Differentials.DividedPowerDerivation
import Masullo.AppendixA.Primewise.GraphComplexStabilityExact_Imports

/-! The ordinary divided power differential on the special fibre of the primewise graph envelope. -/

public section
noncomputable section
namespace Masullo.ADI.Primewise

open TauCeti Crystalline

local notation "Pₚ[" p "," e "]" => MvPolynomial (Fin e) (Sp p)
local notation "D₀[" p "," I "]" => DividedPowerEnvelope.object (reducedEnvelope p I)
local notation "ι₀[" p "," I "]" =>
  IdealPair.Hom.toRingHom (DividedPowerEnvelope.algebraMap (reducedEnvelope p I))
local notation "π₀[" p "," e "]" => Ideal.Quotient.mk (specialIdeal p e)
local notation "D̂₀[" p "," I "]" => System.limit (pAdicSystem p D₀[p,I])
local notation "RegularModPH[" p "," e "," I "]" =>
  (∃ (r : ℕ) (v : Fin r → Pₚ[p,e]), Ideal.span (Set.range v) = I ∧
    Koszul.IsKoszulRegular (fun k ↦ Ideal.Quotient.mk (phIdeal p Pₚ[p,e]) (v k)))

section SpecialFibre

variable (p : Nat.Primes) {e : ℕ} (I : Ideal Pₚ[p,e])

/-- Paper: Complete Lemma A.4.1.6, p. 507. Before completion the reduction of the
algebraic envelope modulo `h` is the ordinary PD envelope of the reduced ideal. -/
theorem exists_reducedEnvelopeAlgEquiv
    (hI : RegularModPH[p,e,I]) :
    ∃ g : (envelopeAlg p I ⧸ Ideal.span {algebraMap (Polynomial ℤ) (envelopeAlg p I) ADII.h}) ≃+*
        D₀[p,I],
      ∀ b : Pₚ[p,e], g (Ideal.Quotient.mk _ (algebraMap _ (envelopeAlg p I) b)) =
        ι₀[p,I] (π₀[p,e] b) := by
  obtain ⟨r, v, hv, hph⟩ := hI
  exact (KoszulReduction.regular_and_fibre p I v hv
    (envelopeAlg_of_span p I (Set.range v) hv) hph).2.2

/-- Paper: Complete Lemma A.4.1.6, p. 507. The algebraic specialization
underlying the comparison of the two completions. -/
def reducedEnvelopeAlgEquiv (hI : RegularModPH[p,e,I]) :
    (envelopeAlg p I ⧸ Ideal.span {algebraMap (Polynomial ℤ) (envelopeAlg p I) ADII.h}) ≃+* D₀[p,I] :=
  (exists_reducedEnvelopeAlgEquiv p I hI).choose

/-- On polynomials the algebraic comparison reduces modulo `h` and then uses the PD envelope map. -/
theorem reducedEnvelopeAlgEquiv_algebraMap (hI : RegularModPH[p,e,I]) (b : Pₚ[p,e]) :
    reducedEnvelopeAlgEquiv p I hI (Ideal.Quotient.mk _ (algebraMap _ (envelopeAlg p I) b)) =
      ι₀[p,I] (π₀[p,e] b) :=
  (exists_reducedEnvelopeAlgEquiv p I hI).choose_spec b

/-- The completion comparison is induced by algebraic specialization. -/
theorem exists_reducedEnvelopeCompletionEquiv (hI : RegularModPH[p,e,I]) :
    ∃ g : envelopeHPrec p I 1 ≃+* D̂₀[p,I], ∀ b : envelopeAlg p I,
      g ((rectSystem p (envelopeAlg p I) 1).of b) =
        (pAdicSystem p D₀[p,I]).of (reducedEnvelopeAlgEquiv p I hI (Ideal.Quotient.mk _ b)) :=
  KoszulReduction.special p (reducedEnvelopeAlgEquiv p I hI) (pAdicSystem p D₀[p,I]) (fun _ ↦ rfl)

/-- Paper: Complete Lemma A.4.1.6, p. 507. The identification of `E_{p,1}`
with the ordinary `p`-completed PD envelope. -/
def reducedEnvelopeCompletionEquiv (hI : RegularModPH[p,e,I]) : envelopeHPrec p I 1 ≃+* D̂₀[p,I] :=
  (exists_reducedEnvelopeCompletionEquiv p I hI).choose

/-- The completion comparison on the image of an algebraic coefficient. -/
theorem reducedEnvelopeCompletionEquiv_of (hI : RegularModPH[p,e,I]) (b : envelopeAlg p I) :
    reducedEnvelopeCompletionEquiv p I hI ((rectSystem p (envelopeAlg p I) 1).of b) =
      (pAdicSystem p D₀[p,I]).of (reducedEnvelopeAlgEquiv p I hI (Ideal.Quotient.mk _ b)) :=
  (exists_reducedEnvelopeCompletionEquiv p I hI).choose_spec b

end SpecialFibre

section PolynomialPartial

private def gcs337_polynomialPartial (p : Nat.Primes) {e : ℕ} (i : Fin e) :
    Derivation ℤ (Pₚ[p,e] ⧸ specialIdeal p e) (Pₚ[p,e] ⧸ specialIdeal p e) := by
  let J := specialIdeal p e
  let d := Derivation.llcomp (Ideal.Quotient.mkₐ Pₚ[p,e] J).toLinearMap
    ((MvPolynomial.pderiv i).restrictScalars ℤ)
  refine derivationQuotient (IsScalarTower.algebraMap_eq ℤ Pₚ[p,e] (Pₚ[p,e] ⧸ J)) d ?_
  intro b hb
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  have hh : MvPolynomial.pderiv i (algebraMap (Polynomial ℤ) Pₚ[p,e] ADII.h) = 0 := by
    rw [IsScalarTower.algebraMap_apply (Polynomial ℤ) (Sp p), MvPolynomial.algebraMap_apply,
      MvPolynomial.pderiv_C]
  have hz : π₀[p,e] (algebraMap (Polynomial ℤ) Pₚ[p,e] ADII.h) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  show π₀[p,e] (MvPolynomial.pderiv i (c * algebraMap (Polynomial ℤ) Pₚ[p,e] ADII.h)) = 0
  rw [MvPolynomial.pderiv_mul, hh, mul_zero, add_zero, map_mul, hz, mul_zero]

private theorem gcs337_polynomialPartial_mk (p : Nat.Primes) {e : ℕ} (i : Fin e)
    (b : Pₚ[p,e]) :
    gcs337_polynomialPartial p i (π₀[p,e] b) = π₀[p,e] (MvPolynomial.pderiv i b) := by
  rfl

end PolynomialPartial

section PDPartial

variable (p : Nat.Primes) {e : ℕ} (I : Ideal Pₚ[p,e]) (i : Fin e)

/-- The ordinary partial derivative extends uniquely as a PD derivation from the
polynomial presentation to its reduced PD envelope. -/
theorem exists_reducedEnvelopePartial :
    ∃! δ : DividedPowerDerivation ℤ D₀[p,I] (algebraMap ℤ D₀[p,I]) D₀[p,I],
      ∀ b : Pₚ[p,e], δ (ι₀[p,I] (π₀[p,e] b)) = ι₀[p,I] (π₀[p,e] (MvPolynomial.pderiv i b)) := by
  let B := Pₚ[p,e] ⧸ specialIdeal p e
  let g := ι₀[p,I]
  let _ : Module B D₀[p,I] := Module.compHom _ g
  let dPoly := gcs337_polynomialPartial p i
  let d : Derivation ℤ B D₀[p,I] := Derivation.mk'
    (g.toIntAlgHom.toLinearMap.comp dPoly.toLinearMap) (fun x y ↦ by
      show g (dPoly (x * y)) = g x * g (dPoly y) + g y * g (dPoly x)
      rw [dPoly.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul])
  obtain ⟨δ, hδ, huniq⟩ := ADII.Affine.ClassicalCech.PDVertical.existsUnique_envelopeDerivation
    (reducedEnvelope p I) (M := D₀[p,I]) d
  have hd (b : Pₚ[p,e]) : d (π₀[p,e] b) = g (π₀[p,e] (MvPolynomial.pderiv i b)) :=
    congrArg g (gcs337_polynomialPartial_mk p i b)
  refine ⟨δ, fun b ↦ (hδ (π₀[p,e] b)).trans (hd b), fun η hη ↦ huniq η ?_⟩
  intro x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (hη b).trans (hd b).symm

/-- Paper: Complete Lemma A.4.1.9, p. 509. The ordinary partial PD derivation
in the `dxᵢ` direction before completion. -/
def reducedEnvelopePartial :
    DividedPowerDerivation ℤ D₀[p,I] (algebraMap ℤ D₀[p,I]) D₀[p,I] :=
  (exists_reducedEnvelopePartial p I i).exists.choose

/-- The ordinary partial PD derivation restricts to the polynomial partial derivative. -/
theorem reducedEnvelopePartial_algebraMap (b : Pₚ[p,e]) :
    reducedEnvelopePartial p I i (ι₀[p,I] (π₀[p,e] b)) =
      ι₀[p,I] (π₀[p,e] (MvPolynomial.pderiv i b)) :=
  (exists_reducedEnvelopePartial p I i).exists.choose_spec b

/-- The ordinary PD partial derivative acts on the `p`-adic completion by reducing
the algebraic PD partial derivative at every precision. -/
theorem exists_reducedEnvelopeCompletedPartial :
    ∃! D : D̂₀[p,I] →+ D̂₀[p,I], ∀ (x : D̂₀[p,I]) (a : ℕ) (b : D₀[p,I]),
      x.val a = Ideal.Quotient.mk _ b →
        (D x).val a = Ideal.Quotient.mk _ (reducedEnvelopePartial p I i b) := by
  let F := pAdicSystem p D₀[p,I]
  let d := (reducedEnvelopePartial p I i).toDerivation
  have hd (a : ℕ) (b : D₀[p,I]) (hb : b ∈ F.level a) : d b ∈ F.level a := by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    have hz : d ((p.val : D₀[p,I]) ^ a) = 0 := by rw [← Nat.cast_pow, d.map_natCast]
    rw [d.leibniz, hz, smul_zero, zero_add, smul_eq_mul]
    exact Ideal.mem_span_singleton'.mpr ⟨d c, mul_comm _ _⟩
  let D (a : ℕ) : (D₀[p,I] ⧸ F.level a) →+ (D₀[p,I] ⧸ F.level a) :=
    QuotientAddGroup.lift (F.level a).toAddSubgroup
      ((Ideal.Quotient.mk (F.level a)).toAddMonoidHom.comp d.toAddMonoidHom)
      (fun b hb ↦ AddMonoidHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (hd a b hb)))
  have hD (a : ℕ) (b : D₀[p,I]) :
      D a (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (d b) := by rfl
  have hstep (a : ℕ) (y : D₀[p,I] ⧸ F.level (a + 1)) :
      F.step a (D (a + 1) y) = D a (F.step a y) := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hD, System.step, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, hD]
  let g : F.limit →+ F.limit :=
    { toFun := fun x ↦ ⟨fun a ↦ D a (x.val a), TauCeti.mem_ringTowerLimit.mpr fun a ↦
        (hstep a _).trans (congrArg (D a) (F.compat x (Nat.le_succ a)))⟩
      map_zero' := Subtype.ext (funext fun a ↦ map_zero (D a))
      map_add' := fun x y ↦ Subtype.ext (funext fun a ↦ map_add (D a) (x.val a) (y.val a)) }
  have hg (x : F.limit) (a : ℕ) (b : D₀[p,I]) (hb : x.val a = Ideal.Quotient.mk _ b) :
      (g x).val a = Ideal.Quotient.mk _ (d b) :=
    (congrArg (D a) hb).trans (hD a b)
  refine ⟨g, hg, fun g' hg' ↦ AddMonoidHom.ext fun x ↦ Subtype.ext (funext fun a ↦ ?_)⟩
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val a)
  exact (hg' x a b hb.symm).trans (hg x a b hb.symm).symm

/-- Paper: Complete Lemma A.4.1.9, p. 509. The `dxᵢ` coefficient of the
ordinary divided power differential on the `p`-completed PD envelope. -/
def reducedEnvelopeCompletedPartial : D̂₀[p,I] →+ D̂₀[p,I] :=
  (exists_reducedEnvelopeCompletedPartial p I i).exists.choose

/-- The completed ordinary PD partial derivative at precision `pᵃ`. -/
theorem reducedEnvelopeCompletedPartial_spec (x : D̂₀[p,I]) (a : ℕ) (b : D₀[p,I])
    (hb : x.val a = Ideal.Quotient.mk _ b) :
    (reducedEnvelopeCompletedPartial p I i x).val a =
      Ideal.Quotient.mk _ (reducedEnvelopePartial p I i b) :=
  (exists_reducedEnvelopeCompletedPartial p I i).exists.choose_spec x a b hb

/-- The completed ordinary PD partial derivative on algebraic PD coefficients. -/
theorem reducedEnvelopeCompletedPartial_of (b : D₀[p,I]) :
    reducedEnvelopeCompletedPartial p I i ((pAdicSystem p D₀[p,I]).of b) =
      (pAdicSystem p D₀[p,I]).of (reducedEnvelopePartial p I i b) :=
  Subtype.ext (funext fun a ↦ reducedEnvelopeCompletedPartial_spec p I i _ a b rfl)

end PDPartial

section AlgebraicSpecialization

local notation "S" => Polynomial ℤ
local notation "Pₗ[" p "," e "]" => Localization (ADII.Ambient.denoms (toricAmbient p e) p)

private theorem gcs337_eval_at_one {A : Type*} [CommRing A] (f : S →+* A)
    (hf : f ADII.h = 0) (t : S) : f t = ((t.eval 1 : ℤ) : A) := by
  have hX : f Polynomial.X = 1 := by
    simpa only [ADII.h, map_sub, map_one, sub_eq_zero] using hf
  have he : f = (Int.castRingHom A).comp (Polynomial.evalRingHom 1) := by
    refine Polynomial.ringHom_ext (fun n ↦ ?_) ?_
    · rw [eq_intCast Polynomial.C n, map_intCast, map_intCast]
    · rw [hX, RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_one]
  rw [he]
  rfl

private theorem gcs337_special_coeff_mem (p : Nat.Primes) (x : Sp p) (hx : specializeBase p x = 0) :
    x ∈ Ideal.span {algebraMap S (Sp p) ADII.h} := by
  obtain ⟨⟨t, s⟩, ht⟩ := IsLocalization.surj (primeToDenoms p) x
  have he (z : S) : specializeBase p (algebraMap S (Sp p) z) = ((z.eval 1 : ℤ) : ℚ) := by
    rw [specializeBase, IsLocalization.lift_eq]
    apply gcs337_eval_at_one
    simp only [ADII.h, map_sub, map_one, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, sub_self]
  have ht0 := congrArg (specializeBase p) ht
  rw [map_mul, hx, zero_mul, he, eq_comm, Int.cast_eq_zero] at ht0
  have hh : ADII.h ∣ t := by
    simpa only [ADII.h, map_one, ht0, map_zero, sub_zero] using
      (Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := t))
  obtain ⟨u, rfl⟩ := hh
  obtain ⟨v, hv⟩ := (IsLocalization.map_units (Sp p) s).exists_right_inv
  apply Ideal.mem_span_singleton.mpr
  refine ⟨algebraMap S (Sp p) u * v, ?_⟩
  rw [← mul_assoc, ← map_mul, ← ht, mul_assoc, hv, mul_one]

private theorem gcs337_specialize_polyJackson (p : Nat.Primes) {e : ℕ} (i : Fin e) (b : Pₚ[p,e]) :
    MvPolynomial.map (specializeBase p) (polyJackson p i b) =
      MvPolynomial.map (specializeBase p) (MvPolynomial.pderiv i b) := by
  let inc := algebraMap Pₚ[p,e] (envelopeAlg p (⊥ : Ideal Pₚ[p,e]))
  have he (z : Pₚ[p,e]) : specialize p (inc z : Pₗ[p,e]) =
      MvPolynomial.map (specializeBase p) z := IsLocalization.lift_eq _ _
  calc
    _ = specialize p (inc (polyJackson p i b) : Pₗ[p,e]) := (he _).symm
    _ = specialize p (jackson p ⊥ i (inc b) : Pₗ[p,e]) :=
      (congrArg (fun z : envelopeAlg p (⊥ : Ideal Pₚ[p,e]) ↦ specialize p (z : Pₗ[p,e]))
        (jackson_algebraMap p ⊥ i b)).symm
    _ = MvPolynomial.pderiv i (specialize p (inc b : Pₗ[p,e])) := jackson_specialize p ⊥ i (inc b)
    _ = _ := (congrArg (MvPolynomial.pderiv i) (he b)).trans MvPolynomial.pderiv_map

private theorem gcs337_polyJackson_mod (p : Nat.Primes) {e : ℕ} (i : Fin e) (b : Pₚ[p,e]) :
    π₀[p,e] (polyJackson p i b) = π₀[p,e] (MvPolynomial.pderiv i b) := by
  have hJ : specialIdeal p e = (Ideal.span {algebraMap S (Sp p) ADII.h}).map MvPolynomial.C := by
    rw [specialIdeal, Ideal.map_span, Set.image_singleton, MvPolynomial.algebraMap_apply]
  apply Ideal.Quotient.eq.mpr
  rw [hJ, MvPolynomial.mem_map_C_iff]
  intro m
  apply gcs337_special_coeff_mem p
  have hj := gcs337_specialize_polyJackson p i b
  rw [← MvPolynomial.coeff_map, map_sub, hj, sub_self, AddMonoidAlgebra.coeff_zero]
  exact Finsupp.zero_apply

private theorem gcs337_denominator (p : Nat.Primes) {e : ℕ} (s : (toricAmbient p e).denoms p) :
    ∃ t : S, t.eval 1 ≠ 0 ∧ algebraMap S Pₚ[p,e] t = s := by
  let T : Submonoid Pₚ[p,e] :=
    { carrier := {s | ∃ t : S, t.eval 1 ≠ 0 ∧ algebraMap S Pₚ[p,e] t = s}
      one_mem' := ⟨1, by rw [Polynomial.eval_one]; exact one_ne_zero, map_one _⟩
      mul_mem' := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
        exact ⟨u * v, by rw [Polynomial.eval_mul]; exact mul_ne_zero hu hv, map_mul _ _ _⟩ }
  have hT : (toricAmbient p e).denoms p ≤ T := by
    apply sup_le
    · rintro _ ⟨n, hn, rfl⟩
      refine ⟨(n : S), ?_, map_intCast _ _⟩
      simpa only [Polynomial.eval_intCast, Int.cast_id] using nonZeroDivisors.ne_zero hn
    · apply Submonoid.closure_le.mpr
      rintro _ ⟨j, rfl⟩
      let _ : Fact p.val.Prime := ⟨p.property⟩
      refine ⟨_, ?_, ((toricAmbient p e).adams_iterate_qInt p j).symm⟩
      rw [Polynomial.eval_one_cyclotomic_prime_pow]
      exact Int.natCast_ne_zero.mpr p.property.ne_zero
  exact hT s.property

private theorem gcs337_int_regular {A : Type*} [CommRing A] (p : Nat.Primes) (f : Sp p →+* A)
    (hp : IsRegular (p.val : A)) (n : ℤ) (hn : n ≠ 0) : IsRegular (n : A) := by
  have hNat (m : ℕ) : m ≠ 0 → IsRegular (m : A) := by
    refine Nat.recOnMul (motive := fun m ↦ m ≠ 0 → IsRegular (m : A)) ?_ ?_ ?_ ?_ m
    · exact fun h ↦ (h rfl).elim
    · intro _
      rw [Nat.cast_one]
      exact isUnit_one.isRegular
    · intro q hq _
      by_cases he : q = p.val
      · exact he ▸ hp
      · have hu := (isUnit_intCast_Sp p (q : ℤ) (fun hd ↦
          he ((Nat.prime_dvd_prime_iff_eq p.property hq).mp (Int.natCast_dvd_natCast.mp hd)).symm)).map f
        rw [map_intCast, Int.cast_natCast] at hu
        exact hu.isRegular
    · intro a b ha hb hab
      rw [Nat.cast_mul]
      exact (ha (left_ne_zero_of_mul hab)).mul (hb (right_ne_zero_of_mul hab))
  obtain he | he := Int.natAbs_eq n
  · rw [he, Int.cast_natCast]
    exact hNat _ (Int.natAbs_ne_zero.mpr hn)
  · rw [he, Int.cast_neg, Int.cast_natCast, ← neg_one_mul]
    exact (isUnit_one.neg.isRegular).mul (hNat _ (Int.natAbs_ne_zero.mpr hn))

private theorem gcs337_jackson_algebraic (p : Nat.Primes) {e : ℕ} (I : Ideal Pₚ[p,e])
    (hI : RegularModPH[p,e,I]) (hp : IsRegular (p.val : D₀[p,I])) (i : Fin e)
    (b : envelopeAlg p I) :
    let g := (reducedEnvelopeAlgEquiv p I hI).toRingHom.comp (Ideal.Quotient.mk _)
    g (jackson p I i b) = reducedEnvelopePartial p I i (g b) := by
  let g := (reducedEnvelopeAlgEquiv p I hI).toRingHom.comp (Ideal.Quotient.mk _)
  let inc := algebraMap Pₚ[p,e] (envelopeAlg p I)
  let d := reducedEnvelopePartial p I i
  have hinc (a : Pₚ[p,e]) : g (inc a) = ι₀[p,I] (π₀[p,e] a) :=
    reducedEnvelopeAlgEquiv_algebraMap p I hI a
  have hpoly (a : Pₚ[p,e]) : g (jackson p I i (inc a)) = d (g (inc a)) := by
    rw [jackson_algebraMap, hinc, hinc, reducedEnvelopePartial_algebraMap, gcs337_polyJackson_mod]
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj ((toricAmbient p e).denoms p) (b : Pₗ[p,e])
  have hb : b * inc s = inc a := Subtype.ext hs
  obtain ⟨t, ht, hts⟩ := gcs337_denominator p s
  have ht₀ : (g.comp (inc.comp (algebraMap S Pₚ[p,e]))) ADII.h = 0 := by
    show g (inc (algebraMap S Pₚ[p,e] ADII.h)) = 0
    rw [hinc]
    have hz : π₀[p,e] (algebraMap S Pₚ[p,e] ADII.h) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [hz, map_zero]
  have hg : g (inc s) = ((t.eval 1 : ℤ) : D₀[p,I]) := by
    rw [← hts]
    exact gcs337_eval_at_one _ ht₀ t
  have hsreg : IsRegular (g (inc s)) := by
    rw [hg]
    exact gcs337_int_regular p (g.comp (algebraMap (Sp p) (envelopeAlg p I))) hp _ ht
  have hscalar : jackson p I i (b * inc s) = jackson p I i b * inc s := by
    let c := algebraMap S (Sp p) t
    have hc : inc s = algebraMap (Sp p) (envelopeAlg p I) c := by
      rw [← hts, IsScalarTower.algebraMap_apply S (Sp p)]
      exact (IsScalarTower.algebraMap_apply (Sp p) Pₚ[p,e] (envelopeAlg p I) c).symm
    calc
      jackson p I i (b * inc s) = jackson p I i (c • b) := by rw [hc, Algebra.smul_def, mul_comm b]
      _ = c • jackson p I i b := (jackson p I i).map_smul c b
      _ = jackson p I i b * inc s := by rw [hc, Algebra.smul_def, mul_comm]
  have hds : d (g (inc s)) = 0 := by rw [hg]; exact d.toDerivation.map_intCast _
  apply hsreg.right
  calc
    g (jackson p I i b) * g (inc s) = g (jackson p I i (inc a)) := by
      rw [← map_mul, ← hscalar, hb]
    _ = d (g (inc a)) := hpoly a
    _ = d (g b) * g (inc s) := by
      rw [← hb, map_mul, d.leibniz, hds, smul_zero, zero_add, smul_eq_mul, mul_comm]

end AlgebraicSpecialization

section CompletedSpecialization

local notation "S" => Polynomial ℤ

private theorem gcs337_map_sub_eq_zero {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (x y : A) : f (x - y) = 0 ↔ f x = f y := by
  rw [map_sub, sub_eq_zero]

private theorem gcs337_kills_span_pair {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) {x y z : A} (hx : f x = 0) (hy : f y = 0)
    (hz : z ∈ Ideal.span {x, y}) : f z = 0 := by
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hz
  rw [← huv, map_add, map_mul, map_mul, hx, hy, mul_zero, mul_zero, add_zero]

private theorem gcs337_completion_residue (p : Nat.Primes) {e : ℕ} (I : Ideal Pₚ[p,e])
    (hI : RegularModPH[p,e,I])
    (hsurj : Function.Surjective (completeToHPrec p I 1))
    (x : envelopeHPrec p I 1) (a : ℕ) (b : envelopeAlg p I)
    (hb : x.val a = Ideal.Quotient.mk _ b) :
    (reducedEnvelopeCompletionEquiv p I hI x).val a =
      Ideal.Quotient.mk _ (reducedEnvelopeAlgEquiv p I hI (Ideal.Quotient.mk _ b)) := by
  let F := rectSystem p (envelopeAlg p I) 1
  let G := pAdicSystem p D₀[p,I]
  let g := reducedEnvelopeCompletionEquiv p I hI
  let atPrecision : G.limit →+* (D₀[p,I] ⧸ G.level a) :=
    { toFun := fun y ↦ y.val a
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let r := atPrecision.comp g.toRingHom
  have hr (z : envelopeAlg p I) : r (F.of z) =
      Ideal.Quotient.mk _ (reducedEnvelopeAlgEquiv p I hI (Ideal.Quotient.mk _ z)) :=
    congrArg atPrecision (reducedEnvelopeCompletionEquiv_of p I hI z)
  have hrow : completeToHPrec p I 1 (algebraMap S (envelopeComplete p I) ADII.h) =
      F.of (algebraMap S (envelopeAlg p I) ADII.h) :=
    Subtype.ext (funext fun _ ↦ Ideal.quotientMap_mk)
  have hh : (r.comp (completeToHPrec p I 1)) (algebraMap S (envelopeComplete p I) ADII.h) = 0 := by
    rw [RingHom.comp_apply, hrow, hr]
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self (algebraMap S (envelopeAlg p I) ADII.h))
    rw [hz, map_zero, map_zero]
  have hp₀ : (p.val : D₀[p,I] ⧸ G.level a) ^ a = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (G.level a)), ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let bRow : envelopeHPrec p I 1 := F.of b
  obtain ⟨y, hy⟩ := hsurj (x - bRow)
  have hy₀ : y ∈ RingHom.ker ((hPrecToRect p I 1 a).comp (completeToHPrec p I 1)) := by
    exact RingHom.mem_ker.mpr ((congrArg (hPrecToRect p I 1 a) hy).trans
      ((gcs337_map_sub_eq_zero (hPrecToRect p I 1 a) x bRow).mpr hb))
  rw [(KoszulReduction.rect p I a 1).2, rectIdeal, pow_one] at hy₀
  let f := r.comp (completeToHPrec p I 1)
  have hp' : f ((p.val : envelopeComplete p I) ^ a) = 0 :=
    (map_pow f _ _).trans ((congrArg (· ^ a) (map_natCast f p.val)).trans hp₀)
  have hy' : r (x - bRow) = 0 := (congrArg r hy).symm.trans (gcs337_kills_span_pair f hp' hh hy₀)
  exact ((gcs337_map_sub_eq_zero r x bRow).mp hy').trans (hr b)

end CompletedSpecialization

/-- Paper: Complete Lemma A.4.1.9, p. 509. At `h = 0` the Jackson operators on
`E_{p,1}` give the coefficients of the ordinary divided power differential.
The regular generating list modulo `(p,h)` is the one supplied by the polynomial
presentation, including for the graphs of strings. -/
theorem jacksonHPrec_specialize_of_koszul (p : Nat.Primes) {e : ℕ} (I : Ideal Pₚ[p,e])
    (hI : RegularModPH[p,e,I])
    (i : Fin e) (x : envelopeHPrec p I 1) :
    reducedEnvelopeCompletionEquiv p I hI (jacksonHPrec p I 1 i x) =
      reducedEnvelopeCompletedPartial p I i (reducedEnvelopeCompletionEquiv p I hI x) := by
  obtain ⟨r, v, hv, hph⟩ := hI
  let hI : RegularModPH[p,e,I] := ⟨r, v, hv, hph⟩
  obtain ⟨hh, hp, _⟩ := KoszulReduction.regular_and_fibre p I v hv
    (envelopeAlg_of_span p I (Set.range v) hv) hph
  let e₀ := reducedEnvelopeAlgEquiv p I hI
  have hp₀ : IsRegular (p.val : D₀[p,I]) := by
    refine ⟨fun y z hyz ↦ ?_, fun y z hyz ↦ ?_⟩
    · apply e₀.symm.injective
      apply hp.left
      simpa only [map_mul, map_natCast] using congrArg e₀.symm hyz
    · apply e₀.symm.injective
      apply hp.right
      simpa only [map_mul, map_natCast] using congrArg e₀.symm hyz
  have hres := gcs337_completion_residue p I hI (KoszulReduction.hprec p I hh hp 1).1
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val a)
  exact (hres _ a _ (jacksonHPrec_spec p I 1 i x a b hb.symm)).trans
    ((congrArg (Ideal.Quotient.mk _) (gcs337_jackson_algebraic p I hI hp₀ i b)).trans
      (reducedEnvelopeCompletedPartial_spec p I i _ a _ (hres x a b hb.symm)).symm)

section Graph

variable {R₁ R₂ : Type} [CommRing R₁] [Algebra (Polynomial ℤ) R₁]
  [CommRing R₂] [Algebra (Polynomial ℤ) R₂]
  {d₁ d₂ : ℕ} {g₁ : Chart (Polynomial ℤ) R₁ d₁} {g₂ : Chart (Polynomial ℤ) R₂ d₂}
  (p : Nat.Primes) (T₁ : FramedPresentation g₁) (T₂ : FramedPresentation g₂)
  (f : R₁ →ₐ[Polynomial ℤ] R₂)

/-- The generators of the graph ideal remain Koszul-regular modulo `(p,h)`. -/
theorem graphIdeal_regularModPH : RegularModPH[p,T₁.vars + T₂.vars,graphIdeal p T₁ T₂ f] := by
  obtain ⟨lift, hlift⟩ := exists_graphLift p T₁ T₂ f
  exact ⟨_, graphList p T₁ T₂ lift, (graphList_regular p T₁ T₂ f lift hlift).1,
    graphList_koszul_mod_ph p T₁ T₂ f lift hlift⟩

/-- Paper: Complete Lemma A.4.1.9, p. 509. The Jackson operator on the first
completed row of a polynomial graph is the ordinary PD partial derivative under
the completed special-fibre comparison. -/
theorem jacksonHPrec_specialize (i : Fin (T₁.vars + T₂.vars))
    (x : envelopeHPrec p (graphIdeal p T₁ T₂ f) 1) :
    let I := graphIdeal p T₁ T₂ f
    let g := reducedEnvelopeCompletionEquiv p I (graphIdeal_regularModPH p T₁ T₂ f)
    g (jacksonHPrec p I 1 i x) = reducedEnvelopeCompletedPartial p I i (g x) :=
  jacksonHPrec_specialize_of_koszul p _ (graphIdeal_regularModPH p T₁ T₂ f) i x

end Graph

/-- The graph hypotheses hold for the identity of the polynomial line with a
proper nonzero graph ideal and a coordinate in which to take the derivative. -/
theorem jacksonHPrec_specialize_graph_witness (p : Nat.Primes) :
    ∃ (T : FramedPresentation (Graph.identityChart 1)) (i : Fin (T.vars + T.vars)),
      let I := graphIdeal p T T (AlgHom.id (Polynomial ℤ) _)
      I ≠ ⊥ ∧ I ≠ ⊤ ∧
        reducedEnvelopeCompletedPartial p I i ((pAdicSystem p D₀[p,I]).of
          (ι₀[p,I] (π₀[p,T.vars + T.vars] (MvPolynomial.X i)))) = 1 := by
  obtain ⟨T, hbot, htop, _⟩ := graph_witness p
  let i := Fin.castAdd T.vars (T.coord 0)
  refine ⟨T, i, hbot, htop, ?_⟩
  rw [reducedEnvelopeCompletedPartial_of, reducedEnvelopePartial_algebraMap,
    MvPolynomial.pderiv_X_self, map_one, map_one, map_one]

/-- For the polynomial augmentation `x₀ ↦ 0`, the special-fibre comparison has a
nonzero target. The PD partial sends `x₀` to one and its second divided power to
the nonzero image of `x₀`. -/
theorem reducedEnvelopeCompletedPartial_witness (p : Nat.Primes) :
    let X := (MvPolynomial.X 0 : Pₚ[p,1])
    let I := Ideal.span ({X} : Set Pₚ[p,1])
    let x := ι₀[p,I] (π₀[p,1] X)
    let c := (pAdicSystem p D₀[p,I]).of
    ∃ hI : RegularModPH[p,1,I],
      (1 : D̂₀[p,I]) ≠ 0 ∧
        reducedEnvelopeCompletionEquiv p I hI
          ((rectSystem p (envelopeAlg p I) 1).of (algebraMap _ (envelopeAlg p I) X)) =
          c x ∧
        reducedEnvelopeCompletedPartial p I 0 (c x) = 1 ∧
        reducedEnvelopeCompletedPartial p I 0 (c (D₀[p,I].dividedPowers.dpow 2 x)) = c x ∧
        c x ≠ 0 := by
  dsimp only
  obtain ⟨_, hph, hnt⟩ := reducedEnvelope_witness p
  let v : Fin 1 → Pₚ[p,1] := fun _ ↦ MvPolynomial.X 0
  have hv : Set.range v = {MvPolynomial.X 0} := Set.range_const
  have hI : RegularModPH[p,1,Ideal.span ({MvPolynomial.X 0} : Set Pₚ[p,1])] :=
    ⟨1, v, congrArg Ideal.span hv, hph⟩
  let I : Ideal Pₚ[p,1] := Ideal.span {MvPolynomial.X 0}
  change Nontrivial D̂₀[p,Ideal.span (Set.range v)] at hnt
  rw [hv] at hnt
  have : Nontrivial D̂₀[p,I] := hnt
  let x := ι₀[p,I] (π₀[p,1] (MvPolynomial.X 0))
  have hx : reducedEnvelopePartial p I 0 x = 1 := by
    rw [reducedEnvelopePartial_algebraMap, MvPolynomial.pderiv_X_self, map_one, map_one]
  have hc : reducedEnvelopeCompletedPartial p I 0 ((pAdicSystem p D₀[p,I]).of x) = 1 := by
    rw [reducedEnvelopeCompletedPartial_of, hx, map_one]
  refine ⟨hI, one_ne_zero, ?_, hc, ?_, ?_⟩
  · rw [reducedEnvelopeCompletionEquiv_of, reducedEnvelopeAlgEquiv_algebraMap]
  · have hmem : x ∈ D₀[p,I].ideal :=
      (reducedEnvelope p I).algebraMap.ideal_comp
        (Ideal.mem_map_of_mem ι₀[p,I] (Ideal.mem_map_of_mem π₀[p,1]
          (Ideal.mem_span_singleton_self (MvPolynomial.X 0 : Pₚ[p,1]))))
    rw [reducedEnvelopeCompletedPartial_of,
      (reducedEnvelopePartial p I 0).map_dpow 2 (by decide) x hmem,
      show 2 - 1 = 1 by decide, D₀[p,I].dividedPowers.dpow_one hmem, hx, smul_eq_mul, mul_one]
  · intro hzero
    rw [hzero, map_zero] at hc
    exact one_ne_zero hc.symm

end Masullo.ADI.Primewise
