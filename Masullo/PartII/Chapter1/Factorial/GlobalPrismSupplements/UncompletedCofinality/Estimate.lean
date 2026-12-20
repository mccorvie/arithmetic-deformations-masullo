module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedCofinality.Defs
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedCofinality.EstimateFlat
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.RingTheory.DividedPowers.RatAlgebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RingHom.Smooth

/-! Complete, Part II, Chapter 1.

Lemma II.1.4.3.1 and the two inclusions (II.1.4.3.5) of Theorem II.1.4.3.2, pp. 149–151, on the
divided power envelope side, for a base that need not be `I`-complete: `r! c J^[r] ⊆ ρ(G_r)` when
`c` clears the rational jets of `F`, and `ρ(G_r) ⊆ r! J^[r]`.

Both statements are proved for the bundled reduction `ρ : F → D` of `Presentation.Reduction`
(Lemma II.1.3.3.1). Throughout, the polynomial variables and the target ring of a presentation
live in the universe of the base ring: the flatness results on envelopes of smooth presentations
are available in a single universe only.
-/

public section
noncomputable section
namespace Masullo.ADIV.AllOrders

open CategoryTheory Crystalline
open scoped TensorProduct Pointwise

universe u

section Arith

private def p28ii143_pf (n : ℕ) : ℕ := if IsPrimePow n then n.minFac else 1

private theorem p28ii143_pf_one : p28ii143_pf 1 = 1 := by
  simp [p28ii143_pf]

private theorem p28ii143_prod_divisors_pf (m : ℕ) (hm : 0 < m) :
    ∏ n ∈ m.divisors, p28ii143_pf n = m := by
  have hpf : ∀ n : ℕ, ((p28ii143_pf n : ℕ) : ℝ) = Real.exp (ArithmeticFunction.vonMangoldt n) := by
    intro n
    rw [ArithmeticFunction.vonMangoldt_apply]
    unfold p28ii143_pf
    split_ifs with h
    · have hpos : (0 : ℝ) < (n.minFac : ℝ) := by
        have : 0 < n.minFac := Nat.minFac_pos n
        exact_mod_cast this
      rw [Real.exp_log hpos]
    · simp
  have h1 : (((∏ n ∈ m.divisors, p28ii143_pf n : ℕ)) : ℝ) = (m : ℝ) := by
    rw [Nat.cast_prod]
    simp only [hpf]
    rw [← Real.exp_sum, ArithmeticFunction.vonMangoldt_sum, Real.exp_log (by exact_mod_cast hm)]
  exact_mod_cast h1

private theorem p28ii143_prod_pf_pow (r : ℕ) :
    ∏ n ∈ Finset.Icc 2 r, p28ii143_pf n ^ (r / n) = r.factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : ∀ n ∈ Finset.Icc 2 (r + 1), p28ii143_pf n ^ ((r + 1) / n) =
        p28ii143_pf n ^ (r / n) * (if n ∣ r + 1 then p28ii143_pf n else 1) := by
      intro n _
      rw [Nat.succ_div]
      split_ifs <;> simp [pow_add]
    rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
    have h1 : ∏ n ∈ Finset.Icc 2 (r + 1), p28ii143_pf n ^ (r / n) =
        ∏ n ∈ Finset.Icc 2 r, p28ii143_pf n ^ (r / n) := by
      symm
      refine Finset.prod_subset (Finset.Icc_subset_Icc le_rfl (Nat.le_succ r)) ?_
      intro n hn hn'
      have : n = r + 1 := by
        simp only [Finset.mem_Icc, not_and, not_le] at hn'
        have := (Finset.mem_Icc.mp hn).1
        have := (Finset.mem_Icc.mp hn).2
        omega
      subst this
      rw [Nat.div_eq_of_lt (Nat.lt_succ_self r), pow_zero]
    have h2 : ∏ n ∈ Finset.Icc 2 (r + 1), (if n ∣ r + 1 then p28ii143_pf n else 1) =
        ∏ n ∈ (r + 1).divisors, p28ii143_pf n := by
      rw [← Finset.prod_filter]
      refine Finset.prod_subset ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        exact Nat.mem_divisors.mpr ⟨hn.2, Nat.succ_ne_zero r⟩
      · intro n hn hn'
        have hn1 : n = 1 := by
          have hd := Nat.mem_divisors.mp hn
          have hle := Nat.le_of_dvd (Nat.succ_pos r) hd.1
          have hpos := Nat.pos_of_mem_divisors hn
          by_contra hne
          exact hn' (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, hd.1⟩)
        rw [hn1, p28ii143_pf_one]
    rw [h1, h2, p28ii143_prod_divisors_pf (r + 1) (Nat.succ_pos r), ih, Nat.factorial_succ]
    ring

variable {A : Type u} [CommRing A] {G : Prism A}

private theorem p28ii143_mk_d (N : Normalized G) {n : ℕ} (hn : 1 < n) :
    Ideal.Quotient.mk G.I (N.d n) = ((p28ii143_pf n : ℕ) : A ⧸ G.I) := by
  by_cases hpp : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
    have hmin : (p ^ (a + 1)).minFac = p := Nat.Prime.pow_minFac hp (Nat.succ_ne_zero a)
    have := N.residue_primePow ⟨p, hp⟩ a
    simp only [p28ii143_pf, hpp, ↓reduceIte, hmin]
    exact this
  · have := N.residue_mixed n ⟨hn, hpp⟩
    simp only [p28ii143_pf, hpp, ↓reduceIte, Nat.cast_one]
    exact this

/-- Paper: Complete Definition II.1.4.1.1, p. 146 and Lemma II.1.4.1.2, p. 147. Modulo `I` the
scalar factorial `b_r = ∏ d_n^⌊r/n⌋` is the ordinary factorial `r!`. -/
theorem Normalized.mk_b (N : Normalized G) (r : ℕ) :
    Ideal.Quotient.mk G.I (N.b r) = (r.factorial : A ⧸ G.I) := by
  unfold Normalized.b MixedOrders.weight
  rw [map_prod]
  have h : ∀ n ∈ Finset.Icc 2 r, Ideal.Quotient.mk G.I (N.d n ^ (r / n)) =
      ((p28ii143_pf n ^ (r / n) : ℕ) : A ⧸ G.I) := by
    intro n hn
    rw [map_pow, p28ii143_mk_d N (by have := (Finset.mem_Icc.mp hn).1; omega), Nat.cast_pow]
  rw [Finset.prod_congr rfl h, ← Nat.cast_prod, p28ii143_prod_pf_pow]

end Arith

section Coordinates

variable {A : Type u} [CommRing A] {G : Prism A}

private theorem p28ii143_isAddTorsionFree_quotient (N : Normalized G) :
    IsAddTorsionFree (A ⧸ G.I) := by
  have := N.flat
  have : HasUniqueDiv (A ⧸ G.I) := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  exact inferInstanceAs (IsAddTorsionFree (A ⧸ G.I))

private theorem p28ii143_polynomial_local_coordinates {K : DividedPowerRing.{u}}
    (hK : K.ideal = ⊥) {σ R : Type u} [Finite σ] [CommRing R] (k : K →+* R) (hk : k.Smooth)
    (x : σ → R) (hsur : Function.Surjective (MvPolynomial.eval₂Hom k x)) :
    HasLocalFlatCoordinates (A := K) (RingHom.ker (MvPolynomial.eval₂Hom k x)) := by
  let := k.toAlgebra
  let e := (Ideal.quotEquivOfEq hK).trans (RingEquiv.quotientBot K)
  let := (k.comp e.toRingHom).toAlgebra
  let : IsScalarTower K (K ⧸ K.ideal) R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Smooth (K ⧸ K.ideal) R := (RingHom.Smooth.of_bijective e.bijective).comp hk
  let ev : MvPolynomial σ K →ₐ[K] R := MvPolynomial.aeval x
  exact hasLocalFlatCoordinates_ker_of_smooth (A := K) ev hsur

namespace Presentation

variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u}
  (U : Presentation G R σ)

private theorem p28ii143_eval_eq :
    U.eval = U.baseEval.comp (MvPolynomial.map (Ideal.Quotient.mk G.I)) := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
  · simp only [Presentation.eval, Presentation.baseEval, RingHom.comp_apply, MvPolynomial.map_C,
      MvPolynomial.eval₂Hom_C]
  · simp only [Presentation.eval, Presentation.baseEval, RingHom.comp_apply, MvPolynomial.map_X,
      MvPolynomial.eval₂Hom_X']

private theorem p28ii143_baseEval_surjective : Function.Surjective U.baseEval := by
  intro y
  obtain ⟨x, hx⟩ := U.eval_surjective y
  exact ⟨MvPolynomial.map (Ideal.Quotient.mk G.I) x, by
    rw [← RingHom.comp_apply, ← p28ii143_eval_eq]; exact hx⟩

private theorem p28ii143_map_K :
    U.K.map (MvPolynomial.map (Ideal.Quotient.mk G.I)) = U.baseKernel := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro k hk
    change U.baseEval (MvPolynomial.map (Ideal.Quotient.mk G.I) k) = 0
    have h1 : U.eval k = 0 := hk
    rwa [p28ii143_eval_eq, RingHom.comp_apply] at h1
  · intro y hy
    obtain ⟨k, rfl⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk G.I)
      Ideal.Quotient.mk_surjective y
    refine Ideal.mem_map_of_mem _ ?_
    change U.eval k = 0
    rw [p28ii143_eval_eq, RingHom.comp_apply]
    exact hy

private theorem p28ii143_map_K_pow (r : ℕ) :
    (U.K ^ r).map (MvPolynomial.map (Ideal.Quotient.mk G.I)) = U.baseKernel ^ r := by
  rw [Ideal.map_pow, p28ii143_map_K]

private theorem p28ii143_hasLocalFlatCoordinates :
    HasLocalFlatCoordinates (A := botDPRing (A ⧸ G.I))
      (B := MvPolynomial σ (botDPRing (A ⧸ G.I))) U.baseKernel := by
  have _ := U.finite
  have hs : (algebraMap (A ⧸ G.I) R).Smooth := RingHom.smooth_algebraMap.mpr U.smooth
  exact p28ii143_polynomial_local_coordinates (K := botDPRing (A ⧸ G.I)) rfl
    (algebraMap (A ⧸ G.I) R) hs U.gen (p28ii143_baseEval_surjective U)


section Jets

variable (N : Normalized G) (ch : Choice)

private theorem p28ii143_K_pow_le (r : ℕ) :
    U.K ^ r ≤ (U.baseKernel ^ r).comap (MvPolynomial.map (Ideal.Quotient.mk G.I)) := by
  rw [← Ideal.map_le_iff_le_comap, p28ii143_map_K_pow]

/-- The comparison from the rational jets of `P/K^r` to the rational jets of `P₀/K₀^r`. -/
private def p28ii143_jetMap (r : ℕ) :
    ℚ ⊗[ℤ] (MvPolynomial σ A ⧸ U.K ^ r) →+*
      ℚ ⊗[ℤ] (MvPolynomial σ (A ⧸ G.I) ⧸ U.baseKernel ^ r) :=
  (Algebra.TensorProduct.map (AlgHom.id ℤ ℚ)
    (Ideal.quotientMap (U.baseKernel ^ r) (MvPolynomial.map (Ideal.Quotient.mk G.I))
      (p28ii143_K_pow_le U r)).toIntAlgHom).toRingHom

private theorem p28ii143_jetMap_polyJet (r : ℕ) (x : MvPolynomial σ A) :
    p28ii143_jetMap U r (U.polyJet r x) =
      Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)
        (Ideal.Quotient.mk (U.baseKernel ^ r) (MvPolynomial.map (Ideal.Quotient.mk G.I) x)) := by
  rfl

private theorem p28ii143_eta_algebraMap (r : ℕ) (x : MvPolynomial σ A) :
    U.eta N ch r (algebraMap (MvPolynomial σ A) (adams N σ ch U.K) x) = U.polyJet r x :=
  U.tau_algebraMap N r x

/-- Two ring maps out of the Adams algebra that agree on `P`, one of which inverts the
denominators, coincide. -/
private theorem p28ii143_hom_ext_adams {T : Type*} [CommRing T]
    (g₁ g₂ : adams N σ ch U.K →+* T)
    (hu : ∀ s ∈ Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms,
      IsUnit (g₁ (algebraMap (MvPolynomial σ A) (adams N σ ch U.K) s)))
    (hP : ∀ x : MvPolynomial σ A,
      g₁ (algebraMap (MvPolynomial σ A) (adams N σ ch U.K) x) =
        g₂ (algebraMap (MvPolynomial σ A) (adams N σ ch U.K) x)) : g₁ = g₂ := by
  refine RingHom.ext fun y => ?_
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj
    (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms) y.val
  have hF : y * algebraMap (MvPolynomial σ A) (adams N σ ch U.K) s.val =
      algebraMap (MvPolynomial σ A) (adams N σ ch U.K) a := Subtype.ext h
  have h1 : g₁ y * g₁ (algebraMap (MvPolynomial σ A) (adams N σ ch U.K) s.val) =
      g₁ (algebraMap (MvPolynomial σ A) (adams N σ ch U.K) a) := by rw [← map_mul, hF]
  have h2 : g₂ y * g₁ (algebraMap (MvPolynomial σ A) (adams N σ ch U.K) s.val) =
      g₂ (algebraMap (MvPolynomial σ A) (adams N σ ch U.K) a) := by
    rw [hP s.val, ← map_mul, hF]
  rw [hP a] at h1
  exact (hu s.val s.property).mul_left_inj.mp (h1.trans h2.symm)


private theorem p28ii143_pdJet_exists (r : ℕ) :
    ∃ φ : U.pdEnvelope.object →+*
        ℚ ⊗[ℤ] (MvPolynomial σ (A ⧸ G.I) ⧸ U.baseKernel ^ r),
      φ.comp U.pdEnvelope.algebraMap.toRingHom =
        Algebra.TensorProduct.includeRight.toRingHom.comp
          (Ideal.Quotient.mk (U.baseKernel ^ r)) ∧
      ∀ v ∈ U.pdEnvelope.object.dividedPowers.pdFiltration r, φ v = 0 := by
  let T := ℚ ⊗[ℤ] (MvPolynomial σ (A ⧸ G.I) ⧸ U.baseKernel ^ r)
  let b : MvPolynomial σ (A ⧸ G.I) →+* T :=
    Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk (U.baseKernel ^ r))
  let I_T : Ideal T := U.baseKernel.map b
  let _ : Algebra ℚ T := Algebra.TensorProduct.leftAlgebra
  let δ : DividedPowers I_T := by
    classical exact DividedPowers.RatAlgebra.dividedPowers I_T
  let T_dp : DividedPowerRing.{u} := .of T I_T δ
  obtain ⟨φ, hφ_comp, hφ_dp⟩ := envelopeHom_exists U.pdEnvelope T_dp b le_rfl
    (isDPMorphism_botDPRing T_dp _)
  refine ⟨φ, hφ_comp, ?_⟩
  intro v hv
  have hmem : φ v ∈ δ.pdFiltration r :=
    hφ_dp.map_pdFiltration_le r (Ideal.mem_map_of_mem φ hv)
  have hpow : δ.pdFiltration r = I_T ^ r := DividedPowers.pdFiltration_eq_pow δ r
  rw [hpow] at hmem
  have hbot : I_T ^ r = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    intro x hx
    rw [RingHom.mem_ker]
    change Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (Ideal.Quotient.mk (U.baseKernel ^ r) x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  rw [hbot, Ideal.mem_bot] at hmem
  exact hmem


private theorem p28ii143_rho_scalar (ρ : U.Reduction N ch) (b : A) :
    ρ.hom (algebraMap A (adams N σ ch U.K) b) =
      U.pdEnvelope.structureMap.toRingHom (Ideal.Quotient.mk G.I b) := by
  have h1 : algebraMap A (adams N σ ch U.K) b =
      algebraMap (MvPolynomial σ A) (adams N σ ch U.K) (MvPolynomial.C b) :=
    IsScalarTower.algebraMap_apply A (MvPolynomial σ A) _ b
  rw [h1, ρ.base, MvPolynomial.map_C]
  exact RingHom.congr_fun U.pdEnvelope.algebraMap_comp _

private theorem p28ii143_pdJet_comm (ρ : U.Reduction N ch) (r : ℕ)
    (φ : U.pdEnvelope.object →+* ℚ ⊗[ℤ] (MvPolynomial σ (A ⧸ G.I) ⧸ U.baseKernel ^ r))
    (hφ : φ.comp U.pdEnvelope.algebraMap.toRingHom =
      Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk (U.baseKernel ^ r))) :
    (p28ii143_jetMap U r).comp (U.eta N ch r) = φ.comp ρ.hom := by
  refine p28ii143_hom_ext_adams U N ch _ _ ?_ ?_
  · intro s hs
    have hs' : IsUnit (U.polyJet r s) := U.polyJet_isUnit N r ⟨s, hs⟩
    rw [RingHom.comp_apply, p28ii143_eta_algebraMap U N ch]
    exact hs'.map _
  · intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, p28ii143_eta_algebraMap U N ch, ρ.base,
      p28ii143_jetMap_polyJet]
    exact (RingHom.congr_fun hφ _).symm

/-- Abstract form of the correction step: modifying `c z` by the image of `a - k` lands in the
order ideal without changing the image under `ρ`. -/
private theorem p28ii143_core {Pp F D T : Type*} [CommRing Pp] [CommRing F] [CommRing D]
    [CommRing T] (α : Pp →+* F) (ρ : F →+* D) (η : F →+* T) (pj : Pp →+* T) (ap : Pp →+* D)
    (hη : ∀ x, η (α x) = pj x) (hρ : ∀ x, ρ (α x) = ap x) (z : F) (c : ℕ) (a k : Pp)
    (ha : pj a = (c : T) * η z) (hk : pj k = 0) (hak : ap a = ap k) :
    ((c : F) * z - α (a - k)) ∈ RingHom.ker η ∧
      ρ ((c : F) * z - α (a - k)) = (c : D) * ρ z := by
  constructor
  · rw [RingHom.mem_ker, map_sub, map_mul, map_natCast, hη, map_sub, ← ha, hk, sub_zero, sub_self]
  · rw [map_sub, map_mul, map_natCast, hρ, map_sub, hak, sub_self, sub_zero]

/-- Paper: Complete Lemma II.1.4.3.1, p. 150. If the integer `c` clears the denominators of the
rational jets of order `r` of the Adams algebra `F`, then `r! c J^[r] ⊆ ρ(G_r)` in the ordinary
divided power envelope of the special fibre. -/
theorem Reduction.lower_of_clearsJets
    {U : Presentation G R σ} {N : Normalized G} {ch : Choice}
    (ρ : U.Reduction N ch) (r c : ℕ) (_hr : 0 < r) (hc : U.ClearsJets N ch r c) :
    (c : U.pdEnvelope.object) • U.pdLevels.level r ≤ (U.weighted N ch r).map ρ.hom := by
  have hTF : IsAddTorsionFree (A ⧸ G.I) := p28ii143_isAddTorsionFree_quotient N
  have : IsAddTorsionFree (botDPRing (A ⧸ G.I)) := hTF
  have hQtf : IsAddTorsionFree (MvPolynomial σ (A ⧸ G.I) ⧸ U.baseKernel ^ r) :=
    quotient_pow_isAddTorsionFree (R₀ := botDPRing (A ⧸ G.I)) rfl U.baseKernel
      (p28ii143_hasLocalFlatCoordinates U) r
  obtain ⟨φ, hφc, hφk⟩ := p28ii143_pdJet_exists U r
  have hcomm := p28ii143_pdJet_comm U N ch ρ r φ hφc
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [Presentation.pdLevels_level] at hy
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  obtain ⟨z, hz⟩ := ρ.surjective v
  obtain ⟨a, ha⟩ := hc z
  have hq0 : p28ii143_jetMap U r (U.polyJet r a) = 0 := by
    rw [ha, map_mul, map_natCast]
    have h2 : p28ii143_jetMap U r (U.eta N ch r z) = φ (ρ.hom z) :=
      RingHom.congr_fun hcomm z
    rw [h2, hz, hφk v hv, mul_zero]
  rw [p28ii143_jetMap_polyJet] at hq0
  have hmk0 : Ideal.Quotient.mk (U.baseKernel ^ r) (MvPolynomial.map (Ideal.Quotient.mk G.I) a) = 0 :=
    (map_eq_zero_iff _ (rational_includeRight_injective _)).mp hq0
  have hp_mem : MvPolynomial.map (Ideal.Quotient.mk G.I) a ∈
      (U.K ^ r).map (MvPolynomial.map (Ideal.Quotient.mk G.I)) := by
    rw [p28ii143_map_K_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
  obtain ⟨k, hk_mem, hk_eq⟩ := (Ideal.mem_map_iff_of_surjective _
    (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective)).mp hp_mem
  have hk0 : U.polyJet r k = 0 := by
    change Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)
      (Ideal.Quotient.mk (U.K ^ r) k) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hk_mem, map_zero]
  have hak : U.pdEnvelope.algebraMap.toRingHom (MvPolynomial.map (Ideal.Quotient.mk G.I) a) =
      U.pdEnvelope.algebraMap.toRingHom (MvPolynomial.map (Ideal.Quotient.mk G.I) k) := by
    rw [hk_eq]
  obtain ⟨hw_ord, hρ_w⟩ := p28ii143_core
    (algebraMap (MvPolynomial σ A) (adams N σ ch U.K)) ρ.hom (U.eta N ch r) (U.polyJet r)
    (U.pdEnvelope.algebraMap.toRingHom.comp (MvPolynomial.map (Ideal.Quotient.mk G.I)))
    (p28ii143_eta_algebraMap U N ch r) (fun x => ρ.base x) z c a k ha hk0 hak
  have hbw : algebraMap A (adams N σ ch U.K) (N.b r) *
      ((c : adams N σ ch U.K) * z -
        algebraMap (MvPolynomial σ A) (adams N σ ch U.K) (a - k)) ∈ U.weighted N ch r :=
    Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hw_ord
  have hρ_bw : ρ.hom (algebraMap A (adams N σ ch U.K) (N.b r) *
      ((c : adams N σ ch U.K) * z -
        algebraMap (MvPolynomial σ A) (adams N σ ch U.K) (a - k))) =
      (c : U.pdEnvelope.object) • ((r.factorial : U.pdEnvelope.object) • v) := by
    rw [RingHom.map_mul, p28ii143_rho_scalar U N ch ρ, Normalized.mk_b, hρ_w, hz]
    have hfac : U.pdEnvelope.structureMap.toRingHom (r.factorial : A ⧸ G.I) =
        (r.factorial : U.pdEnvelope.object) :=
      map_natCast U.pdEnvelope.structureMap.toRingHom r.factorial
    rw [hfac, smul_eq_mul, smul_eq_mul]
    ring
  rw [← hρ_bw]
  exact Ideal.mem_map_of_mem _ hbw


private theorem p28ii143_kernel_map_le :
    U.baseKernel.map U.pdEnvelope.algebraMap.toRingHom ≤ U.pdEnvelope.object.ideal :=
  U.pdEnvelope.algebraMap.ideal_comp

/-- Paper: Complete Lemma II.1.3.3.1, p. 145, and Theorem II.1.4.3.2, p. 150. The upper inclusion
`ρ(G_r) ⊆ r! J^[r]` of (II.1.4.3.5): the reduction of the factorial filtration `G_r = b_r M_r`
lies in the factorial level of the divided power filtration of the ordinary envelope. -/
theorem Reduction.upper {U : Presentation G R σ} {N : Normalized G} {ch : Choice}
    (ρ : U.Reduction N ch) (r : ℕ) (_hr : 0 < r) :
    (U.weighted N ch r).map ρ.hom ≤ U.pdLevels.level r := by
  have hTF : IsAddTorsionFree (A ⧸ G.I) := p28ii143_isAddTorsionFree_quotient N
  have : IsAddTorsionFree (botDPRing (A ⧸ G.I)) := hTF
  let Q := U.pdEnvelope
  let H := Q.object.dividedPowers.pdFiltration r
  let B := Q.object ⧸ H
  let q : Q.object →+* B := Ideal.Quotient.mk H
  let e : B →+* ℚ ⊗[ℤ] B := Algebra.TensorProduct.includeRight.toRingHom
  have hflat : Module.Flat ℤ B :=
    pdFiltration_quotient_flat (K := botDPRing (A ⧸ G.I)) rfl Q
      (p28ii143_hasLocalFlatCoordinates U) r
  have hinj : Function.Injective e := Module.Flat.tensorProduct_mk_injective ℤ B ℚ
  let πP : MvPolynomial σ A →+* MvPolynomial σ (A ⧸ G.I) := MvPolynomial.map (Ideal.Quotient.mk G.I)
  let ρP : MvPolynomial σ A →+* Q.object := Q.algebraMap.toRingHom.comp πP
  have hk : U.K ^ r ≤ RingHom.ker (q.comp ρP) := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, ← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    have h1 : U.K.map ρP ≤ Q.object.ideal := by
      have hm := Ideal.map_map (I := U.K) πP Q.algebraMap.toRingHom
      exact le_trans (le_of_eq hm.symm)
        ((Ideal.map_mono (p28ii143_map_K U).le).trans (p28ii143_kernel_map_le U))
    exact (Ideal.pow_right_mono h1 _).trans (Q.object.dividedPowers.pow_le_pdFiltration _)
  let b : MvPolynomial σ A ⧸ U.K ^ r →+* B := Ideal.Quotient.lift _ (q.comp ρP) hk
  let j : ℚ ⊗[ℤ] (MvPolynomial σ A ⧸ U.K ^ r) →+* ℚ ⊗[ℤ] B :=
    (Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) b.toIntAlgHom).toRingHom
  have hj : ∀ x, j (U.polyJet r x) = e (q (ρP x)) := fun x => rfl
  have heq : j.comp (U.eta N ch r) = (e.comp q).comp ρ.hom := by
    refine p28ii143_hom_ext_adams U N ch _ _ ?_ ?_
    · intro s hs
      have hs' : IsUnit (U.polyJet r s) := U.polyJet_isUnit N r ⟨s, hs⟩
      rw [RingHom.comp_apply, p28ii143_eta_algebraMap U N ch]
      exact hs'.map _
    · intro x
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        p28ii143_eta_algebraMap U N ch, ρ.base, hj]
      rfl
  have hmem : ∀ z ∈ RingHom.ker (U.eta N ch r), ρ.hom z ∈ H := by
    intro z hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply hinj
    have h1 := RingHom.congr_fun heq z
    rw [RingHom.comp_apply, RingHom.mem_ker.mp hz, map_zero] at h1
    rw [map_zero]
    exact h1.symm
  rw [Ideal.map_le_iff_le_comap, Presentation.weighted, weightedKernel,
    Ideal.span_singleton_mul_le_iff]
  intro z hz
  rw [Ideal.mem_comap, Presentation.pdLevels_level, map_mul]
  have hρb : ρ.hom (algebraMap A (adams N σ ch U.K) (N.b r)) =
      (r.factorial : Q.object) := by
    rw [p28ii143_rho_scalar U N ch ρ, Normalized.mk_b]
    exact map_natCast Q.structureMap.toRingHom r.factorial
  rw [hρb]
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, hmem z hz, rfl⟩

end Jets

end Presentation

end Coordinates

end Masullo.ADIV.AllOrders
