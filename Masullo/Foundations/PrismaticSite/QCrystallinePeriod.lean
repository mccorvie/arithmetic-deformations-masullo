module

public import Masullo.Foundations.PrismaticSite.QCrystallineBase
import Masullo.Foundations.PrismaticSite.QCrystallinePeriod_Imports

/-!
# The period q-PD base

BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Notation 17.1.
Construct the base from the primitive root system alone, including the
Taylor δ-map and the two different ideals (ξ) and (φξ).
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.ChartSite
open scoped PowerSeries TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard

open TauCeti.Perfectoid TauCeti.QCrys

section Fields

variable (p : ℕ) [Fact p.Prime] (C : Type) [NontriviallyNormedField C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C]

private theorem norm_prime : ‖(p : C)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] C), norm_algebraMap', Padic.norm_p]

private theorem perfectoid_field : IsPerfectoidTateRing p C := by
  apply isPerfectoidTateRing_of_isAlgClosed
  rw [norm_prime p C]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

private theorem integral_perfectoid : IsIntegralPerfectoid p 𝒪[C] := by
  have := perfectoid_field p C
  exact (Huber.isRingOfIntegralElements_integer C).isIntegralPerfectoid

private theorem prime_ne_zero : (p : 𝒪[C]) ≠ 0 := by
  intro h
  have he : (p : C) = 0 := by
    simpa only [Subring.coe_natCast, Subring.coe_zero] using congrArg (fun a : 𝒪[C] => (a : C)) h
  have hn : 0 < ‖(p : C)‖ := by
    rw [norm_prime p C]
    exact inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  exact (norm_pos_iff.mp hn) he

end Fields

private theorem cyclo_aux (p : Nat.Primes) [Fact p.val.Prime] (C : Type)
    [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C] : Nonempty (Cyclo p) := by
  have := integral_perfectoid p.val C
  have : IsAdicComplete (Ideal.span {(p.val : 𝒪[C])}) 𝒪[C] :=
    IsIntegralPerfectoid.isAdicComplete_span_natCast
  have : Fact ¬IsUnit (p.val : 𝒪[C]) :=
    ⟨IsAdicComplete.not_isUnit_of_mem (Ideal.mem_span_singleton_self _)⟩
  have : NeZero (p.val : 𝒪[C]) := ⟨prime_ne_zero p.val C⟩
  have : IsAbsolutelyIntegrallyClosed 𝒪[C] := .of_isIntegrallyClosed_of_isAlgClosed C
  obtain ⟨ε, h⟩ := PreTilt.exists_isPrimitiveRootSystem (A := 𝒪[C]) (p := p.val)
  exact ⟨{ C := C, ε := ε, roots := ⟨h.untilt_eq_one, h.untilt_frobeniusEquiv_symm_ne_one⟩ }⟩

/-- Paper: BS Notation 17.1, p. 117. A joint witness for the field and
compatible primitive roots is provided by the completed algebraic closure. -/
theorem cyclo_nonempty (p : Nat.Primes) [Fact p.val.Prime] : Nonempty (Cyclo p) :=
  cyclo_aux p ℂ_[p.val]

section Witt

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
  [IsDomain (PreTilt O p)] {ε : PreTilt O p}

local notation "W" => WittVector p (PreTilt O p)
local notation "q" => WittVector.teichmuller p ε
local notation "d" => qInteger q p
local notation "Φ" => WittVector.frobeniusEquiv p (PreTilt O p)

private theorem period_d : d = xiTilde p ε := by
  rw [qInteger_eq_sum, xiTilde_eq_sum]

private theorem period_phi : DeltaRing.frobenius p W (xi p ε) = d := by
  rw [period_d, xiTilde_eq, WittVector.frobeniusEquiv_apply, frobenius_wittVector]

private theorem period_regular (h : ε.IsPrimitiveRootSystem) : IsRegular d := by
  rw [period_d, isRegular_iff_mem_nonZeroDivisors]
  exact xiTilde_mem_nonZeroDivisors p h.ne_one

private theorem period_mod_regular (x : W) (hx : x.coeff 0 ≠ 0) :
    IsLeftRegular (p : W ⧸ Ideal.span {x}) := by
  have h := WittVector.mk_natCast_mem_nonZeroDivisors x (mem_nonZeroDivisors_of_ne_zero hx)
  rw [map_natCast] at h
  exact (isRegular_iff_mem_nonZeroDivisors.mpr h).left

private theorem period_bounded (h : ε.IsPrimitiveRootSystem) :
    IsLeftRegular (p : W ⧸ Ideal.span {d}) := by
  apply period_mod_regular
  rw [period_d, xiTilde_eq, WittVector.frobeniusEquiv_apply, WittVector.coeff_frobenius_charP]
  exact pow_ne_zero _ (coeff_zero_xi_ne_zero p h.ne_one)

private theorem period_complete (h : ε.IsPrimitiveRootSystem) :
    IsDerivedComplete (Ideal.span {(p : W), d}) W := by
  let I := Ideal.span {(p : W), mu p ε}
  have : IsAdicComplete I W := h.isAdicComplete_span_natCast_mu 0
  apply (IsDerivedComplete.of_isAdicComplete (I := I) (M := W)).of_le
  rw [Ideal.span_insert]
  apply sup_le
  · exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Set.mem_insert _ _))
  rw [Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, map_qInteger]
  have he : Ideal.Quotient.mk I q = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (mu_eq p ε).symm)
  rw [he, qInteger_one_left, ← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert _ _)

private theorem period_deltaMap (h : ε.IsPrimitiveRootSystem)
    (f : PowerSeries ℤ_[p] →+* W) (hf : f (1 + PowerSeries.X) = q) :
    letI := DeltaRing.qDeRham p
    DeltaRing.IsDeltaMap p f := by
  let := DeltaRing.qDeRham p
  apply (DeltaRing.isDeltaMap_iff_comp_frobenius WittVector.isRegular_natCast _).mpr
  let g := f.comp (DeltaRing.frobenius p (PowerSeries ℤ_[p]))
  have he : g (1 + PowerSeries.X) = Φ q := by
    rw [RingHom.comp_apply, DeltaRing.frobenius_one_add_X_qDeRham, map_pow, hf,
      WittVector.frobeniusEquiv_apply, WittVector.frobenius_teichmuller]
  have hu : ∀ a : PowerSeries ℤ_[p] →+* W, a (1 + PowerSeries.X) = q →
      a PowerSeries.X = mu p ε := by
    intro a ha
    rw [map_add, map_one, add_comm, ← eq_sub_iff_add_eq] at ha
    exact ha.trans (mu_eq p ε).symm
  have hu' := (h.existsUnique_ringHom_apply_X_eq_mu 0).unique
    (hu ((Φ).symm.toRingHom.comp g) (by
      change (Φ).symm (g _) = _
      rw [he, RingEquiv.symm_apply_apply])) (hu f hf)
  apply RingHom.ext
  intro x
  have hx : (Φ).symm (g x) = f x := DFunLike.congr_fun hu' x
  have hx' := (Φ).symm_apply_eq.mp hx
  rw [frobenius_wittVector]
  exact hx'

private theorem period_stable (h : ε.IsPrimitiveRootSystem)
    (hp : (p : O) ≠ 0)
    (hk : RingHom.ker (WittVector.fontaineTheta O p) = Ideal.span {xi p ε}) :
    Ideal.span {xi p ε} ≤ gammaIdeal (period_regular h) (Ideal.span {xi p ε}) := by
  let θ := WittVector.fontaineTheta O p
  have hξ : θ (xi p ε) = 0 := RingHom.mem_ker.mp (hk.symm ▸ Ideal.mem_span_singleton_self _)
  have hd : θ d = p := by
    rw [period_d]
    exact PreTilt.fontaineTheta_xiTilde ε h.untilt_eq_one
  have he := congrArg θ (period_phi (ε := ε))
  rw [hd, DeltaRing.frobenius_apply, map_add, map_pow, hξ, zero_pow (Fact.out : p.Prime).ne_zero,
    zero_add, map_mul, map_natCast] at he
  have hδ : θ (DeltaRing.delta p (xi p ε)) = 1 :=
    mul_left_cancel₀ hp (he.trans (mul_one _).symm)
  apply (span_le_gammaIdeal_iff _).mpr
  rintro _ (rfl : _ = xi p ε)
  refine ⟨Ideal.mem_span_singleton_self _, mem_frobeniusPreimageIdeal.mpr ?_, ?_⟩
  · rw [period_phi]
  · have hg : gamma p q (xi p ε) = 1 - DeltaRing.delta p (xi p ε) :=
      gamma_eq_of_mul_eq (period_regular h) (by rw [sub_add_cancel, mul_one, period_phi])
    rw [hg, ← hk, RingHom.mem_ker, map_sub, map_one, hδ, sub_self]

private theorem period_build (h : ε.IsPrimitiveRootSystem) (hp : (p : O) ≠ 0)
    (hk : RingHom.ker (WittVector.fontaineTheta O p) = Ideal.span {xi p ε})
    (f : PowerSeries ℤ_[p] →+* W) (hf : f (1 + PowerSeries.X) = q) :
    ∃ (P : Prism p W) (hb : P.IsBounded),
      IsQPD (⟨PrismCat.of P, hb⟩ : BP p) q (Ideal.span {xi p ε}) := by
  let := DeltaRing.qDeRham p
  have hfδ := period_deltaMap h f hf
  have hd := DeltaRing.isDistinguished_qInteger_qDeRham.map hfδ
  rw [map_qInteger, hf] at hd
  have hc := period_complete h
  have hs := period_stable h hp hk
  have hr := period_regular h
  have hξ := isRegular_iff_mem_nonZeroDivisors.mpr (xi_mem_nonZeroDivisors p h.ne_one)
  have hj := hc.of_linearEquiv (LinearEquiv.toSpanSingletonOfInjective (xi p ε) hξ.right)
  have hq : DeltaRing.delta p q = 0 := by
    rw [← hf, ← hfδ.map_delta, DeltaRing.delta_one_add_X_qDeRham, map_zero]
  have hm : q - 1 ∈ Ideal.span {xi p ε} := by
    rw [← hk, RingHom.mem_ker, ← mu_eq]
    exact PreTilt.fontaineTheta_mu_eq_zero ε h.untilt_eq_one
  have hpμ : IsLeftRegular (p : W ⧸ Ideal.span {q - 1}) := by
    rw [← mu_eq]
    exact period_mod_regular _ (coeff_zero_mu_ne_zero p h.ne_one)
  have hμ : q - 1 ≠ 0 := (mu_eq p ε) ▸ mu_ne_zero p h.ne_one
  have ht := finiteCompleteTor_principal hμ (Ideal.span {(p : W), d})
  let P := Prism.ofIsDistinguished hr hd (by rw [← Ideal.span_insert]; exact hc)
  have hP : P.ideal = Ideal.span {d} := Prism.ofIsDistinguished_ideal _ _ _
  have hb : P.IsBounded := P.isBounded_of_isLeftRegular (by rw [hP]; exact period_bounded h)
  exact ⟨P, hb, hq, hm, hP, hr, hc, hj, hs.trans (gammaIdeal_le_frobeniusPreimageIdeal _ _),
    fun _ hx => ((mem_gammaIdeal _).mp (hs hx)).2.2, hpμ, ht⟩

end Witt

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

/-- Paper: BS Notation 17.1, p. 117. The actual twisted Witt prism,
Taylor structure map and q-PD ideal on the Fontaine ring. -/
theorem periodPair_nonempty : Nonempty (PeriodPair c) := by
  have h : c.ε.IsPrimitiveRootSystem := ⟨c.roots.1, c.roots.2⟩
  have := perfectoid_field p.val c.C
  have := integral_perfectoid p.val c.C
  have hk := PreTilt.ker_fontaineTheta_eq_span_xi c.ε
    h.isPrimitiveRoot_untilt_frobeniusEquiv_symm
  have hx : c.ξ = xi p.val c.ε := by
    rw [Cyclo.ξ, period_d, xiTilde_eq, RingEquiv.symm_apply_apply]
  obtain ⟨f, hf, _⟩ := h.existsUnique_ringHom_apply_X_eq_mu 0
  have hq : f (1 + PowerSeries.X) = WittVector.teichmuller p.val c.ε := by
    rw [map_add, map_one, show f PowerSeries.X = mu p.val c.ε from hf,
      mu_eq, add_comm, sub_add_cancel]
  obtain ⟨P, hb, H⟩ := period_build h (prime_ne_zero p.val c.C) hk f hq
  let := DeltaRing.qDeRham p.val
  have hi : Ideal.map f (Prism.qDeRham p.val).ideal ≤ P.ideal := by
    have hP : P.ideal = Ideal.span {qInteger (WittVector.teichmuller p.val c.ε) p.val} :=
      H.prismIdeal
    rw [hP, Prism.qDeRham_ideal, Ideal.map_span, Set.image_singleton, map_qInteger, hq]
  let u : Prism.Hom (Prism.qDeRham p.val) P := ⟨f, period_deltaMap h f hq, hi⟩
  refine ⟨⟨P, hb, ObjectProperty.homMk u, hq, ?_,
    IsIntegralPerfectoid.surjective_fontaineTheta, ?_⟩⟩
  · rw [hx]
    exact H
  · rw [hx]
    exact hk

/-- The period base needs only the cyclotomic field data. -/
noncomputable instance instPeriodPairCyclo : PeriodPair c :=
  Classical.choice (periodPair_nonempty c)

end Masullo.Foundations.PrismaticSite
