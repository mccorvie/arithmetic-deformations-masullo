module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Fibre
import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Basis_Imports

/-!
# Topological freeness of the integral lift

Paper: BMS Lemma 9.13, pp. 76–77. Lift a basis modulo (p, ξ).
The regular sequence relation descends to the integral summand by
projection onto the constant coefficient.
-/
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass
open Ideal TauCeti EtaleKummerTower KummerTorus EnlargedKummer TauCeti.Perfectoid FrameLift
open scoped TensorProduct NormedField Valued nonZeroDivisors

section BaseChange

variable {k : Type} [CommRing k] (I : Ideal k) (R : Type) [CommRing R]

local notation "B" => k ⊗[ℤ] R
local notation "J" => Ideal.map (algebraMap k B) I
local notation "N" => AdicCompletion J B
local notation "V" => (k ⧸ I) ⊗[ℤ] R

private theorem freeFibre (p : ℕ) [Fact p.Prime] (h : (p : k) ∈ I) :
    Module.Free (k ⧸ I) V := by
  have hp : ringChar (k ⧸ I) ∣ p := by
    rw [← CharP.cast_eq_zero_iff (k ⧸ I), ← map_natCast (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  let := (ZMod.castHom hp (k ⧸ I)).toAlgebra
  exact Module.Free.of_equiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ (ZMod p) (k ⧸ I) (k ⧸ I) R)

private theorem fibreMap (fg : I.FG) :
    ∃ t : N →ₗ[k] V, Function.Surjective t ∧
      ∀ x, t x = 0 ↔ x ∈ I • (⊤ : Submodule k N) := by
  let e := Algebra.TensorProduct.quotientTensorEquiv (R := ℤ) k R k I
  let r := (AdicCompletion.evalOneₐ J).restrictScalars k
  refine ⟨e.symm.toLinearMap.comp r.toLinearMap,
    e.symm.surjective.comp (AdicCompletion.evalOneₐ_surjective J),fun x => ?_⟩
  change e.symm (AdicCompletion.evalOneₐ J x) = 0 ↔ _
  rw [map_eq_zero_iff _ e.symm.injective,Ideal.smul_top_eq_map]
  change x ∈ RingHom.ker (AdicCompletion.evalOneₐ J).toRingHom ↔ _
  rw [AdicCompletion.ker_evalOneₐ_eq_map J (fg.map _), Ideal.map_map,
    ← IsScalarTower.algebraMap_eq]
  rfl

private theorem liftFibre (p : ℕ) [Fact p.Prime] (ξ : k) (he : I = span {(p : k),ξ})
    (fg : I.FG) [IsAdicComplete I k]
    (rel : ∀ x y : N, (p : k) • x + ξ • y = 0 → ∃ z, x = ξ • z ∧ y = -((p : k) • z)) :
    ∃ ι : Type, Nonempty (N ≃ₗ[k] adicRestrictedSum I ι k) := by
  have := FrameLift.complete I R fg
  have := freeFibre I R p (by rw [he]; exact Ideal.subset_span (Set.mem_insert ..))
  let v := Module.Free.chooseBasis (k ⧸ I) V
  obtain ⟨t,ht,kt⟩ := fibreMap I R fg
  choose y hy using fun i => ht (v i)
  let f := fun i => LinearMap.toSpanSingleton k N (y i)
  have hb := expansion_bijective fg (p : k) ξ he rel f (Ideal.Quotient.mk I).toAddMonoidHom
    Ideal.Quotient.mk_surjective (by
      intro x
      rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]
      exact Ideal.Quotient.eq_zero_iff_mem)
    (v.repr.toLinearMap.toAddMonoidHom.comp t.toAddMonoidHom)
    (by
      intro x
      change v.repr (t x) = 0 ↔ _
      rw [map_eq_zero_iff _ v.repr.injective, kt])
    (by
      intro i x
      change v.repr (t (x • y i)) = Finsupp.single i (Ideal.Quotient.mk I x)
      rw [map_smul,hy,← IsScalarTower.algebraMap_smul (k ⧸ I) x,map_smul,
        Module.Basis.repr_self,Finsupp.smul_single,smul_eq_mul,mul_one]
      rfl)
  exact ⟨_,⟨(LinearEquiv.ofBijective _ hb).symm.trans (series fg)⟩⟩

end BaseChange

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {R : Type} [CommRing R] (F : VerySmallFrame R)
local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "I" => Ideal.span {(q : W₀), Cyclo.ξ c}
local notation "B" => W₀ ⊗[ℤ] R
local notation "M" => AdicCompletion (Ideal.map (algebraMap W₀ B) I) B
local notation "b" => EnlargedKummer.coeff c F
local notation "U" => frameUnits c F
local notation "T" => Completed c b U
local notation "W" => WittVector q (PreTilt T q)
local notation "w" => towerScalars c b U
local notation "θ" => WittVector.fontaineTheta T q
variable [Fact ¬IsUnit (p.val : Completed c (EnlargedKummer.coeff c F) (frameUnits c F))]
local instance expansionScalars : Algebra W₀ W := (w).toAlgebra
private theorem frameRelation (x y : W) (h : (q : W₀) • x + c.ξ • y = 0) :
    ∃ z, x = c.ξ • z ∧ y = -((q : W₀) • z) := by
  have hk : θ (w c.ξ) = 0 := RingHom.mem_ker.mp (by
    rw [frameKernel]; exact mem_span_singleton_self _)
  change w (q : W₀) * x + w c.ξ * y = 0 at h
  have hx := congrArg θ h
  rw [map_add,map_mul,map_mul,map_natCast,map_natCast,hk,zero_mul,add_zero,map_zero] at hx
  have hm : x ∈ RingHom.ker θ := RingHom.mem_ker.mpr
    ((isRegular_iff_mem_nonZeroDivisors.mpr (completedRegular c b U)).left
        (hx.trans (mul_zero _).symm))
  rw [frameKernel,mem_span_singleton] at hm
  obtain ⟨z,rfl⟩ := hm
  refine ⟨z,rfl,?_⟩
  apply (isRegular_iff_mem_nonZeroDivisors.mpr (frameWitt_regular c F)).left
  change w c.ξ * y = w c.ξ * -(w (q : W₀) * z)
  rw [mul_neg,mul_left_comm (w c.ξ),eq_neg_iff_add_eq_zero,add_comm,h]

private theorem baseComplete : IsAdicComplete I W₀ := by
  have : IsPerfectoidTateRing q c.C := by
    apply isPerfectoidTateRing_of_isAlgClosed
    rw [← map_natCast (algebraMap ℚ_[q] c.C), norm_algebraMap', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have : IsIntegralPerfectoid q O := (Huber.isRingOfIntegralElements_integer c.C).isIntegralPerfectoid
  have := IsIntegralPerfectoid.isAdicComplete_span_coeff_zero (PeriodPair.kernel (c := c))
  exact WittVector.isAdicComplete_span_pair_of_dvd_coeff_zero (ϖ := c.ξ.coeff 0)
    (by rw [WittVector.coeff_p_zero]; exact dvd_zero _) dvd_rfl

include F in
/-- Paper: BMS Lemma 9.13, p. 77. The integral lift is topologically free over Ainf. -/
public theorem frameBasis : ∃ ι : Type, Nonempty (M ≃ₗ[W₀] adicRestrictedSum I ι W₀) := by
  classical
  have := baseComplete c
  apply liftFibre I R q c.ξ rfl (frameIdeal_fg c)
  let z := origin q F.d
  let P := (LinearMap.proj z).comp
    ((adicRestrictedSum I (↥(box q F.d)) M).subtype.comp (frameSeries c F).toLinearMap)
  have he (x : M) : P (frameToWitt c F x) = x := by
    change (frameSeries c F (frameToWitt c F x)).val z = x
    simpa only [z,frameMonomial_origin,mul_one,ite_true] using frameSeries_single c F z z x
  intro x y h
  obtain ⟨v,hx,hy⟩ := frameRelation c F (frameToWitt c F x) (frameToWitt c F y)
    (by rw [← map_smul,← map_smul,← map_add,h,map_zero])
  exact ⟨P v,by rw [← map_smul,← hx,he],by rw [← map_smul,← map_neg,← hy,he]⟩

end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass
