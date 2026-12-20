module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.ReductionDefs
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction.Generators
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction.Flat
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction.Regular
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction.Integral
import Mathlib.RingTheory.DividedPowers.RatAlgebra

/-! # Specialization of the uncompleted Adams algebras

Complete Lemma II.1.3.3.1, pp. 145–146. The two integral algebras are compared by
specializing fractions into the rationalization of the PD envelope. The reverse
rational map detects the kernel because the Adams fibre is flat over the integers.
The mixed-order denominators are already units on this fibre.
-/

public section
noncomputable section
namespace Masullo.ADIV.AllOrders

open TauCeti Crystalline DividedPowers PrimeReduction
open scoped TensorProduct

universe u w v

section
variable {A : Type u} [CommRing A] {G : Prism A}
    {R : Type v} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type w}
    (U : Presentation G R σ) (N : Normalized G)

local notation "P" => MvPolynomial σ A
local notation "P₀" => MvPolynomial σ (A ⧸ G.I)
local notation "π" => MvPolynomial.map (σ := σ) (Ideal.Quotient.mk G.I)
local notation "F" => fractions N σ U.K
local notation "D" => U.pdEnvelope.object
local notation "ρP" => U.pdEnvelope.algebraMap.toRingHom.comp π

private theorem pred301_ext {B T : Type*} [CommRing B] [CommRing T] (S : Submonoid B)
    (C : Subalgebra B (Localization S)) (f g : C →+* T)
    (he : f.comp (algebraMap B C) = g.comp (algebraMap B C))
    (hu : ∀ s : S, IsUnit (g (algebraMap B C s.val))) : f = g := by
  apply RingHom.ext
  intro x
  obtain ⟨⟨b, s⟩, hb⟩ := IsLocalization.surj S x.val
  have hx : x * algebraMap B C s.val = algebraMap B C b := Subtype.ext hb
  apply (hu s).mul_right_cancel
  calc
    _ = f x * f (algebraMap B C s.val) := congrArg (f x * ·) (RingHom.congr_fun he s.val).symm
    _ = f (algebraMap B C b) := by rw [← map_mul, hx]
    _ = g (algebraMap B C b) := RingHom.congr_fun he b
    _ = _ := by rw [← map_mul, hx]

private theorem pred301_base (x : P) : U.baseEval (π x) = U.eval x :=
  MvPolynomial.eval₂Hom_map_hom _ _ _ _

private theorem pred301_kill : G.I ≤ RingHom.ker ((ρP).comp (algebraMap A P)) := by
  intro x hx
  change U.pdEnvelope.algebraMap.toRingHom (π (MvPolynomial.C x)) = 0
  rw [MvPolynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  exact map_zero U.pdEnvelope.algebraMap.toRingHom

private theorem pred301_kill_coeff (ρ : F →+* D) (hρ : ρ.comp (algebraMap P F) = ρP)
    (x : A) (hx : x ∈ G.I) : ρ (algebraMap P F (algebraMap A P x)) = 0 :=
  (RingHom.congr_fun hρ _).trans (pred301_kill U hx)

private theorem pred301_surjective (ρ : F →+* D) (hρ : ρ.comp (algebraMap P F) = ρP)
    [Module.Flat ℤ D] : Function.Surjective ρ := by
  have := U.finite
  have := N.noetherian
  have hfg : U.baseKernel.FG := IsNoetherian.noetherian _
  have hs : Function.Surjective π := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have : HasUniqueDiv D := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  apply pd_range_top.{u,w} (K := botDPRing (A ⧸ G.I)) (B := P₀) rfl U.pdEnvelope hfg ρ.range
  · intro z
    obtain ⟨x, rfl⟩ := hs z
    exact ⟨_, RingHom.congr_fun hρ x⟩
  · intro z hz n
    obtain ⟨x, rfl⟩ := hs z
    have hx : x ∈ U.K := (pred301_base U x).symm.trans hz
    have hmem := U.pdEnvelope.algebraMap.ideal_comp
      (Ideal.mem_map_of_mem U.pdEnvelope.algebraMap.toRingHom hz)
    have he := RingHom.congr_fun hρ x
    change ρ (algebraMap P F x) = U.pdEnvelope.algebraMap.toRingHom (π x) at he
    have hh := powers_in_range N σ U.K (D).dividedPowers ρ (pred301_kill_coeff U N ρ hρ)
      ⟨x, hx⟩ (he.symm ▸ hmem) n
    exact (congrArg ((D).dividedPowers.dpow n) he) ▸ hh

private theorem pred301_detect {B : Type (max u w)} [CommRing B] [Module.Flat ℤ B]
    (q : F →+* B)
    (hI : G.I ≤ RingHom.ker ((q.comp (algebraMap P F)).comp (algebraMap A P)))
    (ρ : F →+* D) (hρ : ρ.comp (algebraMap P F) = ρP)
    (x : F) (hx : ρ x = 0) : q x = 0 := by
  classical
  let c := q.comp (algebraMap P F)
  have hs : Function.Surjective π := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hle : RingHom.ker π ≤ RingHom.ker c := by
    rw [MvPolynomial.ker_map, Ideal.mk_ker, Ideal.map_le_iff_le_comap, RingHom.comap_ker]
    exact hI
  let k := (π).liftOfSurjective hs ⟨c, hle⟩
  have hk : k.comp π = c := (π).liftOfSurjective_comp hs _
  let inc : B →+* ℚ ⊗[ℤ] B := Algebra.TensorProduct.includeRight.toRingHom
  let T := DividedPowerRing.of (ℚ ⊗[ℤ] B) ⊤ (RatAlgebra.dividedPowers ⊤)
  obtain ⟨v,hv⟩ := pd_lift_bot (K := botDPRing (A ⧸ G.I)) rfl U.pdEnvelope T (inc.comp k) le_top
  have he : v.toRingHom.comp ρ = inc.comp q := by
    apply pred301_ext _ F
    · change v.toRingHom.comp (ρ.comp (algebraMap P F)) = inc.comp c
      rw [hρ]
      change (v.toRingHom.comp U.pdEnvelope.algebraMap.toRingHom).comp π = inc.comp c
      rw [hv]
      exact congrArg inc.comp hk
    · exact rational_denominators N σ (inc.comp c) (fun _ hx =>
        (congrArg inc (RingHom.mem_ker.mp (hI hx))).trans (map_zero inc))
  have hi : Function.Injective inc := Module.Flat.tensorProduct_mk_injective ℤ B ℚ
  apply hi
  exact (RingHom.congr_fun he x).symm.trans
    ((congrArg v.toRingHom hx).trans ((map_zero _).trans (map_zero inc).symm))

private theorem pred301_kernel (ρ : F →+* D) (hρ : ρ.comp (algebraMap P F) = ρP) :
    RingHom.ker ρ = G.I.map (algebraMap A F) := by
  let I := G.I.map (algebraMap A F)
  let B := F ⧸ I
  let q := Ideal.Quotient.mk I
  let c := q.comp (algebraMap P F)
  have hI : G.I ≤ RingHom.ker (c.comp (algebraMap A P)) := by
    intro x hx
    change q (algebraMap P F (algebraMap A P x)) = 0
    rw [← IsScalarTower.algebraMap_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
  have : Module.Flat ℤ B := fibre_flat N σ U
  apply le_antisymm
  · intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp (pred301_detect U N q hI ρ hρ x hx)
  · rw [IsScalarTower.algebraMap_eq A P F, Ideal.map_le_iff_le_comap]
    exact fun x hx => pred301_kill_coeff U N ρ hρ x hx

private theorem pred301_prime : Nonempty (U.Reduction N .primePower) := by
  have : Module.Flat ℤ D := (presentation_flat U N).1
  let e : D →+* ℚ ⊗[ℤ] D := Algebra.TensorProduct.includeRight.toRingHom
  have hi : Function.Injective e := Module.Flat.tensorProduct_mk_injective ℤ D ℚ
  have hK : U.K ≤ (D).ideal.comap (ρP) := by
    intro x hx
    have h : π x ∈ U.baseKernel := (pred301_base U x).trans hx
    exact U.pdEnvelope.algebraMap.ideal_comp
      (Ideal.mem_map_of_mem U.pdEnvelope.algebraMap.toRingHom h)
  obtain ⟨ρ, hρ⟩ := pd_fraction_lift N σ U.K (D).dividedPowers e hi (ρP) hK (pred301_kill U)
  exact ⟨⟨ρ, RingHom.congr_fun hρ, pred301_surjective U N ρ hρ, pred301_kernel U N ρ hρ⟩⟩

private theorem pred301_transport {B C Z : Type*} [CommRing B] [CommRing C] [CommRing Z]
    [Algebra A B] [Algebra A C] {I : Ideal A} {i : B →ₐ[A] C}
    (hi : Function.Injective i) (hc : MixedOrders.Clears I i)
    (ρ : B →+* Z) (hs : Function.Surjective ρ) (hk : RingHom.ker ρ = I.map (algebraMap A B)) :
    ∃ g : C →+* Z, (∀ b, g (i b) = ρ b) ∧ Function.Surjective g ∧
      RingHom.ker g = I.map (algebraMap A C) := by
  let J := I.map (algebraMap A B)
  let K := I.map (algebraMap A C)
  have hm : J.map i = K := by
    rw [← Ideal.map_coe, Ideal.map_map, i.comp_algebraMap]
  let e := hc.quotientEquiv hi 1 (J := J) (by rw [pow_one]) hm
  let f := (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hs)
  let g := e.symm.toRingEquiv.trans f
  refine ⟨g.toRingHom.comp (Ideal.Quotient.mk K), fun b =>
    congrArg f ((congrArg e.symm (hc.quotientEquiv_mk hi 1 (J := J) (by rw [pow_one]) hm b).symm).trans
      (e.symm_apply_apply (Ideal.Quotient.mk J b))),
    g.surjective.comp Ideal.Quotient.mk_surjective, ?_⟩
  ext x
  rw [RingHom.mem_ker, RingHom.comp_apply, ← map_zero g.toRingHom,
    (show Function.Injective g.toRingHom from g.injective).eq_iff, Ideal.Quotient.eq_zero_iff_mem]

private theorem pred301_both (ch : Choice) (h : Nonempty (U.Reduction N .primePower)) :
    Nonempty (U.Reduction N ch) := by
  cases ch with
  | primePower => exact h
  | all =>
    obtain ⟨ρ⟩ := h
    have hi := MixedOrders.inclusion_injective F U.K (psiNat G σ) N.d (mixed_isUnit N σ)
    have hc := MixedOrders.clears F U.K (psiNat G σ) N.d (mixed_isUnit N σ)
      (I := G.I) (fun n hn => (N.residue_mixed n hn).symm ▸ isUnit_one)
    obtain ⟨g, hg, hs, hk⟩ := pred301_transport hi hc ρ.hom ρ.surjective ρ.ker
    exact ⟨⟨g, fun x => (hg (algebraMap P F x)).trans (ρ.base x), hs, hk⟩⟩

end

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. For either choice of Adams algebra, reduction
modulo I gives the ordinary divided power envelope of the special fibre. -/
theorem exists_reduction_proved {A : Type u} [CommRing A] {G : Prism A}
    {R : Type v} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type w}
    (U : Presentation G R σ) (N : Normalized G) (ch : Choice) :
    Nonempty (U.Reduction N ch) :=
  pred301_both U N ch (pred301_prime U N)

end Masullo.ADIV.AllOrders
