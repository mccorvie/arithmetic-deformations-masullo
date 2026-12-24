module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion
public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameLocalComparisonAssembly_Expansion_Imports

/-!
# The integral lift and restricted Koszul expansion of the fixed Kummer tower

Paper: Complete §§I.3.2.3, I.3.3.2.1 and Theorem I.3.5.3.1, pp. 85, 90 and 102.
BMS §9, Theorem 9.4(iii), Lemmas 9.6 and 9.13, pp. 70–72 and 76–77.
Identify the two lifts and compute the integral and fractional blocks.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.FixedAssembly

open CategoryTheory CategoryTheory.Limits Masullo.ADI.Scholze
open Ideal TauCeti TauCeti.Perfectoid KummerTorus EtaleKummerTower EnlargedKummer
open PeriodChart JacksonLog FrameLift
open scoped TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

section Coefficients

-- The two models present the inclusion of R by different interfaces.
-- Prove that the comparison is the identity on original functions.
private theorem linear_ext {k A : Type} [CommRing k] [CommRing A] (J : Ideal k) (fg : J.FG)
    {N : Type} [AddCommGroup N] [Module k N] [IsAdicComplete J N]
    (f g : AdicCompletion (J.map (algebraMap k (k ⊗[ℤ] A))) (k ⊗[ℤ] A) →ₗ[k] N)
    (h : ∀ a, f (functionsIn J A a) = g (functionsIn J A a)) : f = g := by
  have := FrameLift.complete J A fg
  refine LinearMap.ext fun x => sub_eq_zero.mp (FrameLift.dense_zero fg
    .of_isAdicComplete .of_isAdicComplete (f - g) ?_ x)
  intro z
  obtain ⟨y,hy⟩ := FrameLift.dense J A fg z
  refine ⟨_,hy,FrameLift.tensor_ind J (P := fun a => (f - g) a = 0) ?_ ?_ y⟩
  · intro a b ha hb
    rw [map_add,ha,hb,add_zero]
  · intro a b
    rw [← Algebra.smul_def, map_smul, LinearMap.sub_apply, h, sub_self, smul_zero]

end Coefficients

section Basis

variable {k A : Type} [CommRing k] [CommRing A] (p : ℕ) [Fact p.Prime]
  (J : Ideal k)

private theorem freeFibre (hp : (p : k) ∈ J) : Module.Free (k ⧸ J) ((k ⧸ J) ⊗[ℤ] A) := by
  have hz : (p : k ⧸ J) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem]
    exact hp
  let := ZMod.algebra' (k ⧸ J) (n := p) (ringChar (k ⧸ J)) (ringChar.dvd hz)
  exact Module.Free.of_equiv
    (Algebra.TensorProduct.cancelBaseChange ℤ (ZMod p) (k ⧸ J) (k ⧸ J) A).toLinearEquiv

local notation "S" => k ⊗[ℤ] A
local notation "H" => Ideal.map (algebraMap k S) J
local notation "N" => AdicCompletion H S

-- Lift a basis after reduction to k/J. A need not be free over ℤ.
private theorem basisExists [IsAdicComplete J k] (fg : J.FG) (z : k)
    (eq : J = Ideal.span {(p : k), z})
    (rel : ∀ x y : N, (p : k) • x + z • y = 0 → ∃ t, x = z • t ∧ y = -((p : k) • t)) :
    ∃ ι : Type, Nonempty (N ≃ₗ[k] adicRestrictedSum J ι k) := by
  have : IsAdicComplete J N := FrameLift.complete J A fg
  have hp : (p : k) ∈ J := eq.symm ▸ Ideal.subset_span (Set.mem_insert ..)
  have := freeFibre (A := A) p J hp
  let v := Module.Free.chooseBasis (k ⧸ J) ((k ⧸ J) ⊗[ℤ] A)
  let e := (Algebra.TensorProduct.quotientTensorEquiv (R := ℤ) k A k J).symm
  let r : N →ₐ[k] (k ⧸ J) ⊗[ℤ] A :=
    e.toAlgHom.comp ((AdicCompletion.evalOneₐ H).restrictScalars k)
  have sur : Function.Surjective r := e.surjective.comp (AdicCompletion.evalOneₐ_surjective H)
  choose lift hl using fun i => sur (v i)
  let f := fun i => LinearMap.toSpanSingleton k N (lift i)
  have h := expansion_bijective fg (p : k) z eq rel f
    (Ideal.Quotient.mk J).toAddMonoidHom Ideal.Quotient.mk_surjective
    (fun x => by rw [Ideal.smul_eq_mul, Ideal.mul_top]; exact Ideal.Quotient.eq_zero_iff_mem)
    (v.repr.toLinearMap.toAddMonoidHom.comp r.toRingHom.toAddMonoidHom)
  have ht (x : N) : v.repr (r x) = 0 ↔ x ∈ J • (⊤ : Submodule k N) := by
    change v.repr (e ((AdicCompletion.evalOneₐ H).toRingHom x)) = 0 ↔ _
    rw [map_eq_zero_iff _ v.repr.injective, map_eq_zero_iff _ e.injective,
      ← RingHom.mem_ker, AdicCompletion.ker_evalOneₐ_eq_map H (fg.map _),
      Ideal.map_map, ← IsScalarTower.algebraMap_eq, Ideal.smul_top_eq_map]
    rfl
  have hf (i) (x : k) : v.repr (r (f i x)) = Finsupp.single i (Ideal.Quotient.mk J x) := by
    change v.repr (r (x • lift i)) = _
    rw [map_smul, hl]
    change v.repr (Ideal.Quotient.mk J x • v i) = _
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact ⟨_,⟨(LinearEquiv.ofBijective _ (h ht hf)).symm.trans (series fg)⟩⟩

end Basis

section Weights

variable (p d : ℕ) [Fact p.Prime]

private theorem maxSlot :
    ∃ s : ↥(box p d) → Option (Fin d), (∀ z, s z = none ↔ z = origin p d) ∧
      ∀ t z, s z = some t → ¬p ∣ numerator p d z t ∧
        ∀ i, z.val.val i ≠ 0 → denominator p d z i ≤ denominator p d z t := by
  classical
  have pick (z : ↥(box p d)) (h : z ≠ origin p d) :
      ∃ t, z.val.val t ≠ 0 ∧
        ∀ i, z.val.val i ≠ 0 → denominator p d z i ≤ denominator p d z t := by
    let S := Finset.univ.filter (fun i => z.val.val i ≠ 0)
    have hs : S.Nonempty := by
      by_contra he
      apply h
      refine Subtype.ext (Subtype.ext (funext fun i => ?_))
      rw [origin_zero]
      exact of_not_not fun hi => he ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    obtain ⟨t,ht,hm⟩ := Finset.exists_max_image S (denominator p d z) hs
    exact ⟨t,(Finset.mem_filter.mp ht).2,fun i hi =>
      hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)⟩
  refine ⟨fun z => if h : z = origin p d then none else some (pick z h).choose,?_,?_⟩
  · intro z
    dsimp only
    split <;> simp_all
  · intro t z he
    dsimp only at he
    split at he
    · contradiction
    · rename_i h
      cases Option.some.inj he
      exact ⟨(numerator_spec p d _ _).2.2 (pick z h).choose_spec.1, (pick z h).choose_spec.2⟩

end Weights

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {R : Type} [CommRing R] (F : VerySmallFrame R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
local notation "I" => JacksonLog.periodIdeal c
local notation "B" => W₀ ⊗[ℤ] R
local notation "I₀" => Ideal.span {(q : W₀), Cyclo.ξ c}
local notation "M" => AdicCompletion (Ideal.map (algebraMap W₀ B) I) B
local notation "M₀" => AdicCompletion (Ideal.map (algebraMap W₀ B) I₀) B
local notation "j₀" => FrameLift.functionsIn I R
local notation "V" => JacksonLog.coefficients p (periodScalars c) I R
local notation "δ" => divided p (periodScalars c) I (frame F)
local notation "hδ" => divided_commute p (periodScalars c) I (frame F)
local notation "b" => EnlargedKummer.coeff c F
local notation "U" => frameUnits c F
local notation "T" => Completed c b U
local notation "W" => WittVector q (PreTilt T q)
local notation "J" => Subtype (fun z => z ∈ FrameLift.box q (VerySmallFrame.d F))
local notation "o" => origin q (VerySmallFrame.d F)
local notation "L" => decalage (QBase.period c)

section Coefficients

include F in
private theorem aligned :
    ∃ e : V ≃ₗ[W₀] M, ∀ a, e (original p (periodScalars c) I a) = j₀ a := by
  have : IsAdicComplete I M := frameComplete c (R := R)
  obtain ⟨w,v,_,_,_,hv⟩ := identifyModel F p (periodScalars c) I (periodIdeal_fg c)
    (periodScalars_le c) (F.scalarX W₀) (F.scalarX_etale W₀) (RingEquiv.refl _) (fun _ => rfl)
  let u : R →+* M := w.toRingHom.comp ((algebraMap B M).comp
    (Algebra.TensorProduct.includeRight (R := ℤ) (A := W₀)).toRingHom)
  obtain ⟨g,hg⟩ := FrameLift.extend I u
  let f := (originalHomEquiv p (periodScalars c) I (periodIdeal_fg c)
    (periodScalars_le c) M).symm (j₀).toIntAlgHom.toLinearMap
  have hf (a : R) : f (original p (periodScalars c) I a) = j₀ a := by
    rw [← originalHomEquiv_apply p _ _ (periodIdeal_fg c) (periodScalars_le c)]
    exact LinearMap.congr_fun (Equiv.apply_symm_apply _ _) a
  let l := v.symm.toLinearMap.comp g.toLinearMap
  have hl (a : R) : l (j₀ a) = original p (periodScalars c) I a := by
    change v.symm (g (j₀ a)) = _
    rw [hg, LinearEquiv.symm_apply_eq]
    exact (hv a).symm
  have : IsAdicComplete I V := extended_complete p _ _ (periodIdeal_fg c)
  have left : l.comp f = LinearMap.id := by
    apply original_ext p _ _ (periodIdeal_fg c) (periodScalars_le c)
    intro a
    rw [LinearMap.comp_apply,hf,hl,LinearMap.id_apply]
  have right : f.comp l = LinearMap.id := by
    apply linear_ext I (periodIdeal_fg c)
    intro a
    rw [LinearMap.comp_apply,hl,hf,LinearMap.id_apply]
  exact ⟨LinearEquiv.ofLinearMap f l right left,hf⟩

/-- Paper: Complete I.3.2.3, p. 85, BMS §9, p. 70. The coefficient
identification for the constant lift and the given integral frame. -/
def liftEquiv (_F : VerySmallFrame R) : V ≃ₗ[W₀] M := (aligned c _F).choose

theorem liftEquiv_original (a : R) :
    liftEquiv c F (original p (periodScalars c) I a) = j₀ a :=
  (aligned c F).choose_spec a

local notation "K₀" => Ideal.map (algebraMap W₀ M) I

private theorem residue (i : Fin F.d) (a : R) :
    Ideal.Quotient.mk K₀ (frameGamma c F i (j₀ a)) = Ideal.Quotient.mk K₀ (j₀ a) := by
  obtain ⟨y,hy⟩ := frameGamma_mod c F i (j₀ a)
  apply Ideal.Quotient.eq.mpr
  erw [hy, Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (frameMu c))

/-- The lifted Jackson shift equals the specified coordinate automorphism,
by formal étale uniqueness on the completed chart. -/
theorem liftEquiv_dilation (i : Fin F.d) (x : V) :
    liftEquiv c F (dilation p (periodScalars c) I (frame F) i x) =
      frameGamma c F i (liftEquiv c F x) := by
  have : IsAdicComplete I M := frameComplete c (R := R)
  have : IsAdicComplete K₀ M := (IsAdicComplete.map_algebraMap_iff I M).mpr this
  refine model_dilation F p _ I (periodIdeal_fg c) (periodScalars_le c) j₀
    (liftEquiv c F) (liftEquiv_original c F) K₀ ?_ i (frameGamma c F i) ?_ (residue c F i) x
  · rw [RingHom.comp_apply, RingHom.comp_apply, periodScalars_h]
    exact Ideal.mem_map_of_mem _ (frameMu c)
  · intro j
    rw [RingHom.comp_apply, RingHom.comp_apply, periodScalars_X]
    exact frameGamma_coord c F i j

theorem liftEquiv_difference (i : Fin F.d) (x : V) :
    liftEquiv c F ((μ • δ i : Module.End W₀ V) x) =
      frameDiff c F i (liftEquiv c F x) := by
  rw [period_difference]
  refine (map_sub (liftEquiv c F) (dilation p (periodScalars c) I (frame F) i x) x).trans ?_
  exact (congrArg (· - liftEquiv c F x) (liftEquiv_dilation c F i x)).trans
    (frameDiff_apply c F i _).symm

/-- The divided operator on the integral lift. -/
def frameDivided (i : Fin F.d) : Module.End W₀ M := (liftEquiv c F).conj (δ i)

theorem frameDivided_spec (i : Fin F.d) (x : M) :
    frameDiff c F i x = μ • frameDivided c F i x := by
  obtain ⟨y,rfl⟩ := (liftEquiv c F).surjective x
  rw [← liftEquiv_difference]
  refine (map_smul (liftEquiv c F) μ (δ i y)).trans ?_
  exact congrArg (fun a : V => μ • liftEquiv c F (δ i a))
    ((liftEquiv c F).symm_apply_apply y).symm

end Coefficients

variable [Fact ¬IsUnit (p.val : Completed c (EnlargedKummer.coeff c F) (frameUnits c F))]

local instance assemblyScalars : Algebra W₀ W := (towerScalars c b U).toAlgebra

section Model

open Masullo.ADII Masullo.ADI.Primewise
local notation "S" => Polynomial ℤ
local notation "H" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "K₀" => Ideal.map (algebraMap W₀ M) I

theorem liftEquiv_divided (i : Fin F.d) (x : V) :
    liftEquiv c F (δ i x) = frameDivided c F i (liftEquiv c F x) :=
  congrArg (fun a : V => liftEquiv c F (δ i a)) ((liftEquiv c F).symm_apply_apply x).symm

theorem frameDivided_commute (i j : Fin F.d) :
    Function.Commute (frameDivided c F i) (frameDivided c F j) := by
  intro x
  obtain ⟨y,rfl⟩ := (liftEquiv c F).surjective x
  have aux (i' j' : Fin F.d) :
      frameDivided c F i' (frameDivided c F j' (liftEquiv c F y)) =
        liftEquiv c F (δ i' (δ j' y)) :=
    (congrArg (frameDivided c F i') (liftEquiv_divided c F j' y).symm).trans
      (liftEquiv_divided c F i' (δ j' y)).symm
  exact (aux i j).trans ((congrArg (liftEquiv c F) (hδ i j y)).trans (aux j i).symm)

/-- Paper: Complete I.3.2.3, p. 85, BMS Definition 9.5, p. 71.
The strict logarithmic model on the integral lift, including the exterior
multiplier on the images of the original coefficients. -/
theorem integralModelIso :
    ∃ e : periodJackson c F ≅ koszul _ (frameDivided_commute c F),
      ∀ (n : ℕ) (x : (Fin n ↪o Fin F.d) → H) (K : Fin n ↪o Fin F.d),
        e.hom.f n (includeCoeff p (periodScalars c) I x) K =
          liftEquiv c F (includeCoeff p (periodScalars c) I ((∏ j, (frame F).t (K j)) * x K)) := by
  have : IsAdicComplete I M := frameComplete c (R := R)
  have : IsAdicComplete K₀ M := (IsAdicComplete.map_algebraMap_iff I M).mpr this
  refine modelIso F p _ I (periodIdeal_fg c) (periodScalars_le c) j₀
    (liftEquiv c F) (liftEquiv_original c F) K₀ ?_ (frameGamma c F) ?_ (residue c F)
    ?_ (frameDivided c F) ?_ (frameDivided_commute c F)
  · rw [RingHom.comp_apply, RingHom.comp_apply, periodScalars_h]
    exact Ideal.mem_map_of_mem _ (frameMu c)
  · intro i j
    rw [RingHom.comp_apply, RingHom.comp_apply, periodScalars_X]
    exact frameGamma_coord c F i j
  · rw [periodScalars_h]
    exact frameMu_regular c F
  · intro i x
    rw [periodScalars_h]
    exact (frameDivided_spec c F i x).symm.trans (frameDiff_apply c F i x)

end Model

section Characters

private theorem character_pow (n a : ℕ) :
    fractionalCharacter c (n+a) ^ q^a = fractionalCharacter c n := by
  induction a with
  | zero => rw [Nat.add_zero, pow_zero, pow_one]
  | succ a ih =>
    rw [← Nat.add_assoc, pow_succ', pow_mul, fractionalCharacter_step, ih]

private theorem commonCharacter (z : J) (i t : Fin F.d)
    (h : z.val.val i ≠ 0 → denominator q F.d z i ≤ denominator q F.d z t) :
    frameCharacter c F z i = fractionalCharacter c (denominator q F.d z t + 1) ^
      (q ^ (denominator q F.d z t - denominator q F.d z i) * numerator q F.d z i) := by
  rw [frameCharacter_apply]
  by_cases hz : z.val.val i = 0
  · rw [(numerator_spec q F.d z i).2.1 hz, mul_zero, pow_zero, pow_zero]
  · have he := character_pow c (denominator q F.d z i + 1)
      (denominator q F.d z t - denominator q F.d z i)
    rw [show denominator q F.d z i + 1 + (denominator q F.d z t - denominator q F.d z i) =
      denominator q F.d z t + 1 by have := h hz; omega] at he
    rw [pow_mul, he]

end Characters

section Regular

private theorem periodComplete : IsAdicComplete I W₀ := by
  have : IsIntegralPerfectoid q O := by
    have : IsPerfectoidTateRing q c.C := by
      apply isPerfectoidTateRing_of_isAlgClosed
      rw [← map_natCast (algebraMap ℚ_[q] c.C), norm_algebraMap', Padic.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)
    exact (Huber.isRingOfIntegralElements_integer c.C).isIntegralPerfectoid
  have := IsIntegralPerfectoid.isAdicComplete_span_coeff_zero (PeriodPair.kernel (c := c))
  exact WittVector.isAdicComplete_span_pair_of_dvd_coeff_zero (ϖ := c.ξ.coeff 0)
    (by rw [WittVector.coeff_p_zero]; exact dvd_zero _) dvd_rfl

local notation "w" => towerScalars c b U
local notation "θ" => WittVector.fontaineTheta T q

private theorem towerRelation (x y : W) (h : (q : W₀) • x + c.ξ • y = 0) :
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

include F in
private theorem integralRelation (x y : M) (h : (q : W₀) • x + c.ξ • y = 0) :
    ∃ z, x = c.ξ • z ∧ y = -((q : W₀) • z) := by
  classical
  let P : W →ₗ[W₀] M := (LinearMap.proj o).comp
    ((adicRestrictedSum I J M).subtype.comp (frameSeries c F).toLinearMap)
  have hP (a : M) : P (frameToWitt c F a) = a := by
    have he := frameSeries_single c F o o a
    rw [frameMonomial_origin,mul_one] at he
    exact he.trans (ite_eq_left rfl)
  have hw := congrArg (frameToWitt c F) h
  erw [map_add, map_smul, map_smul, map_zero] at hw
  obtain ⟨z,hx,hy⟩ := towerRelation c F _ _ hw
  exact ⟨P z,by rw [← map_smul, ← hx, hP],by rw [← map_smul, ← map_neg, ← hy, hP]⟩

end Regular

section Expansion

private def twisted (i : Fin F.d) (z : J) : Module.End W₀ M₀ :=
  frameCharacter c F z i • (frameGamma c F i).toLinearMap - LinearMap.id

private theorem twisted_apply (i : Fin F.d) (z : J) (x : M₀) : twisted c F i z x =
    frameCharacter c F z i • frameGamma c F i x - x := by rfl

private theorem twisted_action (i : Fin F.d) (z : J) (x : M₀) :
    towerDiff c b U i (frameExpansion c F (AdicCompletion.of I₀ _ (Finsupp.single z x))) =
      frameExpansion c F (AdicCompletion.of I₀ _ (Finsupp.single z (twisted c F i z x))) := by
  rw [frameExpansion_single,frameExpansion_single,towerDiff_apply,map_mul,frameMonomial_action,
    twisted_apply,map_sub,map_smul,frameToWitt_action,sub_mul]
  rw [Algebra.smul_def]
  change _ = towerScalars c b U (frameCharacter c F z i) * _ * _ - _
  rw [mul_left_comm,← mul_assoc]

private theorem cyclotomic_mem : cyclotomicQuotient c ∈ I₀ := by
  rw [frameXi]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

local notation "X₀" => RestrictedKoszulExpansion c I₀ M₀ (towerDiff c b U)

/-- Paper: BMS Lemma 9.13, pp. 76–77. Split the actual series by a nonzero
slot of largest denominator. All other coordinates are expressed with this
same denominator, including the zero coordinates. The integral summand
retains its specified inclusion and a left inverse. -/
theorem expansion_exists :
    ∃ X : X₀, X.E = frameDiff c F ∧ X.f = (frameToWitt c F).toLinearMap ∧
      ∀ x, X.P (X.f x) = x := by
  have : IsAdicComplete I₀ M₀ := frameComplete c (R := R)
  have : IsAdicComplete I₀ W₀ := periodComplete c
  obtain ⟨ι,⟨basis⟩⟩ := basisExists (A := R) q I₀ (frameIdeal_fg c) c.ξ rfl
    (integralRelation c F)
  obtain ⟨s,hs,hn⟩ := maxSlot q F.d
  have hf (x : M₀) : (frameToWitt c F).toLinearMap x =
      frameExpansion c F (AdicCompletion.of I₀ _ (Finsupp.single o x)) := by
    rw [frameExpansion_single,frameMonomial_origin,mul_one]
    rfl
  obtain ⟨G,P,u,v,hc,hG,hP,hu,hv,hpf,hsum⟩ := splitSeries (frameIdeal_fg c)
    (frameExpansion c F) (towerDiff c b U) (towerDiff_commute c b U) (twisted c F)
    (twisted_action c F) o s hs _ hf
  refine ⟨⟨ι,basis,frameDiff c F,frameDiff_commute c F,frameDivided c F,frameDivided_spec c F,
    fun t => {z // s z = some t},fun t z => denominator q F.d z.val t,
    fun t i z => q ^ (denominator q F.d z.val t - denominator q F.d z.val i) *
      numerator q F.d z.val i,?_,G,hc,?_,(frameToWitt c F).toLinearMap,P,u,v,
    frameDiff_action c F,?_,hu,hv,hsum⟩,rfl,rfl,hpf⟩
  · intro t z
    rw [Nat.sub_self, pow_zero, one_mul]
    exact (hn t _ z.property).1
  · intro t i x z
    rw [hG, twisted_apply, commonCharacter c F z.val i t ((hn t _ z.property).2 i)]
    rw [frameDiff_apply, add_sub_cancel]
  · intro i x
    rw [hP, twisted_apply, frameCharacter_origin, one_smul]
    exact (frameDiff_apply c F i _).symm

/-- The fixed-frame data for the restricted Koszul criterion. -/
def expansion : X₀ := (expansion_exists c F).choose

theorem expansion_spec :
    (expansion c F).E = frameDiff c F ∧
      (expansion c F).f = (frameToWitt c F).toLinearMap ∧
      ∀ x, (expansion c F).P ((expansion c F).f x) = x :=
  (expansion_exists c F).choose_spec

private theorem cofinal :
    ∃ k : ℕ, (I₀)^k ≤ Ideal.span {(q : W₀)} ⊔ Ideal.span {μ} := by
  refine ⟨1+2,?_⟩
  rw [Ideal.span_insert, ← frameXi]
  exact cyclotomic_ideal_pow_le c

local notation "C₀" => DerivedCategory.Q.obj
  (HomologicalComplex.extend (continuousCochains c b U) ComplexShape.embeddingUpNat)

/-- Paper: BMS Lemma 9.13, p. 76. The countable intersection on the
cohomology of continuous cochains, in every integer degree. -/
theorem dividedIntersection (i : ℤ) : DividedIntersection c
    ((DerivedCategory.homologyFunctor (ModuleCat.{0} W₀) i).obj C₀) := by
  have : IsAdicComplete I₀ M₀ := frameComplete c (R := R)
  exact towerNiceIntersection c b U I₀ (Ideal.subset_span (Set.mem_insert ..))
    (cyclotomic_mem c) (cofinal c) (expansion c F) i

/-- Paper: BMS Lemma 9.13, p. 76. The full Witt-vector intersection. -/
theorem wittDividedIntersection (i : ℤ) : WittDividedIntersection c
    ((DerivedCategory.homologyFunctor (ModuleCat.{0} W₀) i).obj C₀) :=
  DividedIntersection.witt c (dividedIntersection c F i)

end Expansion

section IntegralMap

/-- The two lifts of the original ring give the same Witt point. -/
theorem fixedPoint_eq (a : R) :
    fixedPoint c F a = frameToWitt c F (j₀ a) := by
  let f := (frameToWitt c F).toRingHom.comp j₀
  have he : fixedPoint c F = f := by
    refine (fixedLift c F).unique ⟨fixedPoint_X c F, fixedPoint_theta c F⟩ ⟨?_,?_⟩
    · exact frameToWitt_coord c F
    · intro x
      exact (frameToWitt_theta c F x).trans (frameBase c F _)
  exact DFunLike.congr_fun he a

/-- The actual coefficient comparison on the whole completed module. -/
theorem toWitt_eq :
    toWitt c F = (frameToWitt c F).toLinearMap.comp (liftEquiv c F).toLinearMap := by
  have := witt_complete c F
  apply original_ext p _ _ (periodIdeal_fg c) (periodScalars_le c)
  intro a
  rw [toWitt_original, fixedPoint_eq]
  exact congrArg (frameToWitt c F) (liftEquiv_original c F a).symm

local notation "A₀" => koszul (frameDiff c F) (frameDiff_commute c F)

/-- Undivided Koszul comparison with the fixed lift. -/
def rawEquiv : raw c F ≅ A₀ where
  hom := koszulMap (scaled_commute μ hδ) (frameDiff_commute c F)
    (liftEquiv c F).toLinearMap (liftEquiv_difference c F)
  inv := koszulMap (frameDiff_commute c F) (scaled_commute μ hδ)
    (liftEquiv c F).symm.toLinearMap (fun i y => by
      apply (liftEquiv c F).injective
      exact ((liftEquiv c F).apply_symm_apply _).trans
        ((congrArg (frameDiff c F i) ((liftEquiv c F).apply_symm_apply y).symm).trans
          (liftEquiv_difference c F i _).symm))
  hom_inv_id := by
    ext n x
    funext K
    exact (liftEquiv c F).symm_apply_apply (x K)
  inv_hom_id := by
    ext n x
    funext K
    exact (liftEquiv c F).apply_symm_apply (x K)

theorem rawEquiv_apply (n : ℕ) (x : (Fin n ↪o Fin F.d) → V) (K : Fin n ↪o Fin F.d) :
    (rawEquiv c F).hom.f n x K = liftEquiv c F (x K) := by rfl

/-- Inclusion of the integral block, with its coefficient formula exposed. -/
@[expose] def integralMap : A₀ ⟶ towerKoszul c b U :=
  koszulMap (frameDiff_commute c F) (towerDiff_commute c b U)
    (frameToWitt c F).toLinearMap (frameDiff_action c F)

theorem rawMap_fac : rawMap c F = (rawEquiv c F).hom ≫ integralMap c F := by
  ext n x
  funext K
  exact (rawMap_apply c F n x K).trans (LinearMap.congr_fun (toWitt_eq c F) (x K))

/-- Before décalage the same factorization recovers the actual Jackson
cochain map, including its factor μⁿ in degree n. -/
theorem jacksonToTower_fac_integral :
    jacksonToTower c F = (jacksonIso c F).hom ≫ scaleMap μ hδ ≫
      (rawEquiv c F).hom ≫ integralMap c F := by
  exact (jacksonToTower_fac c F).trans
    (congrArg (fun f => (jacksonIso c F).hom ≫ scaleMap μ hδ ≫ f) (rawMap_fac c F))

end IntegralMap

section Comparison

/-- Paper: BMS Lemma 9.6, p. 71. Compute the integral inclusion with
its specified linear map using the same splitting as in Lemma 9.13. -/
theorem integralMap_quasiIso : QuasiIso ((L).map (integralMap c F)) := by
  have : IsAdicComplete I₀ M₀ := frameComplete c (R := R)
  obtain ⟨⟨_,_,D,hD,d,hd,ι,m,a,ha,G,hc,hG,f,P,u,v,hf,hP,hu,hv,hs⟩,he,hi,hpf⟩ :=
    expansion_exists c F
  dsimp only at he hi hpf
  subst D f
  exact towerIntegral_quasiIso c b U M₀ I₀ (cyclotomic_mem c) (frameMu_regular c F)
    (frameDiff c F) hD d hd ι m (fun t => a t t) ha G hc (fun t => hG t t)
    (frameToWitt c F).toLinearMap hf P hP u v hu hv hpf hs

end Comparison

end Masullo.Foundations.PrismaticSite.AOmega.FixedAssembly
