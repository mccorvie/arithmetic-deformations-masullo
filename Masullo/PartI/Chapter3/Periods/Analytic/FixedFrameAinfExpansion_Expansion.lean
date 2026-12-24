module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Monomial
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Reduction

/-!
# Lifting the fractional expansion to the Witt vectors
-/
public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega
open Ideal TauCeti EtaleKummerTower KummerTorus
open scoped TensorProduct NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open EnlargedKummer TauCeti.Perfectoid FrameLift

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {R : Type} [CommRing R] (F : VerySmallFrame R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "Q" => WittVector.teichmuller q (Cyclo.ε c)
local notation "μ" => Q - 1
local notation "I" => Ideal.span {(q : W₀), Cyclo.ξ c}
local notation "B" => W₀ ⊗[ℤ] R
local notation "M" => AdicCompletion (Ideal.map (algebraMap W₀ B) I) B
local notation "j" => FrameLift.functionsIn I R
local notation "X" i:max => FrameLift.functionsIn I R (VerySmallFrame.x F (MvPolynomial.X i))
local notation "b" => EnlargedKummer.coeff c F
local notation "U" => frameUnits c F
local notation "T" => Completed c b U
local notation "W" => WittVector q (PreTilt T q)
local notation "A" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "L" => Limit(q, c, VerySmallFrame.d F, VerySmallFrame.torus F)
local notation "j₀" => functions q (stageMap c (VerySmallFrame.d F) 0) (VerySmallFrame.torus F)
local notation "t₀" => toric q (stageMap c (VerySmallFrame.d F) 0) (VerySmallFrame.torus F)
local notation "i₀" => intoLimit c (VerySmallFrame.d F) (VerySmallFrame.torus F) 0
local notation "w" => towerScalars c b U
local notation "θ" => WittVector.fontaineTheta T q
local notation "θ₀" => WittVector.fontaineTheta O q
local notation "e" => frameNormalization c F
local notation "J" => Subtype (fun z => z ∈ FrameLift.box q (VerySmallFrame.d F))
local notation "l" => lattice q (VerySmallFrame.d F)
local notation "τ" => toric q (limitMap c (VerySmallFrame.d F)) (VerySmallFrame.torus F)
local notation "D" => Torus(q, O, l)
local notation "σ" i:max => wittAction c b U (direction c (VerySmallFrame.d F) i)
variable [Fact ¬IsUnit (p.val : Completed c (EnlargedKummer.coeff c F) (frameUnits c F))]
variable [PeriodPair c]

local instance expansionScalars : Algebra W₀ W := (w).toAlgebra
local notation "C" => AdicCompletion I (J →₀ M)

/-- The tower with its framing, reduced at the closed fibre. -/
def frameReduce : W →+* ModK(q, 1, L) :=
  (Ideal.Quotient.mk _).comp ((e).symm.toRingHom.comp θ)

theorem frameReduce_kernel : RingHom.ker (frameReduce c F) = Ideal.map w I := by
  have := framePerfectoid c F
  let g := (e).symm.toRingHom.comp θ
  have hg : Function.Surjective g :=
    (e).symm.surjective.comp IsIntegralPerfectoid.surjective_fontaineTheta
  have hk : RingHom.ker g = span {w c.ξ} := by
    rw [← frameKernel c F]
    ext x
    rw [RingHom.mem_ker, RingHom.mem_ker]
    exact map_eq_zero_iff _ (e).symm.injective
  have he := Ideal.comap_map_of_surjective g hg (span {(q : W)})
  rw [Ideal.map_span,Set.image_singleton,map_natCast,← RingHom.ker_eq_comap_bot,hk] at he
  rw [frameReduce,← RingHom.comap_ker,Ideal.mk_ker,pow_one,Ideal.map_span,Set.image_insert_eq,
    Set.image_singleton,map_natCast,Ideal.span_insert]
  exact he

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

private theorem frameReduce_compat
    (r : M →+* ModK(q, 1, A))
    (kr : ∀ x, r x = 0 ↔ x ∈ I • (⊤ : Submodule W₀ M))
    (ha : ∀ a, r (algebraMap W₀ M a) = Ideal.Quotient.mk _ (t₀ (algebraMap O _ (θ₀ a))))
    (hb : ∀ x, r (j x) = Ideal.Quotient.mk _ (j₀ x)) (x : M) :
    frameReduce c F (frameToWitt c F x) = modMap q 1 i₀ (r x) := by
  suffices (frameReduce c F).comp (frameToWitt c F).toRingHom = (modMap q 1 i₀).comp r from
    DFunLike.congr_fun this x
  apply reduction_ext q c.ξ (frameIdeal_fg c)
  · rw [← RingHom.comap_ker,frameReduce_kernel,← Ideal.map_le_iff_le_comap,Ideal.map_map,
      show (frameToWitt c F).toRingHom.comp (algebraMap W₀ M) = w from
        RingHom.ext (frameToWitt_scalar c F)]
  · intro y hy
    rw [RingHom.mem_ker,RingHom.comp_apply,(kr y).mpr (by rw [Ideal.smul_top_eq_map]; exact hy),
      map_zero]
  · intro a
    change Ideal.Quotient.mk _ ((e).symm (θ (frameToWitt c F (algebraMap W₀ M a)))) =
      modMap q 1 i₀ (r _)
    rw [frameToWitt_scalar,frameTheta_scalar,← frameCoeff,RingEquiv.symm_apply_apply,ha,modMap_apply]
  · intro y
    change Ideal.Quotient.mk _ ((e).symm (θ (frameToWitt c F (j y)))) = modMap q 1 i₀ (r _)
    rw [frameToWitt_theta,RingEquiv.symm_apply_apply,hb,modMap_apply]

/-- The integral coefficients multiplied by the Teichmüller lift of z. -/
def frameTerm (z : J) : M →ₗ[W₀] W :=
  (LinearMap.mulRight W₀ (frameMonomial c F z)).comp (frameToWitt c F).toLinearMap

theorem frameTerm_apply (z : J) (x : M) :
    frameTerm c F z x = frameToWitt c F x * frameMonomial c F z := by rfl

private theorem frameBijective :
    letI := frameWitt_complete c F
    Function.Bijective (prolong I (Finsupp.lsum W₀ (frameTerm c F))) := by
  let := frameWitt_complete c F
  obtain ⟨r,hr,kr,ha,hb⟩ := modelReduction q c.ξ θ₀ (PeriodPair.onto (c := c))
    (PeriodPair.kernel (c := c)) ((t₀).comp (algebraMap O _)) j₀
    (zeroSquare c F.d F.torus) (frameIdeal_fg c)
  let := (modMap q 1 i₀).toAlgebra
  obtain ⟨v,hv⟩ := reducedBasis q O F.d t₀ i₀ τ (limitSquare c F.d F.torus)
  apply expansion_bijective (frameIdeal_fg c) (q : W₀) c.ξ rfl (frameRelation c F)
    (frameTerm c F) r.toAddMonoidHom hr kr
    (v.repr.toLinearMap.toAddMonoidHom.comp (frameReduce c F).toAddMonoidHom)
  · intro x
    change v.repr (frameReduce c F x) = 0 ↔ _
    rw [map_eq_zero_iff _ v.repr.injective,← RingHom.mem_ker,frameReduce_kernel,
      Ideal.smul_top_eq_map]
    rfl
  · intro z x
    change v.repr (frameReduce c F (frameTerm c F z x)) = Finsupp.single z (r x)
    have he : frameReduce c F (frameMonomial c F z) = v z := by
      change Ideal.Quotient.mk _ ((e).symm (θ (frameMonomial c F z))) = _
      rw [frameMonomial_theta,RingEquiv.symm_apply_apply,hv]
    rw [frameTerm_apply,map_mul,he,frameReduce_compat c F r kr ha hb]
    change v.repr (r x • v z) = _
    rw [map_smul,Module.Basis.repr_self,Finsupp.smul_single,smul_eq_mul,mul_one]

/-- Paper: BMS §9. The completed expansion on the given frame. -/
def frameExpansion : C ≃ₗ[W₀] W :=
  letI := frameWitt_complete c F
  LinearEquiv.ofBijective _ (frameBijective c F)

theorem frameExpansion_single (z : J) (x : M) :
    frameExpansion c F (AdicCompletion.of I _ (Finsupp.single z x)) =
      frameToWitt c F x * frameMonomial c F z := by
  let := frameWitt_complete c F
  change prolong I (Finsupp.lsum W₀ (frameTerm c F)) _ = _
  rw [prolong_of,Finsupp.lsum_single,frameTerm_apply]

end Masullo.Foundations.PrismaticSite.AOmega
