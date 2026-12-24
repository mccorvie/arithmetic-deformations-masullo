module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Expansion

/-!
# Derived completeness, regularity and the special fibre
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

local instance fibreScalars : Algebra W₀ W := (w).toAlgebra
local notation "C" => AdicCompletion I (J →₀ M)

theorem frameDerived : IsDerivedComplete I C ∧ IsDerivedComplete I W := by
  have := frameWitt_complete c F
  have := AdicCompletion.isAdicComplete («M» := J →₀ M) (frameIdeal_fg c)
  exact ⟨.of_isAdicComplete,.of_isAdicComplete⟩

theorem frameSeries_regular : IsSMulRegular C c.ξ := by
  intro x y h
  dsimp only at h
  apply (frameExpansion c F).injective
  apply (isRegular_iff_mem_nonZeroDivisors.mpr (frameWitt_regular c F)).left
  change c.ξ • frameExpansion c F x = c.ξ • frameExpansion c F y
  rw [← map_smul,← map_smul,h]

/-- Paper: BMS §9. Modulo ξ the expansion identifies the completed
sum with the actual p-completed tensor product defining the tower. -/
theorem frameExpansion_modXi :
    Function.Surjective ((e).symm ∘ θ ∘ frameExpansion c F) ∧
      ∀ x, (e).symm (θ (frameExpansion c F x)) = 0 ↔ ∃ y, x = c.ξ • y := by
  have := framePerfectoid c F
  refine ⟨(e).symm.surjective.comp
    (IsIntegralPerfectoid.surjective_fontaineTheta.comp (frameExpansion c F).surjective),fun x => ?_⟩
  rw [map_eq_zero_iff _ (e).symm.injective,← RingHom.mem_ker,frameKernel,mem_span_singleton]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := (frameExpansion c F).surjective z
    exact ⟨y,(frameExpansion c F).injective (by rw [map_smul]; exact hz)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,map_smul (frameExpansion c F) _ _⟩

theorem frameExpansion_modXi_single (z : J) (a : W₀) (x : R) :
    (e).symm (θ (frameExpansion c F (AdicCompletion.of I _
      (Finsupp.single z (algebraMap W₀ M a * j x))))) =
    i₀ (t₀ (algebraMap O _ (θ₀ a)) * j₀ x) *
      τ (algebraMap (AddMonoidAlgebra O l) D (AddMonoidAlgebra.single z.val 1)) := by
  rw [frameExpansion_single,map_mul (frameToWitt c F),frameToWitt_scalar,map_mul θ,map_mul θ,
    frameTheta_scalar,← frameCoeff,frameToWitt_theta,frameMonomial_theta,
    ← map_mul (e),← map_mul (e), RingEquiv.symm_apply_apply,map_mul]

theorem frameToWitt_injective : Function.Injective (frameToWitt c F) := by
  have := frameComplete c (R := R)
  let o := origin q F.d
  intro x y h
  have he : AdicCompletion.of I _ (Finsupp.single o x) =
      AdicCompletion.of I _ (Finsupp.single o y) := by
    apply (frameExpansion c F).injective
    rw [frameExpansion_single,frameExpansion_single,h]
  have hh := congrArg (prolong I (Finsupp.lapply o : (J →₀ M) →ₗ[W₀] M)) he
  rwa [prolong_of,prolong_of,Finsupp.lapply_apply,Finsupp.lapply_apply,
    Finsupp.single_eq_same,Finsupp.single_eq_same] at hh

include F in
theorem frameMu_regular : IsSMulRegular M (μ) := by
  intro x y h
  dsimp only at h
  apply frameToWitt_injective c F
  apply (isRegular_iff_mem_nonZeroDivisors.mpr (towerMu_regular c b U)).left
  change (μ) • frameToWitt c F x = (μ) • frameToWitt c F y
  rw [← map_smul,← map_smul,h]

include F in
theorem frameXi_regular : IsSMulRegular M c.ξ := by
  intro x y h
  dsimp only at h
  apply frameToWitt_injective c F
  apply (isRegular_iff_mem_nonZeroDivisors.mpr (frameWitt_regular c F)).left
  change c.ξ • frameToWitt c F x = c.ξ • frameToWitt c F y
  rw [← map_smul,← map_smul,h]

/-- Paper: BMS §9. The inverse expansion, with the adic decay condition. -/
def frameSeries : W ≃ₗ[W₀] adicRestrictedSum I J M :=
  letI := frameComplete c (R := R)
  (frameExpansion c F).symm.trans (series (frameIdeal_fg c))

theorem frameSeries_single (z y : J) (x : M) [DecidableEq J] :
    (frameSeries c F (frameToWitt c F x * frameMonomial c F z)).val y =
      if z = y then x else 0 := by
  have := frameComplete c (R := R)
  rw [← frameExpansion_single,frameSeries,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    series_apply,prolong_of,Finsupp.lapply_apply,Finsupp.single_apply]

end Masullo.Foundations.PrismaticSite.AOmega
