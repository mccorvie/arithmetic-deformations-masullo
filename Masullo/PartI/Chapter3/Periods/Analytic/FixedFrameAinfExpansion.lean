module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Comparison
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Laurent
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Tensor
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Zero

/-!
# Fixed-frame integral comparison and the zero formal model

Paper: Complete I.3.5.3.1, p. 102, BMS §9.
The integral lift uses the associative presentation of the base change
as the completion of Ainf ⊗[ℤ] R. The Laurent action is `frameLaurent`.
`frameTensorEquiv` computes the completed tensor product on these coordinates.
`frameSeries` gives the expansion and `frameDecalageIso` the integral
comparison. `zeroModel_test` and `zeroModel_comparison` concern the empty model.
-/
public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega
open Ideal TauCeti EtaleKummerTower KummerTorus
open scoped TensorProduct NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open EnlargedKummer TauCeti.Perfectoid FrameLift

section
open CategoryTheory CategoryTheory.Limits Analytification
attribute [local instance] HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
    (R : smoothZ.FullSubcategory) (F : VerySmallFrame R.obj)
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) R)
local notation "Base" => EnlargedKummer.coeff c F
local notation "UnitList" => frameUnits c F

/-- A nonzero completed model supplies the nonunit needed for the tilt. -/
theorem frameModelNonunit [Nontrivial Model] :
    Fact ¬IsUnit (p.val : Completed c Base UnitList) := by
  have : Nontrivial Stage(p.val, c, F.d, F.torus, 0) :=
    (modelEquiv c F.d R F.torus).symm.injective.nontrivial
  exact frameNonunit c F

/-- Paper: Complete I.3.5.3.1, p. 102, BMS Theorem 9.4(iii).
On every smooth framed algebra either the formal model is zero or the
integral comparison is a quasi-isomorphism on the original tower. -/
theorem fixedFrameComparison :
    (Subsingleton Model ∧ IsZero ((qSections (.period c)).obj R) ∧
      IsEmpty (affineGeneric c R).obj ∧ IsEmpty (formalSpace (frameModelMap R c))) ∨
    ∃ h : Fact ¬IsUnit (p.val : Completed c Base UnitList),
      letI := h
      QuasiIso ((PeriodChart.decalage (.period c)).map (frameKoszulMap c F)) := by
  cases subsingleton_or_nontrivial Model with
  | inl h =>
    exact Or.inl ⟨h,zeroModel_qSections (.period c) R,zeroModel_generic R c,
      zeroModel_formalSpace R c⟩
  | inr h =>
    have ht := frameModelNonunit c R F
    exact Or.inr ⟨ht,frameIntegral_quasiIso c F⟩

end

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

open AddMonoidAlgebra Multiplicative
local notation "H" => stage q (VerySmallFrame.d F) 0
local notation "N" => numerators q (VerySmallFrame.d F) 0
local notation "D₀" => AddMonoidAlgebra W₀ H
local notation "V" => AddMonoidAlgebra W₀ l
local notation "ι" => mapDomainRingHom W₀ (into q (VerySmallFrame.d F) 0)

variable [PeriodPair c]
local instance tensorScalars : Algebra W₀ W := (w).toAlgebra
local instance tensorIntegral : Algebra D₀ M := (frameLaurent c F).toRingHom.toAlgebra
local instance tensorFractional : Algebra D₀ V := (ι).toAlgebra

local notation "S" => M ⊗[D₀] V
local notation "Y" => AdicCompletion (Ideal.map (algebraMap W₀ S) I) S

private theorem tensorExists :
    ∃ φ : Y ≃ₐ[W₀] W, ∀ x y, φ (algebraMap S Y (x ⊗ₜ[D₀] y)) =
      frameToWitt c F x * frameFractional c F y := by
  have := frameWitt_complete c F
  refine completeTensor (frameLaurent c F).toRingHom ι (frameIdeal_fg c)
    (frameToWitt c F) (frameFractional c F).toRingHom (frameLaurent_compat c F)
    (fun z : J => single z.val 1) (cosetBasis _ _ _ (cosetBox q F.d)) (frameExpansion c F) ?_
  intro z x
  change _ = _ * frameFractional c F (single z.val 1)
  rw [frameExpansion_single,frameFractional_box]

/-- Paper: BMS §9. Adjoin the fractional powers on exactly the given
frame, then complete at (p, ξ). The integral and fractional factors map
by the étale lift and the Teichmüller roots respectively. -/
def frameTensorEquiv : Y ≃ₐ[W₀] W := (tensorExists c F).choose

theorem frameTensor_tmul (x : M) (y : V) :
    frameTensorEquiv c F (algebraMap S Y (x ⊗ₜ[D₀] y)) =
      frameToWitt c F x * frameFractional c F y :=
  (tensorExists c F).choose_spec x y

theorem frameTensor_derived : IsDerivedComplete I Y := by
  have : IsAdicComplete I Y := (IsAdicComplete.map_algebraMap_iff («S» := S) I Y).mp
    (AdicCompletion.isAdicComplete ((frameIdeal_fg c).map _))
  exact .of_isAdicComplete

private theorem transportRegular {k E G : Type} [CommRing k] [CommRing E] [CommRing G]
    [Algebra k E] [Algebra k G] (f : E ≃ₐ[k] G) (x : k)
    (h : IsSMulRegular G x) : IsSMulRegular E x := by
  intro y z hy
  apply f.injective
  apply h
  change x • f y = x • f z
  exact (map_smul f x y).symm.trans ((congrArg f hy).trans (map_smul f x z))

theorem frameTensor_regular : IsSMulRegular Y c.ξ :=
  transportRegular (frameTensorEquiv c F) c.ξ
    (isRegular_iff_mem_nonZeroDivisors.mpr (frameWitt_regular c F)).left

/-- The residue morphism into the actual p-completed pushout. -/
def frameTensorResidue : Y →+* L :=
  (e).symm.toRingHom.comp ((θ).comp (frameTensorEquiv c F).toRingHom)

theorem frameTensorResidue_surjective : Function.Surjective (frameTensorResidue c F) := by
  have := framePerfectoid c F
  exact (e).symm.surjective.comp (IsIntegralPerfectoid.surjective_fontaineTheta.comp
    (frameTensorEquiv c F).surjective)

theorem frameTensorResidue_kernel :
    RingHom.ker (frameTensorResidue c F) = span {algebraMap W₀ Y c.ξ} := by
  ext x
  rw [RingHom.mem_ker,mem_span_singleton]
  change (e).symm (θ (frameTensorEquiv c F x)) = 0 ↔ _
  rw [map_eq_zero_iff _ (e).symm.injective,← RingHom.mem_ker,frameKernel,mem_span_singleton]
  have h : frameTensorEquiv c F (algebraMap W₀ Y c.ξ) = w c.ξ :=
    (frameTensorEquiv c F).commutes _
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := (frameTensorEquiv c F).surjective z
    exact ⟨y,(frameTensorEquiv c F).injective (hz.trans
      ((congrArg (· * frameTensorEquiv c F y) h.symm).trans
      ((frameTensorEquiv c F).map_mul _ _).symm))⟩
  · rintro ⟨y,rfl⟩
    exact ⟨frameTensorEquiv c F y,((frameTensorEquiv c F).map_mul _ _).trans
      (congrArg (· * frameTensorEquiv c F y) h)⟩

/-- Paper: BMS §9. The special fibre of the completed tensor is the
tower over the original frame, with its p-adic completion. -/
def frameTensorModXi : Y ⧸ span {algebraMap W₀ Y c.ξ} ≃+* L :=
  (Ideal.quotEquivOfEq (frameTensorResidue_kernel c F).symm).trans
    (RingHom.quotientKerEquivOfSurjective (frameTensorResidue_surjective c F))

theorem frameTensorModXi_apply (a' : W₀) (x : R) (z : l) :
    frameTensorModXi c F (Ideal.Quotient.mk _
      (algebraMap S Y ((algebraMap W₀ M a' * j x) ⊗ₜ[D₀] (single z 1 : V)))) =
    i₀ (t₀ (algebraMap O _ (θ₀ a')) * j₀ x) *
      τ (algebraMap (AddMonoidAlgebra O l) D (single z 1)) := by
  change (e).symm (θ (frameTensorEquiv c F (algebraMap S Y
    ((algebraMap W₀ M a' * j x) ⊗ₜ[D₀] (single z 1 : V))))) = _
  rw [frameTensor_tmul c F,map_mul (frameToWitt c F),frameToWitt_scalar,map_mul θ,map_mul θ,
    frameTheta_scalar,← frameCoeff,frameToWitt_theta,frameFractional_theta,
    ← map_mul (e),← map_mul (e),RingEquiv.symm_apply_apply,map_mul]

end Masullo.Foundations.PrismaticSite.AOmega
