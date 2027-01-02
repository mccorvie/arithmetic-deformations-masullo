module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredFrameInflation
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaWedgeMap

/-!
# A single map between Koszul models for the two frame computations

Paper: Complete, I.3.5.3.1, p. 102, via BS Theorem 17.2.
The continuous comparison square commutes as a square of complexes.
On the integral Jackson coefficients the same map of Koszul complexes
is the prescribed evaluation in the starred totalization.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame

open CategoryTheory Masullo.ADII Masullo.ADII.Affine MvPolynomial
open scoped TensorProduct

local notation "S" => Polynomial ℤ
open TauCeti TauCeti.Perfectoid KummerTorus EtaleKummerTower EnlargedKummer
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
local notation "d" => VerySmallFrame.d F
local notation "m" => Finset.card (VerySmallFrame.units F)
local notation "R" => S ⊗[ℤ] E.obj

local notation "l" => p.val
local notation "O" => 𝒪[Cyclo.C c]
local notation "A" => Stage(l, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "j₀" => functions l (stageMap c (VerySmallFrame.d F) 0) (VerySmallFrame.torus F)
local notation "b" => coeff c F

open JacksonLog Masullo.ADI.Primewise
local notation "V" => units c F
local notation "U" => frameUnits c F
local notation "T" => Completed c b V
local notation "B" => Completed c b U
local notation "W" => WittVector l (PreTilt T l)
local notation "W₀" => WittVector l (PreTilt O l)
local notation "W₁" => WittVector l (PreTilt B l)
local notation "θ" => WittVector.fontaineTheta T l
local notation "θ₀" => WittVector.fontaineTheta B l
local notation "H" => AdicCompletion (Ideal.span {algebraMap S R h}) R
local notation "Ap" => AdicCompletion (phIdeal p S) S

open TopRep PeriodChart Masullo.ADII.ToricPresentation
attribute [local instance] affineTensorSigns scalarTopology scalarDiscrete wNerve rNerve towerAlgebra
variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (units c F))]
attribute [local instance] coordinateNonunit integralPerfectoid
local notation "μ" => WittVector.teichmuller l (Cyclo.ε c) - 1
local notation "D" => point c F
local notation "ι₀" => Fin.castLEOrderEmb (Nat.le_add_right (VerySmallFrame.d F) (Finset.card F.units))

local notation "G₁" => gamma l d O
local notation "G₂" => gamma l (d+m) O
local notation "K₁" => kummerRepresentation c b U
local notation "K₂" => kummerRepresentation c b V
local notation "π" => project c (Fin.castAdd m : Fin d → Fin (d+m))
local notation "γ₁" => direction c d
local notation "γ₂" => direction c (d+m)

open WedgeExtension

/-- The actual map of Koszul complexes for the two lists. -/
def liftKoszul : towerKoszul c b U ⟶ towerKoszul c b V :=
  koszulExtension (wittInclusion c F) (towerDiff_commute c b U) (towerDiff_commute c b V)
    (intertwine c F) (annihilate c F)

theorem liftKoszul_apply (n : ℕ) (x : (Fin n ↪o Fin d) → W₁) :
    (liftKoszul c F).f n x = WedgeExtension.extend (wittInclusion c F) m n x :=
  koszulExtension_f (wittInclusion c F) (towerDiff_commute c b U) (towerDiff_commute c b V)
    (intertwine c F) (annihilate c F) n x

theorem cochain_original (n : ℕ) (x : C(Fin n → G₁, (K₁).V)) :
    ((towerCochainMap c b U).f n).hom x =
      ((continuousKoszulMap γ₁ K₁ (jointAction c b U)).f n).hom x := by
  rw [← towerKoszulIso_comparison]
  exact towerKoszulIso_hom_f c b U n _

theorem cochain_larger (n : ℕ) (x : C(Fin n → G₂, (K₂).V)) :
    ((towerCochainMap c b V).f n).hom x =
      ((continuousKoszulMap γ₂ K₂ (jointAction c b V)).f n).hom x := by
  rw [← towerKoszulIso_comparison]
  exact towerKoszulIso_hom_f c b V n _

/-- The chosen continuous comparison on both frames commutes with inflation. -/
theorem continuous_square :
    inflate c F ≫ towerCochainMap c b V =
      towerCochainMap c b U ≫ liftKoszul c F := by
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine (cochain_larger c F n (((inflate c F).f n).hom x)).trans ?_
  refine Eq.trans ?_ (liftKoszul_apply c F n (((towerCochainMap c b U).f n).hom x)).symm
  have h := koszul_rule c F n x
  erw [cochain_original c F n x]
  exact extend_unique _ _ _
    (fun I => (Inflation.values_zero π (wittInclusion c F)).mp (h.coord I)) h.aux

/-- The same map transports the raw Jackson coefficients to the starred edge. -/
theorem jackson_square (n : ℕ) (x : (framed F).L.X n) :
    ((framed F).comparison ≫ (presentation F).eta ≫ (D).total).f n x =
      (jacksonToTower c F ≫ liftKoszul c F).f n
        (includeCoeff p (periodScalars c) (periodIdeal c) x) := by
  refine Eq.trans ?_ (liftKoszul_apply c F n ((jacksonToTower c F).f n
    (includeCoeff p (periodScalars c) (periodIdeal c) x))).symm
  refine extend_unique _ _ _ ?_ (framed_aux c F n x)
  intro I
  exact (framed_coord c F n x I).trans (wittInclusion_apply c F _).symm

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame
