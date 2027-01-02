module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredFrameEdges
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaWedgeInflation
public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison

/-!
# Comparison for the original and extended frame

Paper: Complete, I.3.5.3.1, p. 102, via BS Theorem 17.2.
The map on continuous cochains extends the Witt coefficients on
pure coordinate wedges and gives zero on the remaining wedges.
This is the same rule as on the Jackson edge.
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

theorem direction_coord (i : Fin d) : π (γ₂ (ι₀ i)) = γ₁ i := by
  apply Subtype.ext
  funext n j
  rw [project_apply, direction_apply, direction_apply]
  have hi : Fin.castAdd m j = ι₀ i ↔ j = i :=
    (ι₀).injective.eq_iff
  simp only [hi]

theorem direction_aux (i : Fin (d+m)) (hi : d ≤ i.val) : π (γ₂ i) = 1 := by
  have hn (j : Fin d) : Fin.castAdd m j ≠ i := by
    intro h
    exact j.isLt.not_ge (show d ≤ (Fin.castAdd m j).val from h.symm ▸ hi)
  apply Subtype.ext
  funext n j
  rw [project_apply, direction_apply, ite_eq_right (hn j)]
  rfl

def wittInclusion : (K₁).V →ₗ[W₀] (K₂).V where
  toFun := liftWitt c F
  map_add' := map_add _
  map_smul' a x := by
    change liftWitt c F (towerScalars c b U a * (show W₁ from x)) =
      towerScalars c b V a * liftWitt c F x
    rw [map_mul, liftWitt_scalar]

theorem wittInclusion_apply (x : W₁) : wittInclusion c F x = liftWitt c F x := by rfl

theorem wittInclusion_ρ (t : G₂) (x : (K₁).V) :
    wittInclusion c F ((K₁).ρ (π t) x) = (K₂).ρ t (wittInclusion c F x) :=
  liftWitt_action c F t x

theorem fromSmall_comm (u : G₂) (x : W₁) :
    periodMap l (fromSmall c F).completed (wittAction c b U (π u) x) =
      wittAction c b V u (periodMap l (fromSmall c F).completed x) := by
  rw [liftWitt_period]
  exact liftWitt_action c F u x

/-- Pull back cochains to the frame with all its generators. -/
def inflate : continuousCochains c b U ⟶ continuousCochains c b V :=
  towerMapCochains c b U V (Fin.castAdd m) (fromSmall c F) (fromSmall_comm c F)

theorem inflate_apply (n : ℕ) (x : C(Fin n → G₁, (K₁).V)) (u : Fin n → G₂) :
    (show C(Fin n → G₂, (K₂).V) from ((inflate c F).f n).hom x) u =
      liftWitt c F (x (π ∘ u)) := by
  exact (towerMapCochains_apply c b U V (Fin.castAdd m) (fromSmall c F)
    (fromSmall_comm c F) n x u).trans (RingHom.congr_fun (liftWitt_period c F) _)

theorem koszul_rule (n : ℕ) (x : C(Fin n → G₁, (K₁).V)) :
    WedgeExtension (Inflation.values (X := K₁) (Y := K₂) π (wittInclusion c F) 0)
      (((continuousKoszulMap γ₁ K₁ (jointAction c b U)).f n).hom x)
      (((continuousKoszulMap γ₂ K₂ (jointAction c b V)).f n).hom (((inflate c F).f n).hom x)) := by
  refine Inflation.comparison (X := K₁) (Y := K₂) π (wittInclusion c F)
    (wittInclusion_ρ c F) γ₁ γ₂ (direction_coord c F) (direction_aux c F)
    (jointAction c b U) (jointAction c b V) n x _ ?_
  exact inflate_apply c F n x

theorem intertwine (i : Fin d) (u : W₁) :
    wittInclusion c F (towerDiff c b U i u) =
      towerDiff c b V (ι₀ i) (wittInclusion c F u) := by
  erw [towerDiff_apply, towerDiff_apply, wittInclusion_apply, wittInclusion_apply, map_sub]
  rw [← direction_coord c F i, liftWitt_action]
  rfl

theorem annihilate (j : Fin (d+m)) (hj : d ≤ j.val) (u : W₁) :
    towerDiff c b V j (wittInclusion c F u) = 0 := by
  erw [towerDiff_apply, sub_eq_zero]
  have hh := wittInclusion_ρ c F (γ₂ j) u
  rw [direction_aux c F j hj, map_one] at hh
  exact hh.symm

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame
