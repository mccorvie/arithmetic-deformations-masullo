module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredFrameMap
public import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison

/-!
# Factoring inflation through the integral list of labels

Paper: Complete, I.3.5.3.1, p. 102. The actual map on continuous
cochains to any enlarged tower factors through the chart with labelled
generators. This allows repeated units in the labelled chart.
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

open GlobalComparison
variable (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
local notation "Z" => periodUnits c F s
local notation "G₃" => gamma l s.val.card O
local notation "K₃" => kummerRepresentation c b Z
local notation "W₃" => WittVector l (PreTilt (Completed c b Z) l)
local notation "τ" => project c (location c F s)

theorem reindexing :
    (toLarger c F s).comp (fromSmall c F) =
      EnlargedKummer.reindex c b U Z _ (periodUnits_frame c F s) := by
  apply TowerMap.ext_roots
  intro n i
  rw [TowerMap.comp_apply, fromSmall_root, larger_root, reindex_root, location_left]

def largerWitt : W →+* W₃ := periodMap l (toLarger c F s).completed

/-- Evaluation on all Witt coordinates of the labelled tower. -/
theorem largerWitt_period :
    largerWitt c F s = periodMap l (toLarger c F s).completed := by rfl

theorem largerWitt_comp : (largerWitt c F s).comp (liftWitt c F) = reindexWitt c F s := by
  rw [largerWitt, ← liftWitt_period, reindexWitt, ← EtaleKummerTower.periodMap_comp]
  apply congrArg (EtaleKummerTower.periodMap l)
  apply RingHom.ext
  intro x
  rw [RingHom.comp_apply, ← TowerMap.completed_comp, reindexing]

theorem largerWitt_action (v : G₃) (x : W) :
    largerWitt c F s (wittAction c b V (τ v) x) =
      wittAction c b Z v (largerWitt c F s x) := by
  let f := (toLarger c F s).completed
  have he : f.comp (completedAction c b V (τ v)).toAlgHom.toRingHom =
      (completedAction c b Z v).toAlgHom.toRingHom.comp f :=
    RingHom.ext fun y => (larger_action c F s v y).symm
  have he' := congrArg (periodMap l) he
  rw [periodMap_comp, periodMap_comp, ← wittAction_period, ← wittAction_period] at he'
  exact DFunLike.congr_fun he' x

/-- The map on continuous cochains from the chart with labels. -/
def toEnlargement : continuousCochains c b V ⟶ continuousCochains c b Z :=
  towerMapCochains c b V Z (location c F s) (toLarger c F s) (largerWitt_action c F s)

theorem toEnlargement_apply (n : ℕ) (x : C(Fin n → G₂, (K₂).V)) (u : Fin n → G₃) :
    (show C(Fin n → G₃, (K₃).V) from ((toEnlargement c F s).f n).hom x) u =
      largerWitt c F s (x (τ ∘ u)) :=
  towerMapCochains_apply c b V Z (location c F s) (toLarger c F s)
    (largerWitt_action c F s) n x u

theorem project_comp (v : G₃) : π (τ v) = project c (frameSlots c F s) v := by
  apply Subtype.ext
  funext n i
  rw [project_apply, project_apply, project_apply, location_left]

theorem inflate_comp : inflate c F ≫ toEnlargement c F s = frameInflate c F s := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext
    (LinearMap.ext fun x => ContinuousMap.ext fun u => ?_)
  refine (toEnlargement_apply c F s n (((inflate c F).f n).hom x) u).trans ?_
  refine Eq.trans ?_ (frameInflate_apply c F s n x u).symm
  have e : π ∘ (τ ∘ u) = project c (frameSlots c F s) ∘ u :=
    funext fun i => project_comp c F s (u i)
  erw [inflate_apply, ← RingHom.comp_apply, largerWitt_comp, e]

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame
