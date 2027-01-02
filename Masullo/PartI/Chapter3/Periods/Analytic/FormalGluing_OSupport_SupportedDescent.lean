module
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportEtale
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeUnder
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_SupportedDescent_Imports

/-!
# v-descent for cochains with support

Paper: Complete Theorem I.3.5.3.2, p. 103. The cochains supported on the special fibre are the
kernel of a surjective restriction map. Descent for valuation covers therefore passes from the
étale cochains to the supported ones.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Masullo.ADIV.Interpolation.NearbyCycles.Descent ArcSupport ArcHigher ValuativeUnder
universe u

section
variable (p : ℕ)

private theorem away_loc (R : CommRingCat.{u}) :
    @IsLocalization.Away R _ (p : R) ((away p).obj R) _ ((toAway p).app R).hom.toAlgebra := by
  change @IsLocalization.Away R _ (p : R) (Localization.Away (p : R)) _
    (algebraMap R (Localization.Away (p : R))).toAlgebra
  rw [toAlgebra_algebraMap]
  infer_instance

private theorem away_pushout {R S : CommRingCat.{u}} (a : R ⟶ S) :
    IsPushout ((toAway p).app R) a ((away p).map a) ((toAway p).app S) :=
  ArcCechBase.away p _ _ _ _ ((toAway p).naturality a).symm (away_loc p R) (away_loc p S)

private theorem away_connected (J : Type*) [Category* J] [CategoryTheory.IsConnected J] :
    PreservesColimitsOfShape J (away.{u} p) :=
  preserves_connected (away p) (toAway p) (fun a ↦ away_pushout p a) J

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Descent for all valuation covers passes from
the étale cochains to the cochains with support in the special fibre. -/
public theorem supported_descentAll (m : ℕ) (h : DescentAll (etale.{u} m)) :
    DescentAll (supported p (etale.{u} m)) := by
  intro a ha
  refine ArcTotalExact.descends_left _ _ _ (fun R ↦
    (supported_exact p _ (etale_epi p m)).map_of_exact ((evaluation _ _).obj R)) a (h a ha) ?_
  have (n : ℕ) : PreservesColimitsOfShape (WidePushoutShape (Fin n)) (away.{u} p) :=
    away_connected p _
  have hb : ((away p).map a.hom).hom.IsVCover :=
    (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
      RingHom.IsVCover.isStableUnderBaseChange).of_isPushout (away_pushout p a.hom) ha
  exact of_preserves (away p) a (h _ hb)

end

end Masullo.Complete.BettiLattices.FormalGluing.Support
