module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_CechComparison
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_TiltPullback

/-!
# A change of site on the tilt of completed sections

Paper: Complete I.3.5.3.1, pp. 102–103. The morphism to the tilted sheaf commutes with the integral
pullback. The proof projects to every finite Frobenius degree, and includes rings of sections in
which p is a unit.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace Huber
open AnalyticSite AnalyticEtale ProEtale PrincipalCech LocalizedTower
open scoped NormedField Valued

namespace CoverRows

variable {X Y : AdicSpace.{0}} (m : Y ⟶ X)
local notation "Γ" Z:max => (Functor.op (toAdic Z) ⋙ adicPlus)
local notation "SX" t:max => ProEtale.analyticData X t
local notation "SY" t:max => ProEtale.analyticData Y t
local notation "JX" t:max => ProEtale.analyticTopology X t
local notation "JY" t:max => ProEtale.analyticTopology Y t
local notation "changeAt" x:max y:max z:max => Functor.obj (Functor.op (proChange m x y)) z
local notation "changeRing" x:max y:max q:max z:max =>
  CommRingCat.Hom.hom (CategoryTheory.Functor.map (completeRing q) (NatTrans.app (integralChange m x y) z))

theorem tiltSheafHom_change (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic)
    [(proChange m hX hY).IsContinuous (JX hX)
    (JY hY)] (q : ℕ) [Fact q.Prime]
    (P : (AnalyticProEtale X hX)ᵒᵖ) :
    letI := finiteLimits hX
    letI := finiteLimits hY
    ∀ x : SpecialTilt q ((completedColimit (SX hX) (Γ X) q).obj P),
      ((tiltedChange m hX hY q).hom.app P).hom (tiltSheafHom (SX hX) (Γ X) q P x) =
        tiltSheafHom (SY hY) (Γ Y) q (changeAt hX hY P) (tiltMap q (changeRing hX hY q P) x) := by
  let := finiteLimits hX
  let := finiteLimits hY
  intro x
  let d := integralChange m hX hY
  let δ := (sectionsChange (JX hX) (JY hY) (proChange m hX hY) d).app (reduction q)
  let z := tiltSheafHom (SX hX) (Γ X) q P x
  apply tiltedSheaf_ext
  intro n
  have hπ := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (congrArg (fun v => v.hom.app P) (tiltedChange_proj m hX hY q n))) z
  let w := completionMod q ((integralPresheaf (SX hX) (Γ X)).obj P) (tiltCoeff n x)
  have hu := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (NatTrans.congr_app (sectionsChange_unit (JX hX) (JY hY) (proChange m hX hY) d
      (reduction q)) P)) (ULift.up w)
  refine hπ.trans ((congrArg (δ.hom.app P).hom (tiltSheafHom_proj (SX hX) (Γ X) q P x n)).trans
    (hu.trans (Eq.trans ?_ (tiltSheafHom_proj (SY hY) (Γ Y) q (changeAt hX hY P) _ n).symm)))
  let W := ((integralPresheaf (SY hY) (Γ Y) ⋙ reduction q) ⋙ liftRing)
  have h₁ := congrArg (completionMod q ((integralPresheaf (SY hY) (Γ Y)).obj (changeAt hX hY P)))
    (tiltCoeff_map (changeRing hX hY q P) n x)
  have h₂ := completionMod_natural q (d.app P) (tiltCoeff n x)
  exact congrArg (fun t => ((toSheafify (JY hY) W).app (changeAt hX hY P)).hom (ULift.up t)) (h₁.trans h₂).symm

theorem wittToSheaf_change (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic)
    [(proChange m hX hY).IsContinuous (JX hX)
    (JY hY)] (q : ℕ) [Fact q.Prime]
    (P : (AnalyticProEtale X hX)ᵒᵖ) :
    letI := finiteLimits hX
    letI := finiteLimits hY
    ∀ x : WittVector q (SpecialTilt q ((completedColimit (SX hX) (Γ X) q).obj P)),
      ((wittChange m hX hY q).hom.app P).hom (((wittToSheaf (SX hX) (Γ X) q).app P).hom (ULift.up x)) =
        ((wittToSheaf (SY hY) (Γ Y) q).app (changeAt hX hY P)).hom
          (ULift.up (WittVector.map (tiltMap q (changeRing hX hY q P)) x)) := by
  let := finiteLimits hX
  let := finiteLimits hY
  intro x
  rw [wittChange_hom]
  refine WittVector.ext fun i => ?_
  let T := ((tiltedChange m hX hY q).hom.app P).hom
  have hs := wittToSheaf_coeff (SX hX) (Γ X) q P x i
  have ht := wittToSheaf_coeff (SY hY) (Γ Y) q (changeAt hX hY P)
    (WittVector.map (tiltMap q (changeRing hX hY q P)) x) i
  exact (congrArg T hs).trans ((tiltSheafHom_change m hX hY q P (x.coeff i)).trans ht.symm)

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
