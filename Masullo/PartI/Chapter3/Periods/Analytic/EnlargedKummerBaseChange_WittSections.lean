module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_TiltPullback

/-!
# Witt evaluation under geometric pullback

Paper: Complete I.3.5.3.1–2, pp. 102–104. Naturality before passage to derived sections, through the
actual maps on the two sheaves of Witt vectors.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open AnalyticSite AnalyticEtale ProEtale

variable {X Y : AdicSpace.{0}} (m : Y ⟶ X) {p : Nat.Primes} [hp : Fact p.val.Prime]
local notation "Γ" Z:max => (Functor.op (toAdic Z) ⋙ adicPlus)
local notation "SX" h:max => ProEtale.analyticData X h
local notation "SY" h:max => ProEtale.analyticData Y h
local notation "JX" h:max => ProEtale.analyticTopology X h
local notation "JY" h:max => ProEtale.analyticTopology Y h
local notation "q" => p.val

variable {B B' : Type} [CommRing B] [CommRing B']
  [Fact ¬IsUnit (p.val : B)] [Fact ¬IsUnit (p.val : B')]

theorem wittEvaluation_change (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic)
    [(proChange m hX hY).IsContinuous (JX hX) (JY hY)] :
    letI := finiteLimits hX
    letI := finiteLimits hY
    ∀ (P : (AnalyticProEtale X hX)ᵒᵖ) (Q : (objects (SY hY)).FullSubcategoryᵒᵖ)
      (r : (proChange m hX hY).op.obj P ⟶ Q)
      (e : ModP B q ≃+* ModP ((integralPresheaf (SX hX) (Γ X)).obj P) q)
      (e' : ModP B' q ≃+* ModP ((integralPresheaf (SY hY) (Γ Y)).obj Q) q)
      (f : B →+* B'),
    (∀ z, e' (ModP.map q f z) =
      ModP.map q (((integralChange m hX hY).app P) ≫
        (integralPresheaf (SY hY) (Γ Y)).map r).hom (e z)) →
    ∀ x : WittVector q (PreTilt B q),
    ((wittSheaf q (tiltedSheaf (SY hY) (Γ Y) q)).obj.map r).hom
      (((wittChange m hX hY q).hom.app P).hom
        (wittEvaluation (p := p) (SX hX) (Γ X) P e x)) =
      wittEvaluation (p := p) (SY hY) (Γ Y) Q e' (WittVector.map (PreTilt.map q f) x) := by
  let := finiteLimits hX
  let := finiteLimits hY
  intro P Q r e e' f hf x
  erw [@wittEvaluation_eq _ _ _ (SX hX) p hp (Γ X) P B _ _ e,
    @wittEvaluation_eq _ _ _ (SY hY) p hp (Γ Y) Q B' _ _ e']
  erw [wittChange_hom m hX hY q]
  apply WittVector.ext
  intro i
  exact tiltEvaluation_change (p := p) m hX hY P Q r e e' f hf (x.coeff i)

end Masullo.Foundations.PrismaticSite.AOmega
