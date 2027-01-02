module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Coefficients

/-!
# Evaluation on the tilt under geometric pullback

Paper: Complete I.3.5.3.1–2, pp. 102–104. Compare a change of analytic base followed by a map of
pro-étale objects by reducing to the integral presheaf modulo p.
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

theorem tiltEvaluation_change (hX : X.IsLocallyNoetherianAnalytic)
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
    ∀ x : PreTilt B q,
    ((tiltedSheaf (SY hY) (Γ Y) q).obj.map r).hom (((tiltedChange m hX hY q).hom.app P).hom
      (tiltEvaluation (p := p) (SX hX) (Γ X) P e x)) =
      tiltEvaluation (p := p) (SY hY) (Γ Y) Q e' (PreTilt.map q f x) := by
  let := finiteLimits hX
  let := finiteLimits hY
  intro P Q r e e' f hf x
  let F := proChange m hX hY
  let d := integralChange m hX hY
  let z := tiltEvaluation (p := p) (SX hX) (Γ X) P e x
  let L := tiltTower (SY hY) (Γ Y) q
  let V := (integralPresheaf (SY hY) (Γ Y) ⋙ reduction q) ⋙ liftRing
  let A := (tiltedChange m hX hY q).hom.app P
  let δ := (sectionsChange (JX hX) (JY hY) F d).app (reduction q)
  apply Concrete.isLimit_ext _ (isLimitOfPreserves
    (sheafToPresheaf (ProEtaleSite (SY hY)) CommRingCat.{1} ⋙
      (evaluation _ _).obj Q) (limit.isLimit (tiltTower (SY hY) (Γ Y) q)))
  rintro ⟨n⟩
  have hn := ConcreteCategory.congr_hom ((limit.π L (op n)).hom.naturality r) (A.hom z)
  refine hn.trans (Eq.trans ?_ (tiltEvaluation_coeff (p := p) (SY hY) (Γ Y) Q e' _ n).symm)
  have hπ := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (congrArg (fun v => v.hom.app P) (tiltedChange_proj m hX hY q n))) z
  let w := e (PreTilt.coeff n x)
  have hu := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (NatTrans.congr_app (sectionsChange_unit (JX hX) (JY hY) F d (reduction q)) P))
      (ULift.up w)
  have hv := ConcreteCategory.congr_hom ((toSheafify (JY hY) V).naturality r)
    (ULift.up (ModP.map q (d.app P).hom w))
  refine (congrArg ((sheafify (JY hY) V).map r).hom
    (hπ.trans ((congrArg (δ.hom.app P).hom
      (tiltEvaluation_coeff (p := p) (SX hX) (Γ X) P e x n)).trans hu))).trans ?_
  refine hv.symm.trans ?_
  rw [PreTilt.coeff_map, hf, CommRingCat.hom_comp, ModP.map_comp]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega
