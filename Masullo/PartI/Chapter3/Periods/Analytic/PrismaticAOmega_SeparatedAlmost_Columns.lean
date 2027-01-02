module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_CechComparison_Frame
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalAdmissible_Almost
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaFrameNormalization

/-!
# The sections of `𝔸_inf` on the Čech powers and the Witt sheaf

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 5.5(i), p. 46, and Proposition 9.14, pp. 77–80.
Given tilted acyclicity, the map from the presheaf `𝔸_inf` to the Witt sheaf is an isomorphism on all Čech
powers of the localized Kummer towers. Over nonempty opens this is the evaluation of the tilted sheaf on
affinoid perfectoid objects. Over the empty open both sides are zero.

* `tiltSheafHom_bijective`, `wittToSheaf_bijective`: over nonempty opens.
* `cechAinfToSheaf_isIso`: the map `cechAinfToSheaf` of cosimplicial presheaves is an isomorphism.
* `cechAinfToSheaf_isIso_of_obligation`: the same conclusion from `PerfectoidCechObligation`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory CategoryTheory.Limits Opposite Simplicial TauCeti TauCeti.AdicSpace Huber
open TopologicalSpace Masullo.ADI.Scholze AlmostCech FixedCech
open Analytification AnalyticSite AnalyticEtale ProEtale EnlargedKummer KummerTorus EtaleKummerTower
open AOmega.GlobalComparison AOmega.FormalLeg LocalizedTower PrincipalOpens affineGeneric DerivedCech
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "ψ" => algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj))
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "Dₓ" => ProEtale.analyticData (affineGeneric c E) hX
local notation "Γₓ" => analyticPlus (affineGeneric c E)
local notation "Ĉ" => completedColimit (ProEtale.analyticData (affineGeneric c E) hX) Γₓ (p : ℕ)

/-- Finite limits in the étale site of the affine generic fibre. -/
local instance columnLimits : HasFiniteLimits (AnalyticEtale (affineGeneric c E)) :=
  AnalyticEtale.finiteLimits (affineGeneric_isLocallyNoetherianAnalytic c E)

section Values

variable (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj) (k : ℕ)

/-- Paper: BMS Lemma 5.5(i), p. 46. Over a nonempty principal open the map from the tilt of the completed
sections to the tilted sheaf is bijective on every Čech power, given tilted acyclicity. -/
theorem tiltSheafHom_bijective (ha : AdmissibleTiltedAcyclicity c hX (affineGenericBase c E))
    (h : principalOpen ψ f ≠ ⊥) :
    Function.Bijective (tiltSheafHom Dₓ Γₓ q (op (cechObject c F f k))) := by
  have hn : Fact ¬IsUnit (p.val : ((Ĉ).obj (op (cechObject c F f k)) : CommRingCat)) :=
    cechCompleted_nonunit c F f k h
  have hb := (cechObject_evaluation c F f k ha h).comp
    (tiltEquiv q ((Ĉ).obj (op (cechObject c F f k)))).bijective
  refine (congrArg Function.Bijective (funext fun x => ?_)).mpr hb
  refine Eq.trans ?_ (tiltSheafHom_evaluation Dₓ Γₓ (op (cechObject c F f k))
    (tiltEquiv q ((Ĉ).obj (op (cechObject c F f k))) x))
  exact congrArg (tiltSheafHom Dₓ Γₓ q (op (cechObject c F f k)))
    ((tiltEquiv q ((Ĉ).obj (op (cechObject c F f k)))).symm_apply_apply x).symm

/-- Paper: BMS Lemma 5.5(i) and Definition 5.4(vi), p. 46. Over a nonempty principal open the sections of
the presheaf `𝔸_inf` on every Čech power are the sections of the Witt sheaf, given tilted acyclicity. -/
theorem wittToSheaf_bijective (ha : AdmissibleTiltedAcyclicity c hX (affineGenericBase c E))
    (h : principalOpen ψ f ≠ ⊥) :
    Function.Bijective ((wittToSheaf Dₓ Γₓ q).app (op (cechObject c F f k))).hom := by
  have hb := tiltSheafHom_bijective c F f k ha h
  have hw := Function.Bijective.comp
    (⟨WittVector.map_injective _ hb.1, WittVector.map_surjective _ hb.2⟩ :
      Function.Bijective (WittVector.map (p := q) (tiltSheafHom Dₓ Γₓ q (op (cechObject c F f k)))))
    (ULift.ringEquiv (R := WittVector q (SpecialTilt q ((Ĉ).obj (op (cechObject c F f k)))))).bijective
  exact (congrArg Function.Bijective (funext fun x =>
    wittToSheaf_apply Dₓ Γₓ q (op (cechObject c F f k)) (ULift.down x))).mpr hw

end Values

section Cosimplicial

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] frameSheafify frameGrothendieck

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 5.5(i), p. 46, and Proposition 9.14. Given
tilted acyclicity, the map from the sections of the presheaf `𝔸_inf` to the sections of the Witt sheaf is an
isomorphism on all Čech powers and all principal opens, including the empty one. -/
theorem cechAinfToSheaf_isIso (ha : AdmissibleTiltedAcyclicity c hX (affineGenericBase c E)) :
    IsIso (cechAinfToSheaf c F) := by
  have key (n : SimplexCategory) (b : (BasisOpens 𝓑)ᵒᵖ) :
      IsIso (((cechAinfToSheaf c F).app n).app b) := by
    by_cases hb : b.unop.open = ⊥
    · exact (cechAinfModules_empty c F hb n).isIso (cechSheafModules_empty c F hb n) _
    · refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
      have h := wittToSheaf_bijective c F (equation c b.unop) n.len ha
        (fun h => hb ((equation_open c b.unop).symm.trans h))
      exact (congrArg Function.Bijective (funext fun x =>
        cechAinfToSheaf_apply c F n b (ULift.down x))).mpr h
  have (n : SimplexCategory) : IsIso ((cechAinfToSheaf c F).app n) :=
    have := key n
    NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 5.5(i), p. 46. The same conclusion from almost
exactness modulo `p` of coverings by affinoid perfectoid objects. -/
theorem cechAinfToSheaf_isIso_of_obligation
    (h : PerfectoidCechObligation c hX (affineGenericBase c E)) : IsIso (cechAinfToSheaf c F) :=
  cechAinfToSheaf_isIso c F (DirectComparison.FrameMap.tilted c h)

end Cosimplicial

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
