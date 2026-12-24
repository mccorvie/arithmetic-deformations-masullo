module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_WittSites

/-!
# Pullback of reduction on the chosen models

Paper: Complete, Theorem I.3.5.3.2, p. 104. The map between integral period
modules respects the truncations to every Witt level. Use this identity
to compare the two maps out of the Witt limit.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ProperPullback

open CategoryTheory CategoryTheory.Limits Opposite
open DerivedCategory.Plus Stacks.DerivedFunctor ProEtale Analytification AnalyticSite AnalyticEtale
open ConstantsArrow ConstantsAssembly PullbackClosure PullbackFinal
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 10000] directSheafify

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Models

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    (D : ModelCover p) (E : ModelCover q) [AlgebraicGeometry.IsProper q]
    (f : Y ⟶ Z)

attribute [local instance] ConstantsArrow.enoughTowers

local notation "J₁" => ProEtale.analyticTopology E.rigid (rigid_analytic E)
local notation "J₂" => ProEtale.analyticTopology D.rigid (rigid_analytic D)
local notation "R₁" => (ULift (Ainf c) : Type 1)
local notation "v₁" hf:max => proChange (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D)

/-- On the analytic sites of the models, passage from the Witt limit to
completed sections commutes with pullback of the integral period modules. -/
theorem modelQuotientSquare (hf : f ≫ q = p) :
    let m : D.rigid ⟶ E.rigid := formalMap D E f hf
    let A := R₁
    let v := v₁ hf
    let := finiteLimits (rigid_analytic E)
    let := finiteLimits (rigid_analytic D)
    let SE := ProEtale.analyticData E.rigid (rigid_analytic E)
    let SD := ProEtale.analyticData D.rigid (rigid_analytic D)
    let v' : (objects SE).FullSubcategory ⥤ (objects SD).FullSubcategory := v
    have : v'.IsContinuous (ProEtaleSite SE) (ProEtaleSite SD) :=
      proChangeContinuous (X := E.rigid) (Y := D.rigid) m (rigid_analytic E) (rigid_analytic D)
    have : Stacks.Sites.PreservesCoveringPullbacks (ProEtaleSite SE) v' :=
      proPullbacks (X := E.rigid) (Y := D.rigid) m (rigid_analytic E) (rigid_analytic D)
    have : Module.Flat ℤ A := periodFlatInt c
    let u := baseChange (X := E.rigid) (Y := D.rigid) m (rigid_analytic D)
    have : u.IsContinuous (EtaleSite SE) (EtaleSite SD) :=
      chartContinuous (X := E.rigid) (Y := D.rigid) m (rigid_analytic E) (rigid_analytic D)
    let β := νChange (X := E.rigid) (Y := D.rigid) m (rigid_analytic E) (rigid_analytic D)
    let α := tiltedChange (X := E.rigid) (Y := D.rigid) m (rigid_analytic E) (rigid_analytic D) l.val
    let FE := analyticTilted (rigid_analytic E) l.val
    let FD := analyticTilted (rigid_analytic D) l.val
    let aE := tiltedConstants c (Specialization.scalars E) (rigid_analytic E)
    let aD := tiltedConstants c (Specialization.scalars D) (rigid_analytic D)
    have : RepresentablyFlat v' := inferInstanceAs (RepresentablyFlat v)
    quotientTarget SE l.val FE aE (modelWittBase c E) (modelReduction c E) ≫
      sectionsMap J₁ J₂ R₁ (v₁ hf)
        (koszulCompletionPush J₁ J₂ R₁ (v₁ hf) l.val (periodModule_pullback c D E f hf)) =
    ι.map ((RlimModules R₁).map
      (wittPull SE SD u v' β l.val FE FD aE aD (modelWittBase c E) (modelWittBase c D)
        α.hom (terminalMap c D E f hf) (wittCompatible c D E f hf))) ≫
      quotientTarget SD l.val FD aD (modelWittBase c D) (modelReduction c D) := by
  intro m A v _ _ SE SD v' _ _ _ u _ β α FE FD aE aD _
  exact quotientTarget_natural SE SD u v' β l.val FE FD aE aD (modelWittBase c E)
    (modelWittBase c D) α.hom (terminalMap c D E f hf) (wittCompatible c D E f hf)
    (periodModule_pullback c D E f hf) (modelReduction c E) (modelReduction c D)
    (modelReduction_hom c E) (modelReduction_hom c D) (truncateTower_pullback c D E f hf)

end Models

end Masullo.Foundations.PrismaticSite.AOmega.ProperPullback
