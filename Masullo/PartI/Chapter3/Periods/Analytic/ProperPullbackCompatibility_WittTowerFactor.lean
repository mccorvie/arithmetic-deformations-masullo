module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_LocalizedDirect
import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_WittTowerFactor_Imports

/-!
# The completed sections comparison

Paper: Complete, Theorem I.3.5.3.2, p. 104. Identify the inverse of
the comparison with the derived limit of the reduction maps on a model.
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

local notation "SD₀" => ProEtale.analyticData D.rigid (rigid_analytic D)
local notation "FD₀" => analyticTilted (rigid_analytic D) l.val
local notation "aD₀" => tiltedConstants c (Specialization.scalars D) (rigid_analytic D)

private theorem completedToWitt_inverse :
    let := finiteLimits (rigid_analytic D)
    (completedToWitt c D).inv =
      quotientTarget SD₀ l.val FD₀ aD₀ (modelWittBase c D) (modelReduction c D) := by
  rfl

private theorem square_of_inverse {C : Type*} [Category* C] {X Y Z W : C}
    (s : X ≅ Z) (t : Y ≅ W) (a : X ⟶ Y) (b : Z ⟶ W)
    (h : s.inv ≫ a = b ≫ t.inv) : a ≫ t.hom = s.hom ≫ b := by
  rw [← cancel_epi s.inv, ← Category.assoc, h, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Iso.inv_hom_id_assoc]

private theorem wittPullback_limit (hf : f ≫ q = p) :
    have : Module.Flat ℤ R₁ := periodFlatInt c
    let := finiteLimits (rigid_analytic E)
    let := finiteLimits (rigid_analytic D)
    let SE := ProEtale.analyticData E.rigid (rigid_analytic E)
    let SD := ProEtale.analyticData D.rigid (rigid_analytic D)
    let m := formalMap D E f hf
    let v : (objects SE).FullSubcategory ⥤ (objects SD).FullSubcategory := v₁ hf
    let u := baseChange (X := E.rigid) (Y := D.rigid) m (rigid_analytic D)
    have : u.IsContinuous (EtaleSite SE) (EtaleSite SD) :=
      chartContinuous (X := E.rigid) (Y := D.rigid) m (rigid_analytic E) (rigid_analytic D)
    have : v.IsContinuous (ProEtaleSite SE) (ProEtaleSite SD) :=
      proChangeContinuous (X := E.rigid) (Y := D.rigid) m (rigid_analytic E) (rigid_analytic D)
    have : Stacks.Sites.PreservesCoveringPullbacks (ProEtaleSite SE) v :=
      proPullbacks (X := E.rigid) (Y := D.rigid) m (rigid_analytic E) (rigid_analytic D)
    let β := νChange (X := E.rigid) (Y := D.rigid) m (rigid_analytic E) (rigid_analytic D)
    let α := tiltedChange (X := E.rigid) (Y := D.rigid) m (rigid_analytic E) (rigid_analytic D) l.val
    let FE := analyticTilted (rigid_analytic E) l.val
    let aE := tiltedConstants c (Specialization.scalars E) (rigid_analytic E)
    wittPullback c D E f hf = ι.map ((RlimModules R₁).map
      (wittPull SE SD u v β l.val FE FD₀ aE aD₀ (modelWittBase c E) (modelWittBase c D)
        α.hom (terminalMap c D E f hf) (wittCompatible c D E f hf))) := by
  rfl

private theorem compareSquare {C : Type*} [Category* C] {X Y Z W : C}
    (s : X ≅ Z) (t : Y ≅ W) (a : X ⟶ Y) (b : Z ⟶ W)
    {r : Z ⟶ X} {u : W ⟶ Y} {d : Z ⟶ W}
    (hs : s.inv = r) (ht : t.inv = u) (hb : b = d) (h : r ≫ a = d ≫ u) :
    a ≫ t.hom = s.hom ≫ b := by
  apply square_of_inverse s t
  rw [hs, ht, hb, h]

/-- Paper: Complete I.3.5.3.2, p. 104. The map into the direct image of
the completed coefficient induces the prescribed map of Witt limits. -/
theorem completedToWitt_natural (hf : f ≫ q = p) :
    sectionsMap J₁ J₂ R₁ (v₁ hf)
        (koszulCompletionPush J₁ J₂ R₁ (v₁ hf) l.val (periodModule_pullback c D E f hf)) ≫
      (completedToWitt c D).hom =
    (completedToWitt c E).hom ≫ wittPullback c D E f hf := by
  exact compareSquare (completedToWitt c E) (completedToWitt c D)
    (sectionsMap J₁ J₂ R₁ (v₁ hf)
      (koszulCompletionPush J₁ J₂ R₁ (v₁ hf) l.val (periodModule_pullback c D E f hf)))
    (wittPullback c D E f hf) (completedToWitt_inverse c E) (completedToWitt_inverse c D)
    (wittPullback_limit c D E f hf) (modelQuotientSquare c D E f hf)

end Models

end Masullo.Foundations.PrismaticSite.AOmega.ProperPullback
