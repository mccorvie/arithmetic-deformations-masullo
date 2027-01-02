module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementComparison
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralLocalization

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaDirectComparison_Rigid

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalSections_Closed
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity

/-!
# The framed map and its normalization on every enlargement

Paper: Complete I.3.5.3.1, p. 102 and BS Theorem 17.2. The direct map is defined
before either comparison on the target is known to be invertible. After
inverting μ it agrees with direct restriction up to a single endomorphism
which is independent of both the frame and the enlarged list of units.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.FrameMap

open CategoryTheory Limits IntegralSource IntegralQPeriod InvertMu
open EnlargedKummer GlobalComparison Masullo.Foundations.ChartSite.NormalizedLimit
open scoped NormedField Valued Simplicial
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

private theorem pasteDefect {A B : Type*} [Category* A] [Category* B] (L : A ⥤ B)
    {X W V Z K K' T : A} (q : X ⟶ W) (a : W ⟶ V) (f : W ⟶ Z)
    (r : L.obj Z ⟶ L.obj K) (i : K ⟶ K') (m : K' ⟶ T) (g : K ⟶ T) (l : L.obj V ⟶ L.obj T)
    (t : X ⟶ K') (d : L.obj T ⟶ L.obj T)
    (h₁ : L.map a ≫ l = L.map f ≫ r ≫ L.map g ≫ d)
    (h₂ : L.map (q ≫ f) ≫ r ≫ L.map i = L.map t) (h₃ : i ≫ m = g) :
    L.map (q ≫ a) ≫ l = L.map (t ≫ m) ≫ d := by
  rw [L.map_comp, Category.assoc, h₁, L.map_comp t m, ← h₂, ← h₃]
  simp only [L.map_comp, Category.assoc]

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

local notation "μ" => periodMu c
local notation "D" => smoothModel c E
local notation "η" => largeModuleLEta (Ainf c) (ULift.down (periodMu c))

/-- The framed integral map to the formal model. -/
@[expose] def map :
    (qSections (.period c)).obj E ⟶ formalSections c D :=
  (source c E F).hom ≫ canonicalFixedFrameToFormal c E F

variable (s : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

/-- The second-leg endomorphism is the only remaining discrepancy, for every enlargement. -/
theorem localized :
    (invertMu μ).map (map c F) ≫ (formalToProEtaleLocalized c E).hom =
      (invertMu μ).map (directContinuous c F s ≫ periodCechToModel c F s) ≫ legTwoDefect c E := by
  have h₁ := canonicalFixedFrame_localized c E F (fixedFrameUnfolded c E F)
  have h₂ := Starred.Frame.source_localized c F s
  have h₃ := Refinement.refinement c F s
  exact pasteDefect (invertMu μ) _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃

theorem normalized :
    (invertMu μ).map (map c F) ≫ (formalToProEtaleLocalized c E).hom =
      (invertMu μ).map (directContinuous c F s ≫ periodCechToModel c F s) := by
  rw [localized c F s, FormalLeg.legTwoDefect_eq_one c E, Category.comp_id]

/-- On the fixed frame only the two analytic assertions are needed for invertibility. -/
theorem map_iso
    (ha : AdmissibleTiltedAcyclicity c (affineGeneric_isLocallyNoetherianAnalytic c E)
      (FixedCech.affineGenericBase c E))
    (hs : IsIso (proEtaleToFormalSections c D)) : IsIso (map c F) := by
  exact IsIso.comp_isIso' (source c E F).isIso_hom (two_legs c E F ha hs)

/-- Supply all the data of the affine criterion from tilted acyclicity and
Mayer–Vietoris on the principal opens of the formal model. -/
def obligations
    (ha : AdmissibleTiltedAcyclicity c (affineGeneric_isLocallyNoetherianAnalytic c E)
      (FixedCech.affineGenericBase c E))
    (hmv : FormalLeg.PrincipalMayerVietoris c D) :
    FixedFrameObligations c E F where
  source := source c E F
  source_localized := fun s _ => Starred.Frame.source_localized c F s
  leg_one := first_leg c E F ha
  leg_two := FormalLeg.legTwo_isIso_of_mayerVietoris c E hmv
  leg_two_localized := FormalLeg.legTwoDefect_eq_one c E
  refinement := fun s _ => Refinement.refinement c F s

open AlmostCech

/-- Coverwise almost exactness implies the tilted input, with the actual specialization map. -/
theorem tilted (h : PerfectoidCechObligation c (affineGeneric_isLocallyNoetherianAnalytic c E)
    (FixedCech.affineGenericBase c E)) :
    AdmissibleTiltedAcyclicity c (affineGeneric_isLocallyNoetherianAnalytic c E)
      (FixedCech.affineGenericBase c E) := by
  obtain ⟨B, hB, H⟩ := h
  refine ⟨fun Y hY hN => H.evaluation (hB Y hY) ?_ (hN := ⟨hN⟩),
    fun Y hY i hi a ha => H.higher (hB Y hY) i hi a ha⟩
  letI hx : Fact (¬ IsUnit (p.val : analyticPlusRing (affineGeneric_isLocallyNoetherianAnalytic c E)
    p.val Y)) := ⟨hN⟩
  unfold SpecialMapUnfolded
  letI := AnalyticSite.AnalyticEtale.finiteLimits (affineGeneric_isLocallyNoetherianAnalytic c E)
  intro S x
  exact @specialMap_apply _ _ _ S p _ (analyticPlus (affineGeneric c E)) (Opposite.op Y)
    _ _ hx (completionMod p.val ((integralPresheaf S (analyticPlus (affineGeneric c E))).obj
      (Opposite.op Y))) x

/-- On a very small affine chart these are sufficient hypotheses for the direct map to
be an isomorphism. Its normalization is independent of these hypotheses. -/
theorem map_iso_of_descent
    (h : PerfectoidCechObligation c (affineGeneric_isLocallyNoetherianAnalytic c E)
      (FixedCech.affineGenericBase c E))
    (hmv : FormalLeg.PrincipalMayerVietoris c D) : IsIso (map c F) :=
  map_iso c F (tilted c h) (FormalLeg.legTwo_isIso_of_mayerVietoris c E hmv)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.FrameMap
