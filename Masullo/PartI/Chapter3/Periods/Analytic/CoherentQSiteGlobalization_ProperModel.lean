module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Formal
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Ends

/-!
# Integral base change in the proper comparison

The arithmetic base is an open subscheme of Spec ℤ. Hence the model
in the proper comparison is already a pullback over Spec ℤ.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory Limits Opposite AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Analytification AOmega AOmega.InvertMu
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

private theorem overMono {C : Type*} [Category* C] {X Y S T : C}
    (f : X ⟶ S) (g : Y ⟶ S) (u : S ⟶ T) [Mono u] [HasPullback f g] :
    IsPullback (pullback.fst f g) (pullback.snd f g) (f ≫ u) (g ≫ u) := by
  refine IsPullback.of_isLimit' ⟨by rw [← Category.assoc, pullback.condition, Category.assoc]⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun z => pullback.lift z.fst z.snd
    ((cancel_mono u).mp (by rw [Category.assoc, Category.assoc, z.condition]))) ?_ ?_ ?_
  · intro z
    exact pullback.lift_fst _ _ _
  · intro z
    exact pullback.lift_snd _ _ _
  · intro z m h k
    exact pullback.hom_ext (h.trans (pullback.lift_fst _ _ _).symm)
      (k.trans (pullback.lift_snd _ _ _).symm)

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))
variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
local notation "S" => Spec (CommRingCat.of 𝒪[ℂ_[p.val]])

theorem integralSquare {Z : Scheme.{0}} (g : Z ⟶ Base(N)) :
    IsPullback (pullback.fst g (base d)) (structureMap d g)
      (specZIsTerminal.from Z) (specZIsTerminal.from S) := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap ℤ B(N)))
  have : Mono i := by unfold i; infer_instance
  rw [specZIsTerminal.hom_ext (specZIsTerminal.from Z) (g ≫ i),
    specZIsTerminal.hom_ext (specZIsTerminal.from S) (base d ≫ i)]
  exact overMono g (base d) i

/-- The atlas is the existing proper model, with the pullback square over ℤ. -/
@[expose] def integralModel {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g) (h : IsProper g) :
    QIntegralModel (cyclo d) (smoothScheme g s) :=
  have : IsProper (structureMap d g) := modelProper d g
  { Z := pullback g (base d)
    π := pullback.fst g (base d)
    a := structureMap d g
    square := integralSquare d g
    separated := inferInstanceAs (IsSeparated (structureMap d g))
    atlas := model d g s }

variable (a : GlobalPrismaticAOmegaComparisonData (cyclo d))
  {X Y : Over Base(N)}

/-- The comparison square uses the given pullback on the chosen models. -/
theorem integralComparison_natural (u : Smooth X.hom) (v : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y) :
    (qGlobalSections (.period (cyclo d))).map
      (ObjectProperty.homMk f.left : smoothScheme X.hom u ⟶ smoothScheme Y.hom v).op ≫
        (a.comparison _ (integralModel d X.hom u hX)).hom =
      (a.comparison _ (integralModel d Y.hom v hY)).hom ≫
        PullbackClosure.formalSections_pullback (cyclo d)
          (integralModel d X.hom u hX).atlas (integralModel d Y.hom v hY).atlas
          (modelMap d f) (modelMap_over d f) :=
  a.natural (ObjectProperty.homMk f.left : smoothScheme X.hom u ⟶ smoothScheme Y.hom v)
    (integralModel d X.hom u hX) (integralModel d Y.hom v hY) (modelMap d f)
    (modelMap_over d f) (pullback.lift_fst _ _ _)

end Masullo.Complete.BettiLattices.ProperBetaBMS57
