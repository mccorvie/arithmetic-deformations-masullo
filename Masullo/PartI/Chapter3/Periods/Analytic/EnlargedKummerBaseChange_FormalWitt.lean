module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_SectionsTransport

/-!
# Pullback between formal models

Paper: Complete I.3.5.3.1, p. 102. Pullback of the completed periods uses the same coefficient and scalar maps as the Witt change.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex FixedCech
open ConstantsArrow ConstantsAssembly FormalLeg.PushComposition ProperPullback PullbackFinal
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] frameSheafify frameGrothendieck
attribute [local instance] towerLimitAdditive completeTowerInjectives

open ProEtale TauCeti GlobalComparison
open AnalyticSite Analytification AnalyticEtale
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

open PullbackClosure
open AlgebraicGeometry (Scheme Spec)
variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)
    (f : Y ⟶ Z)

local notation "R" => (ULift (Ainf c) : Type 1)
local notation "JD" => ProEtale.analyticTopology (ModelCover.rigid D) (rigid_analytic D)
local notation "JE" => ProEtale.analyticTopology (ModelCover.rigid E) (rigid_analytic E)
local notation "a" => Specialization.scalars E
local notation "b" => Specialization.scalars D

theorem formal_witt_module (hf : f ≫ q = p) :
    periodModule_pullback c D E f hf =
      wittModuleChange c (formalMap D E f hf : ModelCover.rigid D ⟶ ModelCover.rigid E)
        (rigid_analytic E) (rigid_analytic D) a b
        (formalMap_scalars c D E f hf) := by
  let m : ModelCover.rigid D ⟶ ModelCover.rigid E := formalMap D E f hf
  let u := proChange (X := ModelCover.rigid E) (Y := ModelCover.rigid D)
    m (rigid_analytic E) (rigid_analytic D)
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext P
  apply ConcreteCategory.hom_ext
  intro x
  refine Eq.trans ?_ (wittModuleChange_apply c m (rigid_analytic E) (rigid_analytic D) a b
    (formalMap_scalars c D E f hf) P x).symm
  exact scalarModuleMap_apply (G := ((u).sheafPushforwardContinuous CommRingCat.{1} JE JD).obj
    (analyticWitt (rigid_analytic D) l.val)) (formalWittBase c E)
    (Functor.whiskerLeft (u).op (formalWittBase c D)) _ (wittChange_base c D E f hf) P x

theorem formal_completed_witt (hf : f ≫ q = p) :
    sectionsMap JE JD R (proChange (X := ModelCover.rigid E) (Y := ModelCover.rigid D)
        (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D))
        (formalPeriodComplex_pullback c D E f hf) ≫
        (RΓ JD R).map (eqToHom (formalPeriodComplex_completion c D)) =
      (RΓ JE R).map (eqToHom (formalPeriodComplex_completion c E)) ≫
        completedWittMap c (formalMap D E f hf : ModelCover.rigid D ⟶ ModelCover.rigid E)
          (rigid_analytic E) (rigid_analytic D) a b
          (formalMap_scalars c D E f hf) := by
  let m : ModelCover.rigid D ⟶ ModelCover.rigid E := formalMap D E f hf
  let u := proChange (X := ModelCover.rigid E) (Y := ModelCover.rigid D)
    m (rigid_analytic E) (rigid_analytic D)
  apply completedSectionsMap_transport JE JD R u l.val
  rw [← formal_witt_module]
  unfold formalPeriodComplex_pullback
  simp only [eq_mpr_eq_cast, cast_cast]
  exact (cast_heq _ _).trans (cast_heq _ _)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
