module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Witt
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Push

/-!
# Composition of pullback on completed period complexes

Paper: Complete, Theorem I.3.5.3.1, p. 102. BMS Definitions 5.4 and 9.1.
The pullback of ordinary period modules composes. The functoriality of derived completion
under direct images carries the composition law to the completed period complexes.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti
open AnalyticSite Analytification AnalyticEtale PullbackClosure
open Stacks.DerivedFunctor
open scoped NormedField Valued
open AlgebraicGeometry (Scheme Spec)
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance periodsGrothendieck {C : Type 1} [Category.{0} C]
    (J : GrothendieckTopology C) (A : Type 1) [CommRing A] :
    IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J (ModuleCat.{1} A)

local instance periodsInjectives {C : Type 1} [Category.{0} C]
    (J : GrothendieckTopology C) (A : Type 1) [CommRing A] :
    EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) :=
  completeTowerInjectives J A

section Transport

variable {C : Type*} [Category* C]

private theorem eq_of_hom_heq {X X' Y Y' : C} (h : X = X') (k : Y' = Y) {a : X ⟶ Y} {b : X' ⟶ Y'}
    (e : HEq a b) : a = eqToHom h ≫ b ≫ eqToHom k := by
  subst h k
  simpa using eq_of_heq e

private theorem eqToHom_functor {D : Type*} [Category* D] (F : C ⥤ D) {X Y : C} (h : X = Y)
    (k : F.obj X = F.obj Y) : eqToHom k = F.map (eqToHom h) := by
  subst h
  exact (F.map_id X).symm

private theorem transport_comp {B T : Type*} [Category* B] [Category* T]
    {u : B ⥤ C} {v : T ⥤ B} {w : T ⥤ C} (δ : w ⟶ v ⋙ u) {X₁ X₁' : C} {X₂ X₂' : B} {X₃ X₃' : T}
    (e₁ : X₁' ⟶ X₁) (e₂ : X₂ ⟶ X₂') (d₂ : X₂' ⟶ X₂) (e₃ : X₃ ⟶ X₃') (h₂ : e₂ ≫ d₂ = 𝟙 _)
    {a : X₁ ⟶ u.obj X₂} {b : X₂ ⟶ v.obj X₃} {k : X₁ ⟶ w.obj X₃}
    (h : k ≫ δ.app X₃ = a ≫ u.map b) :
    (e₁ ≫ k ≫ w.map e₃) ≫ δ.app X₃' =
      (e₁ ≫ a ≫ u.map e₂) ≫ u.map (d₂ ≫ b ≫ v.map e₃) := by
  have n : w.map e₃ ≫ δ.app X₃' = δ.app X₃ ≫ u.map (v.map e₃) := δ.naturality e₃
  have h₂' : u.map e₂ ≫ u.map d₂ = 𝟙 _ := by rw [← u.map_comp, h₂, u.map_id]
  simp only [Category.assoc, Functor.map_comp]
  rw [n, reassoc_of% h, reassoc_of% h₂']

end Transport

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z W : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} {r : W ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    (D : ModelCover p) (E : ModelCover q) (F : ModelCover r)

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "JP" D:max => ProEtale.analyticTopology (ModelCover.rigid D) (rigid_analytic D)
local notation "m" D:max E:max f:max h:max => (formalMap D E f h :
  ModelCover.rigid D ⟶ ModelCover.rigid E)
local notation "U" D:max E:max f:max h:max => proChange (X := ModelCover.rigid E)
  (Y := ModelCover.rigid D) (m D E f h) (rigid_analytic E) (rigid_analytic D)
local notation "κ[" D ", " E ", " F ", " f ", " hf ", " g ", " hg ", " hfg "]" =>
  proChangeOf (X := ModelCover.rigid F) (Y := ModelCover.rigid E) (Z := ModelCover.rigid D)
    (m E F g hg) (m D E f hf) (m D F (f ≫ g) hfg) (rigid_analytic F) (rigid_analytic E)
    (rigid_analytic D) (formalMap_comp D E F f g hf hg)

/-- The period complex is the derived completion of the period module. -/
theorem formalPeriodComplex_completion :
    formalPeriodComplex c D =
      koszulCompletion l.val (formalPeriodModule c D) := by
  have := towerLimitAdditive (M := Sheaf (JP D) (ModuleCat.{1} A))
  rw [formalPeriodComplex_eq, completeDerived_eq]
  rfl

/-- The pullback of period complexes is the completed map into the direct image. -/
theorem formalPeriodComplex_pullback_eq (f : Y ⟶ Z) (hf : f ≫ q = p) :
    formalPeriodComplex_pullback c D E f hf =
      eqToHom (formalPeriodComplex_completion c E) ≫
        koszulCompletionPush (JP E) (JP D) A (U D E f hf) l.val (periodModule_pullback c D E f hf) ≫
          (derivedPush (JP E) (JP D) A (U D E f hf)).map
            (eqToHom (formalPeriodComplex_completion c D).symm) := by
  rw [← eqToHom_functor _ _ (congrArg _ (formalPeriodComplex_completion c D).symm)]
  apply eq_of_hom_heq
  unfold formalPeriodComplex_pullback
  simp only [eq_mpr_eq_cast, cast_cast]
  exact (cast_heq _ _).trans (cast_heq _ _)

/-- Pullback of completed period complexes composes. -/
theorem formalPeriodComplex_pullback_comp (f : Y ⟶ Z) (hf : f ≫ q = p) (g : Z ⟶ W)
    (hg : g ≫ r = q) (hfg : (f ≫ g) ≫ r = p) :
    formalPeriodComplex_pullback c D F (f ≫ g) hfg ≫
        (derivedPushComparison (JP F) (JP E) (JP D) A (U E F g hg) (U D E f hf)
          (U D F (f ≫ g) hfg) κ[D, E, F, f, hf, g, hg, hfg]).app (formalPeriodComplex c D) =
      formalPeriodComplex_pullback c E F g hg ≫
        (derivedPush (JP F) (JP E) A (U E F g hg)).map
          (formalPeriodComplex_pullback c D E f hf) := by
  have k := koszulCompletionPush_comp (JP F) (JP E) (JP D) A (U E F g hg) (U D E f hf)
    (U D F (f ≫ g) hfg) κ[D, E, F, f, hf, g, hg, hfg] l.val
    (periodModule_pullback c E F g hg) (periodModule_pullback c D E f hf)
    (periodModule_pullback c D F (f ≫ g) hfg)
    (periodModule_pullback_comp c D E F f hf g hg hfg)
  rw [formalPeriodComplex_pullback_eq, formalPeriodComplex_pullback_eq,
    formalPeriodComplex_pullback_eq]
  exact transport_comp _ _ _ _ _ (by rw [eqToHom_trans, eqToHom_refl]) k

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
