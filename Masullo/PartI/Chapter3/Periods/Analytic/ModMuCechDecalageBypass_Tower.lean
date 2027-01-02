module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_General
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Sections
import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Tower
import Mathlib.Algebra.Category.ModuleCat.Projective
import StacksFrontier.Homology.DerivedComplete.MilnorEpiTower
import Mathlib.Algebra.Category.ModuleCat.Products

/-!
# Derived completeness of inverse limits of module towers

Work with the actual right derived limit. On an injective representative
the transition maps are split epimorphisms. The Milnor triangle therefore
computes this limit, without a finiteness hypothesis on the stages.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass

open CategoryTheory CategoryTheory.Limits Opposite Pretriangulated
open Masullo.Complete.BettiLattices.ProperBetaBMS57
open ConstantsArrow

attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

variable {A : Type 1} [CommRing A]
local notation "M" => (ModuleCat A : Type 2)
local notation "H(" i ")" => DerivedCategory.homologyFunctor M i
local notation "Towers" => (ℕᵒᵖ ⥤ M)
local notation "L" => (lim : Towers ⥤ M)
local notation "E(" k ")" => CategoryTheory.Functor.obj (evaluation ℕᵒᵖ M) (op k)

section

open DerivedCategory CountableMilnorTower

private theorem completeProduct (X : ℕ → DerivedCategory M) {p : A}
    (h : ∀ n, completeCohomology p (X n)) : completeCohomology p (∏ᶜ X) := by
  intro i
  have : IsIso (piComparison (H(i)) X) :=
    Stacks.DerivedProducts.isIso_piComparison_homologyFunctor X i
  let e := asIso (piComparison (H(i)) X) ≪≫ ModuleCat.piIsoPi (fun n => (H(i)).obj (X n))
  exact (TauCeti.IsDerivedComplete.pi fun n => h n i).of_linearEquiv e.symm.toLinearEquiv

private theorem completeInjectiveTower (K : CochainComplex Towers ℤ)
    (hK : ∀ i, Injective (K.X i)) {p : A}
    (h : ∀ k : ℕ, completeCohomology p (Q.obj (K.asFunctor.obj (op k)))) :
    completeCohomology p (Q.obj (projectionsCone K).pt) := by
  have : ∀ n : ℕ, Epi (K.asFunctor.map (homOfLE (Nat.le_succ n)).op) := by
    intro n
    apply HomologicalComplex.epi_of_epi_f
    intro j
    have := towerInjectiveTransition (K.X j) n
    exact inferInstanceAs (Epi ((K.X j).map (homOfLE (Nat.le_succ n)).op))
  let X := fun n : ℕ => Q.obj (K.asFunctor.obj (op n))
  obtain ⟨δ,hδ⟩ := map_quasiIso_and_milnor_triangle.2 K.asFunctor
  have hc := completeProduct X h
  have hm : completeCohomology p (Q.obj (countableMilnorFunctor.obj K.asFunctor)) :=
    complete_fibre _ hδ hc hc
  let a := TowerAugmentation.ofCone (projectionsCone K)
  have hqa : QuasiIso a.augmentationMap :=
    quasiIso_augmentationMap_ofCone _ (projectionsIsLimit K)
  have : IsIso (Q.map a.augmentationMap) := (isIso_Q_map_iff_quasiIso _ _).mpr hqa
  let e := asIso (Q.map a.augmentationMap)
  intro i
  exact (hm i).of_linearEquiv ((H(i)).mapIso e).symm.toLinearEquiv

end

open DerivedCategory.Plus

section

variable {C : Type 2} [Category.{1} C] [Abelian C] [EnoughInjectives C]

private theorem towerResolution (X : DerivedCategory.Plus C) :
    ∃ I : CochainComplex.Plus (InjectiveObject C),
      Nonempty (Q.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj I) ≅ X) := by
  have : (Q (C := C)).EssSurj := Localization.essSurj _ (CochainComplex.Plus.quasiIso C)
  let K := Q.objPreimage X
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism C).RightResolution K))
  have : IsIso (Q.map r.w) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso C) _ r.hw
  exact ⟨r.X₁, ⟨(asIso (Q.map r.w)).symm ≪≫ Q.objObjPreimageIso X⟩⟩


variable {X : DerivedCategory.Plus C} {I : CochainComplex.Plus (InjectiveObject C)}
local notation "K" => CategoryTheory.Functor.obj (CategoryTheory.Functor.mapCochainComplexPlus (InjectiveObject.ι C)) I

private def towerCompute (F : C ⥤ M) [F.Additive] (e : Q.obj K ≅ X) (i : ℤ) :
    (H(i)).obj (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj (K).obj)) ≅
      (H(i)).obj (ι.obj (F.rightDerivedFunctorPlus.obj X)) :=
  (ι ⋙ H(i)).mapIso
    (asIso (F.rightDerivedFunctorPlusUnit.app K) ≪≫ F.rightDerivedFunctorPlus.mapIso e)

end

local instance additiveTowerLimitComplete : (L).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Cohomological completeness of all derived stages passes to the actual
right derived inverse limit. No bound on the exponents is needed. -/
theorem complete_limit (X : DerivedCategory.Plus Towers) {p : A}
    (h : ∀ k : ℕ, completeCohomology p (ι.obj ((E(k)).rightDerivedFunctorPlus.obj X))) :
    completeCohomology p (ι.obj ((RlimModules A).obj X)) := by
  obtain ⟨I,⟨e⟩⟩ := towerResolution X
  let K := (InjectiveObject.ι Towers).mapCochainComplexPlus.obj I
  have hK (j : ℤ) : Injective (K.obj.X j) := (I.obj.X j).property
  have hc (k : ℕ) : completeCohomology p (DerivedCategory.Q.obj (K.obj.asFunctor.obj (op k))) :=
    fun i => (h k i).of_linearEquiv (towerCompute (E(k)) e i).symm.toLinearEquiv
  intro i
  exact (completeInjectiveTower K.obj hK hc i).of_linearEquiv (towerCompute L e i).toLinearEquiv

end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass
