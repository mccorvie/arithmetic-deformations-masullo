module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenChart_Atlas
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsFamilies_Transport

/-!
# Evaluation of the décalage test

Paper: Complete I.3.5.3.1, pp. 102–103. Invertibility of the selected map after décalage can be checked on individual rows of the original diagram. This does not assert pointwise detection of equalities.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta


open PullbackClosure PullbackFinal ProperPullback Stacks.DerivedFunctor FormalLeg PrincipalOpens
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck

variable {C B L : Type 1} [Category.{0} C] [Category.{0} B] [Category.{0} L]
    {I : Type} [SmallCategory I] {A : Type 1} [CommRing A]

local notation "V" => (ModuleCat A : Type 2)
local notation "ρ" X:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) X
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "S" J:max => totalRightDerived (sheafToPresheaf J V)

local notation "ev" t:max => Functor.obj (CategoryTheory.evaluation _ (ModuleCat A : Type 2)) t
variable (μ : A) (v : I ⥤ Lᵒᵖ)

theorem eta_detect {M N : DerivedCategory (I ⥤ V)} (d : M ⟶ N) :
    IsIso ((derived μ I).map d) ↔
      ∀ i : I, IsIso ((moduleLEta μ).map ((D (ev i)).map d)) := by
  constructor
  · intro h i
    apply (NatIso.isIso_map_iff (atRow μ i) d).mp
    exact (D (ev i)).map_isIso ((derived μ I).map d)
  · intro h
    apply CoherentChange.isIso_of_evaluation
    intro i
    exact (NatIso.isIso_map_iff (atRow μ i) d).mpr (h i)

theorem eta_pull {M N : DerivedCategory (Lᵒᵖ ⥤ V)} (d : M ⟶ N) :
    IsIso ((derived μ I).map ((D (ρ v)).map d)) ↔
      ∀ i : I, IsIso ((moduleLEta μ).map ((D (ev (v.obj i))).map d)) := by
  rw [eta_detect]
  exact forall_congr' fun i => NatIso.isIso_map_iff
    (Functor.isoWhiskerRight (Functor.mapDerivedCategoryCompIso (ρ v) (ev i)) (moduleLEta μ)) d

variable {J : GrothendieckTopology C} {X : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    (T : L ⥤ C) (x : I ⥤ Cᵒᵖ) (a : v ⋙ T.op ⟶ x) [IsIso a]
    {M : DerivedCategory (Lᵒᵖ ⥤ ModuleCat.{1} A)}

theorem eta_selected (m : M ⟶ sectionsOver J A T X) :
    IsIso ((derived μ I).map (selected v T x a m)) ↔
      ∀ i : I, IsIso ((moduleLEta μ).map ((D (ev (v.obj i))).map m)) := by
  have := selectSections_isIso v T x a X
  unfold selected
  rw [Functor.map_comp, isIso_comp_right_iff]
  exact eta_pull μ v m

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
