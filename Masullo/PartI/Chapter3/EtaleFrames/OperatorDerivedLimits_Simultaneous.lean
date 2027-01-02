module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDerivedLimits_Resolved
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPrismaticAOmega_Limits

/-!
# Replacing an arrow together with both ends

Paper: Complete I.3.5.3.1, pp. 102–103. A single injective resolution
in the category of diagrams preserves the map under consideration strictly.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Holim

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Masullo.Foundations.PrismaticSite Masullo.Roos
open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

namespace Detection

variable {R : Type} [CommRing R] {J : Type} [SmallCategory J]

local notation "M" => (ModuleCat R : Type 1)
local notation "N" => (ModuleCat R : Type 2)
local notation "Z" => ComplexShape.up ℤ
local notation "L" => (lim : (J ⥤ M) ⥤ M)
local notation "F" => (lim : (J ⥤ N) ⥤ N)
local notation "U" => (ModuleCat.uliftFunctor R : M ⥤ N)
local notation "A" => CategoryTheory.Functor.obj (Functor.whiskeringRight J M N) U

local notation "Sep" => (complexOfFunctorsToFunctorToComplex :
  CochainComplex (J ⥤ M) ℤ ⥤ (J ⥤ CochainComplex M ℤ))

private theorem eval_injective {C : Type} [SmallCategory C] {B : Type*} [Category* B] [Abelian B]
    [HasCoproducts.{0} B] [AB4OfSize.{0} B] (i : C) :
    ((CategoryTheory.evaluation C B).obj i).PreservesInjectiveObjects := by
  have : (evaluationLeftAdjoint B i).PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    have (j : C) : Mono (((evaluationLeftAdjoint B i).map f).app j) := by
      let D := Discrete (i ⟶ j)
      let g := (Functor.const D).map f
      have : Mono g := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := D) (C := B)).map g))
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight B i)

theorem replace {C : Type} [SmallCategory C] (X : C ⥤ CochainComplex (J ⥤ M) ℤ)
    (h : ∀ i, (X.obj i).IsStrictlyGE 0) :
    ∃ (Y : C ⥤ CochainComplex (J ⥤ M) ℤ) (u : X ⟶ Y),
      (∀ i, QuasiIso (u.app i)) ∧ ∀ i, Resolved (Y.obj i) := by
  have : EnoughInjectives (C ⥤ J ⥤ M) :=
    EnoughInjectives.of_equivalence
      (Functor.currying : _ ≌ (C × J ⥤ M)).functor
  let K := collectQ.obj X
  have hk : K.IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn =>
    (Functor.isZero_iff _).mpr fun i =>
      (CochainComplex.isStrictlyGE_iff _ _).mp (h i) n hn
  obtain ⟨T, _, ht⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0 K
  refine ⟨T.cocomplex.asFunctor, complexOfFunctorsToFunctorToComplex.map T.ι, ?_, ?_⟩
  · exact (HomologicalComplex.quasiIso_iff_evaluation T.ι).mp T.quasiIso
  · intro i
    have := eval_injective (B := J ⥤ M) i
    exact ⟨(CochainComplex.isStrictlyGE_iff _ _).mpr (fun n hn =>
      (Functor.isZero_iff _).mp ((CochainComplex.isStrictlyGE_iff _ _).mp ht n hn) i),
      fun n => ((CategoryTheory.evaluation C (J ⥤ M)).obj i).injective_obj_of_injective
        (T.injective n)⟩

end Detection

end Masullo.Complete.EInfinity.Holim
