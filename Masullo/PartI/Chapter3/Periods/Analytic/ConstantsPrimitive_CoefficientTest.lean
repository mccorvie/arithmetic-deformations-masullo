module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_UnitAndScalar

/-!
# Transferring the coefficient test to the original map

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
One comparison suffices to recover the cohomology of the original
scalar transfer. Preserving injectives supplies that comparison.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Pretriangulated ConstantsArrow DerivedCategory.Plus
open Stacks.DerivedIndexing
attribute [local instance] HasDerivedCategory.standard Functor.commShiftRightDerivedFunctorPlus
  Functor.isTriangulated_rightDerivedFunctorPlus
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C D : Type 2} [Category.{1} C] [Category.{1} D] [Abelian C] [Abelian D]
    [EnoughInjectives C] [EnoughInjectives D] (P : D ⥤ C) [P.Additive]
local notation "I(" C ")" => DerivedCategory.Plus.singleFunctor C 0

variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)
    (G : C ⥤ ModuleCat.{1} R) [G.Additive] (H : D ⥤ ModuleCat.{1} S) [H.Additive]

local notation "MR" => (ModuleCat R : Type 2)
local notation "MS" => (ModuleCat S : Type 2)
local notation "L" => (ModuleCat.extendScalars f : MR ⥤ MS)
local notation "W" => (ModuleCat.restrictScalars f : MS ⥤ MR)

/-- An exact criterion on the chosen map. In the reverse direction
the comparison isomorphism is the one constructed from the two right
derived functors. -/
theorem derivedTest_iff [Linear S D] [H.Linear S] [P.PreservesInjectiveObjects]
    (I : Set S) (e : P ⋙ G ≅ H ⋙ W) (h : AcyclicImage P G)
    {X : C} {Y : D} (a : X ⟶ P.obj Y) :
    derivedTest P f G H I a ↔
      ∀ i : ℤ, ∀ x ∈ I, killsDefect x (plainTranspose f i (ordinaryComparison f P G H e h a)) := by
  constructor
  · intro ht i x hx
    let d := groupsComparison P f G H e i
    obtain ⟨u,hu⟩ := ordinary_unit_iso P f G H i e h d a
    exact (ht i d x hx).of_square (Iso.refl _) u.symm (by
      erw [Iso.refl_hom, Category.id_comp, ← hu, Iso.symm_hom, Category.assoc, u.hom_inv_id,
        Category.comp_id])
  · intro ht i d x hx
    obtain ⟨u,hu⟩ := ordinary_unit_iso P f G H i e h d a
    exact (ht i x hx).of_square (Iso.refl _) u (hu.trans (Category.id_comp _).symm)

/-- Annihilation of both defects is preserved by extension of finite
coefficient sheaves, provided the scalars in question admit repeated
factorization. -/
theorem ordinary_middle [Linear S D] [H.Linear S] [P.PreservesInjectiveObjects]
    (hf : f.Flat) (I : Set S) (hI : ∀ x ∈ I, ∃ y ∈ I, ∃ z ∈ I, x = y * z)
    (e : P ⋙ G ≅ H ⋙ W) (h : AcyclicImage P G)
    {T : ShortComplex C} {U : ShortComplex D} (hT : T.ShortExact) (hU : U.ShortExact)
    (a : T ⟶ U.map P)
    (h₁ : ∀ i : ℤ, ∀ x ∈ I,
      killsDefect x (plainTranspose f i (ordinaryComparison f P G H e h a.τ₁)))
    (h₃ : ∀ i : ℤ, ∀ x ∈ I,
      killsDefect x (plainTranspose f i (ordinaryComparison f P G H e h a.τ₃))) :
    ∀ i : ℤ, ∀ x ∈ I, killsDefect x (plainTranspose f i (ordinaryComparison f P G H e h a.τ₂)) := by
  exact (derivedTest_iff P f G H I e h a.τ₂).mp (derivedTest_middle P f G H hf I hI hT hU a
    ((derivedTest_iff P f G H I e h a.τ₁).mpr h₁) ((derivedTest_iff P f G H I e h a.τ₃).mpr h₃))

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
