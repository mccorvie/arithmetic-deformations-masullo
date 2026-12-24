module

public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Sheaf
import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Bounded_Imports

/-!
# Boundedness below of the formal décalage

Use a strictly bounded below representative. Both the reduced free
resolution and the pair construction use only adjacent degrees and send
zero terms to zero terms. The resulting bound suffices to restrict the
comparison to the bounded below category.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega.InvertMu

open CategoryTheory CategoryTheory.Limits Stacks.DerivedFunctor
open Masullo.ADI.Scholze DerivedCategory
attribute [local instance] HasDerivedCategory.standard

section

variable {R : Type 1} [CommRing R] (c : R)

private theorem freeZero (N : ModuleCat.{1} R) (h : IsZero N) :
    Subsingleton (ReducedFree R N) := by
  have h₁ : (LinearMap.id : N →ₗ[R] N) = 0 := congrArg ModuleCat.Hom.hom (h.eq_of_src (𝟙 N) 0)
  have h₂ : (LinearMap.id : ReducedFree R N →ₗ[R] ReducedFree R N) = 0 :=
    reducedFreeMap_id.symm.trans ((congrArg reducedFreeMap h₁).trans reducedFreeMap_zero)
  exact ⟨fun x y => (LinearMap.congr_fun h₂ x).trans (LinearMap.congr_fun h₂ y).symm⟩

private theorem termZero (K : CochainComplex (ModuleCat.{1} R) ℤ) (i : ℤ)
    (h : IsZero (K.X i)) (h₁ : IsZero (K.X (i + 1))) :
    Subsingleton (freeTerm K i) := by
  have := freeZero _ h
  have := freeZero _ h₁
  exact ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩

private theorem pairZero (K : CochainComplex (ModuleCat.{1} R) ℤ) (i : ℤ)
    (h : IsZero (K.X i)) (h₁ : IsZero (K.X (i + 1))) (h₂ : IsZero (K.X (i + 1 + 1))) :
    IsZero (((leta c).obj K).X i) := by
  have := termZero K i h h₁
  have := termZero K (i + 1) h₁ h₂
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact ⟨fun x y => Subtype.ext (Prod.ext
    (Subsingleton.elim (α := freeTerm K i) _ _)
    (Subsingleton.elim (α := freeTerm K (i + 1)) _ _))⟩

variable (D : Type 1) [SmallCategory D]

private theorem strictBound (K : CochainComplex (D ⥤ ModuleCat.{1} R) ℤ)
    (n : ℤ) [K.IsStrictlyGE n] : ((etaDiagram D c).obj K).IsStrictlyGE (n - 2) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  apply (Functor.isZero_iff _).mpr
  intro d
  have h (j : ℤ) (hj : j < n) : IsZero ((K.X j).obj d) :=
    (Functor.isZero_iff _).mp (K.isZero_of_isStrictlyGE n j hj) d
  exact pairZero c ((HomologicalComplex.complexOfFunctorsToFunctorToComplex.obj K).obj d)
    i (h _ (by lia)) (h _ (by lia)) (h _ (by lia))

private theorem diagramBound (K : DerivedCategory (D ⥤ ModuleCat.{1} R))
    (hK : TStructure.t.plus K) : TStructure.t.plus ((derivedEtaDiagram D c).obj K) := by
  obtain ⟨n, hn⟩ := hK
  obtain ⟨L, hL, ⟨e⟩⟩ := K.exists_iso_Q_obj_of_isGE n
  let f : Q ⋙ derivedEtaDiagram D c ≅ etaDiagram D c ⋙ Q :=
    Localization.fac _ (etaDiagram_inverts D c) Q
  have := strictBound c D L n
  exact TStructure.t.plus.prop_of_iso (((derivedEtaDiagram D c).mapIso e ≪≫ f.app L).symm)
    ⟨n - 2, inferInstanceAs ((Q.obj ((etaDiagram D c).obj L)).IsGE (n - 2))⟩

end

section

variable {A B : Type 2} [Category.{1} A] [Category.{1} B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive]

/-- Boundedness below passes through unbounded right derivation. -/
theorem rightBound [IsGrothendieckAbelian.{1} A] (K : DerivedCategory A)
    (h : TStructure.t.plus K) : TStructure.t.plus ((totalRightDerived F).obj K) :=
  TStructure.t.plus.prop_of_iso ((rightDerivedFunctorPlusCompιIso F).app ⟨K, h⟩)
    (F.rightDerivedFunctorPlus.obj ⟨K, h⟩).property

private theorem exactBound [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : DerivedCategory A) (h : TStructure.t.plus K) :
    TStructure.t.plus (F.mapDerivedCategory.obj K) :=
  (F.mapDerivedCategoryPlus.obj ⟨K, h⟩).property

end

section

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  {R : Type 1} [CommRing R] (c : R)

/-- The sheaf construction preserves boundedness below, with no regularity hypothesis. -/
theorem sheafBound (K : DerivedCategory (Sheaf J (ModuleCat.{1} R)))
    (h : TStructure.t.plus K) : TStructure.t.plus ((sheafDecalage J c).obj K) := by
  have : IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} R)) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _
  let i := (Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} R)).obj AsSmall.down
  let r := (Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} R)).obj AsSmall.up
  exact exactBound (presheafToSheaf J _) _ (exactBound r _ (diagramBound c _ _
    (exactBound i _ (rightBound (sheafToPresheaf J _) _ h))))

end

end Masullo.Foundations.PrismaticSite.AOmega.InvertMu
