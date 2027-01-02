module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnmarked_Marked
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMarking_Class
import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Raise

/-!
# Detection of equivalences on period modules

Paper: Complete I.3.5.3.1, pp. 102–103. Detection is applied to a
given coherent edge. We retain both the particular edge and its values
after passage to the universe of the site.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Opposite Masullo.ADII.Scholze Masullo.ADII.Higher
open Masullo.Foundations.ChartSite Masullo.Complete.EInfinity
open scoped NormedField Valued Classical Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "RW" => CommRingCat.of (Ainf c)

open SSet SSet.HomotopyCategory OperatorDescent.Strings OperatorSingleton
open CAlgEndpoint AlgebraTotalization

local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "U" => Marked.readModules c

section

private theorem detect {I : Type 1} [SmallCategory I] {X : SSet.{1}} [Quasicategory X]
    {F G : nerve I ⟶ X} (e : Edge pt(F) pt(G)) (h : IsIso (readMap e)) :
    e.IsEquivalence := by
  refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).mpr fun x => ?_
  obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective x
  have a : IsIso ((CAlgEndpoint.transform e).app (.mk (nerveEquiv.symm i))) :=
    NatIso.isIso_app_of_isIso (readMap e) i
  erw [transform_app e (nerveEquiv.symm i), ← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk] at a
  exact (Edge.isEquivalence_iff_of_edge_eq (component_edge e (nerveEquiv.symm i))).mp a

end

variable {I : Type 1} [SmallCategory I]

/-- Passage to the site universe remains conservative. -/
theorem read_reflects : (U).ReflectsIsomorphisms := by
  let a : (AlgebraRoof.forget RW).ReflectsIsomorphisms :=
    algebraToDerived_reflectsIsomorphisms RW
  let b : (ModuleCat.uliftFunctor.{1,0} (Ainf c)).mapDerivedCategory.ReflectsIsomorphisms :=
    Masullo.ADIV.SmallModel.raise_reflectsIsomorphisms
  exact inferInstanceAs ((AlgebraRoof.forget RW) ⋙
    (ModuleCat.uliftFunctor.{1,0} (Ainf c)).mapDerivedCategory).ReflectsIsomorphisms

theorem detect_modules {F G : nerve I ⟶ (D₀).obj} (e : Edge pt(F) pt(G))
    (h : IsIso (Functor.whiskerRight (readMap e) (U))) : e.IsEquivalence := by
  have := (D₀).property
  have := read_reflects c
  apply detect e
  have hh (i : I) : IsIso ((readMap e).app i) := by
    have : IsIso ((U).map ((readMap e).app i)) :=
      NatIso.isIso_app_of_isIso (Functor.whiskerRight (readMap e) (U)) i
    exact isIso_of_reflects_iso _ (U)
  exact NatIso.isIso_of_isIso_app _

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
