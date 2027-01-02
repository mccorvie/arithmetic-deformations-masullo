module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Large

/-!
# Determination of the comparison by the complexes over covers

Paper: Complete I.3.5.3.1, pp. 102–103. Any independent natural markings of the two total complexes determine a unique natural comparison on smooth rings. The formula uses the actual strict fraction on all covers.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
local notation "Qb" => QBase.period c


open Masullo.Complete.EInfinity

namespace Principal.Tuple

open Masullo.ADII.Higher SSet AlgebraRoof.Family
open scoped Simplicial

local notation "RW" => CommRingCat.of (Ainf c)
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
open CechLimit OperatorDescent



local notation "μ" => BEPeriods.parameter c
local notation "U" => Factor.evaluations c
local notation "Ind" => Atlas × SimplexCategory
local notation "δ" => Rows.derived RW Atlas SimplexCategory

local notation "L" => CategoryTheory.Functor.mapDerivedCategory (ModuleCat.uliftFunctor (Ainf c) :
  (ModuleCat (Ainf c) : Type 1) ⥤ (ModuleCat (Ainf c) : Type 2))
local notation "Big" => DerivedCategory (ModuleCat (Ainf c) : Type 2)
local notation "Sm" => ULiftHom smoothZ.FullSubcategory
local notation "P" => Atlas.projection
local notation "Ex" => Rows.Realization Atlas.projection (toEnvelope c) (toWitt c)

local notation "Q₀" => qSections (QBase.period c)
local notation "F₀" => IntegralLift.formalFunctor c

theorem strictComparison_iso (h : ∀ X, Marked.CoverCriterion c X) :
    IsIso (strictComparison c) := by
  have := (good_envelope c).isIso
  have := (good_witt c h).isIso
  have hs : IsIso (totalComparison c) := by
    rw [totalComparison, Rows.ratio]
    infer_instance
  exact (Functor.isoWhiskerRight (asIso (totalComparison c)) (L)).isIso_hom

theorem descend_iso {F G : smoothZ.FullSubcategory ⥤ Big}
    (w : Atlas.underlying ⋙ F ≅ Atlas.underlying ⋙ G) :
    ∃ e : F ≅ G, Functor.whiskerLeft Atlas.underlying e.hom = w.hom := by
  obtain ⟨e, he⟩ := Union.exists_iso Atlas.projection Atlas.reachable Atlas.addition
    (F := ULiftHom.down ⋙ F) (G := ULiftHom.down ⋙ G) w
  exact ⟨Functor.isoWhiskerLeft ULiftHom.up e, he⟩

theorem total_iso (h : ∀ X, Marked.CoverCriterion c X)
    (a : Atlas.underlying ⋙ Q₀ ≅ sourceTotal c) (b : targetTotal c ≅ Atlas.underlying ⋙ F₀) :
    ∃ e : Q₀ ≅ F₀, Functor.whiskerLeft Atlas.underlying e.hom =
      a.hom ≫ strictComparison c ≫ b.hom := by
  have := strictComparison_iso c h
  exact descend_iso c (a ≪≫ asIso (strictComparison c) ≪≫ b)

theorem total_unique {F G : smoothZ.FullSubcategory ⥤ Big} {f g : F ⟶ G}
    (h : Functor.whiskerLeft Atlas.underlying f = Functor.whiskerLeft Atlas.underlying g) :
    f = g := by
  ext X
  exact NatTrans.congr_app h (Atlas.select X)

end Principal.Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
