module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Collapse
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Totals
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalSpan
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Period

/-!
# Comparison to the joint integral roof over the atlas

Paper: Complete I.3.5.3.1, pp. 102–103. Extend the uncollapsed-to-collapsed
algebra map to the limit cones. Compare to the left row of the given
simultaneous cone and use the given descent on its first vertex.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Opposite Masullo.ADII.Scholze Masullo.ADII.Higher
open Masullo.Foundations.ChartSite Masullo.Complete.EInfinity Principal
open scoped NormedField Valued Classical Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  SplitEnvelope.frameEnvelopes

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "RW" => CommRingCat.of (Ainf c)

open Principal.Tuple SSet SSet.HomotopyCategory CechLimit OperatorDescent Strings SectionLimit
open AlgebraRoof.Family

local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "Ex" => Rows.Realization Atlas.projection (toEnvelope c) (toWitt c)
local notation "P" => Atlas.projection
local notation "v₀" => stdSimplex.obj₀Equiv.symm (0 : Fin 2)

theorem rows_equivalence : (leg (toRows c)).IsEquivalence :=
  leg_equiv _ (toRows_quasi c)

/-- An equivalence of cones with prescribed restriction to every term. -/
theorem rows_extension (t : Total (rows c)) :
    Nonempty (Extension (compareFamilies (leg (toRows c))) t) :=
  exists_extension _ (compareFamilies_equiv _ (rows_equivalence c)) t

theorem along_source (t : Ex) :
    Alike (Rows.row t.total .left) (nerveMap P ≫ t.descent.source) := by
  have := (D₀).property
  have h := (alike_iff_exists.mpr t.descent.along).post (evalAt v₀ (D₀).obj)
  rw [arrows_source, Category.assoc, arrows_source] at h
  exact h

/-- The comparison is induced by the collapse on the original terms
and the unique comparison with the simultaneous cone. -/
theorem atlas_equivalence (t : Ex) (s : Total (rows c)) :
    Alike s.functor (nerveMap P ≫ t.descent.source) := by
  have := (D₀).property
  obtain ⟨l⟩ := rows_extension c s
  obtain ⟨e, he, -⟩ := same_total l.target (rowTotal t.total .left)
  refine (alike_iff_exists.mpr ⟨l.result, l.result_equiv⟩).trans
    ((alike_iff_exists.mpr ⟨e, he⟩).trans ?_)
  rw [rowTotal_functor]
  exact along_source c t

/-- The common vertex of the given triangle has the same geometric
description along the given inclusion. -/
theorem atlas_common (t : Ex) (s : Total (rows c)) {U : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (i : Edge pt(U) pt(t.descent.source)) (hi : i.IsEquivalence) :
    Alike s.functor (nerveMap P ≫ U) := by
  have := (D₀).property
  exact (atlas_equivalence c t s).trans ((alike_iff_exists.mpr ⟨i, hi⟩).symm.pre (nerveMap P))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
