module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUncollapsed_Total
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmall_Ordinary

/-!
# Acyclicity on empty completed intersections

Paper: Complete I.3.5.3.1, pp. 102–103. The arity-one complex of the actual
q-PD envelopes is acyclic whenever the completed target is the zero ring. This uses
the geometric vanishing theorem on q-sections.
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

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local notation "Qb" => QBase.period c


open Masullo.ADII.Scholze Masullo.ADII.Higher Masullo.Complete.EInfinity
open Masullo.ADI.Scholze
open scoped Simplicial
attribute [local instance] SplitEnvelope.frameEnvelopes

namespace Principal

local notation "RW" => CommRingCat.of (Ainf c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of (Ainf c))

universe v u
namespace Frames

variable {J : Type u} [Category.{v} J] (P : Frames J)
open NormalizedLimit BEDecalage.Residue
local notation "W" => Ainf c
local notation "L" => CategoryTheory.Functor.mapDerivedCategory
  (ModuleCat.uliftFunctor (Ainf c) : (ModuleCat (Ainf c) : Type 1) ⥤ (ModuleCat (Ainf c) : Type 2))
local notation "Q₀" => DerivedCategory.Q

theorem zero_derived (j : J) (h : ¬Nontrivial ((qTarget Qb).obj (P.rings.obj j))) :
    IsZero ((L).obj ((Q₀).obj ((P.complexes c).obj j))) :=
  (SmallCharts.q_vanishes c (P.rings.obj j) (not_nontrivial_iff_subsingleton.mp h)).of_iso
    ((P.onModules c).symm.app j)

/-- Any map from the envelope complex to a zero complex is a quasi-isomorphism here. -/
theorem quasiIso_empty (j : J) (h : ¬Nontrivial ((qTarget Qb).obj (P.rings.obj j)))
    {Y : CochainComplex (ModuleCat.{0} W) ℤ} (g : (P.complexes c).obj j ⟶ Y) (hy : IsZero Y) :
    QuasiIso g :=
  (liftDetects g).mp (OperatorEmpty.zero_iso _ (P.zero_derived c j h)
    ((L).map_isZero ((Q₀).map_isZero hy)))

end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
