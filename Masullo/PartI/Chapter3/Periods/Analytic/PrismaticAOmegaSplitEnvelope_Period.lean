module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaSplitEnvelope_Pair
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaSplitEnvelope_Tests
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.BlockPoint

/-!
# Splitting the actual completed period block

Paper: Complete I.3.5.3.1–2, pp. 102–104. The (p,ξ) regular sequence on the completed tensor descends to every split δ-subalgebra over the Witt vectors, as does the q-PD pair.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.SplitEnvelope

open Masullo.ADII Masullo.ADII.Scholze
open scoped Classical

open CategoryTheory Opposite TauCeti
open scoped TensorProduct NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local notation "B" => QBase.period c

open DeltaRing PeriodEnvelope RingTheory.Sequence ToricNerve

local instance splitNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit

local instance splitComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "ξ₀" => xi p.val c.C c.ε c.roots

theorem supports_period (T : QTest B)
    (ht : IsTarget p.val (T.U.hom.hom.toRingHom (B).q)
      (T.U.hom.hom.toRingHom ξ₀) T.J)
    (hs : IsWeaklyRegular T.U.right.obj.carrier
      [(p.val : T.U.right.obj.carrier), T.U.hom.hom.toRingHom ξ₀]) :
    Supports T := by
  intro A _ _ i r _ hr h ha hj
  let a : W →+* A := r.comp T.U.hom.hom.toRingHom
  have hu (x : W) : i (a x) = T.U.hom.hom.toRingHom x := DFunLike.congr_fun ha x
  refine prism_of_period_target c a (hr.comp T.U.hom.hom.isDeltaMap) (T.J.comap i)
    (fun _ hx => hj (T.over hx)) ?_ ?_
  · refine target_of_split i r h hr _ _ _ hj ?_
    erw [hu, hu]
    exact ht
  · refine regular_pair_of_split i r h _ _ ?_
    rw [map_natCast, hu]
    exact hs

theorem supports_chart (D : Chart) (A : smoothZ.FullSubcategory)
    (φ : D.R ⧸ Ideal.span {algebraMap (Polynomial ℤ) D.R Masullo.ADII.h} ≃+* A.obj) :
    Supports (periodChartTest c D A φ) :=
  supports_period c _
    (period_qPD p c.C c.ε D.setup c.roots D.equations.finite) (periodBlock_regular c D)

end Masullo.Foundations.PrismaticSite.AOmega.SplitEnvelope
