module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPrismaticAOmega_Ready

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCoverRestriction_Invert

/-!
# Restriction along a refinement of finite affine covers

Paper: Complete I.3.5.3.1, pp. 102–103. Transport invariance of the period complex across the natural Taylor comparison.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.PrismaticSite AOmega.DirectComparison
open Stacks.DerivedFunctor

attribute [local instance] HasDerivedCategory.standard

namespace Restriction


open Masullo.ADII Hab.TaylorNatural Masullo.Complete.BettiLattices FiniteAffines
open Masullo.Foundations.PrismaticSite.AOmega
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "Sp(" E ")" => smoothSpec.obj (Opposite.op E)
local notation "Qb" => QBase.period c
local notation "W" => Ainf c

variable (Y : Descent.smoothSchemes.FullSubcategory) {U V : FiniteAffines Y.obj}
  (r : Refinement V U (𝟙 Y.obj))

/-- The strict q-crystalline complexes on the intersections. -/
@[expose] def siteTerms (U : FiniteAffines Y.obj) :=
  collectQ.obj (rings Y U ⋙ qLowerComplex Qb)

/-- Restriction of the q-crystalline diagram on a refinement. -/
@[expose] def siteMap :
    (along W r.reindex).obj (siteTerms c Y U) ⟶ siteTerms c Y V :=
  collectQ.map (qCoverMap Qb (𝟙 Y) r)

theorem site_inv (e : CoverTaylorQData c) :
    IsIso (pull W r.reindex (siteTerms c Y U) ≫
      (total W V.intersections).map (siteMap c Y r)) := by
  refine (direct_iff W r.reindex (K := siteTerms c Y U) (D := siteTerms c Y V)
    (siteMap c Y r)).mpr ?_
  exact (Holim.Detection.move_test (𝟭 _) (e.natural (𝟙 Y) r)
    (Iso.isIso_hom (e.iso Y U)) (Iso.isIso_hom (e.iso Y V))).mp
      (periodCoverPull_isIso c r)

end Restriction

end Masullo.Complete.EInfinity.CechLimit
