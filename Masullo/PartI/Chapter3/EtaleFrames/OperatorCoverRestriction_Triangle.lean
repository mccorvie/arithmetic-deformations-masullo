module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCoverRestriction_Constant

/-!
# The canonical change of index over a spectrum

Paper: Complete I.3.5.3.1, pp. 102–103. The triangle relating a tuple to the intersection of its support commutes over the base ring.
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

open Opposite

variable (A : smoothZ.FullSubcategory) (C : Type) [SmallCategory C]

local notation "Top(" A ")" => Functor.obj (Functor.const C) (spectrumTop A)
local notation "Ring(" A ")" => rings Sp(A) (spectrumCover A)

variable (U : FiniteAffines (smoothSpec.obj (op A)).obj)
  {I : Type} [SmallCategory I] (π : I ⥤ C) (v : I ⥤ U.intersections)

local notation "s₀" => spectrumTopInitial A
local notation "r₀" => toOne A U

/-- The unique map from the chosen whole chart to the restriction associated to each support. -/
@[expose] def spanIndex : π ⋙ Top(A) ⟶ v ⋙ (r₀).reindex where
  app i := (s₀).to _
  naturality _ _ _ := (s₀).hom_ext _ _

theorem span_ring (i : I) :
    (Ring(A)).map ((spanIndex A C U π v).app i) ≫
      ((r₀).ringMap (𝟙 Sp(A))).app (v.obj i) =
    (point A).inv ≫ periodRestriction A U (v.obj i) := by
  apply (point A).eq_inv_comp.mpr
  erw [← Category.assoc, point_hom]
  exact (congrArg (· ≫ ((r₀).ringMap (𝟙 Sp(A))).app (v.obj i))
    (underMap A (spectrumCover A) ((spanIndex A C U π v).app i))).trans
    (underOne A U (v.obj i))

theorem span_q (i : I) :
    (qLowerComplex Qb).map ((Ring(A)).map ((spanIndex A C U π v).app i)) ≫
      (qLowerComplex Qb).map (((r₀).ringMap (𝟙 Sp(A))).app (v.obj i)) =
    (oneIso c A C).hom.app (π.obj i) ≫
      (qLowerComplex Qb).map (periodRestriction A U (v.obj i)) := by
  rw [oneIso_app]
  let F := qLowerComplex Qb
  exact (F.map_comp _ _).symm.trans ((congrArg F.map (span_ring A C U π v i)).trans
    (F.map_comp _ _))

end Restriction

end Masullo.Complete.EInfinity.CechLimit
