module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCoverRestriction_Refinement

/-!
# Computing the maps out of the one-chart cover

Paper: Complete I.3.5.3.1, pp. 102–103. Every refinement of a spectrum by a finite affine cover reads by the ordinary restriction maps.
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

open AlgebraicGeometry Opposite

variable (A : smoothZ.FullSubcategory)
  (U : FiniteAffines (smoothSpec.obj (op A)).obj)

/-- A finite affine cover over the one-chart cover of the spectrum. -/
@[expose] def toOne : Refinement U (spectrumCover A) (𝟙 (Sp(A)).obj) :=
  ⟨fun _ => (), fun _ _ _ => trivial⟩

theorem underOne (i : U.intersections) :
    periodRestriction A (spectrumCover A) ((toOne A U).reindex.obj i) ≫
      ((toOne A U).ringMap (𝟙 Sp(A))).app i = periodRestriction A U i := by
  apply ObjectProperty.hom_ext
  apply Spec.map_injective
  let r := toOne A U
  change Spec.map (Spec.preimage ((charts Sp(A) (spectrumCover A)).obj
      (r.reindex.obj i)).unop.hom ≫ ((r.ringMap (𝟙 Sp(A))).app i).hom) =
    Spec.map (Spec.preimage ((charts Sp(A) U).obj i).unop.hom)
  let f := ((charts Sp(A) (spectrumCover A)).obj (r.reindex.obj i)).unop.hom
  let g := ((charts Sp(A) U).obj i).unop.hom
  let k := ((r.ringMap (𝟙 Sp(A))).app i).hom
  exact (Spec.map_comp (Spec.preimage f) k).trans
    ((congrArg (Spec.map k ≫ ·) (Spec.map_preimage f)).trans
      ((r.square (𝟙 Sp(A)) i).trans ((Category.comp_id g).trans (Spec.map_preimage g).symm)))

theorem underMap {i k : U.intersections} (a : i ⟶ k) :
    periodRestriction A U i ≫ (rings Sp(A) U).map a = periodRestriction A U k := by
  apply ObjectProperty.hom_ext
  apply Spec.map_injective
  have h := Masullo.Foundations.ChartSite.EtaleChart.affineEtale_w ((charts Sp(A) U).map a).unop
  exact (Spec.map_comp _ _).trans ((congrArg (_ ≫ ·) (Spec.map_preimage _)).trans
    (h.trans (Spec.map_preimage _).symm))

end Restriction

end Masullo.Complete.EInfinity.CechLimit
