module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCoverRestriction_Triangle
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFibreLimit_Factors

/-!
# Identifying the induced map on individual intersections

Paper: Complete I.3.5.3.1, pp. 102–103. A map into the family is determined by the restrictions on each labelled intersection.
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

open Labelled

variable (U : FiniteAffines (smoothSpec.obj (op A)).obj)
  (P : Cᵒᵖ ⥤ Type) (v : P.Elementsᵒᵖ ⥤ U.intersections)
  {Y : C ⥤ CochainComplex (ModuleCat.{1} (Ainf c)) ℤ}

local notation "r₀" => toOne A U
local notation "F₀" => qLowerComplex (QBase.period c)
local notation "Base" => Functor.obj (Functor.const C) (Functor.obj (qLowerComplex (QBase.period c)) A)

theorem individual_across (a : Presentation P (v ⋙ rings Sp(A) U ⋙ F₀) Y)
    (f : Base ⟶ Y) (h : ∀ i x, f.app i ≫ a.π i x =
      (F₀).map (periodRestriction A U (v.obj (node P i x)))) :
    a.individual ((oneIso c A C).hom ≫ f) =
    across W (Top(A)) (projection P) v (r₀).reindex
      (spanIndex A C U (projection P) v)
      (K := siteTerms c Sp(A) (spectrumCover A)) (D := siteTerms c Sp(A) U)
      (siteMap c Sp(A) r₀) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply NatTrans.ext
  funext j
  let i := j.unop.obj.unop
  let x := j.unop.val
  have h₁ := (Category.assoc ((oneIso c A C).hom.app i) (f.app i) (a.π i x)).trans
    ((congrArg ((oneIso c A C).hom.app i ≫ ·) (h i x)).trans
      (span_q c A C U (projection P) v j).symm)
  exact (a.individual_app ((oneIso c A C).hom ≫ f) n i x).trans
    (congrArg (fun t => t.f n) h₁)

end Restriction

end Masullo.Complete.EInfinity.CechLimit
