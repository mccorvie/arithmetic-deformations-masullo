module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechLimit_Equivalence
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodFamily_Evaluation
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_FamilyAlike

/-!
# Reindexing comparisons of families

Paper: Complete I.3.5.3.1, pp. 102–103. Transport the specified edge of
realized diagrams across the change of indexing universes. The comparison retains
the parameters and all maps between them.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher
open CAlgEndpoint SectionLimit Holim
open scoped Simplicial

attribute [local instance] uliftCategory

variable {R : CommRingCat.{0}} {J : Type} [Category.{0} J]
local notation "D" => (ULift.downFunctor : (ULift J : Type 1) ⥤ J)
local notation "M" => (ModuleCat R : Type 1)

open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
variable {S : Type 1} [SmallCategory S]
local notation "I" => (ULift J : Type 1)
local notation "D₀" => TotalLoc.derivedAlgebras R
local notation "Al" => OperatorRealization.algebras R

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "K" => nerve (ULift J : Type 1)
variable {A B : S × J ⥤ ChainAlgebra R}

open AlgebraRoof.Family

local notation "whole(" F ")" => (nerveMap F ≫ OperatorRealization.algebras R)
local notation "paired(" F ")" => pt(pair S J ≫ whole(F))
variable (z : Edge (point A) (point B))

/-- Restriction to the product of the two nerves. -/
@[expose] def restrict : Edge paired(A) paired(B) :=
  (z.map ((pre (pair S J)).app (D₀).obj)).ofEq
    (pre_app_app_ihomObj₀Equiv_symm (pair S J) whole(A))
    (pre_app_app_ihomObj₀Equiv_symm (pair S J) whole(B))

theorem restrict_equiv (hz : z.IsEquivalence) : (restrict z).IsEquivalence :=
  (Edge.isEquivalence_ofEq_iff _ _).mpr (hz.map _)

/-- The comparison, regarded as an equivalence of diagrams in the functor category. -/
@[expose] def compareFamilies : Edge pt(family A) pt(family B) :=
  ((restrict z).map (ihomCurry (nerve S) (K) (D₀).obj)).ofEq
    (currying_vertex (pair S J ≫ whole(A))) (currying_vertex (pair S J ≫ whole(B)))

theorem compareFamilies_equiv (hz : z.IsEquivalence) : (compareFamilies z).IsEquivalence :=
  (Edge.isEquivalence_ofEq_iff _ _).mpr ((restrict_equiv z hz).map _)

end Masullo.Complete.EInfinity.CechLimit
