module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechLimit_Equivalence

/-!
# The map of coherent totalizations

Paper: Complete I.3.5.3.1, pp. 102–103. A specified equivalence of diagrams
extends to the cones. Evaluate that extension at the cone point to obtain an
equivalence between the two totalizations as functors on the parameter category.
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

namespace Extension

variable {T : Total A} {e : Edge pt(family A) pt(family B)} (L : Extension e T)

theorem vertex (T : Total A) :
    T.cone.app _ (joinApex (K)) = pt(T.functor) :=
  (SSet.yonedaEquiv_comp _ T.cone).symm.trans T.at_apex.symm

/-- The edge at each vertex of the comparison of cones. -/
@[expose] def component (x : (join Δ[0] (K)) _⦋0⦌) :
    Edge (T.cone.app _ x) (L.target.cone.app _ x) :=
  trackEdge L.path L.start L.finish x

theorem component_equiv (x : (join Δ[0] (K)) _⦋0⦌) :
    (L.component x).IsEquivalence :=
  (Edge.isEquivalence_iff_of_edge_eq (e := L.component x)
    (e' := Edge.mk' (track L.path x)) rfl).2 (L.invertible x)

/-- The induced map at the totalizations, still coherent in all the parameters. -/
@[expose] def result : Edge pt(T.functor) pt(L.target.functor) :=
  (L.component (joinApex (K))).ofEq (vertex T) (vertex L.target)

theorem result_equiv : L.result.IsEquivalence :=
  (Edge.isEquivalence_ofEq_iff _ _).2 (L.component_equiv _)

end Extension

end Masullo.Complete.EInfinity.CechLimit
