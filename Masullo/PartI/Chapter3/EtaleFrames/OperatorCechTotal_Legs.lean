module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechTotal_Components

/-!
# Legs of the totalization

Paper: Complete I.3.5.3.1, pp. 102–103. The maps from a totalization to the
objects of its diagram take values in the functor quasicategory. Reindexing
the four vertices of a square preserves its commutativity.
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

theorem square {X : SSet.{1}} {a b c d a' b' c' d' : X _⦋0⦌}
    {f : Edge a b} {g : Edge b c} {h : Edge a d} {i : Edge d c}
    (eq : homMk f ≫ homMk g = homMk h ≫ homMk i)
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
    homMk (f.ofEq ha hb) ≫ homMk (g.ofEq hb hc) =
      homMk (h.ofEq ha hd) ≫ homMk (i.ofEq hd hc) := by
  subst a' b' c' d'
  exact eq

theorem Total.on_index (T : Total A) (x : (K) _⦋0⦌) :
    T.cone.app _ ((join.inr Δ[0] (K)).app _ x) = (family A).app _ x :=
  congrArg (fun f => f.app _ x) T.along

/-- The projection of the coherent totalization at any object of the index category. -/
@[expose] def Total.projection (T : Total A) (x : (K) _⦋0⦌) :
    Edge pt(T.functor) ((family A).app _ x) :=
  ((joinLeg x).map T.cone).ofEq (Extension.vertex T) (T.on_index x)

/-- Evaluation of a coherent comparison of diagrams at any one object. -/
@[expose] def evaluate (e : Edge pt(family A) pt(family B)) (x : (K) _⦋0⦌) :
    Edge ((family A).app _ x) ((family B).app _ x) :=
  (e.map (evalAt x _)).ofEq (evalAt_app_ihomObj₀Equiv_symm _ _)
    (evalAt_app_ihomObj₀Equiv_symm _ _)

end Masullo.Complete.EInfinity.CechLimit
