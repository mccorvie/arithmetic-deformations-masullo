module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsMark_Base
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitRestriction_Constant

/-!
# Constant diagrams over a category with a terminal object

Paper: Complete I.3.5.3.1, pp. 102–103. On a constant diagram restriction from a single object induces an isomorphism. Its inverse is computed using the projection for the category with one object.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.PrismaticSite AOmega.DirectComparison
open Stacks.DerivedFunctor

attribute [local instance] HasDerivedCategory.standard

namespace Restriction

variable (R : Type) [CommRing R]
  {I J L : Type} [SmallCategory I] [SmallCategory J] [SmallCategory L]

local notation "N" => (ModuleCat R : Type 2)
local notation "Z" => ComplexShape.up ℤ
local notation "pre(" w ")" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R : Type 2)) w
local notation "q(" I ")" => HomotopyCategory.quotient (I ⥤ (ModuleCat R : Type 2)) (ComplexShape.up ℤ)
local notation "T(" I ")" => coverDerivedLimit I R

local notation "One" => Discrete Unit
local notation "o" => (Discrete.mk () : One)
local notation "Ch" => CochainComplex N ℤ
local notation "Dia(" D ")" => ((Functor.const D : Ch ⥤ D ⥤ Ch) ⋙ collectQ)

/-- The sole vertex of the one-object diagram is initial. -/
def oneInitial : IsInitial o :=
  IsInitial.ofUniqueHom (fun x => eqToHom (Subsingleton.elim _ _))
    (fun _ _ => Subsingleton.elim _ _)

/-- Restriction from the single index to a constant family. -/
@[expose] def constantPull {j : J} (h : IsTerminal j) :
    (Dia(One) ⋙ total R One) ≅ (Dia(J) ⋙ total R J) := by
  let w : J ⥤ One := (Functor.const J).obj o
  exact NatIso.ofComponents (fun K => @asIso _ _ _ _ (pull R w ((Dia(One)).obj K))
    (pull_constant R oneInitial h _)) fun {_ _} f =>
    pull_natural R w ((Dia(One)).map f)

/-- Identify the limit on one index by evaluation. -/
@[expose] def baseLimit : (Dia(One) ⋙ Q ⋙ T(One)) ≅ (Q : Ch ⥤ _) :=
  Functor.isoWhiskerLeft (Dia(One) ⋙ Q) (coverDerivedLimitInitialIso R oneInitial) ≪≫
    Functor.isoWhiskerLeft Dia(One) (((evaluation One N).obj o).mapDerivedCategoryFactors)

/-- The natural identification for constant families. -/
@[expose] def repeatIso {j : J} (h : IsTerminal j) :
    (Q : Ch ⥤ _) ≅ (Dia(J) ⋙ Q ⋙ T(J)) :=
  (baseLimit R).symm ≪≫ (Functor.isoWhiskerLeft Dia(One) (totalIso R One)).symm ≪≫
    constantPull R h ≪≫ Functor.isoWhiskerLeft Dia(J) (totalIso R J)

end Restriction

end Masullo.Complete.EInfinity.CechLimit
