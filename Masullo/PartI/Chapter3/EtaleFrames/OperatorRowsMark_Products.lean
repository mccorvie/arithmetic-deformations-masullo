module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsMark_Stability

/-!
# Totalization of marked products

Paper: Complete I.3.5.3.1, pp. 102–103. Apply the natural comparison of limit models followed by the actual product map in the derived category and evaluation at the parameter.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard

namespace Labelled

open DerivedCategory CoherentChange Holim
variable {I J : Type} [SmallCategory I] [SmallCategory J] {R : Type} [CommRing R]

local notation "M" => (ModuleCat R : Type 1)
local notation "N" => (ModuleCat R : Type 2)
local notation "Curry" => (Functor.curry : ((I × J) ⥤ N) ⥤ (I ⥤ J ⥤ N))
local notation "Rows" => (collectQ (J := J) (V := N) ⋙ DerivedCategory.Q)
local notation "U" => (ModuleCat.uliftFunctor R : M ⥤ N)
local notation "Z" => ComplexShape.up ℤ


local notation "Small" => (totalFunctor R J ⋙ DerivedCategory.Q ⋙ CategoryTheory.Functor.mapDerivedCategory (U))
local notation "Large" => (collectQ ⋙ DerivedCategory.Q ⋙ coverDerivedLimit J R)

variable (P : (I × J)ᵒᵖ ⥤ Type)

/-- The specified markings on the factors induce markings on the totalized products. -/
@[expose] def markProducts {T : P.Elementsᵒᵖ ⥤ CochainComplex M ℤ}
    {V : P.Elementsᵒᵖ ⥤ CochainComplex N ℤ}
    (hf : ∀ i, Finite (P.obj (op i))) (h : ∀ x, (T.obj x).IsStrictlyGE 0)
    (e : Q.obj (collectQ.obj (T ⋙ (U).mapHomologicalComplex Z)) ≅ Q.obj (collectQ.obj V)) :
    (Functor.curry.obj (products P T) ⋙ Small) ≅ (Functor.curry.obj (products P V) ⋙ Large) := by
  let E := (U).mapHomologicalComplex Z
  have (i : I × J) : PreservesLimitsOfShape (Discrete (P.obj (op i))) E := by
    have : Finite (P.obj (op i)) := hf i
    infer_instance
  let a := productIso P ((standard P T).map E) (standard P V) hf e
  exact Detection.Marks.comparison (Functor.curry.obj (products P T))
    (fun i j => products_bound P T h (i,j)) ≪≫
    Functor.isoWhiskerRight (rowIso a) (coverDerivedLimit J R)

end Labelled

end Masullo.Complete.EInfinity.CechLimit
