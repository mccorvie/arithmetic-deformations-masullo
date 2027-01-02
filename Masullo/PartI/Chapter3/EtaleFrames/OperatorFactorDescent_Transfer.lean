module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactorDescent_Move

/-!
# Passing from a product family to a large derived diagram

Paper: Complete I.3.5.3.1, pp. 102–103. Nonnegative input
complexes suffice to detect whether a transition of product diagrams gives an
equivalence after totalization.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard

namespace Labelled

open DerivedCategory Holim

variable {I J : Type} [SmallCategory I] [SmallCategory J] {R : Type} [CommRing R]
  (P : (I × J)ᵒᵖ ⥤ Type)
local notation "M" => (ModuleCat R : Type 1)
local notation "N" => (ModuleCat R : Type 2)
local notation "U" => (ModuleCat.uliftFunctor R : M ⥤ N)
local notation "Z" => ComplexShape.up ℤ

theorem pass_products {T : P.Elementsᵒᵖ ⥤ CochainComplex M ℤ}
    {V : P.Elementsᵒᵖ ⥤ CochainComplex N ℤ}
    (hf : ∀ i, Finite (P.obj (op i))) (h : ∀ x, (T.obj x).IsStrictlyGE 0)
    (e : Q.obj (collectQ.obj (T ⋙ (U).mapHomologicalComplex Z)) ≅ Q.obj (collectQ.obj V))
    {i j : I} (f : i ⟶ j) :
    Pass (products P T) f ↔
      IsIso ((coverDerivedLimit J R).map (Q.map (collectQ.map
        ((Functor.curry.obj (products P V)).map f)))) := by
  let E := (U).mapHomologicalComplex Z
  have (i : I × J) : PreservesLimitsOfShape (Discrete (P.obj (op i))) E := by
    have : Finite (P.obj (op i)) := hf i
    infer_instance
  obtain ⟨d⟩ := compare_exists P ((standard P T).map E) (standard P V) hf e
  exact total_iff d f (fun n => products_bound P T h (i,n))
    (fun n => products_bound P T h (j,n))

end Labelled

end Masullo.Complete.EInfinity.CechLimit
