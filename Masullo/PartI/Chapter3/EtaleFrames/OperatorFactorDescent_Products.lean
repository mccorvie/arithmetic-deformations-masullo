module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabelledProducts_Transport
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFrameNormalization_Factors

/-!
# Pointwise comparison of product complexes

Paper: Complete I.3.5.3.1, pp. 102–103. The products of complexes preserve
both the strict lower bound and all pointwise quasi-isomorphisms.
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

theorem products_bound (T : P.Elementsᵒᵖ ⥤ CochainComplex M ℤ)
    (h : ∀ x, (T.obj x).IsStrictlyGE 0) (i : I × J) :
    ((products P T).obj i).IsStrictlyGE 0 := by
  refine (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn => ?_
  let H := (standard P T).map (HomologicalComplex.eval M (.up ℤ) n)
  refine (H.limit i).isZero_pt ((Functor.isZero_iff _).mpr fun x => ?_)
  exact (CochainComplex.isStrictlyGE_iff _ _).mp (h (node P i x.as)) n hn

theorem products_quasi {T T' : P.Elementsᵒᵖ ⥤ CochainComplex M ℤ} (u : T ⟶ T')
    (h : ∀ x, QuasiIso (u.app x)) (i : I × J) :
    QuasiIso ((productMap P u).app i) := by
  let a := fun x => u.app (node P i x)
  have hs := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape
    (A := M) (I := P.obj (op i))
  exact hs.condition _ _ _ _ (productIsProduct (fun x => T.obj (node P i x)))
    (productIsProduct (fun x => T'.obj (node P i x))) (Discrete.natTrans (fun j => a j.as))
    (fun j => h (node P i j.as)) (component P u i) (fun j => component_proj P u i j.as)

end Labelled

end Masullo.Complete.EInfinity.CechLimit
