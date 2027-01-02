module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorMarking_Diagram
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCharts_Read

/-!
# The tautological arrow evaluates to the given edge

Paper: Complete I.3.5.3.1, pp. 102–103. The transformation on the homotopy category of arrows has a component for every coherent family of comparisons. Compute it on the original simplex of the parameterized edge.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorDescent.Strings

open CategoryTheory SSet SSet.HomotopyCategory OperatorSingleton
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite
open scoped Simplicial

local notation "v₀" => stdSimplex.obj₀Equiv.symm (0 : Fin 2)
local notation "v₁" => stdSimplex.obj₀Equiv.symm (1 : Fin 2)
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

variable {Q : SSet.{1}}
local notation "Ar" => Functor.obj (ihom Δ[1]) Q

/-- The tautological edge, with the explicit evaluation cylinder. -/
@[expose] def tautological (Q : SSet.{1}) :
    Edge pt(𝟙 ((ihom Δ[1]).obj Q) ≫ evalAt v₀ Q)
      pt(𝟙 ((ihom Δ[1]).obj Q) ≫ evalAt v₁ Q) :=
  (ihomEdgeEquiv _ _).symm
    (SSet.Homotopy.mk' ((β_ ((ihom Δ[1]).obj Q) Δ[1]).hom ≫ uncurry (𝟙 _)) (by
      conv_rhs => rw [← curry_uncurry (𝟙 ((ihom Δ[1]).obj Q)), curry_evalAt]
      rfl) (by
      conv_rhs => rw [← curry_uncurry (𝟙 ((ihom Δ[1]).obj Q)), curry_evalAt]
      rfl))

/-- The universal comparison on the homotopy category of the arrow quasicategory. -/
@[expose] def universalArrow (Q : SSet.{1}) :
    mapHomotopyCategory (𝟙 ((ihom Δ[1]).obj Q) ≫ evalAt v₀ Q) ⟶
      mapHomotopyCategory (𝟙 ((ihom Δ[1]).obj Q) ≫ evalAt v₁ Q) :=
  CAlgEndpoint.transform (tautological Q)

variable {K : SSet.{1}} {F G : K ⟶ Q}

private theorem cylinder_at (e : Edge pt(F) pt(G)) (x : K _⦋0⦌) :
    (CAlgEndpoint.component e x).edge =
      yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ (ihomEdgeEquiv F G e).h) := by
  have h := ihomEdgeEquiv_symm_map_evalAt_edge K (ihomEdgeEquiv F G e) x
  rw [Equiv.symm_apply_apply] at h
  exact (CAlgEndpoint.component_edge e x).trans h

theorem universal_component (e : Edge pt(F) pt(G)) (x : K _⦋0⦌) :
    (CAlgEndpoint.component (tautological Q) ((arrows e).app _ x)).edge =
      (CAlgEndpoint.component e x).edge := by
  rw [cylinder_at, cylinder_at, tautological, Equiv.apply_symm_apply, SSet.Homotopy.mk'_h]
  rw [← Category.assoc, lift_braiding_hom, ← SSet.const_comp, ← lift_whiskerLeft,
    Category.assoc, ← uncurry_natural_left, Category.comp_id, arrows, uncurry_curry,
    ← Category.assoc, lift_braiding_hom]

end Masullo.Complete.EInfinity.OperatorDescent.Strings
