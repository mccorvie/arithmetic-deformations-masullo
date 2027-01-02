module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.EssImage
public import TauCeti.AlgebraicTopology.SimplicialSet.HoFunctorIhom

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRelative_Descent

/-!
# Detecting ordinary base maps on homotopy categories

Generalize the rigidity lemmas of DerivedCAlgCategoricalFibration to arbitrary ordinary nerves and small universes.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

open SSet.HomotopyCategory

namespace Rigid

variable {K X : SSet.{u}} {B : Type u} [SmallCategory B]

theorem target_eq {C D : Type u} [Category.{u} C] [Category.{u} D]
    {F G H : C ⥤ D} (a : F ⟶ G) (b : F ⟶ H) [IsIso a]
    (h : ∀ x, Arrow.mk (a.app x) = Arrow.mk (b.app x)) : G = H := by
  have he (x) := (Arrow.mk_eq_mk_iff _ _).mp (h x)
  let t (x) : G.obj x = H.obj x := (he x).choose_spec.choose
  have ha (x) : a.app x = b.app x ≫ eqToHom (t x).symm := by
    simpa only [eqToHom_refl, Category.id_comp] using (he x).choose_spec.choose_spec
  refine CategoryTheory.Functor.ext t fun x y f ↦ ?_
  rw [← cancel_epi (a.app x), ← a.naturality, ha, ha]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, b.naturality_assoc]

theorem ho_injective {f g : K ⟶ (nerve B)} (h : mapHomotopyCategory f = mapHomotopyCategory g) :
    f = g := by
  apply (nerveAdjunction.homEquiv _ (Cat.of B)).symm.injective
  erw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, show hoFunctor.map f =
    hoFunctor.map g from Cat.Hom.ext h]
  rfl

theorem components {x y : ((ihom K).obj (nerve B)) _⦋0⦌} (e : Edge x y) (z : K _⦋0⦌) :
    Arrow.mk (((ihomHoFunctor K (nerve B)).map (homMk e)).app (.mk z)) =
      Arrow.mk (homMk (e.map (evalAt z (nerve B)))) := by
  rw [ihomHoFunctor_map_homMk_app, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom,
    arrowMk_homMk_eq_arrowMk_homMk_iff]
  simp only [evalAt_eq, Edge.map_edge, Edge.mk_edge, NatTrans.comp_app_apply]
  exact congrArg (((ihom.ev K).app (nerve B)).app _) (Prod.ext (const_app_one z e.edge).symm rfl)

end Rigid

end Masullo.Complete.EInfinity.OperatorDescent
