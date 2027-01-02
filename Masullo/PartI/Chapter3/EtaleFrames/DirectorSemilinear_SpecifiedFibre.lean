module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton_Base

/-!
# Restriction to a fibre with prescribed image of the equivalence
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorSingleton.Explicit

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open Masullo.ADII.Higher OperatorLevels OperatorLabels OperatorDescent
open OperatorTuples SSet MonoidalClosed CartesianMonoidalCategory
open Series
open scoped Simplicial CategoryTheory.Prod
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

open SSet.HomotopyCategory
local notation "Base" => nerve (FinPointed : Type 1)
variable {K X Y : SSet.{1}}

/-- A natural equivalence over the identity on arity. -/
@[expose] def Witness (q : Y ⟶ Base) (f g : K ⟶ Y) (z : ((ihom K).obj Y) _⦋1⦌) : Prop :=
  ∃ e : Edge ((ihomObj₀Equiv _ _).symm f) ((ihomObj₀Equiv _ _).symm g),
    e.edge = z ∧ e.IsEquivalence ∧ ((ihom K).map q).app _ e.edge =
      (Edge.id ((ihomObj₀Equiv _ _).symm (g ≫ q))).edge

theorem Witness.pre {q : Y ⟶ Base} {f g : K ⟶ Y}
    {z : ((ihom K).obj Y) _⦋1⦌} (h : Witness q f g z) (a : X ⟶ K) :
    Witness q (a ≫ f) (a ≫ g) (((MonoidalClosed.pre a).app Y).app _ z) := by
  obtain ⟨e, rfl, he, hv⟩ := h
  refine ⟨(e.map ((MonoidalClosed.pre a).app Y)).ofEq
    (pre_app_app_ihomObj₀Equiv_symm a f) (pre_app_app_ihomObj₀Equiv_symm a g),
    rfl, (Edge.isEquivalence_ofEq_iff _ _).mpr (he.map _), ?_⟩
  change ((MonoidalClosed.pre a).app Y ≫ (ihom X).map q).app _ e.edge = _
  rw [pre_comm_ihom_map, NatTrans.comp_app_apply, hv, Category.assoc,
    ← pre_app_app_ihomObj₀Equiv_symm a (g ≫ q)]
  exact congrArg Edge.edge (Edge.map_id ((ihomObj₀Equiv _ _).symm (g ≫ q)) ((MonoidalClosed.pre a).app Base))


private theorem post_eval {Y : SSet.{1}} (p : X ⟶ Y) (v : K _⦋0⦌) :
    (ihom K).map p ≫ evalAt v Y = evalAt v X ≫ p := by
  erw [evalAt_eq, evalAt_eq, Category.assoc, ← (ihom.ev K).naturality p]
  change _ = lift (SSet.const v) (𝟙 _) ≫ K ◁ (ihom K).map p ≫ (ihom.ev K).app Y
  rw [comp_lift_assoc, comp_const, Category.comp_id, lift_whiskerLeft_assoc, Category.id_comp]

private theorem post_vertex {Y : SSet.{1}} (q : X ⟶ Y) (F : K ⟶ X) :
    ((ihom K).map q).app _ ((ihomObj₀Equiv _ _).symm F) =
      (ihomObj₀Equiv _ _).symm (F ≫ q) :=
  (Equiv.eq_symm_apply _).2 (by rw [ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply])

variable [Quasicategory X] {p : X ⟶ Base}

/-- A vertical equivalence between maps into the fibre lifts to a natural
equivalence inside that fibre. -/
theorem restrict_witness (b : Base _⦋0⦌) (f g : K ⟶ (fiber p b : SSet))
    (z : ((ihom K).obj X) _⦋1⦌)
    (h : Witness p (f ≫ (fiber p b).ι) (g ≫ (fiber p b).ι) z) :
    ∃ e : Edge ((ihomObj₀Equiv _ _).symm f) ((ihomObj₀Equiv _ _).symm g),
      e.IsEquivalence ∧ ((ihom K).map (fiber p b).ι).app _ e.edge = z := by
  obtain ⟨e, rfl, he, hv⟩ := h
  let j := (fiber p b).ι
  let H := ihomObjEquiv K X e.edge
  have hH : H ≫ p = SSet.const b := by
    dsimp only [H]
    rw [← ihomObjEquiv_ihom_map_app, hv, Category.assoc, fiber.ι_comp, comp_const,
      ihomObjEquiv_apply, ← yonedaEquiv_const_one, Equiv.symm_apply_apply,
      const_ihomObj₀Equiv_symm, uncurry_curry, comp_const]
  let w := (ihomObjEquiv K (fiber p b)).symm (fiber.lift H p b hH)
  have hw : ((ihom K).map j).app _ w = e.edge := by
    apply (ihomObjEquiv K X).injective
    rw [ihomObjEquiv_ihom_map_app, Equiv.apply_symm_apply]
    exact fiber.lift_ι _ _ _ _
  have hv' (a : K ⟶ (fiber p b : SSet)) (i : Fin 2)
      (ha : ((ihom K).obj X).δ i e.edge = (ihomObj₀Equiv _ _).symm (a ≫ j)) :
      ((ihom K).obj (fiber p b : SSet)).δ i w = (ihomObj₀Equiv _ _).symm a := by
    apply (ihomObj₀Equiv _ _).injective
    apply (cancel_mono j).mp
    rw [← ihomObj₀Equiv_ihom_map_app, ← ihomObj₀Equiv_ihom_map_app, post_vertex,
      ← ha, ← hw, δ_naturality_apply]
  let d := Edge.mk w (hv' f 1 e.src_eq) (hv' g 0 e.tgt_eq)
  refine ⟨d, ?_, hw⟩
  refine (
    (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt d).mpr fun v ↦ ?_)
  apply fibre_reflects
  apply (Edge.isEquivalence_iff_of_edge_eq (e' := e.map (evalAt v X)) ?_).mpr (he.map _)
  change (evalAt v _ ≫ j).app _ w = (evalAt v X).app _ e.edge
  rw [← post_eval, NatTrans.comp_app_apply, hw]

end Masullo.Complete.EInfinity.OperatorSingleton.Explicit
