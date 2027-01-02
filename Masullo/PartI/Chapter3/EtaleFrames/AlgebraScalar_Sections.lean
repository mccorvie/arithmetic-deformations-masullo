module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Descent
public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit
import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton_Levels

/-!
# Extension of scalars on coherent commutative algebras

Paper: Complete I.1.6.4.3, p. 46 and II.3.8.2.1, p. 208.
Postcomposition over pointed arities acts on all parameter simplices.
Evaluation in the singleton fibre gives the module functor strictly.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators SSet CAlgEndpoint
open MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
local notation "Flat" T:max => ObjectProperty.FullSubcategory (flatCochains T)
local notation "one" => (FinPointed.mk 1 : (FinPointed : Type 1))
local notation "One" T:max => (fiber (derivedArity T) (FinPointed.vertex one) : SSet)
local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)

/-- Derived extension of scalars on the quasicategory of commutative
algebras. In particular, no condition on the Tor dimension of `S` is needed. -/
@[expose] def extend : (TotalLoc.derivedAlgebras R).obj ⟶ (TotalLoc.derivedAlgebras S).obj :=
  let z : (ihomOver (derivedArity S) (derivedArity R) : SSet) _⦋0⦌ :=
    ihomOver.obj₀Equiv.symm ⟨(descent φ).map, (descent φ).over⟩
  Subcomplex.lift (ihomOver.compHom (inertSections (derivedArity R)).ι (SSet.const z)) (by
    apply (range_le_fullEnhancedSubcategory_iff _ _).mpr
    intro s x y e he
    rw [ihomOver.obj₀Equiv_compHom_app_coe]
    have hs := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).mp s.property
    have hz : (SSet.const z : (inertSections (derivedArity R) : SSet) ⟶ _).app _ s = z := by simp
    rw [hz, Equiv.apply_symm_apply]
    exact ((descent φ).preserves _ (hs e he)).of_edge_eq rfl)

/-- The functor on underlying derived modules. -/
@[expose] def modules : One R ⟶ One S :=
  fiber.map (descent φ).map (descent φ).over (FinPointed.vertex one)

/-- The defining computation on all arities, with the algebra variable retained. -/
theorem extend_evaluate :
    nerve FinPointed.{1} ◁ extend φ ≫ evaluate (derivedArity S) =
      evaluate (derivedArity R) ≫ (descent φ).map := by
  erw [evaluate, ← ihomOver.homEquiv_comp_coe]
  unfold extend
  erw [Subcomplex.lift_ι, ihomOver.homEquiv_compHom_coe, ihomOver.homEquiv_const_coe,
    lift_fst_assoc]

theorem extend_at (n : FinPointed.{1}) :
    extend φ ≫ atArity (derivedArity S) n =
      atArity (derivedArity R) n ≫ fiber.map (descent φ).map (descent φ).over n.vertex := by
  erw [← cancel_mono (fiber (derivedArity S) n.vertex).ι, Category.assoc, Category.assoc,
    atArity_ι, fiber.map_ι, ← Category.assoc _ _ (descent φ).map, atArity_ι,
    Category.assoc, ← extend_evaluate, lift_whiskerLeft_assoc, comp_lift_assoc,
    comp_const, Category.comp_id]

theorem extend_underlying :
    extend φ ≫ TotalLoc.underlying S = TotalLoc.underlying R ≫ modules φ :=
  extend_at φ one

/-- Action on natural transformations, with no conditions on the indexing simplicial set. -/
@[expose] def transform {K : SSet.{1}} {F G : K ⟶ (TotalLoc.derivedAlgebras R).obj}
    (a : Edge pt(F) pt(G)) : Edge pt(F ≫ extend φ) pt(G ≫ extend φ) :=
  (a.map ((ihom K).map (extend φ))).ofEq
    (by apply (ihomObj₀Equiv _ _).injective; simp only [ihomObj₀Equiv_ihom_map_app,
      Equiv.apply_symm_apply])
    (by apply (ihomObj₀Equiv _ _).injective; simp only [ihomObj₀Equiv_ihom_map_app,
      Equiv.apply_symm_apply])

theorem transform_equiv {K : SSet.{1}} {F G : K ⟶ (TotalLoc.derivedAlgebras R).obj}
    (a : Edge pt(F) pt(G)) (ha : a.IsEquivalence) : (transform φ a).IsEquivalence :=
  (Edge.isEquivalence_ofEq_iff _ _).mpr (ha.map _)

section Singleton
open OperatorSingleton

private theorem include_app (T : Type) [CommRing T] (n : SimplexCategoryᵒᵖ)
    (x : (nerve (Flat T)).obj n) :
    (includeSingleton T).app n x = x ⋙ diagonal (Flat T) one ⋙ ι (Flat T) one := by
  have h : nerveMap (diagonal (Flat T) one) ≫ (nerveFiberIso (Flat T) one).hom =
      (nerveFiberOneIso (Flat T)).inv := by
    rw [← cancel_mono (nerveFiberOneIso (Flat T)).hom, Iso.inv_hom_id, nerveFiberOneIso_hom,
      Category.assoc, nerveFiberIso_hom_eval]
    rfl
  rw [includeSingleton, ← h]
  exact nerveFiberIso_hom_app_coe (Flat T) one n (x ⋙ diagonal (Flat T) one)

theorem include_operators :
    includeSingleton R ≫ nerveMap (operators (flat φ)) = nerveMap (flat φ) ≫ includeSingleton S := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, include_app, include_app]
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact applyOp_family (flat φ) ((diagonal (Flat R) one).map (x.map f))

/-- On the nerve of K-flat complexes, an equivalence of entire diagrams
with degreewise scalar extension followed by singleton localization. -/
theorem modules_onSingleton :
    ∃ e : Edge pt(onSingleton R ≫ modules φ) pt(nerveMap (flat φ) ≫ onSingleton S),
      e.IsEquivalence := by
  apply restrict_equiv
  have h : Vertical (derivedArity S) (localizeOp R ≫ (descent φ).map) (input φ) :=
    ⟨(descent φ).comparison, (descent φ).equiv, (descent φ).vertical⟩
  have w := h.pre (includeSingleton R)
  rw [← Category.assoc, includeSingleton_localize, input, ← Category.assoc,
    include_operators, Category.assoc (nerveMap (flat φ)), includeSingleton_localize] at w
  rw [Category.assoc, modules, fiber.map_ι, ← Category.assoc _ _ (descent φ).map,
    Category.assoc (nerveMap (flat φ))]
  exact w

end Singleton
end Masullo.Complete.EInfinity.AlgebraScalar
