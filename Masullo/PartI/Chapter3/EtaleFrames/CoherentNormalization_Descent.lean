module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Sections
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraFamily_Totalization
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Discrete

/-!
# The scalar comparison at singleton operators

Paper: Complete II.3.8.2.1, p. 208. Retain the very edge of operator
descent when restricting to the fibre. An existential equivalence of
the two functors alone does not specify the map on K-flat complexes.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CoherentNormalization

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "Base" => nerve (FinPointed : Type 1)
section Restriction
variable {K X : SSet.{1}} {p : X ⟶ Base}

/-- Lift a given vertical equivalence, retaining its entire simplex. -/
theorem lift_vertical [Quasicategory X] (b : Base _⦋0⦌) (f g : K ⟶ (fiber p b : SSet))
    {x y : K ⟶ X} (e : Edge pt(x) pt(y)) (he : e.IsEquivalence)
    (hv : ((ihom K).map p).app _ e.edge = (Edge.id pt(y ≫ p)).edge)
    (hx : x = f ≫ (fiber p b).ι) (hy : y = g ≫ (fiber p b).ι) :
    ∃ d : Edge pt(f) pt(g), d.IsEquivalence ∧
      ((ihom K).map (fiber p b).ι).app _ d.edge = e.edge := by
  subst x y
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
    have hpost : ((ihom K).map j).app _ pt(a) = pt(a ≫ j) :=
      (Equiv.eq_symm_apply _).2 (by rw [ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply])
    rw [← ihomObj₀Equiv_ihom_map_app, ← ihomObj₀Equiv_ihom_map_app, hpost,
      ← ha, ← hw, δ_naturality_apply]
  let d := Edge.mk w (hv' f 1 e.src_eq) (hv' g 0 e.tgt_eq)
  refine ⟨d,
    (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt d).mpr fun v ↦ ?_, hw⟩
  apply fibre_reflects
  apply (Edge.isEquivalence_iff_of_edge_eq (e' := e.map (evalAt v X)) ?_).mpr (he.map _)
  change (evalAt v _ ≫ j).app _ w = (evalAt v X).app _ e.edge
  rw [← CAlgEndpoint.evalAt_natural, NatTrans.comp_app_apply, hw]

end Restriction

open AlgebraScalar
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
local notation "one" => (FinPointed.mk 1 : (FinPointed : Type 1))
local notation "i₁" => Subcomplex.ι (fiber (derivedArity S) (FinPointed.vertex one))
local notation "K" => nerve (ObjectProperty.FullSubcategory (flatCochains R))

/-- The extension comparison with a specified lift on singleton labels. -/
theorem singleton_exists :
    ∃ e : Edge pt(onSingleton R ≫ AlgebraScalar.modules φ) pt(nerveMap (flat φ) ≫ onSingleton S),
      e.IsEquivalence ∧ ((ihom (K)).map (i₁)).app _ e.edge =
        ((pre (includeSingleton R)).app (derivedOp S)).app _ (descent φ).comparison.edge := by
  let a := includeSingleton R
  let e := (descent φ).comparison
  let d := (e.map ((pre a).app _)).ofEq (pre_app_app_ihomObj₀Equiv_symm a _)
    (pre_app_app_ihomObj₀Equiv_symm a _)
  refine lift_vertical _ _ _ d ((Edge.isEquivalence_ofEq_iff _ _).mpr ((descent φ).equiv.map _))
    ?_ ?_ ?_
  · change ((pre a).app _ ≫ (ihom (K)).map (derivedArity S)).app _ (descent φ).comparison.edge = _
    rw [pre_comm_ihom_map, NatTrans.comp_app_apply, (descent φ).vertical, Category.assoc,
      ← pre_app_app_ihomObj₀Equiv_symm a (input φ ≫ derivedArity S)]
    exact congrArg Edge.edge (Edge.map_id pt(input φ ≫ derivedArity S) ((pre a).app Base))
  · dsimp only [a]
    rw [← Category.assoc, includeSingleton_localize, Category.assoc, Category.assoc, AlgebraScalar.modules,
      fiber.map_ι]
  · dsimp only [a]
    rw [input, ← Category.assoc, include_operators, Category.assoc, includeSingleton_localize,
      Category.assoc]

end Masullo.Complete.EInfinity.CoherentNormalization
