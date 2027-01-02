module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCoefficientIdentification_Rings
import Masullo.PartII.Chapter3.PrimeBase.AdamsCompletion_Fibre
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# The derived completion unit on the base chart

Complete (2026-12-13), Part II, (II.3.5.2.3), p. 188. We use the universal
property in the derived category of modules over the factorial limit. For
the zero generator the ordinary unit is already an isomorphism.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.CoefficientIdentification

open AlgebraicGeometry CategoryTheory
open Masullo.PartII.Chapter2 PerfectTower EffectivityUncompleted

universe u

open Masullo.ADIV.AllOrders.AdamsCompletion

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section Derived
variable {R S : Type u} [CommRing R] [CommRing S]

private theorem universal (I : Ideal R) (hr : ∃ s, I = Ideal.span {s} ∧
    (s = 0 ∨ IsRegular s)) (Y : DerivedCategory (ModuleCat.{u} R))
    (hc : IsDerivedComplete I Y) :
    let Q := DerivedCategory.singleFunctor (ModuleCat.{u} R) 0
    Function.Bijective (fun g : Q.obj (ModuleCat.of R (AdicCompletion I R)) ⟶ Y =>
      Q.map (ModuleCat.ofHom (AdicCompletion.of I R)) ≫ g) := by
  obtain ⟨s, rfl, h⟩ := hr
  rcases h with rfl | h
  · rw [Ideal.span_singleton_eq_bot.mpr rfl]
    let : IsIso (ModuleCat.ofHom (AdicCompletion.of (⊥ : Ideal R) R)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (AdicCompletion.ofLinearEquiv ⊥ R).bijective
    let v := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map
      (ModuleCat.ofHom (AdicCompletion.of (⊥ : Ideal R) R))
    exact ⟨fun _ _ e => (cancel_epi v).mp e, fun f => ⟨inv v ≫ f, IsIso.hom_inv_id_assoc v f⟩⟩
  · exact principal R s h.left Y (hc s (Ideal.mem_span_singleton_self _))

private theorem derived_model (I : Ideal R) (fg : I.FG)
    (hr : ∃ s, I = Ideal.span {s} ∧ (s = 0 ∨ IsRegular s))
    (φ : R →+* S) (e : AdicCompletion I R ≃+* S)
    (he : ∀ x, e (AdicCompletion.of I R x) = φ x) :
    letI := φ.toAlgebra
    let Q := DerivedCategory.singleFunctor (ModuleCat.{u} R) 0
    let X := Q.obj (ModuleCat.of R R)
    ∃! i : (ADIV.completionFunctor I fg).obj X ≅ Q.obj (ModuleCat.of R S),
      (ADIV.completionUnit I fg).app X ≫ i.hom =
        Q.map (ModuleCat.ofHom (Algebra.ofId R S).toLinearMap) := by
  let := φ.toAlgebra
  intro Q X
  let l : AdicCompletion I R ≃ₗ[R] S := (AlgEquiv.ofCommutes (R := R) e he).toLinearEquiv
  let j := Q.mapIso l.toModuleIso
  have hc : IsDerivedComplete I (Q.obj (ModuleCat.of R S)) := by
    apply single_adic
    have := AdicCompletion.isAdicComplete (M := R) fg
    exact IsAdicComplete.of_linearEquiv l
  apply realize I fg _ hc
  intro Z hZ
  have hj : Function.Bijective (fun f : Q.obj (ModuleCat.of R S) ⟶ Z => j.hom ≫ f) :=
    ⟨fun _ _ h => (cancel_epi j.hom).mp h, fun f => ⟨j.inv ≫ f, j.hom_inv_id_assoc _⟩⟩
  have hu : ModuleCat.ofHom (Algebra.ofId R S).toLinearMap =
      ModuleCat.ofHom (AdicCompletion.of I R) ≫ l.toModuleIso.hom :=
    ModuleCat.hom_ext (LinearMap.ext fun x => (he x).symm)
  rw [hu, Q.map_comp]
  simp only [Category.assoc]
  exact (universal I hr Z hZ).comp hj

end Derived

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)
variable (C : Chart g) (a : SimplexCategory)

variable [Smooth g]

local notation "D" => baseRing N k C a
local notation "𝓘" => baseIdeal N k C a

private theorem generator : ∃ s, 𝓘 = Ideal.span {s} ∧ (s = 0 ∨ IsRegular s) := by
  obtain ⟨s, hs, h⟩ := exists_regular_generator N k C a
  exact ⟨s, hs, h.imp_right And.left⟩

/-- Paper: Complete (II.3.5.2.3), p. 188. The perfect tower ring in degree zero
realizes derived completion over the factorial limit, with its specified unit. -/
theorem derived_tower :
    letI := (toCompleted N k C a).toAlgebra
    let Q := DerivedCategory.singleFunctor (ModuleCat.{u} D) 0
    let X := Q.obj (ModuleCat.of D D)
    ∃! i : (ADIV.completionFunctor 𝓘 (baseIdeal_fg N k C a)).obj X ≅
        Q.obj (ModuleCat.of D (completedBaseRing N k C a)),
      (ADIV.completionUnit 𝓘 (baseIdeal_fg N k C a)).app X ≫ i.hom =
        Q.map (ModuleCat.ofHom (Algebra.ofId D (completedBaseRing N k C a)).toLinearMap) :=
  derived_model _ _ (generator N k C a) _ (adicModel N k C a) (adicModel_of N k C a)

/-- Paper: Complete (II.3.5.2.3), p. 188. The inverse limit in Lemma II.3.4.1.2
realizes the same derived completion, with the unit given by all finite projections. -/
theorem derived_coefficients :
    letI := (coefficientUnit N k C a).toAlgebra
    let Q := DerivedCategory.singleFunctor (ModuleCat.{u} D) 0
    let X := Q.obj (ModuleCat.of D D)
    ∃! i : (ADIV.completionFunctor 𝓘 (baseIdeal_fg N k C a)).obj X ≅
        Q.obj (ModuleCat.of D (completedRing N k C a.len)),
      (ADIV.completionUnit 𝓘 (baseIdeal_fg N k C a)).app X ≫ i.hom =
        Q.map (ModuleCat.ofHom (Algebra.ofId D (completedRing N k C a.len)).toLinearMap) :=
  derived_model _ _ (generator N k C a) (coefficientUnit N k C a)
    ((adicModel N k C a).trans (coefficientEquiv N k C a))
    (fun x => (congrArg (coefficientEquiv N k C a) (adicModel_of N k C a x)).trans
      (coefficientUnit_apply N k C a x).symm)

end Masullo.PartII.Chapter3.EtaleMixed.CoefficientIdentification
