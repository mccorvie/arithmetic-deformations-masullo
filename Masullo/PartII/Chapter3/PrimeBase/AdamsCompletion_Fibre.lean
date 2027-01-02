module

public import Masullo.PartII.Chapter3.PrimeBase.AdamsCompletion_Joint
public import TauCeti.RingTheory.AdicCompletion.Extended
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Comparison with the ordinary completed algebra

Paper: Complete Theorem II.3.6.4.1, p. 197. The identification respects the unit from the uncompleted algebra over the original base.
-/

public section
noncomputable section

namespace Masullo.ADIV.AllOrders.AdamsCompletion

open TauCeti CategoryTheory CategoryTheory.Limits
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {A : Type u} [CommRing A]

/-- Uniqueness of the degree-zero model with its reduction map. -/
theorem realize (I : Ideal A) (fg : I.FG) {X Y : DerivedCategory (ModuleCat.{u} A)}
    (u : X ⟶ Y) (hy : _root_.IsDerivedComplete I Y)
    (fac : ∀ Z : DerivedCategory (ModuleCat.{u} A), _root_.IsDerivedComplete I Z →
      Function.Bijective (fun g : Y ⟶ Z => u ≫ g)) :
    ∃! e : (completionFunctor I fg).obj X ≅ Y, (completionUnit I fg).app X ≫ e.hom = u := by
  let η := (completionUnit I fg).app X
  let D := (completionFunctor I fg).obj X
  have r := DerivedCompletion.derivedCompletion_isReflection A (completionGenerators I fg).val
  rw [(completionGenerators I fg).property] at r
  have hd : _root_.IsDerivedComplete I D := r.1 X
  have uni (Z : DerivedCategory (ModuleCat.{u} A)) (hz : _root_.IsDerivedComplete I Z) :
      Function.Bijective (fun g : D ⟶ Z => η ≫ g) := r.2 X Z hz
  obtain ⟨a,ha : η ≫ _ = u⟩ := (uni Y hy).surjective u
  obtain ⟨b,hb : u ≫ _ = η⟩ := (fac D hd).surjective η
  have h₁ : a ≫ b = 𝟙 D :=
    (uni D hd).injective ((Category.assoc _ _ _).symm.trans (by rw [ha,hb,Category.comp_id]))
  have h₂ : b ≫ a = 𝟙 Y :=
    (fac Y hy).injective ((Category.assoc _ _ _).symm.trans (by rw [hb,ha,Category.comp_id]))
  exact ⟨⟨a,b,h₁,h₂⟩,ha,fun _ he => Iso.ext ((uni Y hy).injective (he.trans ha.symm))⟩

/-- A regular first parameter and regularity of the second on every first-parameter
reduction make joint derived completion the ordinary completed algebra in degree zero. -/
theorem discrete (F : Type u) [CommRing F] [Algebra A F] (I : Ideal A) (p : A)
    (fg : (Ideal.span {p} ⊔ I).FG)
    (hI : I = ⊥ ∨ ∃ h : A, IsSMulRegular F h ∧ I = Ideal.span {h})
    (hp : ∀ n : ℕ, IsSMulRegular (F ⧸ (I ^ n • ⊤ : Submodule A F)) p) :
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let H := Ideal.span {p} ⊔ I
    let K := H.map (algebraMap A F)
    let X := S.obj (ModuleCat.of A F)
    ∃! e : (completionFunctor H fg).obj X ≅ S.obj (ModuleCat.of A (AdicCompletion K F)),
      (completionUnit H fg).app X ≫ e.hom =
        S.map (ModuleCat.ofHom ((AdicCompletion.of K F).restrictScalars A)) := by
  intro S H K X
  have hc : IsAdicComplete H (AdicCompletion K F) :=
    (IsAdicComplete.map_algebraMap_iff (S := F) H _).mp
      (AdicCompletion.isAdicComplete (fg.map (algebraMap A F)))
  apply realize H fg _ (single_adic H _ hc)
  intro Y hY
  let e := AdicCompletion.mapAlgebraMapLinearEquiv H F F
  let f := S.mapIso e.toModuleIso
  have he : Function.Bijective (fun g : S.obj (ModuleCat.of A (AdicCompletion K F)) ⟶ Y =>
      S.map e.toModuleIso.hom ≫ g) :=
    ⟨fun _ _ a => (cancel_epi f.hom).mp a, fun g => ⟨f.inv ≫ g, f.hom_inv_id_assoc _⟩⟩
  have hu : ModuleCat.ofHom ((AdicCompletion.of K F).restrictScalars A) =
      ModuleCat.ofHom (AdicCompletion.of H F) ≫ e.toModuleIso.hom :=
    ModuleCat.hom_ext (LinearMap.ext fun x =>
      (AdicCompletion.mapAlgebraMapLinearEquiv_of H F F x).symm)
  rw [hu,S.map_comp]
  simp only [Category.assoc]
  exact (joint F I p hI hp Y hY).comp he

end Masullo.ADIV.AllOrders.AdamsCompletion
