module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ConstantTransfer

/-!
# Comparing two choices of transfer on a resolution

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The two natural transformations need only be invertible on the
chosen resolution. Naturality for scalar multiplication forces the
resulting change of target to respect the larger coefficient ring.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus ConstantsArrow TiltedCech

attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "Δ(" C ")" => (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)


/-- Compare the two arrows at X by taking their ratio at J. -/
theorem transfer_change {A B E : Type*} [Category* A] [Category* B] [Category* E]
    [Preadditive A] [Preadditive B] (S : Type*) [CommRing S] [Linear S A] [Linear S B]
    (T : A ⥤ E) (V : A ⥤ B) [V.Additive] [V.Linear S] (W : B ⥤ E)
    (α β : T ⟶ V ⋙ W) {X J : A} (j : X ⟶ J)
    [IsIso (V.map j)] [IsIso (α.app J)] [IsIso (β.app J)] :
    ∃ z : W.obj (V.obj X) ≅ W.obj (V.obj X), α.app X ≫ z.hom = β.app X ∧
      ∀ r : S, W.map (r • 𝟙 (V.obj X)) ≫ z.hom =
        z.hom ≫ W.map (r • 𝟙 (V.obj X)) := by
  let a := asIso (α.app J)
  let b := asIso (β.app J)
  let e := W.mapIso (asIso (V.map j))
  let u := a.symm ≪≫ b
  have he (r : S) : W.map (r • 𝟙 (V.obj X)) ≫ e.hom =
      e.hom ≫ W.map (r • 𝟙 (V.obj J)) := by
    change W.map _ ≫ W.map (V.map j) = W.map (V.map j) ≫ W.map _
    rw [← W.map_comp, ← W.map_comp, Linear.comp_smul, Linear.smul_comp,
      Category.comp_id, Category.id_comp]
  have hu (r : S) : W.map (r • 𝟙 (V.obj J)) ≫ u.hom =
      u.hom ≫ W.map (r • 𝟙 (V.obj J)) := by
    have hα := α.naturality (r • 𝟙 J)
    have hβ := β.naturality (r • 𝟙 J)
    rw [Functor.comp_map, V.map_smul, V.map_id] at hα hβ
    apply (cancel_epi a.hom).mp
    change a.hom ≫ _ ≫ a.inv ≫ b.hom = a.hom ≫ (a.inv ≫ b.hom) ≫ _
    have hα' : a.hom ≫ W.map (r • 𝟙 (V.obj J)) = T.map (r • 𝟙 J) ≫ a.hom := hα.symm
    rw [← Category.assoc, hα', Category.assoc, a.hom_inv_id_assoc, Category.assoc,
      a.hom_inv_id_assoc]
    exact hβ
  refine ⟨e ≪≫ u ≪≫ e.symm, ?_, ?_⟩
  · have hα : α.app X ≫ e.hom = T.map j ≫ a.hom := (α.naturality j).symm
    have hβ : β.app X ≫ e.hom = T.map j ≫ b.hom := (β.naturality j).symm
    change α.app X ≫ e.hom ≫ (a.inv ≫ b.hom) ≫ e.inv = _
    rw [← Category.assoc, hα, Category.assoc, Category.assoc, a.hom_inv_id_assoc,
      ← Category.assoc, ← hβ, Category.assoc, e.hom_inv_id]
    exact Category.comp_id _
  · intro r
    change _ ≫ e.hom ≫ u.hom ≫ e.inv = (e.hom ≫ u.hom ≫ e.inv) ≫ _
    have hi : W.map (r • 𝟙 (V.obj J)) ≫ e.inv = e.inv ≫ W.map (r • 𝟙 (V.obj X)) := by
      apply (cancel_mono e.hom).mp
      rw [Category.assoc, e.inv_hom_id, Category.comp_id, Category.assoc, he, e.inv_hom_id_assoc]
    rw [← Category.assoc, he, Category.assoc, ← Category.assoc _ u.hom, hu,
      Category.assoc, Category.assoc, Category.assoc, hi]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
