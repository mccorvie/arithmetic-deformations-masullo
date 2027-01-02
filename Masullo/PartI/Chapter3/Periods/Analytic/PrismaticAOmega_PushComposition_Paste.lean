module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Pasting mates through a sheafified endofunctor

Paper: Complete, Theorem I.3.5.3.1, p. 102. Direct images act on sections by reindexing. If the
reindexings and an endofunctor of diagrams are compatible with composition, then so are the
induced comparisons after sheafification. The argument is formal and is isolated here.
-/

public section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open CategoryTheory

section

variable {D₁ D₂ D₃ P₁ P₂ P₃ : Type*} [Category* D₁] [Category* D₂] [Category* D₃]
    [Category* P₁] [Category* P₂] [Category* P₃]
    {F₁ : P₁ ⥤ D₁} {T₁ : D₁ ⥤ P₁} {F₂ : P₂ ⥤ D₂} {T₂ : D₂ ⥤ P₂} {F₃ : P₃ ⥤ D₃} {T₃ : D₃ ⥤ P₃}
    (j₁ : F₁ ⊣ T₁) (j₂ : F₂ ⊣ T₂) (j₃ : F₃ ⊣ T₃)
    {U : D₂ ⥤ D₁} {V : D₃ ⥤ D₂} {W : D₃ ⥤ D₁} {Ru : P₂ ⥤ P₁} {Rv : P₃ ⥤ P₂} {Rw : P₃ ⥤ P₁}
    (au : U ⋙ T₁ ≅ T₂ ⋙ Ru) (av : V ⋙ T₂ ≅ T₃ ⋙ Rv) (aw : W ⋙ T₁ ≅ T₃ ⋙ Rw)
    (t : W ⟶ V ⋙ U) (r : Rw ⟶ Rv ⋙ Ru)

/-- The mate of the comparison of direct images with sections. -/
@[expose] def mate : Ru ⋙ F₁ ⟶ F₂ ⋙ U :=
  (mateEquiv (G := Ru) (H := U) j₂ j₁).symm au.inv

/-- The adjoint equation determining the mate. -/
theorem mate_unit (X : P₂) :
    j₁.unit.app (Ru.obj X) ≫ T₁.map ((mate j₁ j₂ au).app X) =
      Ru.map (j₂.unit.app X) ≫ au.inv.app (F₂.obj X) :=
  (unit_mateEquiv_symm (G := Ru) (H := U) j₂ j₁ au.inv X).symm

/-- Mates of comparisons with sections compose. -/
theorem mate_comp
    (hA : ∀ X, aw.hom.app X ≫ r.app (T₃.obj X) =
      T₁.map (t.app X) ≫ au.hom.app (V.obj X) ≫ Ru.map (av.hom.app X)) (X : P₃) :
    F₁.map (r.app X) ≫ (mate j₁ j₂ au).app (Rv.obj X) ≫ U.map ((mate j₂ j₃ av).app X) =
      (mate j₁ j₃ aw).app X ≫ t.app (F₃.obj X) := by
  have hi : aw.inv.app (F₃.obj X) ≫ T₁.map (t.app (F₃.obj X)) =
      r.app (T₃.obj (F₃.obj X)) ≫ Ru.map (av.inv.app (F₃.obj X)) ≫
        au.inv.app (V.obj (F₃.obj X)) := by
    have h := hA (F₃.obj X)
    have h₁ := aw.inv_hom_id_app (F₃.obj X)
    have h₂ := av.hom_inv_id_app (F₃.obj X)
    have h₃ := au.hom_inv_id_app (V.obj (F₃.obj X))
    dsimp only [Functor.comp_obj] at h h₁ h₂ h₃ ⊢
    calc _ = aw.inv.app (F₃.obj X) ≫ (T₁.map (t.app (F₃.obj X)) ≫
          au.hom.app (V.obj (F₃.obj X)) ≫ Ru.map (av.hom.app (F₃.obj X))) ≫
            Ru.map (av.inv.app (F₃.obj X)) ≫ au.inv.app (V.obj (F₃.obj X)) := by
          simp only [Category.assoc]
          rw [← Functor.map_comp_assoc, h₂, CategoryTheory.Functor.map_id, Category.id_comp, h₃]
          exact congrArg _ (Category.comp_id _).symm
      _ = _ := by rw [← h, Category.assoc, reassoc_of% h₁]
  apply (j₁.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have hu := mate_unit j₁ j₂ au (Rv.obj X)
  have hv := mate_unit j₂ j₃ av X
  have hw := mate_unit j₁ j₃ aw X
  have n₁ := j₁.unit.naturality (r.app X)
  have n₂ := au.inv.naturality ((mate j₂ j₃ av).app X)
  have n₃ := r.naturality (j₃.unit.app X)
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at n₁ n₂ n₃ ⊢
  simp only [Functor.map_comp]
  rw [← reassoc_of% n₁, reassoc_of% hu, ← n₂, ← Functor.map_comp_assoc Ru, hv, reassoc_of% hw, hi,
    reassoc_of% n₃, Functor.map_comp, Category.assoc]

variable {E₁ : P₁ ⥤ P₁} {E₂ : P₂ ⥤ P₂} {E₃ : P₃ ⥤ P₃}
    (bu : Ru ⋙ E₁ ≅ E₂ ⋙ Ru) (bv : Rv ⋙ E₂ ≅ E₃ ⋙ Rv) (bw : Rw ⋙ E₁ ≅ E₃ ⋙ Rw)

/-- The value on one object of the comparison of a sheafified endofunctor with direct image. -/
@[expose] def pushAt (X : D₂) : F₁.obj (E₁.obj (T₁.obj (U.obj X))) ⟶
    U.obj (F₂.obj (E₂.obj (T₂.obj X))) :=
  F₁.map (E₁.map (au.hom.app X) ≫ bu.hom.app (T₂.obj X)) ≫
    (mate j₁ j₂ au).app (E₂.obj (T₂.obj X))

/-- The sheafified comparisons compose when their two ingredients do. -/
theorem pushAt_comp
    (hA : ∀ X, aw.hom.app X ≫ r.app (T₃.obj X) =
      T₁.map (t.app X) ≫ au.hom.app (V.obj X) ≫ Ru.map (av.hom.app X))
    (hB : ∀ X, bw.hom.app X ≫ r.app (E₃.obj X) =
      E₁.map (r.app X) ≫ bu.hom.app (Rv.obj X) ≫ Ru.map (bv.hom.app X)) (X : D₃) :
    pushAt j₁ j₃ aw bw X ≫ t.app (F₃.obj (E₃.obj (T₃.obj X))) =
      F₁.map (E₁.map (T₁.map (t.app X))) ≫ pushAt j₁ j₂ au bu (V.obj X) ≫
        U.map (pushAt j₂ j₃ av bv X) := by
  have hC := mate_comp j₁ j₂ j₃ au av aw t r hA (E₃.obj (T₃.obj X))
  have n₁ := (mate j₁ j₂ au).naturality (E₂.map (av.hom.app X) ≫ bv.hom.app (T₃.obj X))
  have n₂ := bu.hom.naturality (av.hom.app X)
  dsimp only [Functor.comp_obj, Functor.comp_map] at n₁ n₂ hC
  dsimp only [pushAt, Functor.comp_obj]
  rw [Category.assoc, ← hC, U.map_comp, Category.assoc, ← reassoc_of% n₁]
  simp only [← Functor.map_comp_assoc, Category.assoc]
  congr 2
  rw [hB, ← Functor.map_comp_assoc E₁, hA]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% n₂]

end

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
