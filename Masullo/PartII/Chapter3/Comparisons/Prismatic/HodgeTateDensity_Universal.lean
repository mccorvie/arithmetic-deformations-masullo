module

public import Mathlib.CategoryTheory.Sites.Sheafification

/-!
# Detecting the cohomology sheaf by its universal property

Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The classes represent morphisms into any sheaf by precomposition with the canonical map.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory

variable {C D A : Type*} [Category* C] [Category* D] [Category* A]
  {K : GrothendieckTopology D} {P : Dᵒᵖ ⥤ A} {S T : Sheaf K A}

/-- The universal property of a presheaf map whose transpose is
invertible. In particular, two sheaf maps agreeing on classes agree. -/
theorem classes_universal [HasWeakSheafify K A] (v : P ⟶ T.obj)
    (hv : IsIso (((sheafificationAdjunction K A).homEquiv _ _).symm v)) (Y : Sheaf K A) :
    Function.Bijective (fun a : T ⟶ Y => v ≫ a.hom) := by
  let h := (sheafificationAdjunction K A).homEquiv P T
  let t := asIso (h.symm v)
  let e : (T ⟶ Y) ≃ (P ⟶ Y.obj) :=
    (Iso.homCongr t.symm (Iso.refl Y)).trans ((sheafificationAdjunction K A).homEquiv _ Y)
  have he (a : T ⟶ Y) : e a = v ≫ a.hom := by
    change ((sheafificationAdjunction K A).homEquiv _ Y) (h.symm v ≫ a ≫ 𝟙 _) = _
    rw [Category.comp_id, Adjunction.homEquiv_naturality_right]
    exact congrArg (· ≫ a.hom) (h.apply_symm_apply v)
  exact (funext he : (⇑e) = _ ) ▸ e.bijective

end Masullo.ADIV.PrimeComparison.HodgeTateChart
