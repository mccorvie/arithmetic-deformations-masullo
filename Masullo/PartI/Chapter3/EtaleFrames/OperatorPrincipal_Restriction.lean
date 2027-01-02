module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPrincipal_Chart

/-!
# Unique restriction maps on framed principal opens

Paper: Complete I.3.5.3.1, pp. 102–103. The uniqueness statement over the base yields strict
compatibility with composites and identities.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory
open scoped Classical
open VerySmallFrame

open Masullo.Foundations.ChartSite

variable {R S T : smoothZ.FullSubcategory}

namespace Piece
variable {X : Piece R} {Y : Piece S} {Z : Piece T} {f : R ⟶ S} {g : S ⟶ T}

namespace Over

/-- The unique map on the localized rings. -/
@[expose] def map (h : Over f X Y) : X.ring ⟶ Y.ring := h.choose

theorem square (h : Over f X Y) : X.base ≫ h.map = f ≫ Y.base := h.choose_spec.1

theorem images (h : Over f X Y) : IntegralImages h.map X.frame Y.frame := h.choose_spec.2

theorem comp (h : Over f X Y) (k : Over g Y Z) : Over (f ≫ g) X Z := by
  refine ⟨h.map ≫ k.map, ?_, IntegralImages.comp _ _ _ _ _ h.images k.images⟩
  rw [← Category.assoc, h.square, Category.assoc f Y.base, k.square, Category.assoc]

theorem map_comp (h : Over f X Y) (k : Over g Y Z) :
    (h.comp k).map = h.map ≫ k.map := by
  apply X.cancel
  rw [square, ← Category.assoc X.base, h.square, Category.assoc f Y.base, k.square, Category.assoc]

theorem after {Y' : Piece S} (h : Over f X Y) (k : Over (𝟙 S) Y Y') :
    Over f X Y' := (Category.comp_id f) ▸ h.comp k

theorem before {X' : Piece R} (h : Over (𝟙 R) X' X) (k : Over f X Y) :
    Over f X' Y := (Category.id_comp f) ▸ h.comp k

end Over

theorem map_ident (X : Piece R) : X.ident.map = 𝟙 X.ring := by
  apply X.cancel
  rw [Over.square, Category.id_comp, Category.comp_id]

end Piece

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
