module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Resolution
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Intersections as the fibres of an indexing functor
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.CrisRoof

open CategoryTheory Limits Crystalline Opposite AlgebraicGeometry AffineCris
open scoped TensorProduct

universe u

variable {A : DividedPowerRing.{u}} {S : CrisBase A}
variable {X : Scheme.{u}} {ι : Type u} {g : X ⟶ Spec (CommRingCat.of A)}
  {U : ι → X.Opens}
variable {J : Type u} [PartialOrder J]

/-- A family of affine opens indexed by a poset. The label of a thickening
is the largest intersection index through which its closed part factors. -/
structure Atlas (g : X ⟶ Spec (CommRingCat.of A)) (U : ι → X.Opens) (J : Type u) [PartialOrder J] where
  atOpen : J → Window g U
  label : (Object g U)ᵒᵖ ⥤ J
  le_iff (j : J) (P : Object g U) :
    j ≤ label.obj (op P) ↔ Set.range P.window.j ⊆ Set.range (atOpen j).j

namespace Atlas

variable (D : Atlas g U J) (j : J)

/-- The affine site of an intersection maps to the indexing comma category. -/
@[expose] def fibre : (AffineCris (D.atOpen j).base)ᵒᵖ ⥤ StructuredArrow j D.label where
  obj T := StructuredArrow.mk (Y := (D.atOpen j).embed.op.obj T)
    (homOfLE ((D.le_iff _ _).mpr ((D.atOpen j).inside T.unop)))
  map f := StructuredArrow.homMk ((D.atOpen j).embed.op.map f) (Subsingleton.elim _ _)
  map_id _ := StructuredArrow.hom_ext _ _ rfl
  map_comp _ _ := StructuredArrow.hom_ext _ _ rfl

instance instFibreFull : (D.fibre j).Full where
  map_surjective f := ⟨(D.atOpen j).embed.op.preimage f.right,
    StructuredArrow.hom_ext _ _ ((D.atOpen j).embed.op.map_preimage _)⟩

instance instFibreFaithful : (D.fibre j).Faithful where
  map_injective h := (D.atOpen j).embed.op.map_injective (congrArg (·.right) h)

instance instFibreEssSurj : (D.fibre j).EssSurj where
  mem_essImage T := by
    let W := D.atOpen j
    have h : Set.range T.right.unop.window.j ⊆ Set.range W.j :=
      (D.le_iff j T.right.unop).mp (leOfHom T.hom)
    exact ⟨op (W.restrict T.right.unop h),
      ⟨StructuredArrow.isoMk (W.restrictionIso T.right.unop h).symm.op (Subsingleton.elim _ _)⟩⟩

instance instFibreEquivalence : (D.fibre j).IsEquivalence where

end Atlas

end Masullo.PartII.Chapter3.EtaleMixed.CrisRoof
