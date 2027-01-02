module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Vertices
public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Lift

/-!
# Crystalline global sections from the simultaneous presentation nerves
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

attribute [local instance] ModuleCat.hasLimitsOfShape
local notation "upN" => ComplexShape.up ℕ

local notation "Idx" => SimplexCategory × ℕᵒᵖ

variable (I : InjectiveResolution (structureSheaf g U))

open DerivedCategory VerticalTotal DiagramRoof HomologicalComplex
attribute [local instance] HasDerivedCategory.standard

namespace Atlas

variable (D : Atlas g U J) (N : J ⥤ Idx ⥤ (Object g U)ᵒᵖ)

/-- A presented diagram lies over its prescribed windows. -/
theorem over_label (hn : ∀ j, D.Presented j (N.obj j)) (j : J) (i : Idx) :
    j ≤ D.label.obj ((N.obj j).obj i) := by
  obtain ⟨_, P, h⟩ := hn j
  rw [h]
  exact (D.le_iff _ _).mpr ((D.atOpen j).inside _)

/-- The two edges of the crystalline double complex, localized in the
category of diagrams, before taking any limit. -/
@[expose] def edgesIso (hn : ∀ j, D.Presented j (N.obj j)) :
    Plus.Q.obj (extendPlus (degreewise.obj (N ⋙ functions g U))) ≅
      Plus.Q.obj (extendPlus (D.chartComplex I)) :=
  let h := D.over_label N hn
  diagramIso (Functor.whiskerLeft N (coefficient I))
    (fun j ↦ (D.both_edges I j _ (h j) (hn j)).1) ≪≫
  (diagramIso (D.sectionsEdge I N h)
    (fun j ↦ (D.both_edges I j _ (h j) (hn j)).2)).symm

end Atlas

/-- Paper: Complete II.3.5.2.2, p. 189. Sections of the structure sheaf
on the affine crystalline basis computed using a global injective resolution. -/
@[expose] def crystallineSections : Plus (ModuleCat.{u+1} A) :=
  Plus.Q.obj (extendPlus (((sheafToPresheaf _ _ ⋙ lim).mapHomologicalComplex upN).obj I.cocomplex))

namespace Atlas

variable (D : Atlas g U J) (N : J ⥤ Idx ⥤ (Object g U)ᵒᵖ)

/-- Paper: GB Proposition 5.2.1, p. 28, applied over a cover. The small
diagram of alternating complexes computes the global sections of the
structure sheaf, compatibly with the specified change of universe. -/
@[expose] def sectionsComparison (hn : ∀ j, D.Presented j (N.obj j))
    (K : J ⥤ CochainComplex (ModuleCat.{u} A) ℕ)
    (e : K ⋙ (ModuleCat.uliftFunctor.{u+1} A).mapHomologicalComplex upN ≅
      N ⋙ functions g U) :
    (ModuleCat.uliftFunctor.{u+1} A).mapDerivedCategoryPlus.obj (sections (plus K)) ≅
      crystallineSections I :=
  liftLimit K (D.chartComplex I) (D.chartComplex_injective I)
    (diagramIso e.hom (fun j ↦ inferInstance) ≪≫ D.edgesIso I N hn) ≪≫
  Plus.Q.mapIso (ObjectProperty.isoMk _
    ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso (D.globalIso I)))

end Atlas

end Masullo.PartII.Chapter3.EtaleMixed.CrisRoof
