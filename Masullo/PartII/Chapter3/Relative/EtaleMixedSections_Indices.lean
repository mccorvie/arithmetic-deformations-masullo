module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSections_Augmentation
public import Masullo.PartII.Chapter3.Relative.EtaleMixedNormalizedChange_Cochains
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDerivedDoubleLimit_Orders

/-!
# The enlarged comparison over all fibre charts and simplices
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.Sections

open AlgebraicGeometry CategoryTheory Limits
open Masullo.PartII.Chapter2 (Chart chartScalars)
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}
  {M L T : MixedChart g f}

open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
open DerivedCategory DiagramRoof
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] instHasLimitsModule
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)
    {K : Type (u + 1)} [Category.{u} K] [EssentiallySmall.{u} K]
    (w : K ⥤ MixedChart g f × SimplexCategory)

/-- The enlarged mixed levels with base simplices last, for any diagram of
pairs of charts and fibre simplices. -/
@[expose] def presentations : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A :=
  Functor.prod (Functor.uncurry.obj (w ⋙ rows g f)) (𝟭 _) ⋙ frameLevels N k

/-- Interchanging the remaining indices with order limits. -/
@[expose] def readLevels :
    completedLevels (presentations N k w) ≅
      (w ⋙ rows g f) ⋙ (Functor.whiskeringRight _ _ _).obj (coefficients N k) := by
  let F := w ⋙ rows g f
  let e := Functor.curryObjProdComp (Functor.uncurry.obj F) (𝟭 _) (levelModules (frameLevels N k))
  exact Functor.curry.mapIso (Functor.isoWhiskerRight e lim) ≪≫
    (Functor.isoWhiskerRight (Functor.currying.unitIso.app F)
      ((Functor.whiskeringRight _ _ _).obj (coefficients N k))).symm

/-- The original normalized cochains in a agree with the alternating model
used for the extra codegeneracy. -/
@[expose] def normalizedIso :
    sections (cechDiagram (presentations N k w)) ≅
      sections (plus (w ⋙ mixed g f (coefficients N k))) :=
  let e := Functor.isoWhiskerRight (readLevels N k w)
    (AlgebraicTopology.alternatingCofaceMapComplex _)
  DiagramRoof.compare (NormalizedChange.inclusionPlus (presentations N k w))
    (NormalizedChange.inclusionPlus_quasiIso _) ≪≫
      DiagramRoof.iso e.hom (fun i ↦ by infer_instance)

/-- Paper: Complete II.3.5.2.3, p. 191. The actual augmentation remains
an isomorphism after deriving the limit in the remaining variables. -/
@[expose] def atIndices :
    sections (plus (w ⋙ source g f (coefficients N k))) ≅
      sections (cechDiagram (presentations N k w)) :=
  DiagramRoof.iso (Functor.whiskerLeft w (augmentation g f (coefficients N k)))
    (fun i ↦ augmentation_quasiIso g f (coefficients N k) (w.obj i)) ≪≫
    (normalizedIso N k w).symm

/-- The base augmentation for a fixed chart, with all fibre charts and
all fibre simplices still present. -/
@[expose] def overChart (f : X ⟶ Y) (C : Chart g) :=
  letI := DoubleLimit.essentiallySmall_orders (Chart (fibreStructure f C)) SimplexCategory
  atIndices N k (Functor.prod (fibreInclusion f C) (𝟭 SimplexCategory))

end Masullo.PartII.Chapter3.EtaleMixed.Sections
