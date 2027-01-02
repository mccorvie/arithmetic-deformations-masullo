module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSections_Diagram
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof

/-!
# The augmentation to mixed complexes is natural after base totalization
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

open SimplexCategory AlgebraicTopology
local notation "Index" => MixedChart g f × SimplexCategory
local notation "fibre(" M "," b ")" => Functor.obj (baseFrame
  (fibreStructure f (MixedChart.base M))) (MixedChart.fibre M, b)

open VerticalTotal DiagramRoof DerivedCategory
open Masullo.Foundations.ChartSite
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] instHasLimitsModule

section

variable {V : Type*} [Category* V] [Abelian V] (F : Frame G ⥤ V)
variable (g f)

/-- The source diagonal alone, in base degree zero. -/
@[expose] def source : Index ⥤ CochainComplex V ℕ :=
  absolute g f ⋙ F ⋙ CochainComplex.single₀ V

/-- Totalize in the base variable at each pair of charts and fibre simplex. -/
@[expose] def mixed : Index ⥤ CochainComplex V ℕ :=
  rows g f ⋙ (Functor.whiskeringRight _ _ _).obj F ⋙ alternatingCofaceMapComplex V

/-- Paper: Complete II.3.5.2.3, p. 191. Only the inclusion has to be
natural in the fibre simplex. Its contracting homotopy uses slot zero. -/
@[expose] def augmentation : source g f F ⟶ mixed g f F where
  app i := (insert_quasiIso i.1 i.2 F).choose
  naturality {i j} t := by
    apply HomologicalComplex.from_single_hom_ext
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      (insert_quasiIso i.1 i.2 F).choose_spec.2, (insert_quasiIso j.1 j.2 F).choose_spec.2]
    erw [CochainComplex.single₀_map_f_zero]
    exact (F.map_comp _ _).symm.trans ((congrArg F.map
      (insert_natural t.1 t.2 ⦋0⦌)).trans (F.map_comp _ _))

theorem augmentation_quasiIso (i : Index) : QuasiIso ((augmentation g f F).app i) :=
  (insert_quasiIso i.1 i.2 F).choose_spec.1

theorem augmentation_zero (i : Index) :
    ((augmentation g f F).app i).f 0 = F.map (insert i.1 i.2 0) :=
  (insert_quasiIso i.1 i.2 F).choose_spec.2

end

variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- The actual Adams envelopes with their order limits taken in modules. -/
@[expose] def coefficients : Frame G ⥤ ModuleCat.{u} A :=
  Functor.curry.obj (levelModules (frameLevels N k)) ⋙ lim

/-- The augmentation gives a derived isomorphism of diagrams before
taking sections in the remaining variables. -/
@[expose] def augmented (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (f : X ⟶ Y) :
    Plus.Q.obj (plus (source g f (coefficients N k))) ≅
      Plus.Q.obj (plus (mixed g f (coefficients N k))) :=
  @asIso _ _ _ _ _ (show IsIso (Plus.Q.map (plusMap (augmentation g f (coefficients N k)))) from
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _
      (plusMap_quasiIso _ (augmentation_quasiIso g f (coefficients N k))))

end Masullo.PartII.Chapter3.EtaleMixed.Sections
