module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Spaces
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmallSections_Natural
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmallSections_Diagram

/-!
# The ordinary chart diagram as a diagram of sections
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open DividedPowers Crystalline
open CategoryTheory Limits AlgebraicGeometry ChartIntersection SpecialDiagonal SmoothLift
open Masullo.PartII.Chapter2 (Chart)
open DerivedCategory DiagramRoof PerfectTower SmallSections
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram
attribute [local instance] ambientScheme_proper ambientScheme_smooth

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} {C : Chart g}
  [Smooth g] [Smooth f] {n : ℕ+}
  {ι : Type u} (Z : {I : Finset ι // I.Nonempty} ⥤ Chart (fibreStructure f C))
  (a : SimplexCategory) (s : ChartSection C a.len n)
  (U : ι → (pullback f C.U.hom).Opens)

local notation "Fcs" => {I : Finset ι // I.Nonempty}
local notation "space" => ambientScheme f s
local notation "proj" => (ambientToBase f s : space ⟶ Spec (CommRingCat.of (levelRing C a n)))
local notation "M(" j ")" => MixedChart.mk C (Functor.obj Z j)
local notation "v(" j ")" => ambientChart M(j) s
local notation "b(" j ")" => CommRingCat.ofHom (R := levelRing C a n) (DPMorphism.toRingHom
  (chartAmbientStructure M(j) (SimplexCategory.len a) n s))

attribute [local instance 2000] SmallSections.abelianSheaf SmallSections.enoughSheaf

local notation "P" => FullComparison.ordinary f C a n s
local notation "Uj(" j ")" => Opposite.unop (Functor.obj (opens a s U) j)

/-- On one chart the coordinate ring presents the sections over the image. -/
@[expose] def chartSections (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) (j : Fcs) :
    (P).obj (Z.obj j) ≅ openComplex proj Uj(j) :=
  haveI : IsOpenImmersion v(j) := ambient_open s (Z.obj j)
  chartIso proj (opens_affine Z a s U h hr j) b(j) v(j) (opens_range Z a s U hr j)
    (ambientChart_base _ _)

/-- Naturality of the prescribed ordinary chart maps. -/
theorem chartSections_natural (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i)))
    {i j : Fcs} (t : i ⟶ j) (k : ℕ) :
    ((P).map (Z.map t)).f k ≫ (chartSections Z a s U h hr j).hom.f k =
      (chartSections Z a s U h hr i).hom.f k ≫
        ((diagram (coeff proj) (opens a s U)).obj ((proj).deRhamComplex.X k)).map t := by
  have : IsOpenImmersion v(i) := ambient_open s (Z.obj i)
  have : IsOpenImmersion v(j) := ambient_open s (Z.obj j)
  exact chart_natural proj (opens_affine Z a s U h hr i) b(i) b(j)
    v(i) (opens_range Z a s U hr i) v(j) (opens_range Z a s U hr j)
    (opens_affine Z a s U h hr j) ((opens a s U).map t).unop.le
    (ambientChart_base _ _) (ambientChart_base _ _)
    (CommRingCat.ofHom (chartAmbientLocal C a.len n s (Z.map t)).toRingHom)
    (restriction_chart s (Z.map t)) k _ (fibre_word a s k (Z.map t))

/-- The comparison on the full finite diagram, before integer extension. -/
@[expose] def finiteDiagramIso (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) :
    VerticalTotal.degreewise.obj (Z ⋙ P) ≅
      ((diagram (coeff proj) (opens a s U)).mapHomologicalComplex (.up ℕ)).obj
        (proj).deRhamComplex :=
  HomologicalComplex.Hom.isoOfComponents (fun k ↦ NatIso.ofComponents
    (fun j ↦ (HomologicalComplex.eval _ _ k).mapIso (chartSections Z a s U h hr j))
    (fun t ↦ chartSections_natural Z a s U h hr t k))
    (fun i j _ ↦ NatTrans.ext (funext fun x ↦ (chartSections Z a s U h hr x).hom.comm i j))

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
