module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Comparison
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmallSections_Intersections

/-!
# Affine images of labelled intersections on the actual smooth lift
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
local notation "proj" => ambientToBase f s
local notation "M(" j ")" => MixedChart.mk C (Functor.obj Z j)
local notation "v(" j ")" => ambientChart M(j) s
local notation "b(" j ")" => CommRingCat.ofHom (DPMorphism.toRingHom
  (chartAmbientStructure M(j) (SimplexCategory.len a) n s))

/-- Pull the intersection diagram back from the source fibre. -/
@[expose] def opens : Fcs ⥤ ((space).Opens)ᵒᵖ :=
  faces (fun i ↦ ambientToSource f s ⁻¹ᵁ U i)

theorem opens_cover (hc : (⨆ i, U i) = ⊤) :
    (⨆ i, ((opens a s U).obj i).unop) = ⊤ := by
  refine faces_cover (fun i ↦ ambientToSource f s ⁻¹ᵁ U i) (top_unique fun x _ ↦ ?_)
  have hx : ambientToSource f s x ∈ (⨆ i, U i) := by rw [hc]; exact Set.mem_univ _
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩

theorem opens_range
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) (j : Fcs) :
    Set.range v(j) = (((opens a s U).obj j).unop : Set (space)) := by
  rw [ambient_range, hr]
  ext x
  refine Iff.trans ?_ (mem_face _ j x).symm
  simp only [Set.mem_preimage, Set.mem_iInter, SetLike.mem_coe]
  rfl

theorem opens_affine
    (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) (j : Fcs) :
    IsAffineOpen ((opens a s U).obj j).unop := by
  have : IsOpenImmersion v(j) := ambient_open s (Z.obj j)
  have e : (v(j)).opensRange = ((opens a s U).obj j).unop := SetLike.ext' (opens_range Z a s U hr j)
  rw [← e]
  exact isAffineOpen_opensRange _

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
