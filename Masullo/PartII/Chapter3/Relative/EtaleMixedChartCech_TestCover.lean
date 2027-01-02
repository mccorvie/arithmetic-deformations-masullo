module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_TestCone
public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Cover

/-!
# Pulling the chosen cover back to each affine test

The square of ambient charts identifies the open at a face and its
underlying set, even for tests that are only étale over the source.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open DividedPowers Crystalline
open CategoryTheory Limits AlgebraicGeometry ChartIntersection SpecialDiagonal SmoothLift
open Masullo.PartII.Chapter2 (Chart)

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} {C : Chart g}
  [Smooth g] [Smooth f] {n : ℕ+}
  {W V P Q : Chart (fibreStructure f C)}

variable [IsProper f] {b : ℕ} (s : ChartSection C b n)
  (W : Chart (fibreStructure f C)) {ι : Type u}

local notation "B(" Z ")" => chartAmbient (MixedChart.mk C Z) b n s
local notation "pr(" Z ")" => NatTrans.app (ChartIntersection.p Z) W

/-- The ambient ring of an intersection represents an open in the test. -/
theorem test_open (V : Chart (fibreStructure f C)) [IsOpenImmersion V.U.hom] :
    IsOpenImmersion (restriction s pr(V)) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (intersection_isPullback s V W).flip (ambient_open s V)

/-- This open is exactly the inverse image of the labelled open in the source. -/
theorem test_range (V : Chart (fibreStructure f C)) :
    Set.range (restriction s pr(V)) =
      (ambientChart ⟨C, W⟩ s ≫ ambientToSource f s) ⁻¹' Set.range V.U.hom := by
  let h := intersection_isPullback s V W
  rw [← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr h.isoPullback.hom.surjective, Set.image_univ,
    Scheme.Pullback.range_fst, ambient_range]
  rfl

variable (Z : {I : Finset ι // I.Nonempty} ⥤ Chart (fibreStructure f C))

/-- The given augmented diagram computes sections over each test in each degree. -/
theorem computes_faces [Finite ι] (k : ℕ)
    (U : ι → (pullback f C.U.hom).Opens) (hc : (⨆ i, U i) = ⊤)
    (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) :
    Computes (testCone s k (first.{u,u,u} Z h) W) := by
  let a := ambientChart ⟨C, W⟩ s ≫ ambientToSource f s
  let V : ι → Set (PrimeSpectrum B(W)) := fun i ↦ a ⁻¹' SetLike.coe (U i)
  refine test_computes s k _ W V (fun i ↦ (U i).isOpen.preimage a.continuous) ?_
    (fun j ↦ test_open s W (Z.obj j)) ?_
  · intro x
    have hx : a x ∈ (⨆ i, U i) := by rw [hc]; exact Set.mem_univ _
    exact TopologicalSpace.Opens.mem_iSup.mp hx
  · intro j
    refine (test_range s W (Z.obj j)).trans ?_
    rw [hr, Set.preimage_iInter]
    exact congrArg Set.iInter (funext fun i ↦ Set.preimage_iInter)

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
