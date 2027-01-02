module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_TestTerms
public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Adjoin

/-!
# Descent of the individual terms on a fixed affine test

Work over the ambient coordinate ring of the test. Every term computes
its derived limit over a finite diagram of opens whose images are the
prescribed intersections of members of a cover.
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

variable {b : ℕ} (s : ChartSection C b n) (k : ℕ)

local notation "Charts" => Chart (fibreStructure f C)
local notation "Dn" => truncation (baseEnvelope C b) n
local notation "B(" Z ")" => chartAmbient (MixedChart.mk C Z) b n s
local notation "res(" t ")" => DPMorphism.toRingHom (chartAmbientLocal C b n s t)
local notation "str(" Z ")" => DPMorphism.toRingHom (chartAmbientStructure (MixedChart.mk C Z) b n s)
local notation "leg(" a "," x "," j ")" => NatTrans.app a (x, j)

section Cone

variable {J : Type u} [SmallCategory J]
  {H : Chart (fibreStructure f C) × J ⥤ Chart (fibreStructure f C)}
  (α : CategoryTheory.Prod.fst (Chart (fibreStructure f C)) J ⟶ H)
  (W : Chart (fibreStructure f C))

/-- Compatibility of the restriction maps with arrows of the face category. -/
theorem leg_comm {i j : J} (t : i ⟶ j) :
    leg(α,W,i) ≫ H.map (Prod.mkHom (𝟙 W) t) = leg(α,W,j) :=
  (α.naturality (Prod.mkHom (𝟙 W) t)).symm.trans (Category.id_comp _)

/-- The diagram of restrictions in degree k, linear over the test. -/
@[expose] def testDiagram : J ⥤ ModuleCat.{u} B(W) where
  obj j := testTerm s k leg(α,W,j)
  map t := testMap s k _ _ _ (leg_comm α W t)
  map_id j := testMap_id s k _ _ _ (H.map_id _)
  map_comp t u := testMap_comp s k _ _ _ _ _ _ _ _ _ (by
    rw [← H.map_comp]
    exact congrArg H.map (Prod.ext (Category.id_comp _) rfl))

/-- The augmentation in degree k from the full affine test. -/
@[expose] def testCone : Cone (testDiagram s k α W) where
  pt := testTerm s k (𝟙 W)
  π :=
    { app := fun j ↦ testMap s k (𝟙 W) leg(α,W,j) leg(α,W,j) (Category.id_comp _)
      naturality := fun i j t ↦ (Category.id_comp _).trans
        (testMap_comp s k (𝟙 W) leg(α,W,i) leg(α,W,j) leg(α,W,i) _ leg(α,W,j)
          (Category.id_comp _) (leg_comm α W t) (Category.id_comp _) (leg_comm α W t)) }

end Cone

section Cover

variable {ι : Type u}
  {H : Chart (fibreStructure f C) × {I : Finset ι // I.Nonempty} ⥤ Chart (fibreStructure f C)}
  (α : CategoryTheory.Prod.fst (Chart (fibreStructure f C)) {I : Finset ι // I.Nonempty} ⟶ H)
  (W : Chart (fibreStructure f C))

/-- The given cone over an affine test is split locally on that test. -/
theorem test_split (U : ι → Set (PrimeSpectrum B(W))) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) (hi : ∀ j, IsOpenImmersion (restriction s leg(α,W,j)))
    (hr : ∀ j, Set.range (restriction s leg(α,W,j)) = ⋂ i ∈ j.val, U i) :
    LocallySplit (testCone s k α W) := by
  refine split_faces _ (fun m hm ↦ ?_)
  obtain ⟨i, h⟩ := hc ⟨m, inferInstance⟩
  have : IsOpenImmersion (restriction s (𝟙 W)) := by
    have e : restriction s (𝟙 W) = 𝟙 _ := by
      unfold restriction
      rw [chartAmbientLocal_id]
      exact Spec.map_id _
    rw [e]
    infer_instance
  refine ⟨i, testMap_at_point s k (𝟙 W) leg(α,W,vertex i) leg(α,W,vertex i) (Category.id_comp _)
    m (U i) (ho i) h ?_, fun I ↦ ?_⟩
  · rw [hr]
    intro x hx
    exact Set.mem_iInter₂.mpr fun j hj ↦ (Finset.mem_singleton.mp hj).symm ▸ hx.2
  · refine testMap_at_point s k _ _ _ (leg_comm α W ((toAdjoin i).app I))
      m (U i) (ho i) h ?_
    rw [hr, hr]
    exact adjoin_mem i U I

/-- For a finite cover, the cone over any test computes the higher limit. -/
theorem test_computes [Finite ι] (U : ι → Set (PrimeSpectrum B(W))) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) (hi : ∀ j, IsOpenImmersion (restriction s leg(α,W,j)))
    (hr : ∀ j, Set.range (restriction s leg(α,W,j)) = ⋂ i ∈ j.val, U i) :
    Computes (testCone s k α W) := by
  let := Fintype.ofFinite ι
  classical
  exact computes_of_split _ (test_split s k α W U ho hc hi hr)

end Cover

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
