module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Labels

/-!
# Cartesian changes on every face of a finite affine cover
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof

open CategoryTheory Limits AlgebraicGeometry
open Masullo.PartII.Chapter2 SpecialDiagonal SmoothLift ChartIntersection

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} {C D : Chart g}
  {W : Chart (fibreStructure f C)} {T : Chart (fibreStructure f D)}

open ChartCech
local notation "Faces(" I ")" => {s : Finset I // Finset.Nonempty s}

/-- The mixed arrow specified by an arrow to the transported chart. -/
@[expose] def mixed (t : C ⟶ D) (τ : W ⟶ (transport f t).obj T) :
    (fibreInclusion f C).obj W ⟶ (fibreInclusion f D).obj T where
  base := t
  pull := τ.base.left.unop
  w := base_w τ
  labels := τ.labels

theorem mixed_factor (t : C ⟶ D) (τ : W ⟶ (transport f t).obj T) :
    (fibreInclusion f C).map τ ≫ (transportLift f t).app T = mixed t τ :=
  MixedChart.hom_ext (Category.id_comp _) (Category.comp_id _)

variable {ι : Type u}

theorem mixed_cartesian (t : C ⟶ D) (τ : W ⟶ (transport f t).obj T)
    [IsOpenImmersion W.U.hom] [IsOpenImmersion T.U.hom]
    (h : Set.range T.U.hom = (fibreSourceMap f t) ⁻¹' Set.range W.U.hom) :
    IsPullback (Spec.map (mixed t τ).pull) T.U.hom W.U.hom (fibreSourceMap f t) := by
  refine IsOpenImmersion.isPullback _ T.U.hom W.U.hom (fibreSourceMap f t) (mixed t τ).w.symm ?_
  apply SetLike.coe_injective
  rw [Scheme.Hom.coe_preimage, Scheme.Hom.coe_opensRange, Scheme.Hom.coe_opensRange, h]

variable (f) [Smooth g] [Smooth f] [IsProper f]

/-- Paper: Complete II.3.5.2.2, p. 190. Nonempty intersections of a
finite affine cover and the pulled-back cover, with compatible labels.
The square at every vertex is a pullback. -/
theorem paired_cover (t : C ⟶ D) :
    ∃ (ι : Type u) (_ : Finite ι) (U : ι → (pullback f C.U.hom).Opens)
      (Z : Faces(ι) ⥤ Chart (fibreStructure f C))
      (V : Faces(ι) ⥤ Chart (fibreStructure f D)) (α : Z ⟶ V ⋙ transport f t),
      (⨆ i, U i) = ⊤ ∧ (⨆ i, fibreSourceMap f t ⁻¹ᵁ U i) = ⊤ ∧
      (∀ j, IsOpenImmersion (Z.obj j).U.hom ∧
        Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) ∧
      (∀ j, IsOpenImmersion (V.obj j).U.hom ∧
        Set.range (V.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (fibreSourceMap f t ⁻¹ᵁ U i))) ∧
      ∀ j, IsPullback (Spec.map (mixed (T := V.obj j) t (α.app j)).pull)
        (V.obj j).U.hom (Z.obj j).U.hom (fibreSourceMap f t) := by
  obtain ⟨I, hI, U, ha, hc⟩ := fibre_cover f C
  choose W hw hr using fun i ↦ exists_label f C (U i) (ha i)
  choose T ht hs h using fun i ↦ lift_label t (W i) (U i) (ha i) (hr i)
  obtain ⟨Z, hz⟩ := exists_faces W hw
  obtain ⟨V, hv⟩ := exists_faces T ht
  have q (j : Faces(I)) : Nonempty (Z.obj j ⟶ (transport f t).obj (V.obj j)) := by
    refine ((hz j).2.2 _).mpr fun i hi ↦ ?_
    obtain ⟨k⟩ := ((hv j).2.2 _).mp ⟨𝟙 _⟩ i hi
    exact ⟨Classical.choice (h i) ≫ (transport f t).map k⟩
  let α : Z ⟶ V ⋙ transport f t :=
    { app := fun j ↦ Classical.choice (q j)
      naturality := fun {j _} _ ↦ by have := (hz j).1; exact from_open _ _ }
  refine ⟨I, hI, U, Z, V, α, hc, ?_, ?_, ?_, ?_⟩
  · rw [← Scheme.Hom.preimage_iSup, hc, Scheme.Hom.preimage_top]
  · exact fun j ↦ ⟨(hz j).1, (hz j).2.1.trans (by simp only [hr])⟩
  · exact fun j ↦ ⟨(hv j).1, (hv j).2.1.trans (by simp only [hs])⟩
  · intro j
    have := (hz j).1
    have := (hv j).1
    apply mixed_cartesian t (α.app j)
    rw [(hv j).2.1, (hz j).2.1]
    simp only [hr, hs, Scheme.Hom.coe_preimage, Set.preimage_iInter]

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
