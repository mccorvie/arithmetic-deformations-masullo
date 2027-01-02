module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech
public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Derived

/-!
# A single labelled cover for all finite lifts

Complete II.3.5.2.2, pp. 189–190. Choose the cover once on the source
fibre and lift all nonempty finite intersections simultaneously. The
intersection squares concern every affine étale test, including charts
not belonging to the chosen cover.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open CategoryTheory Limits AlgebraicGeometry ChartIntersection
open Masullo.PartII.Chapter2 (Chart)
open SpecialDiagonal SmoothLift
open scoped AlgebraicGeometry

universe u

/-- Product with a small face category preserves essential smallness. -/
theorem small_product (K : Type (u+1)) [Category.{u} K] [EssentiallySmall.{u} K]
    (J : Type u) [SmallCategory J] : EssentiallySmall.{u} (K × J) := by
  let e := equivSmallModel.{u} K
  rw [essentiallySmall_iff]
  let s (x : SmallModel.{u} K × J) : K × J := (e.inverse.obj x.1, x.2)
  refine ⟨small_of_surjective (f := fun x ↦ toSkeleton (s x)) fun y ↦ ?_, inferInstance⟩
  let i := (fromSkeleton (K × J)).obj y
  refine ⟨(e.functor.obj i.1, i.2), toSkeleton_eq_iff.mpr ⟨?_⟩⟩
  exact (Iso.prod (e.unitIso.app i.1) (Iso.refl _)).symm

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) (C : Chart g)
  [Smooth g] [Smooth f] [IsProper f] {ι : Type u}

local notation "Charts" => Chart (fibreStructure f C)
local notation "Faces(" I ")" => {s : Finset I // Finset.Nonempty s}

section Cover

/-- Every selected affine open admits a chart with precisely this image. -/
theorem exists_label (U : (pullback f C.U.hom).Opens) (h : IsAffineOpen U) :
    ∃ V : Charts, IsOpenImmersion V.U.hom ∧ Set.range V.U.hom = SetLike.coe U := by
  obtain ⟨V, hV, i, hi⟩ := exists_open C U h
  refine ⟨V, hV, ?_⟩
  rw [← hi, ← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_comp_of_isIso,
    Scheme.Hom.coe_opensRange, Scheme.Opens.range_ι]

/-- A functorial labelling for all nonempty intersections in a chosen affine cover. -/
theorem label_cover (U : ι → (pullback f C.U.hom).Opens) (hU : ∀ i, IsAffineOpen (U i)) :
    ∃ Z : Faces(ι) ⥤ Charts, ∀ I, IsOpenImmersion (Z.obj I).U.hom ∧
      Set.range (Z.obj I).U.hom = (⋂ i ∈ I.val, SetLike.coe (U i)) := by
  choose V hV h using fun i ↦ exists_label f C (U i) (hU i)
  obtain ⟨Z, hZ⟩ := exists_faces V hV
  exact ⟨Z, fun I ↦ ⟨(hZ I).1, (hZ I).2.1.trans (by simp only [h])⟩⟩

/-- Lift a labelled intersection to the matching open of the ambient scheme. -/
theorem lift_face {b : ℕ} {n : ℕ+} (s : ChartSection C b n)
    (U : ι → (pullback f C.U.hom).Opens) (I : Finset ι) (V : Charts) [IsOpenImmersion V.U.hom]
    (h : Set.range V.U.hom = (⋂ i ∈ I, SetLike.coe (U i))) :
    let T := ⨅ i ∈ I, ambientToSource f s ⁻¹ᵁ U i
    ∃ e : Spec (CommRingCat.of (chartAmbient ⟨C, V⟩ b n s)) ≅ T.toScheme,
      e.hom ≫ T.ι = ambientChart ⟨C, V⟩ s ∧
      ∀ W : Charts, IsPullback (restriction s ((p V).app W))
        (restriction s ((q V).app W) ≫ e.hom) (ambientChart ⟨C, W⟩ s) T.ι := by
  intro T
  have := ambient_open s V
  have hr : Set.range (ambientChart ⟨C, V⟩ s) = Set.range T.ι := by
    rw [ambient_range, h, Scheme.Opens.range_ι]
    have e : T = ⨅ i : I, ambientToSource f s ⁻¹ᵁ U i.val := by
      rw [iInf_subtype]
    rw [e, TopologicalSpace.Opens.coe_iInf, Set.iInter_subtype]
    ext x
    simp only [Set.mem_preimage, Set.mem_iInter]
    rfl
  let i := IsOpenImmersion.isoOfRangeEq _ _ hr
  have hi : i.hom ≫ T.ι = ambientChart ⟨C, V⟩ s := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hr
  exact ⟨i, hi, fun W ↦ intersection_over_open s V W T i hi⟩

end Cover

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
