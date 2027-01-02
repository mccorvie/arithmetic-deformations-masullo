module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Contraction

/-!
# Labelled intersections in a finite affine cover

Complete II.3.5.2.2, p. 189. Choose charts for intersections together
with the universal property for maps preserving generators. A containment
of index sets then gives an actual chart morphism, even if arbitrary
labellings of the two affine opens would be incompatible.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open CategoryTheory Limits AlgebraicGeometry ChartIntersection
open Masullo.PartII.Chapter2 (Chart)

universe u v

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} {C : Chart g}
  [IsProper f] {V W D : Chart (fibreStructure f C)}

local notation "Charts" => Chart (fibreStructure f C)

section Open

/-- Restriction from a labelled open is unique if it exists. -/
theorem from_open [IsOpenImmersion V.U.hom] (i j : V ⟶ D) : i = j :=
  Chart.Hom.ext (MorphismProperty.CostructuredArrow.Hom.ext (Quiver.Hom.unop_inj
    (Spec.map_injective ((cancel_mono V.U.hom).mp ((base_w i).trans (base_w j).symm)))))

/-- Extend a pair of arrows through intersection with an open, retaining the labels. -/
@[expose] def join [IsOpenImmersion V.U.hom] (i : W ⟶ D) (j : V ⟶ D) : (L V).obj W ⟶ D :=
  haveI := projection_isIso V j
  (L V).map i ≫ inv ((p V).app D)

/-- The arrow obtained by intersection restricts the variable chart by the given map. -/
theorem join_left [IsOpenImmersion V.U.hom] (i : W ⟶ D) (j : V ⟶ D) :
    (p V).app W ≫ join i j = i := by
  have := projection_isIso V j
  unfold join
  rw [← Category.assoc, ← (p V).naturality, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rfl

/-- Intersection preserves open immersions. -/
theorem intersection_open (V W : Charts) [IsOpenImmersion V.U.hom] [IsOpenImmersion W.U.hom] :
    IsOpenImmersion ((L V).obj W).U.hom := by
  have : IsOpenImmersion (Spec.map ((p V).app W).base.left.unop) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback V W).flip inferInstance
  rw [← base_w ((p V).app W)]
  exact inferInstanceAs (IsOpenImmersion (Spec.map ((p V).app W).base.left.unop ≫ W.U.hom))

/-- The image of the intersection is the intersection of the images. -/
theorem intersection_range (V W : Charts) :
    Set.range ((L V).obj W).U.hom = Set.range W.U.hom ∩ Set.range V.U.hom := by
  let h := isPullback V W
  rw [← base_w ((p V).app W), ← h.isoPullback_hom_fst, Category.assoc, Scheme.Hom.comp_base,
    TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.mpr h.isoPullback.hom.surjective,
    Set.image_univ]
  exact Scheme.Pullback.range_fst_comp _ _

end Open

section Faces

variable {ι : Type v} (U : ι → Chart (fibreStructure f C))

private theorem ranges {B : Type*} (r : ι → Set B)
    (i : ι) (I : Finset ι) (h : i ∉ I) :
    (⋂ j ∈ I, r j) ∩ r i = ⋂ j ∈ I.cons i h, r j := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_cons]
  exact ⟨fun ⟨hs, hi⟩ j hj ↦ hj.elim (fun e ↦ e.symm ▸ hi) (hs j),
    fun hj ↦ ⟨fun j h ↦ hj j (.inr h), hj i (.inl rfl)⟩⟩

/-- The labelled intersection represents simultaneous restriction from the given
opens, against all charts including affine étale charts. -/
theorem exists_face (hU : ∀ i, IsOpenImmersion (U i).U.hom)
    (I : Finset ι) (hne : I.Nonempty) :
    ∃ V : Charts, IsOpenImmersion V.U.hom ∧
      Set.range V.U.hom = (⋂ i ∈ I, Set.range (U i).U.hom) ∧
      ∀ D : Charts, Nonempty (V ⟶ D) ↔ ∀ i ∈ I, Nonempty (U i ⟶ D) := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton i =>
    exact ⟨U i, hU i, by simp, fun D ↦ by simp⟩
  | cons i I hi _ ih =>
    obtain ⟨W, hw, hr, hh⟩ := ih
    have := hU i
    refine ⟨(L (U i)).obj W, intersection_open _ _, ?_, fun D ↦ ?_⟩
    · rw [intersection_range, hr]
      exact ranges (B := ↥(pullback f C.U.hom)) (fun j : ι ↦ Set.range ⇑(U j).U.hom) i I hi
    · constructor
      · rintro ⟨k⟩ j hj
        rcases Finset.mem_cons.mp hj with rfl | hj
        · exact ⟨(q (U j)).app W ≫ k⟩
        · exact (hh D).mp ⟨(p (U i)).app W ≫ k⟩ j hj
      · intro h
        obtain ⟨a⟩ := (hh D).mpr fun j hj ↦ h j (Finset.mem_cons.mpr (.inr hj))
        obtain ⟨b⟩ := h i (Finset.mem_cons.mpr (.inl rfl))
        exact ⟨join a b⟩

/-- The labelled intersections form a diagram on the nonempty faces. -/
theorem exists_faces (hU : ∀ i, IsOpenImmersion (U i).U.hom) :
    ∃ Z : {I : Finset ι // I.Nonempty} ⥤ Charts, ∀ I,
      IsOpenImmersion (Z.obj I).U.hom ∧
      Set.range (Z.obj I).U.hom = (⋂ i ∈ I.val, Set.range (U i).U.hom) ∧
      ∀ D : Charts, Nonempty (Z.obj I ⟶ D) ↔ ∀ i ∈ I.val, Nonempty (U i ⟶ D) := by
  choose Z hZ using fun I : {I : Finset ι // I.Nonempty} ↦ exists_face U hU I.val I.property
  have h {I J : {I : Finset ι // I.Nonempty}} (e : I ⟶ J) : Nonempty (Z I ⟶ Z J) :=
    ((hZ I).2.2 _).mpr fun i hi ↦ ((hZ J).2.2 _).mp ⟨𝟙 (Z J)⟩ i ((leOfHom e : I.val ⊆ J.val) hi)
  exact ⟨{ obj := Z
           map := fun e ↦ Classical.choice (h e)
           map_id := fun I ↦ by have := (hZ I).1; exact from_open _ _
           map_comp := fun {I _ _} _ _ ↦ by have := (hZ I).1; exact from_open _ _ }, hZ⟩

end Faces

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
