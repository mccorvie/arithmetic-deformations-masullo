module

public import Masullo.PartII.Chapter2.Globalisation.SmoothDiagram

/-! # Descending comparisons from presentations

Two choices of a set of generators admit a common enlargement, and any
algebra morphism becomes a morphism of presentations after enlarging its
target. Thus isomorphisms after precomposition with the projection descend.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter2.FactorialNerve
open CategoryTheory
universe u v w

variable {B : Type u} [CommRing B]

private theorem generating_sets (R : SmoothAlgebra B) : ∃ W : Finset R.ring,
    Function.Surjective (MvPolynomial.eval₂Hom (algebraMap B R.ring) (Subtype.val : W → R.ring)) := by
  obtain ⟨V, h⟩ := Presentation.exists_presentation R
  cases V with
  | mk R' W hW =>
    change R' = R at h
    subst R'
    exact ⟨W, hW⟩

private def pick (R : SmoothAlgebra B) : Presentation B :=
  ⟨R, (generating_sets R).choose, (generating_sets R).choose_spec⟩

private def enlarge (V : Presentation B) (W : Finset V.R.ring) (h : V.V ⊆ W) :
    Presentation B where
  R := V.R
  V := W
  generates := by
    intro x
    obtain ⟨p, hp⟩ := V.generates x
    refine ⟨MvPolynomial.rename (fun v : V.V => (⟨v.val, h v.property⟩ : W)) p, ?_⟩
    exact (MvPolynomial.eval₂Hom_rename (algebraMap B V.R.ring)
      (fun v : V.V => (⟨v.val, h v.property⟩ : W)) Subtype.val p).trans hp

private def inclusion (V : Presentation B) (W : Finset V.R.ring) (h : V.V ⊆ W) :
    V ⟶ enlarge V W h :=
  ⟨𝟙 _, fun _ hv => h hv⟩

variable {D : Type v} [Category.{w} D]
variable {F G : SmoothAlgebra B ⥤ D}

private theorem same_component
    (η : Presentation.projection B ⋙ F ⟶ Presentation.projection B ⋙ G)
    (R : SmoothAlgebra B)
    (V W : Finset R.ring)
    (hV : Function.Surjective (MvPolynomial.eval₂Hom (algebraMap B R.ring) (Subtype.val : V → R.ring)))
    (hW : Function.Surjective (MvPolynomial.eval₂Hom (algebraMap B R.ring) (Subtype.val : W → R.ring))) :
    η.app ⟨R, V, hV⟩ = η.app ⟨R, W, hW⟩ := by
  classical
  let P : Presentation B := ⟨R, V, hV⟩
  let Q : Presentation B := ⟨R, W, hW⟩
  let U := enlarge P (V ∪ W) Finset.subset_union_left
  let f : P ⟶ U := inclusion _ _ _
  let g : Q ⟶ U := ⟨𝟙 R, fun _ hv => Finset.mem_union_right _ hv⟩
  have hf := η.naturality f
  have hg := η.naturality g
  change F.map (𝟙 R) ≫ η.app U = η.app P ≫ G.map (𝟙 R) at hf
  change F.map (𝟙 R) ≫ η.app U = η.app Q ≫ G.map (𝟙 R) at hg
  have cancelId (a b : F.obj R ⟶ G.obj R)
      (h : F.map (𝟙 R) ≫ a = b ≫ G.map (𝟙 R)) : a = b := by
    calc
      a = 𝟙 _ ≫ a := (Category.id_comp _).symm
      _ = F.map (𝟙 R) ≫ a := congrArg (· ≫ a) (F.map_id R).symm
      _ = b ≫ G.map (𝟙 R) := h
      _ = b ≫ 𝟙 _ := congrArg (b ≫ ·) (G.map_id R)
      _ = b := Category.comp_id _
  exact (cancelId _ _ hf).symm.trans (cancelId _ _ hg)

private theorem pick_component
    (η : Presentation.projection B ⋙ F ⟶ Presentation.projection B ⋙ G)
    (V : Presentation B) :
    η.app (pick V.R) = η.app V := by
  cases V with
  | mk R W hW =>
    exact same_component η R _ _ _ _

private def descend
    (η : Presentation.projection B ⋙ F ⟶ Presentation.projection B ⋙ G) : F ⟶ G where
  app R := η.app (pick R)
  naturality {R R'} g := by
    classical
    let P := pick R
    let Q := pick R'
    let U := enlarge Q (Q.V ∪ P.V.image (SmoothAlgebra.map g)) Finset.subset_union_left
    let f : P ⟶ U := ⟨g, fun v hv => Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨v, hv, rfl⟩)⟩
    have h := η.naturality f
    change F.map g ≫ η.app U = η.app P ≫ G.map g at h
    exact (congrArg (F.map g ≫ ·) (pick_component η U)).trans h

private def descend_iso
    (η : Presentation.projection B ⋙ F ≅ Presentation.projection B ⋙ G) : F ≅ G :=
  NatIso.ofComponents (fun R => η.app (pick R))
    (fun {_ _} f => (descend η.hom).naturality f)

private theorem descend_iso_app
    (η : Presentation.projection B ⋙ F ≅ Presentation.projection B ⋙ G) (V : Presentation B) :
    (descend_iso η).hom.app V.R = η.hom.app V := by
  change η.hom.app (pick V.R) = η.hom.app V
  exact pick_component η.hom V

/-- Descend the ratio of two comparisons with the same source. -/
theorem descend_comparison {P : Presentation B ⥤ D}
    (a : P ⟶ Presentation.projection B ⋙ F) (ha : ∀ V, IsIso (a.app V))
    (b : P ≅ Presentation.projection B ⋙ G) :
    ∃ e : F ≅ G, ∀ V, a.app V ≫ e.hom.app V.R = b.hom.app V := by
  have := NatIso.isIso_of_isIso_app a
  let u := asIso a
  let e := descend_iso (u.symm ≪≫ b)
  refine ⟨e, fun V => ?_⟩
  have h : e.hom.app V.R = (u.symm ≪≫ b).hom.app V := descend_iso_app _ V
  exact (congrArg (a.app V ≫ ·) h).trans ((u.app V).hom_inv_id_assoc (b.hom.app V))

end Masullo.PartII.Chapter2.FactorialNerve
