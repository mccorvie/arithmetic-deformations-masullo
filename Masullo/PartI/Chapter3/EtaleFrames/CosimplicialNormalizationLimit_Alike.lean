module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Elements
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Uniqueness

/-!
# Naturally equivalent maps to a quasicategory

Two maps to a quasicategory are alike when they are isomorphic in the homotopy category of the
quasicategory of maps. A localization detects this relation.
-/

public section
noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial SSet

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

variable {A B C D : SSet.{u}}

/-- Two maps are alike when they are isomorphic in the homotopy category of maps. -/
@[expose] def Alike (f g : A ⟶ B) : Prop :=
  Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm f) ≅
    HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm g))

theorem Alike.refl (f : A ⟶ B) : Alike f f := ⟨Iso.refl _⟩

theorem Alike.symm {f g : A ⟶ B} (h : Alike f g) : Alike g f := ⟨h.some.symm⟩

theorem Alike.trans {f g h : A ⟶ B} (h₁ : Alike f g) (h₂ : Alike g h) : Alike f h :=
  ⟨h₁.some ≪≫ h₂.some⟩

theorem Alike.pre {f g : A ⟶ B} (h : Alike f g) (k : C ⟶ A) : Alike (k ≫ f) (k ≫ g) := by
  have := (mapHomotopyCategory ((MonoidalClosed.pre k).app B)).mapIso h.some
  have hv (f : A ⟶ B) : ((MonoidalClosed.pre k).app B).app _ ((ihomObj₀Equiv _ _).symm f) =
      (ihomObj₀Equiv _ _).symm (k ≫ f) := (Equiv.eq_symm_apply _).2 (by simp)
  exact ⟨(eqToIso (congrArg HomotopyCategory.mk (hv f))).symm ≪≫ this ≪≫
    eqToIso (congrArg HomotopyCategory.mk (hv g))⟩

theorem Alike.post {f g : A ⟶ B} (h : Alike f g) (k : B ⟶ C) : Alike (f ≫ k) (g ≫ k) := by
  have := (mapHomotopyCategory ((ihom A).map k)).mapIso h.some
  have hv (f : A ⟶ B) : ((ihom A).map k).app _ ((ihomObj₀Equiv _ _).symm f) =
      (ihomObj₀Equiv _ _).symm (f ≫ k) := (Equiv.eq_symm_apply _).2 (by simp)
  exact ⟨(eqToIso (congrArg HomotopyCategory.mk (hv f))).symm ≪≫ this ≪≫
    eqToIso (congrArg HomotopyCategory.mk (hv g))⟩

theorem alike_iff_exists [Quasicategory B] {f g : A ⟶ B} : Alike f g ↔
    ∃ e : Edge ((ihomObj₀Equiv _ _).symm f) ((ihomObj₀Equiv _ _).symm g), e.IsEquivalence :=
  HomotopyCategory.nonempty_iso_mk_iff

theorem Invertible.alike [Quasicategory B] {H : Δ[1] ⊗ A ⟶ B} (h : Invertible H) :
    Alike (atEnd 0 A ≫ H) (atEnd 1 A ≫ H) := alike_iff_exists.2 h.exists_edge

theorem Alike.related [Quasicategory B] {f g : A ⟶ B} (h : Alike f g) : Related f g := by
  obtain ⟨e, he⟩ := alike_iff_exists.1 h
  exact related_of_edge e he

theorem Alike.isEquivalence_iff {f g : A ⟶ B} [Quasicategory B] (h : Alike f g) (w : A _⦋1⦌) :
    ((Edge.mk' w).map f).IsEquivalence ↔ ((Edge.mk' w).map g).IsEquivalence := by
  obtain ⟨e, he⟩ := alike_iff_exists.1 h
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk,
    Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  exact he.isIso_homotopyCategoryHomMk_map_iff w

/-- The image of an edge is the edge of the image of its simplex. -/
theorem isEquivalence_map_iff {f : A ⟶ B} (w : A _⦋1⦌) :
    ((Edge.mk' w).map f).IsEquivalence ↔ (Edge.mk' (f.app _ w)).IsEquivalence :=
  Edge.isEquivalence_iff_of_edge_eq (e := (Edge.mk' w).map f) (e' := Edge.mk' (f.app _ w)) rfl

/-- A natural transformation whose components become equivalences gives alike maps. -/
theorem alike_of_transformation {E E' : Type u} [Category.{0} E] [Category.{0} E'] {F G : E ⥤ E'}
    (τ : F ⟶ G) [Quasicategory B] (q : nerve E' ⟶ B)
    (h : ∀ c, (Edge.mk' (q.app _ (ComposableArrows.mk₁ (τ.app c)))).IsEquivalence) :
    Alike (nerveMap F ≫ q) (nerveMap G ≫ q) := by
  have hτ : Invertible (slide τ ≫ q) := by
    intro (κ : ComposableArrows E 0)
    have e : track (slide τ ≫ q) κ = q.app (op ⦋1⦌) (ComposableArrows.mk₁ (τ.app (κ.obj 0))) :=
      (track_comp _ _ _).trans (congrArg _ (track_slide τ κ))
    rw [e]
    exact h _
  have := hτ.alike
  rwa [← Category.assoc, ← Category.assoc, atEnd_slide_zero, atEnd_slide_one] at this

/-- A localization detects whether maps are alike. -/
theorem alike_of_localization {W : Set (C _⦋1⦌)} {f : C ⟶ A} (hf : IsLocalization f W)
    [Quasicategory B] {g h : A ⟶ B} (e : Alike (f ≫ g) (f ≫ h)) : Alike g h :=
  (hf.nonempty_iso_comp_iff g h).1 e

/-- Descent of a map along a localization. -/
theorem exists_descent {W : Set (C _⦋1⦌)} {f : C ⟶ A} (hf : IsLocalization f W)
    [Quasicategory B] (g : C ⟶ B) (hg : ∀ w ∈ W, ((Edge.mk' w).map g).IsEquivalence) :
    ∃ h : A ⟶ B, Alike (f ≫ h) g := by
  obtain ⟨h, e, he⟩ := hf.exists_factorization_up_to_equivalence g hg
  exact ⟨h, alike_iff_exists.2 ⟨e, he⟩⟩

/-- Maps inverse to each other up to equivalence are categorical equivalences. -/
theorem isCategoricalEquivalence_of_alike [Quasicategory A] [Quasicategory B] {f : A ⟶ B}
    {g : B ⟶ A} (h : Alike (f ≫ g) (𝟙 A)) (h' : Alike (g ≫ f) (𝟙 B)) :
    QCat.IsCategoricalEquivalence (X := ⟨A, inferInstance⟩) (Y := ⟨B, inferInstance⟩)
      (ObjectProperty.homMk f) := by
  let X : QCat := ⟨A, inferInstance⟩
  let Y : QCat := ⟨B, inferInstance⟩
  let g' : X ⟶ Y := ObjectProperty.homMk f
  let h'' : Y ⟶ X := ObjectProperty.homMk g
  obtain ⟨η, hη⟩ := alike_iff_exists.1 h
  obtain ⟨ε, hε⟩ := alike_iff_exists.1 h'
  have η' := QCat.nonempty_iso_of_isEquivalence (f := g' ≫ h'') (g := 𝟙 X) (α := η) hη
  have ε' := QCat.nonempty_iso_of_isEquivalence (f := h'' ≫ g') (g := 𝟙 Y) (α := ε) hε
  exact (QCat.isCategoricalEquivalence_iff_exists_equivalence _).2
    ⟨.mkOfAdjointifyCounit η'.some.symm ε'.some, rfl⟩

end Masullo.Complete.EInfinity.SectionLimit
