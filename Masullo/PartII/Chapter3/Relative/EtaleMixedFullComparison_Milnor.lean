module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Milnor

/-!
# The Milnor triangle with specified projections
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory Limits Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- The homotopy inverse limit of a countable tower, expressed by the
distinguished triangle with middle map one minus the shift. We keep the
maps to every term and do not specify a choice of product object. -/
@[expose] def Milnor (X : ℕ → C) (d : ∀ n, X (n+1) ⟶ X n) (L : C) (p : ∀ n, L ⟶ X n) : Prop :=
  ∃ (P : C) (π : ∀ n, P ⟶ X n) (a : L ⟶ P) (b : P ⟶ P) (δ : P ⟶ L⟦(1 : ℤ)⟧),
    Nonempty (IsLimit (Fan.mk P π)) ∧ (∀ n, a ≫ π n = p n) ∧
    (∀ n, b ≫ π n = π n - π (n+1) ≫ d n) ∧ Triangle.mk a b δ ∈ distTriang C

variable {X Y : ℕ → C} {d : ∀ n, X (n+1) ⟶ X n} {L M : C} {p : ∀ n, L ⟶ X n}

/-- Transfer the projections through a given isomorphism on the source. -/
theorem Milnor.source (h : Milnor X d L p) (e : M ≅ L) :
    Milnor X d M (fun n ↦ e.hom ≫ p n) := by
  obtain ⟨P, π, a, b, δ, hP, ha, hb, ht⟩ := h
  refine ⟨P, π, e.hom ≫ a, b, δ ≫ e.inv⟦(1 : ℤ)⟧', hP,
    fun n ↦ by rw [Category.assoc, ha], hb, isomorphic_distinguished _ ht _
      (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
  · exact Category.comp_id _
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change (δ ≫ _) ≫ (shiftFunctor C (1 : ℤ)).map e.hom = 𝟙 _ ≫ δ
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      (shiftFunctor C (1 : ℤ)).map_id, Category.comp_id, Category.id_comp]

/-- A levelwise isomorphism respecting the transition maps preserves the
homotopy inverse limit with all its projections. -/
theorem Milnor.levels (h : Milnor X d L p) (t : ∀ n, Y (n+1) ⟶ Y n)
    (e : ∀ n, X n ≅ Y n) (he : ∀ n, d n ≫ (e n).hom = (e (n+1)).hom ≫ t n) :
    Milnor Y t L (fun n ↦ p n ≫ (e n).hom) := by
  obtain ⟨P, π, a, b, δ, ⟨hP⟩, ha, hb, ht⟩ := h
  refine ⟨P, fun n ↦ π n ≫ (e n).hom, a, b, δ, ⟨?_⟩, fun n ↦ ?_, fun n ↦ ?_, ht⟩
  · exact (IsLimit.postcomposeHomEquiv (G := Discrete.functor Y) (Discrete.natIso fun n ↦ e n.as) _).symm hP
  · rw [← Category.assoc, ha]
  · rw [← Category.assoc, hb, Preadditive.sub_comp, Category.assoc, he, Category.assoc]

/-- Apply an exact triangulated functor preserving countable products. -/
theorem Milnor.map (h : Milnor X d L p) (F : C ⥤ D) [F.Additive] [F.CommShift ℤ]
    [F.IsTriangulated] [PreservesLimitsOfShape (Discrete ℕ) F] :
    Milnor (fun n ↦ F.obj (X n)) (fun n ↦ F.map (d n)) (F.obj L) (fun n ↦ F.map (p n)) := by
  obtain ⟨P, π, a, b, δ, ⟨hP⟩, ha, hb, ht⟩ := h
  refine ⟨F.obj P, fun n ↦ F.map (π n), F.map a, F.map b, _, ⟨isLimitFanMkObjOfIsLimit F _ _ hP⟩,
    fun n ↦ ?_, fun n ↦ ?_, F.map_distinguished _ ht⟩
  · rw [← F.map_comp, ha]
  · rw [← F.map_comp, hb, F.map_sub, F.map_comp]

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
