module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Normalization
public import Mathlib.Algebra.Homology.Embedding.Extend

/-! Complete III.4.2.3.4, p. 319. Lifting normalized sections across a transition. -/

public section

noncomputable section

namespace Masullo.ADIII

open CategoryTheory Limits Opposite
open scoped Simplicial

section CosimplicialLifts

variable {Λ : Type*} [CommRing Λ] {A : CosimplicialObject (ModuleCat.{1} Λ)}

private theorem earlier_degeneracy {n : ℕ} {j i : Fin (n + 1)} (h : j < i)
    (x : A.obj ⦋n + 1⦌) (hx : A.map (SimplexCategory.σ j) x = 0) :
    A.map (SimplexCategory.σ j)
      (A.map (SimplexCategory.δ i.succ) (A.map (SimplexCategory.σ i) x)) = 0 := by
  cases n with
  | zero => exact (h.ne (Subsingleton.elim (α := Fin 1) j i)).elim
  | succ n =>
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (h.trans_le (Fin.le_last _)))
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt ((Fin.zero_le _).trans_lt h))
    have w := Fin.castSucc_lt_succ_iff.mp h
    rw [← ModuleCat.comp_apply, ← A.map_comp, SimplexCategory.δ_comp_σ_of_gt h, A.map_comp,
      ModuleCat.comp_apply, ← ModuleCat.comp_apply (A.map (SimplexCategory.σ i.succ)),
      ← A.map_comp, ← SimplexCategory.σ_comp_σ w,
      A.map_comp, ModuleCat.comp_apply, hx, map_zero, map_zero]

/-- Successively kill the first k codegeneracies by a natural projection. -/
private theorem project_partial (Λ : Type 1) [CommRing Λ] (n k : ℕ) (hk : k ≤ n+1) :
    ∃ p : ∀ A : CosimplicialObject (ModuleCat.{1} Λ), A.obj ⦋n+1⦌ ⟶ A.obj ⦋n+1⦌,
      (∀ {A B : CosimplicialObject (ModuleCat.{1} Λ)} (α : A ⟶ B) x, α.app ⦋n+1⦌ (p A x) = p B (α.app ⦋n+1⦌ x)) ∧
      (∀ (A : CosimplicialObject (ModuleCat.{1} Λ)) x (i : Fin (n+1)), i.val < k → A.map (SimplexCategory.σ i) (p A x) = 0) ∧
      (∀ (A : CosimplicialObject (ModuleCat.{1} Λ)) x, (∀ i : Fin (n+1), A.map (SimplexCategory.σ i) x = 0) → p A x = x) := by
  induction k with
  | zero =>
    exact ⟨fun A ↦ 𝟙 _, fun _ _ ↦ rfl, fun _ _ _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ _ _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨p, hp, he, hf⟩ := ih (Nat.le_of_succ_le hk)
    let i : Fin (n+1) := ⟨k, hk⟩
    have hsub {V : ModuleCat.{1} Λ} (u v : V ⟶ V) (x : V) :
        (u - v) x = u x - v x := by rfl
    refine ⟨fun A ↦ p A - p A ≫ A.map (SimplexCategory.σ i) ≫ A.map (SimplexCategory.δ i.succ),
      fun {A B} α x ↦ ?_, fun A x j hj ↦ ?_, fun A x hx ↦ ?_⟩
    · simp only [hsub, ModuleCat.comp_apply, map_sub, hp]
      rw [← ModuleCat.comp_apply (A.map (SimplexCategory.δ i.succ)), α.naturality, ModuleCat.comp_apply,
        ← ModuleCat.comp_apply (A.map (SimplexCategory.σ i)), α.naturality, ModuleCat.comp_apply, hp]
    · simp only [hsub, ModuleCat.comp_apply, map_sub, sub_eq_zero]
      rcases (show j ≤ i from Nat.le_of_lt_succ hj).eq_or_lt with h | h
      · subst j
        rw [← ModuleCat.comp_apply (A.map (SimplexCategory.δ i.succ)), ← A.map_comp, SimplexCategory.δ_comp_σ_succ,
          A.map_id, ModuleCat.id_apply]
      · exact (he A x j h).trans (earlier_degeneracy h _ (he A x j h)).symm
    · simp only [hsub, ModuleCat.comp_apply, hf A x hx, hx, map_zero, sub_zero]

private theorem project_normalized (Λ : Type 1) [CommRing Λ] (n : ℕ) :
    ∃ p : ∀ A : CosimplicialObject (ModuleCat.{1} Λ), A.obj ⦋n⦌ ⟶ A.obj ⦋n⦌,
      (∀ {A B : CosimplicialObject (ModuleCat.{1} Λ)} (α : A ⟶ B) x, α.app ⦋n⦌ (p A x) = p B (α.app ⦋n⦌ x)) ∧
      (∀ A x, p A x ∈ cosimplicialNormSubmodule A n) ∧
      (∀ A x, x ∈ cosimplicialNormSubmodule A n → p A x = x) := by
  cases n with
  | zero =>
    exact ⟨fun _ ↦ 𝟙 _, fun _ _ ↦ rfl, fun _ _ ↦ Submodule.mem_top, fun _ _ _ ↦ rfl⟩
  | succ n =>
    obtain ⟨p, hp, he, hf⟩ := project_partial Λ n (n+1) le_rfl
    simp only [cosimplicialNormSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
    exact ⟨p, hp, fun A x i ↦ he A x i i.isLt, hf⟩

variable {R : Type 1} [CommRing R] {D E : CosimplicialObject (ModuleCat.{1} R)}

/-- Paper: Complete Theorem III.4.2.3.2, p. 319. A normalized section
lifts to a normalized section whenever the underlying map is surjective. -/
theorem lift_normalized_section (α : D ⟶ E) (n : ℕ) (hs : Function.Surjective (α.app ⦋n⦌))
    (x : E.obj ⦋n⦌) (hx : x ∈ cosimplicialNormSubmodule E n) :
    ∃ y ∈ cosimplicialNormSubmodule D n, α.app ⦋n⦌ y = x := by
  obtain ⟨y, hy⟩ := hs x
  obtain ⟨p, hp, he, hf⟩ := project_normalized R n
  exact ⟨p D y, he D y, (hp α y).trans ((congrArg (p E) hy).trans (hf E x hx))⟩

end CosimplicialLifts

section Retraction

/-- A sheaf of normalized sections is a retract of all sections.
The projection is natural for the restriction maps of the chart. -/
theorem normalized_sections_retract {C : Type 1} [Category.{0} C]
    {J : GrothendieckTopology C} {R : Type 1} [CommRing R]
    (A : CosimplicialObject (Sheaf J (ModuleCat.{1} R))) (a : ℕ)
    (B : Sheaf J (ModuleCat.{1} R)) :
    let F := fun U ↦ A ⋙ sheafToPresheaf J (ModuleCat.{1} R) ⋙ (evaluation _ _).obj U
    ∀ (e : ∀ U, B.obj.obj U ≃ₗ[R] cosimplicialNormSubmodule (F U) a),
      (∀ {U V} (g : U ⟶ V) x,
        (e V (B.obj.map g x)).val = (A.obj ⦋a⦌).obj.map g (e U x).val) →
      Nonempty (Retract B (A.obj ⦋a⦌)) := by
  intro F e he
  obtain ⟨p, hp, hm, hf⟩ := project_normalized R a
  let r (U) := (e U).symm.toLinearMap.comp
    ((p (F U)).hom.codRestrict (cosimplicialNormSubmodule (F U) a) (hm (F U)))
  have hr (U) (x) : (e U (r U x)).val = p (F U) x :=
    congrArg Subtype.val ((e U).apply_symm_apply _)
  refine ⟨⟨⟨⟨fun U ↦ ModuleCat.ofHom
    ((cosimplicialNormSubmodule (F U) a).subtype.comp (e U).toLinearMap), ?_⟩⟩,
    ⟨⟨fun U ↦ ModuleCat.ofHom (r U), ?_⟩⟩, ?_⟩⟩
  · exact fun _ _ g ↦ ModuleCat.hom_ext (LinearMap.ext (he g))
  · intro U V g
    let α : F U ⟶ F V :=
      { app := fun i ↦ (A.obj i).obj.map g
        naturality := fun _ _ θ ↦ ((A.map θ).hom.naturality g).symm }
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ (e V).injective (Subtype.ext ?_))
    change (e V (r V (α.app ⦋a⦌ x))).val = (e V (B.obj.map g (r U x))).val
    rw [hr, he, hr]
    exact (hp α x).symm
  · apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ (e U).injective (Subtype.ext ?_))
    exact (hr U (e U x).val).trans (hf (F U) _ (e U x).property)

end Retraction

section Extension

/-- Degreewise surjectivity on sections is preserved by extending the
cochain complexes by zero in negative degrees. -/
theorem sections_surjective_extend {C : Type*} [Category* C] [HasZeroObject C] [HasZeroMorphisms C]
    {Λ : Type*} [CommRing Λ] (G : C ⥤ ModuleCat.{1} Λ) [G.PreservesZeroMorphisms]
    {K L : CochainComplex C ℕ} (α : K ⟶ L) (h : ∀ a, Function.Surjective (G.map (α.f a)))
    (i : ℤ) :
    Function.Surjective (G.map ((HomologicalComplex.extendMap α ComplexShape.embeddingUpNat).f i)) := by
  let e := ComplexShape.embeddingUpNat
  by_cases hi : ∃ a, e.f a = i
  · obtain ⟨a, ha⟩ := hi
    rw [HomologicalComplex.extendMap_f α e ha, G.map_comp, G.map_comp]
    rw [← ModuleCat.epi_iff_surjective]
    have := (ModuleCat.epi_iff_surjective _).mpr (h a)
    infer_instance
  · rw [← ModuleCat.epi_iff_surjective]
    exact (G.map_isZero (L.isZero_extend_X e i (not_exists.mp hi))).epi _

end Extension

end Masullo.ADIII
