module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Sections
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Isom

/-!
# Limit cones up to equivalence

Limit cones are invariant under natural equivalence of coherent cones, are detected and preserved by
categorical equivalences, and are detected by the projections of a product.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial

universe u v

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

section LimitCone

variable {K P Y Y' Z : SSet.{u}}

/-- A coherent cone is a limit cone over its restriction to the diagram. -/
@[expose] def IsLimitCone (c : join Δ[0] K ⟶ Y) : Prop :=
  slice.IsLimit (join.inr _ _ ≫ c) (slice.objEquiv.symm ⟨c, rfl⟩ : (slice _) _⦋0⦌)

theorem isLimitCone_iff_exists {q : K ⟶ Y} {c : join Δ[0] K ⟶ Y} (hc : join.inr _ _ ≫ c = q) :
    IsLimitCone c ↔ ∃ d : (slice q) _⦋0⦌, slice.IsLimit q d ∧ (slice.objEquiv d).val = c := by
  subst hc
  constructor
  · intro h
    exact ⟨_, h, by rw [Equiv.apply_symm_apply]⟩
  · rintro ⟨d, hd, h⟩
    have h' : d = slice.objEquiv.symm ⟨c, rfl⟩ := by
      rw [Equiv.eq_symm_apply]
      exact Subtype.ext h
    rwa [h'] at hd

theorem isLimitCone_objEquiv {q : K ⟶ Y} (d : (slice q) _⦋0⦌) :
    IsLimitCone (slice.objEquiv d).val ↔ slice.IsLimit q d := by
  rw [isLimitCone_iff_exists (slice.objEquiv d).property]
  refine ⟨fun ⟨d', hd', h⟩ ↦ ?_, fun h ↦ ⟨d, h, rfl⟩⟩
  have h' : d' = d := slice.objEquiv.injective (Subtype.ext h)
  rwa [h'] at hd'

/-- A cone is a limit cone when every family of cones over the boundary of a simplex, with this
cone at the last vertex, extends to the simplex. -/
theorem isLimitCone_iff (c : join Δ[0] K ⟶ Y) :
    IsLimitCone c ↔ ∀ (n : ℕ) (τ : join (∂Δ[n + 1] : SSet) K ⟶ Y),
      join.map (lastVertex n) (𝟙 K) ≫ τ = c → ∃ σ, join.map ∂Δ[n + 1].ι (𝟙 K) ≫ σ = τ := by
  rw [IsLimitCone, slice.isLimit_iff, isTerminalVertex_iff]
  have key (n : ℕ) (σ : (∂Δ[n + 1] : SSet) ⟶ slice (join.inr _ _ ≫ c)) :
      (slice _).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op
        (yonedaEquiv (boundary.ι 0 ≫ σ)) = slice.objEquiv.symm ⟨c, rfl⟩ ↔
        join.map (lastVertex n) (𝟙 K) ≫ (slice.homEquiv σ).val = c := by
    rw [SSet.yonedaEquiv_naturality, ← Category.assoc, map_last_face, Equiv.eq_symm_apply,
      Subtype.ext_iff, objEquiv_yonedaEquiv, slice.homEquiv_comp_coe]
  constructor
  · intro h n τ hτ
    have hr : join.inr _ _ ≫ τ = join.inr _ _ ≫ c := by
      rw [← hτ, join.inr_map_assoc, Category.id_comp]
    obtain ⟨σ, hσ⟩ := h (slice.homEquiv.symm ⟨τ, hr⟩)
      ((key n _).2 (by rw [Equiv.apply_symm_apply]; exact hτ))
    refine ⟨(slice.homEquiv σ).val, ?_⟩
    rw [← slice.homEquiv_comp_coe, ← hσ, Equiv.apply_symm_apply]
  · intro h n σ hσ
    obtain ⟨σ', hσ'⟩ := h n _ ((key n σ).1 hσ)
    have hr : join.inr _ _ ≫ σ' = join.inr _ _ ≫ c := by
      rw [← (slice.homEquiv σ).property, ← hσ', join.inr_map_assoc, Category.id_comp]
    refine ⟨slice.homEquiv.symm ⟨σ', hr⟩, slice.hom_ext ?_⟩
    rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply, hσ']

private theorem mono_lastVertex (n : ℕ) : Mono (lastVertex.{u} n) :=
  stdSimplex.isTerminalObj₀.mono_from _

/-- A trivial fibration preserves and detects limit cones. -/
theorem isLimitCone_comp_iff_of_rlp {e : P ⟶ Y} (he : (MorphismProperty.monomorphisms SSet.{u}).rlp e)
    (c : join Δ[0] K ⟶ P) : IsLimitCone (c ≫ e) ↔ IsLimitCone c := by
  rw [isLimitCone_iff, isLimitCone_iff]
  constructor
  · intro h n τ hτ
    obtain ⟨σ, hσ⟩ := h n (τ ≫ e) (by rw [← hτ, Category.assoc])
    have := he _ (MorphismProperty.monomorphisms.infer_property (join.map ∂Δ[n + 1].ι (𝟙 K)))
    have sq : CommSq τ (join.map ∂Δ[n + 1].ι (𝟙 K)) e σ := ⟨hσ.symm⟩
    exact ⟨sq.lift, sq.fac_left⟩
  · intro h n τ hτ
    have := mono_lastVertex.{u} n
    have := he _ (MorphismProperty.monomorphisms.infer_property (join.map (lastVertex n) (𝟙 K)))
    have sq : CommSq c (join.map (lastVertex n) (𝟙 K)) e τ := ⟨hτ.symm⟩
    obtain ⟨σ, hσ⟩ := h n sq.lift sq.fac_left
    exact ⟨σ ≫ e, by rw [reassoc_of% hσ, sq.fac_right]⟩

end LimitCone

section Related

variable {K Y Y' Z Z' : SSet.{u}}

/-- Two maps to a quasicategory are naturally equivalent when they are the two ends of a map to
the quasicategory of equivalences. -/
@[expose] def Related (f g : Z ⟶ Y) : Prop :=
  ∃ H : Z ⟶ (isom Y : SSet), H ≫ (isom Y).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) Y = f ∧
    H ≫ (isom Y).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) Y = g

theorem Related.pre {f g : Z ⟶ Y} (h : Related f g) (k : Z' ⟶ Z) : Related (k ≫ f) (k ≫ g) := by
  obtain ⟨H, h₀, h₁⟩ := h
  exact ⟨k ≫ H, by rw [Category.assoc, h₀], by rw [Category.assoc, h₁]⟩

theorem related_of_edge [Quasicategory Y] {f g : Z ⟶ Y}
    (e : Edge ((ihomObj₀Equiv Z Y).symm f) ((ihomObj₀Equiv Z Y).symm g)) (he : e.IsEquivalence) :
    Related f g := by
  let α : Δ[1] ⟶ (ihom Z).obj Y := SSet.yonedaEquiv.symm e.edge
  have hα : Subcomplex.range (ihomSwapEquiv Z Δ[1] Y α) ≤ isom Y := by
    rw [range_ihomSwapEquiv_le_isom_iff]
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 he
    rw [Edge.mk'_edge, Equiv.apply_symm_apply]
  have h₀ : α.app _ (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = (ihomObj₀Equiv Z Y).symm f := by
    rw [← SSet.yonedaEquiv_const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_one_eq_const,
      Edge.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
  have h₁ : α.app _ (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = (ihomObj₀Equiv Z Y).symm g := by
    rw [← SSet.yonedaEquiv_const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)),
      ← SSet.yonedaEquiv_comp, ← stdSimplex.δ_zero_eq_const,
      Edge.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply]
  refine ⟨Subcomplex.lift _ hα, ?_, ?_⟩
  · rw [Subcomplex.lift_ι_assoc, ihomSwapEquiv_evalAt, h₀, Equiv.apply_symm_apply]
  · rw [Subcomplex.lift_ι_assoc, ihomSwapEquiv_evalAt, h₁, Equiv.apply_symm_apply]

/-- **Limit cones are invariant under natural equivalence of cones.** -/
theorem Related.isLimitCone_iff [Quasicategory Y] {c c' : join Δ[0] K ⟶ Y} (h : Related c c') :
    IsLimitCone c ↔ IsLimitCone c' := by
  obtain ⟨H, rfl, rfl⟩ := h
  exact (isLimitCone_comp_iff_of_rlp (isom.rlp_evalAt 0) H).trans
    (isLimitCone_comp_iff_of_rlp (isom.rlp_evalAt 1) H).symm

/-- A functor with a left inverse up to natural equivalence detects limit cones. -/
theorem isLimitCone_of_comp [Quasicategory Y] {f : Y ⟶ Y'} {g : Y' ⟶ Y}
    (h : Related (f ≫ g) (𝟙 Y)) {c : join Δ[0] K ⟶ Y} (hc : IsLimitCone (c ≫ f)) :
    IsLimitCone c := by
  rw [isLimitCone_iff] at hc ⊢
  intro n τ hτ
  obtain ⟨σ, hσ⟩ := hc n (τ ≫ f) (by rw [← hτ, Category.assoc])
  obtain ⟨H, h₀, h₁⟩ := h.pre τ
  have := isom.rlp_evalAt (C := Y) 0 _
    (MorphismProperty.monomorphisms.infer_property (join.map ∂Δ[n + 1].ι (𝟙 K)))
  have sq : CommSq H (join.map ∂Δ[n + 1].ι (𝟙 K))
      ((isom Y).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) Y) (σ ≫ g) :=
    ⟨by rw [h₀, reassoc_of% hσ]⟩
  refine ⟨sq.lift ≫ (isom Y).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) Y, ?_⟩
  rw [← Category.assoc, sq.fac_left, h₁, Category.comp_id]

/-- **Categorical equivalences detect and preserve limit cones.** -/
theorem isLimitCone_comp_iff_of_isCategoricalEquivalence {A B : QCat.{u}} {f : A ⟶ B}
    (hf : QCat.IsCategoricalEquivalence f) (c : join Δ[0] K ⟶ A.obj) :
    IsLimitCone (c ≫ f.hom) ↔ IsLimitCone c := by
  have := A.property
  have := B.property
  obtain ⟨e, rfl⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence f).1 hf
  obtain ⟨a, ha⟩ := QCat.exists_isEquivalence_of_iso e.unit.symm
  obtain ⟨b, hb⟩ := QCat.exists_isEquivalence_of_iso e.counit
  have h₁ : Related (e.hom.hom ≫ e.inv.hom) (𝟙 A.obj) := related_of_edge a ha
  have h₂ : Related (e.inv.hom ≫ e.hom.hom) (𝟙 B.obj) := related_of_edge b hb
  refine ⟨isLimitCone_of_comp h₁, fun h ↦ isLimitCone_of_comp h₂ ?_⟩
  rw [Category.assoc, (h₁.pre c).isLimitCone_iff, Category.comp_id]
  exact h

/-- Limit cones in a product are detected by the projections. -/
theorem isLimitCone_of_pi {ι : Type v} [Small.{u} ι] {W : ι → SSet.{u}} [Limits.HasProduct W]
    {c : join Δ[0] K ⟶ ∏ᶜ W} (h : ∀ i, IsLimitCone (c ≫ Limits.Pi.π W i)) : IsLimitCone c := by
  rw [isLimitCone_iff]
  intro n τ hτ
  have h' (i : ι) : ∃ σ, join.map ∂Δ[n + 1].ι (𝟙 K) ≫ σ = τ ≫ Limits.Pi.π W i :=
    (isLimitCone_iff _).1 (h i) n _ (by rw [← hτ, Category.assoc])
  choose σ hσ using h'
  refine ⟨Limits.Pi.lift σ, Limits.Pi.hom_ext _ _ fun i ↦ ?_⟩
  rw [Category.assoc]
  exact (congrArg (_ ≫ ·) (Limits.limit.lift_π (Limits.Fan.mk _ σ) ⟨i⟩)).trans (hσ i)

/-- The projections of a limit cone in a product are limit cones. -/
theorem isLimitCone_pi {ι : Type v} [Small.{u} ι] {W : ι → SSet.{u}} [Limits.HasProduct W]
    {c : join Δ[0] K ⟶ ∏ᶜ W} (h : IsLimitCone c) (i : ι) :
    IsLimitCone (c ≫ Limits.Pi.π W i) := by
  classical
  rw [isLimitCone_iff] at h ⊢
  intro n τ hτ
  -- Extend by the constant family of cones in the other factors.
  let r : join (∂Δ[n + 1] : SSet) K ⟶ join Δ[0] K := join.map (stdSimplex.isTerminalObj₀.from _) (𝟙 K)
  have hr : join.map (lastVertex n) (𝟙 K) ≫ r = 𝟙 _ := by
    rw [← join.map_comp, stdSimplex.isTerminalObj₀.hom_ext (lastVertex n ≫ _) (𝟙 _),
      Category.id_comp, join.map_id]
  let σ (j : ι) : join (∂Δ[n + 1] : SSet) K ⟶ W j :=
    Function.update (fun j ↦ r ≫ c ≫ Limits.Pi.π W j) i τ j
  have hσ (j : ι) : Limits.Pi.lift σ ≫ Limits.Pi.π W j = σ j :=
    Limits.limit.lift_π (Limits.Fan.mk _ σ) ⟨j⟩
  obtain ⟨l, hl⟩ := h n (Limits.Pi.lift σ) (Limits.Pi.hom_ext _ _ fun j ↦ by
    rw [Category.assoc, hσ]
    by_cases hj : j = i
    · subst hj
      simp only [σ, Function.update_self, hτ]
    · simp only [σ, Function.update_of_ne hj, reassoc_of% hr])
  refine ⟨l ≫ Limits.Pi.π W i, ?_⟩
  rw [← Category.assoc, hl, hσ]
  simp only [σ, Function.update_self]

/-- A limit cone over a diagram gives one over each naturally equivalent diagram. -/
theorem Related.exists_isLimitCone [Quasicategory Y] {f g : K ⟶ Y} (h : Related f g)
    {c : join Δ[0] K ⟶ Y} (hc : IsLimitCone c) (hg : join.inr _ _ ≫ c = g) :
    ∃ c', join.inr _ _ ≫ c' = f ∧ IsLimitCone c' := by
  obtain ⟨H, h₀, h₁⟩ := h
  have := isom.rlp_evalAt (C := Y) 1 _
    (MorphismProperty.monomorphisms.infer_property (join.inr Δ[0] K))
  have sq : CommSq H (join.inr Δ[0] K)
      ((isom Y).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) Y) c := ⟨by rw [h₁, hg]⟩
  have hr : Related (sq.lift ≫ (isom Y).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) Y) c :=
    ⟨sq.lift, rfl, sq.fac_right⟩
  exact ⟨_, by rw [← Category.assoc, sq.fac_left, h₀], hr.isLimitCone_iff.2 hc⟩

/-- Limit cones lift along categorical equivalences. -/
theorem exists_isLimitCone_of_isCategoricalEquivalence {A B : QCat.{u}} {f : A ⟶ B}
    (hf : QCat.IsCategoricalEquivalence f) (q : K ⟶ A.obj) {c : join Δ[0] K ⟶ B.obj}
    (hc : IsLimitCone c) (hq : join.inr _ _ ≫ c = q ≫ f.hom) :
    ∃ c', join.inr _ _ ≫ c' = q ∧ IsLimitCone c' := by
  have := A.property
  have := B.property
  obtain ⟨e, rfl⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence f).1 hf
  obtain ⟨a, ha⟩ := QCat.exists_isEquivalence_of_iso e.unit
  obtain ⟨b, hb⟩ := QCat.exists_isEquivalence_of_iso e.counit
  have h₁ : Related (𝟙 A.obj) (e.hom.hom ≫ e.inv.hom) := related_of_edge a ha
  have h₂ : Related (e.inv.hom ≫ e.hom.hom) (𝟙 B.obj) := related_of_edge b hb
  have h₃ : IsLimitCone (c ≫ e.inv.hom) := by
    refine (isLimitCone_comp_iff_of_isCategoricalEquivalence hf _).1 ?_
    rw [Category.assoc]
    exact (h₂.pre c).isLimitCone_iff.2 (by rwa [Category.comp_id])
  obtain ⟨c', hc', hc''⟩ := (h₁.pre q).exists_isLimitCone h₃ (by
    rw [← Category.assoc, hq, Category.assoc])
  exact ⟨c', by rw [hc', Category.comp_id], hc''⟩

end Related

end Masullo.Complete.EInfinity.SectionLimit
