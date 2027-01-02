module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.Coslice
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Composites of coCartesian edges

Over a quasicategory the composite of two coCartesian edges of an inner fibration is coCartesian.
The composite may be any third side of a triangle on the two edges.
-/

public section

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

section Filling

variable {C D K L X S : SSet.{u}}

private theorem slice_fill {i : L ⟶ K} {p : X ⟶ S} {σ : K ⟶ X}
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp (slice.restrictionMap i p σ))
    (j : C ⟶ D) [Mono j] (a : C ⟶ slice σ) (b : join D L ⟶ X) (t : join D K ⟶ S)
    (hb : join.inr _ _ ≫ b = i ≫ σ) (ht : join.inr _ _ ≫ t = σ ≫ p)
    (hab : join.map (𝟙 _) i ≫ (slice.homEquiv a).val = join.map j (𝟙 _) ≫ b)
    (hat : (slice.homEquiv a).val ≫ p = join.map j (𝟙 _) ≫ t)
    (hbt : b ≫ p = join.map (𝟙 _) i ≫ t) :
    ∃ l : join D K ⟶ X, join.map j (𝟙 _) ≫ l = (slice.homEquiv a).val ∧
      join.map (𝟙 _) i ≫ l = b ∧ l ≫ p = t := by
  have := h j (MorphismProperty.monomorphisms.infer_property _)
  let B : D ⟶ slice (i ≫ σ) := slice.homEquiv.symm ⟨b, hb⟩
  let T : D ⟶ slice (σ ≫ p) := slice.homEquiv.symm ⟨t, ht⟩
  have hB : (slice.homEquiv B).val = b := by simp [B]
  have hT : (slice.homEquiv T).val = t := by simp [T]
  have sq : CommSq a j (slice.restrictionMap i p σ) (Limits.pullback.lift B T (by
      apply slice.hom_ext
      rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_map_coe, hB, hT, Category.comp_id,
        ← hbt]
      simp)) := ⟨by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc, slice.restrictionMap_fst, Limits.pullback.lift_fst]
      apply slice.hom_ext
      rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_coe, hB, Category.comp_id, hab]
    · rw [Category.assoc, Category.assoc, slice.restrictionMap_snd, Limits.pullback.lift_snd]
      apply slice.hom_ext
      rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_coe, hT, ← hat]
      simp⟩
  refine ⟨(slice.homEquiv sq.lift).val, ?_, ?_, ?_⟩
  · rw [← slice.homEquiv_comp_coe, sq.fac_left]
  · have h' := congrArg (· ≫ Limits.pullback.fst _ _) sq.fac_right
    simp only [Category.assoc, slice.restrictionMap_fst, Limits.pullback.lift_fst] at h'
    exact ((congrArg (join.map _ _ ≫ ·) (Category.comp_id _)).symm.trans
      (slice.homEquiv_comp_map_coe sq.lift i (𝟙 X) (by simp)).symm).trans
        ((congrArg (fun k ↦ (slice.homEquiv k).val) h').trans hB)
  · have h' := congrArg (· ≫ Limits.pullback.snd _ _) sq.fac_right
    simp only [Category.assoc, slice.restrictionMap_snd, Limits.pullback.lift_snd] at h'
    refine Eq.trans (Eq.trans ?_ (slice.homEquiv_comp_map_coe sq.lift (𝟙 K) p (by simp)).symm)
      ((congrArg (fun k ↦ (slice.homEquiv k).val) h').trans hT)
    simp

/-- Extension of a relative cone from a subdiagram and a smaller parameter space. -/
private theorem join_fill {i : L ⟶ K} {p : X ⟶ S} {σ : K ⟶ X}
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp (slice.restrictionMap i p σ))
    (j : C ⟶ D) [Mono j] (a : join C K ⟶ X) (b : join D L ⟶ X) (t : join D K ⟶ S)
    (ha : join.inr _ _ ≫ a = σ)
    (hab : join.map (𝟙 _) i ≫ a = join.map j (𝟙 _) ≫ b)
    (hat : a ≫ p = join.map j (𝟙 _) ≫ t) (hbt : b ≫ p = join.map (𝟙 _) i ≫ t) :
    ∃ l : join D K ⟶ X, join.map j (𝟙 _) ≫ l = a ∧ join.map (𝟙 _) i ≫ l = b ∧ l ≫ p = t := by
  have e : (slice.homEquiv (slice.homEquiv.symm ⟨a, ha⟩)).val = a := by simp
  have hr := congrArg (join.inr _ _ ≫ ·) hab
  have ht := congrArg (join.inr _ _ ≫ ·) hat
  simp only [join.inr_map_assoc, Category.id_comp, reassoc_of% ha, ha] at hr ht
  obtain ⟨l, h₁, h₂, h₃⟩ := slice_fill h j (slice.homEquiv.symm ⟨a, ha⟩) b t hr.symm ht.symm
    (by rw [e, hab]) (by rw [e, hat]) hbt
  exact ⟨l, h₁.trans e, h₂, h₃⟩

/-- Extension of a relative cone from a subdiagram, with the diagram prescribed. -/
private theorem join_fill_diagram {i : L ⟶ K} {p : X ⟶ S} {σ : K ⟶ X}
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp (slice.restrictionMap i p σ))
    (b : join D L ⟶ X) (t : join D K ⟶ S) (hb : join.inr _ _ ≫ b = i ≫ σ)
    (ht : join.inr _ _ ≫ t = σ ≫ p) (hbt : b ≫ p = join.map (𝟙 _) i ≫ t) :
    ∃ l : join D K ⟶ X, join.inr _ _ ≫ l = σ ∧ join.map (𝟙 _) i ≫ l = b ∧ l ≫ p = t := by
  have ext' {P : SSet.{u}} {Y : SSet.{u}} (f g : join ((⊥ : D.Subcomplex) : SSet) P ⟶ Y)
      (h : join.inr _ _ ≫ f = join.inr _ _ ≫ g) : f = g := by
    have := congrArg (fun k ↦ (slice.homEquiv k).val)
      (Subcomplex.isInitialBot.hom_ext (slice.homEquiv.symm ⟨f, h⟩)
        (slice.homEquiv.symm ⟨g, rfl⟩))
    simpa using this
  let a : ((⊥ : D.Subcomplex) : SSet) ⟶ slice σ := Subcomplex.isInitialBot.to _
  have ha := (slice.homEquiv a).property
  obtain ⟨l, h₁, h₂, h₃⟩ := slice_fill h (⊥ : D.Subcomplex).ι a b t hb ht
    (ext' _ _ (by simp [ha, hb])) (ext' _ _ (by simp [reassoc_of% ha, ht])) hbt
  refine ⟨l, ?_, h₂, h₃⟩
  rw [← ha, ← h₁]
  simp

/-- Glue two families of cones along a pushout of diagrams. -/
private theorem join_desc {K₀ K₁ K₂ P : SSet.{u}} {f : K₀ ⟶ K₁} {g : K₀ ⟶ K₂} {k₁ : K₁ ⟶ P}
    {k₂ : K₂ ⟶ P} (sq : IsPushout f g k₁ k₂) (a : join D K₁ ⟶ X) (b : join D K₂ ⟶ X)
    (h : join.map (𝟙 _) f ≫ a = join.map (𝟙 _) g ≫ b) :
    ∃ c : join D P ⟶ X, join.map (𝟙 _) k₁ ≫ c = a ∧ join.map (𝟙 _) k₂ ≫ c = b := by
  have hl := congrArg (join.inl _ _ ≫ ·) h
  simp only [join.inl_map_assoc, Category.id_comp] at hl
  let A : K₁ ⟶ coslice (join.inl _ _ ≫ b) := coslice.homEquiv.symm ⟨a, hl⟩
  let B : K₂ ⟶ coslice (join.inl _ _ ≫ b) := coslice.homEquiv.symm ⟨b, rfl⟩
  have hA : (coslice.homEquiv A).val = a := by simp [A]
  have hB : (coslice.homEquiv B).val = b := by simp [B]
  have w : f ≫ A = g ≫ B := coslice.hom_ext (by
    rw [coslice.homEquiv_comp_coe, coslice.homEquiv_comp_coe, hA, hB, h])
  refine ⟨(coslice.homEquiv (sq.desc A B w)).val, ?_, ?_⟩
  · rw [← coslice.homEquiv_comp_coe, sq.inl_desc, hA]
  · rw [← coslice.homEquiv_comp_coe, sq.inr_desc, hB]

private theorem join_ext {K₀ K₁ K₂ P : SSet.{u}} {f : K₀ ⟶ K₁} {g : K₀ ⟶ K₂} {k₁ : K₁ ⟶ P}
    {k₂ : K₂ ⟶ P} (sq : IsPushout f g k₁ k₂) {a b : join D P ⟶ X}
    (h₁ : join.map (𝟙 _) k₁ ≫ a = join.map (𝟙 _) k₁ ≫ b)
    (h₂ : join.map (𝟙 _) k₂ ≫ a = join.map (𝟙 _) k₂ ≫ b) : a = b := by
  have hl := congrArg (join.inl _ _ ≫ ·) h₁
  simp only [join.inl_map_assoc, Category.id_comp] at hl
  let A : P ⟶ coslice (join.inl _ _ ≫ b) := coslice.homEquiv.symm ⟨a, hl⟩
  let B : P ⟶ coslice (join.inl _ _ ≫ b) := coslice.homEquiv.symm ⟨b, rfl⟩
  have hA : (coslice.homEquiv A).val = a := by simp [A]
  have hB : (coslice.homEquiv B).val = b := by simp [B]
  have : A = B := sq.hom_ext
    (coslice.hom_ext (by rw [coslice.homEquiv_comp_coe, coslice.homEquiv_comp_coe, hA, hB, h₁]))
    (coslice.hom_ext (by rw [coslice.homEquiv_comp_coe, coslice.homEquiv_comp_coe, hA, hB, h₂]))
  rw [← hA, this, hB]

/-- A relative slice map is a trivial fibration when all relative cones extend. -/
private theorem rlp_of_fill {i : L ⟶ K} {p : X ⟶ S} {σ : K ⟶ X}
    (h : ∀ {C D : SSet.{u}} (j : C ⟶ D) [Mono j] (a : join C K ⟶ X) (b : join D L ⟶ X)
      (t : join D K ⟶ S), join.inr _ _ ≫ a = σ →
      join.map (𝟙 _) i ≫ a = join.map j (𝟙 _) ≫ b → a ≫ p = join.map j (𝟙 _) ≫ t →
      b ≫ p = join.map (𝟙 _) i ≫ t →
      ∃ l : join D K ⟶ X, join.map j (𝟙 _) ≫ l = a ∧ join.map (𝟙 _) i ≫ l = b ∧ l ≫ p = t) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (slice.restrictionMap i p σ) := by
  intro C D j hj
  have : Mono j := hj
  refine ⟨fun {a b} sq ↦ ?_⟩
  have h₁ := congrArg (fun k ↦ (slice.homEquiv (k ≫ Limits.pullback.fst _ _)).val) sq.w
  have h₂ := congrArg (fun k ↦ (slice.homEquiv (k ≫ Limits.pullback.snd _ _)).val) sq.w
  have h₃ := congrArg (fun k ↦ (slice.homEquiv (b ≫ k)).val)
    (Limits.pullback.condition (f := slice.map (p := i ≫ σ) (q := i ≫ σ ≫ p) (𝟙 L) p (by simp))
      (g := slice.map (p := σ ≫ p) (q := i ≫ σ ≫ p) i (𝟙 S) (by simp)))
  simp only [Category.assoc, slice.restrictionMap_fst, slice.restrictionMap_snd] at h₁ h₂
  rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_coe, Category.comp_id] at h₁
  rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_coe] at h₂
  simp only [← Category.assoc] at h₃
  rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_map_coe] at h₃
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := h j (slice.homEquiv a).val
    (slice.homEquiv (b ≫ Limits.pullback.fst _ _)).val
    (slice.homEquiv (b ≫ Limits.pullback.snd _ _)).val (slice.homEquiv a).property h₁
    (by simpa using h₂) (by simpa using h₃)
  have hl : join.inr _ _ ≫ l = σ := by
    rw [← (slice.homEquiv a).property, ← hl₁, join.inr_map_assoc, Category.id_comp]
  have e : (slice.homEquiv (slice.homEquiv.symm ⟨l, hl⟩)).val = l := by simp
  refine ⟨⟨⟨slice.homEquiv.symm ⟨l, hl⟩, ?_, ?_⟩⟩⟩
  · apply slice.hom_ext
    rw [slice.homEquiv_comp_coe, e, hl₁]
  · apply Limits.pullback.hom_ext
    · rw [Category.assoc, slice.restrictionMap_fst]
      apply slice.hom_ext
      rw [slice.homEquiv_comp_map_coe, e, Category.comp_id, hl₂]
    · rw [Category.assoc, slice.restrictionMap_snd]
      apply slice.hom_ext
      rw [slice.homEquiv_comp_map_coe, e, hl₃]
      simp

end Filling

section Triangle

variable {C D X S : SSet.{u}}

private theorem leftAnodyne_first :
    leftAnodyneExtensions (stdSimplex.δ 1 : Δ[0] ⟶ (Δ[1] : SSet.{u})) := by
  let e : Δ[0] ⟶ (Λ[1, 0] : SSet.{u}) := horn.ι 0 1 (by decide)
  have he : e ≫ Λ[1, 0].ι = stdSimplex.δ 1 := horn.ι_ι _ _ _
  have : IsIso e := horn.isIso_ι_one 0 1 (by decide)
  rw [← he, MorphismProperty.cancel_left_of_respectsIso leftAnodyneExtensions e]
  exact leftAnodyneExtensions.horn_ι (by decide)

private theorem mm {A A' A'' B B' B'' Y : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B') (f' : A' ⟶ A'')
    (g' : B' ⟶ B'') (h : join A'' B'' ⟶ Y) :
    join.map f g ≫ join.map f' g' ≫ h = join.map (f ≫ f') (g ≫ g') ≫ h :=
  (join.map_comp_assoc f g f' g' h).symm

/-- A family of cones over the long side of a triangle extends to the triangle. -/
private theorem extend_triangle (q : X ⟶ S) [InnerFibration q] (σ : Δ[2] ⟶ X)
    (a : join D Δ[1] ⟶ X) (t : join D Δ[2] ⟶ S) (ha : join.inr _ _ ≫ a = stdSimplex.δ 1 ≫ σ)
    (ht : join.inr _ _ ≫ t = σ ≫ q) (hat : a ≫ q = join.map (𝟙 _) (stdSimplex.δ 1) ≫ t) :
    ∃ l : join D Δ[2] ⟶ X, join.inr _ _ ≫ l = σ ∧
      join.map (𝟙 _) (stdSimplex.δ 1) ≫ l = a ∧ l ≫ q = t := by
  have e : (stdSimplex.δ 1 ≫ stdSimplex.δ 2 : Δ[0] ⟶ (Δ[2] : SSet.{u})) =
      stdSimplex.δ 1 ≫ stdSimplex.δ 1 := CosimplicialObject.δ_comp_δ _ (i := 1) (j := 1) le_rfl
  obtain ⟨l₁, h₁, h₂, h₃⟩ := join_fill_diagram (i := stdSimplex.δ 1) (p := q)
    (σ := stdSimplex.δ 2 ≫ σ)
    (slice.rlp_restrictionMap _ leftAnodyne_first q _) (join.map (𝟙 _) (stdSimplex.δ 1) ≫ a)
    (join.map (𝟙 _) (stdSimplex.δ 2) ≫ t) (by simp [ha, reassoc_of% e]) (by simp [ht])
    (by simp [hat, mm, e])
  obtain ⟨m, hm₁, hm₂⟩ := join_desc horn₂₀.isPushout l₁ a h₂
  have hmi : join.inr _ _ ≫ m = Λ[2, 0].ι ≫ σ := by
    refine horn₂₀.isPushout.hom_ext ?_ ?_
    · have := congrArg (join.inr _ _ ≫ ·) hm₁
      simpa [h₁] using this
    · have := congrArg (join.inr _ _ ≫ ·) hm₂
      simpa [ha] using this
  obtain ⟨l, h₄, h₅, h₆⟩ := join_fill_diagram (i := Λ[2, 0].ι) (p := q) (σ := σ)
    (slice.rlp_restrictionMap _ (leftAnodyneExtensions.horn_ι (by decide)) q _) m t hmi ht
    (join_ext horn₂₀.isPushout (by rw [reassoc_of% hm₁, h₃]; simp [mm]) (by rw [reassoc_of% hm₂, hat]; simp [mm]))
  refine ⟨l, h₄, ?_, h₆⟩
  rw [← hm₂, ← h₅]
  simp [mm]

/-- The Cartesian form of composition, along a triangle. -/
private theorem rlp_triangle [Quasicategory S] (p : X ⟶ S) [InnerFibration p] (σ : Δ[2] ⟶ X)
    (hf : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (slice.restrictionMap (stdSimplex.δ 0) p (stdSimplex.δ 2 ≫ σ)))
    (hg : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (slice.restrictionMap (stdSimplex.δ 0) p (stdSimplex.δ 0 ≫ σ))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (slice.restrictionMap (stdSimplex.δ 0) p (stdSimplex.δ 1 ≫ σ)) := by
  have e₁ : (stdSimplex.δ 0 ≫ stdSimplex.δ 2 : Δ[0] ⟶ (Δ[2] : SSet.{u})) =
      stdSimplex.δ 1 ≫ stdSimplex.δ 0 := CosimplicialObject.δ_comp_δ _ (i := 0) (j := 1) (by decide)
  have e₂ : (stdSimplex.δ 0 ≫ stdSimplex.δ 1 : Δ[0] ⟶ (Δ[2] : SSet.{u})) =
      stdSimplex.δ 0 ≫ stdSimplex.δ 0 := CosimplicialObject.δ_comp_δ _ (i := 0) (j := 0) le_rfl
  refine rlp_of_fill fun {C D} j _ a b t ha hab hat hbt ↦ ?_
  have htr : join.inr _ _ ≫ t = stdSimplex.δ 1 ≫ σ ≫ p := by
    have := congrArg (join.inr _ _ ≫ ·) hat
    simpa [reassoc_of% ha] using this.symm
  obtain ⟨T, hT₁, hT₂, -⟩ := extend_triangle (Limits.terminal.from S) (σ ≫ p) t
    (Limits.terminal.from _) htr (Limits.terminal.hom_ext _ _) (Limits.terminal.hom_ext _ _)
  obtain ⟨c, hc₁, hc₂, hc₃⟩ := extend_triangle p σ a (join.map j (𝟙 _) ≫ T) ha
    (by simp [hT₁]) (by rw [hat, ← hT₂]; simp [mm])
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := join_fill hg j (join.map (𝟙 _) (stdSimplex.δ 0) ≫ c) b
    (join.map (𝟙 _) (stdSimplex.δ 0) ≫ T) (by simp [hc₁])
    (by rw [← hab, ← hc₂]; simp [mm, e₂]) (by simp [hc₃, mm]) (by rw [hbt, ← hT₂]; simp [mm, e₂])
  obtain ⟨f, hf₁, hf₂, hf₃⟩ := join_fill hf j (join.map (𝟙 _) (stdSimplex.δ 2) ≫ c)
    (join.map (𝟙 _) (stdSimplex.δ 1) ≫ g) (join.map (𝟙 _) (stdSimplex.δ 2) ≫ T) (by simp [hc₁])
    (by
      have := congrArg (join.map (𝟙 _) (stdSimplex.δ 1) ≫ ·) hg₁
      simp only [mm, Category.id_comp, Category.comp_id] at this ⊢
      rw [this, e₁]) (by simp [hc₃, mm]) (by simp [hg₃, mm, e₁])
  obtain ⟨m, hm₁, hm₂⟩ := join_desc horn₂₁.isPushout f g hf₂
  have hcm : join.map (𝟙 _) Λ[2, 1].ι ≫ c = join.map j (𝟙 _) ≫ m := by
    apply join_ext horn₂₁.isPushout
    · have : join.map (𝟙 _) horn₂₁.ι₀₁ ≫ join.map j (𝟙 _) ≫ m = join.map j (𝟙 _) ≫ f := by
        rw [← hm₁]; simp [mm]
      rw [this, hf₁]; simp [mm]
    · have : join.map (𝟙 _) horn₂₁.ι₁₂ ≫ join.map j (𝟙 _) ≫ m = join.map j (𝟙 _) ≫ g := by
        rw [← hm₂]; simp [mm]
      rw [this, hg₁]; simp [mm]
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := join_fill
    (slice.rlp_restrictionMap _ (leftAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide)) p σ)
    j c m T hc₁ hcm hc₃
    (join_ext horn₂₁.isPushout (by rw [reassoc_of% hm₁, hf₃]; simp [mm]) (by rw [reassoc_of% hm₂, hg₃]; simp [mm]))
  refine ⟨join.map (𝟙 _) (stdSimplex.δ 1) ≫ l, ?_, ?_, by simp [hl₃, hT₂]⟩
  · rw [← hc₂, ← hl₁]; simp [mm]
  · have h' : join.map (𝟙 D) (stdSimplex.δ 0) ≫ g = b := hg₂
    rw [← h', ← hm₂, ← hl₂]
    simp [mm, e₂]

end Triangle

section Edges

variable {X S : SSet.{u}} [Quasicategory S] {p : X ⟶ S} [InnerFibration p] {x y z : X _⦋0⦌}

/-- The composite of two Cartesian edges is Cartesian. -/
theorem isCartesian_of_compStruct {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (c : f.CompStruct g h) (hf : f.IsCartesian p) (hg : g.IsCartesian p) : h.IsCartesian p := by
  have e (i : Fin 3) : stdSimplex.δ i ≫ yonedaEquiv.symm c.simplex =
      yonedaEquiv.symm (X.δ i c.simplex) := stdSimplex.δ_comp_yonedaEquiv_symm _ _
  have key := rlp_triangle p (yonedaEquiv.symm c.simplex)
  rw [e, e, e, c.d₀, c.d₁, c.d₂] at key
  exact (Edge.isCartesian_iff h p).2
    (key ((Edge.isCartesian_iff f p).1 hf) ((Edge.isCartesian_iff g p).1 hg))

/-- The composite of two coCartesian edges is coCartesian. -/
theorem isCoCartesian_of_compStruct {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (c : f.CompStruct g h) (hf : f.IsCoCartesian p) (hg : g.IsCoCartesian p) :
    h.IsCoCartesian p :=
  (Edge.isCoCartesian_iff_isCartesian_opEquiv h p).2
    (isCartesian_of_compStruct (Edge.CompStruct.opEquiv c)
      ((Edge.isCoCartesian_iff_isCartesian_opEquiv g p).1 hg)
      ((Edge.isCoCartesian_iff_isCartesian_opEquiv f p).1 hf))

end Edges

end Masullo.Complete.EInfinity.SectionLimit
