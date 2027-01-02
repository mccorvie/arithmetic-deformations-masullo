module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Equivalence
import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Transformation
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.Join.IteratedSlice
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.FunctorCategory

/-!
# Limits of constant diagrams

An equivalence `x ⟶ y` is a limit cone over the one-point diagram `y`. If the identity of `K` has a
natural transformation to a constant map, the constant cone over a constant diagram on `K` is a
limit cone in every quasicategory. This applies to the nerve of a category with a terminal object,
hence to constant cosimplicial diagrams.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u v

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

section Point

variable {X X' : SSet.{u}}

private noncomputable abbrev Empty : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

private theorem not_nonempty_empty : ¬ Empty.{u}.Nonempty := fun ⟨e⟩ ↦ e.2

private theorem exists_isLimitCone_iff : ∃ j : join Δ[0] Empty.{u} ⟶ Δ[0],
    ∀ {W : SSet.{u}} (w : W _⦋0⦌),
      IsLimitCone (j ≫ yonedaEquiv.symm w) ↔ W.IsTerminalVertex w := by
  have := join.isIso_inl (K := Δ[0]) not_nonempty_empty.{u}
  refine ⟨inv (join.inl Δ[0] Empty), fun w ↦ ?_⟩
  unfold IsLimitCone
  rw [slice.isLimit_iff_isTerminalVertex_π _ not_nonempty_empty, slice.π_app,
    Equiv.apply_symm_apply, IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply]

private theorem isTerminalVertex_of_comp [Quasicategory X] {f : X ⟶ X'} {g : X' ⟶ X}
    (h : Related (f ≫ g) (𝟙 X)) {x : X _⦋0⦌} (hx : X'.IsTerminalVertex (f.app _ x)) :
    X.IsTerminalVertex x := by
  obtain ⟨j, hj⟩ := exists_isLimitCone_iff.{u}
  refine (hj x).1 (isLimitCone_of_comp h ?_)
  rw [Category.assoc, yonedaEquiv_symm_comp]
  exact (hj _).2 hx

/-- A vertex equivalent to a terminal vertex is terminal. -/
theorem isTerminalVertex_of_isEquivalence [Quasicategory X] {x y : X _⦋0⦌} (e : Edge x y)
    (he : e.IsEquivalence) (hy : X.IsTerminalVertex y) : X.IsTerminalVertex x := by
  obtain ⟨j, hj⟩ := exists_isLimitCone_iff.{u}
  let A : Δ[1] ⊗ Δ[0] ⟶ X := fst _ _ ≫ yonedaEquiv.symm e.edge
  have hA := related_of_family A fun z ↦ (Edge.isEquivalence_iff_of_edge_eq (by
    rw [Edge.mk'_edge, track, lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply])).1 he
  have h₀ : atEnd 0 _ ≫ A = yonedaEquiv.symm x := by
    rw [atEnd_fst_assoc, ← stdSimplex.δ_one_eq_const, Edge.δ_one_yonedaEquiv_symm]
  have h₁ : atEnd 1 _ ≫ A = yonedaEquiv.symm y := by
    rw [atEnd_fst_assoc, ← stdSimplex.δ_zero_eq_const, Edge.δ_zero_yonedaEquiv_symm]
  rw [h₀, h₁] at hA
  exact (hj x).1 ((hA.pre j).isLimitCone_iff.2 ((hj y).2 hy))

/-- A functor preserving one limit cone over a diagram preserves all of them. -/
theorem isLimit_map_of_isLimit {K : SSet.{u}} [Quasicategory X'] {q : K ⟶ X} (f : X ⟶ X')
    {c d : (slice q) _⦋0⦌} (hc : slice.IsLimit q c)
    (hc' : slice.IsLimit (q ≫ f) ((slice.map (𝟙 K) f (Category.id_comp _)).app _ c))
    (hd : slice.IsLimit q d) :
    slice.IsLimit (q ≫ f) ((slice.map (𝟙 K) f (Category.id_comp _)).app _ d) := by
  obtain ⟨e⟩ := hc.nonempty_edge d
  exact (slice.isLimit_iff _).2 (isTerminalVertex_of_isEquivalence _
    ((hd.isEquivalence hc e).map _) ((slice.isLimit_iff _).1 hc'))

private theorem rlp_map_inr [Quasicategory X] {x y : X _⦋0⦌} (e : Edge x y) (he : e.IsEquivalence)
    {σ : join Δ[0] Δ[0] ⟶ X} (hσ : (join.coneIso 0).hom ≫ yonedaEquiv.symm e.edge = σ)
    {q : Δ[0] ⟶ X} (hq : join.inr _ _ ≫ σ ≫ 𝟙 X = q) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (slice.map (join.inr _ _) (𝟙 X) hq) := by
  subst hσ hq
  have h := (Edge.isEquivalence_iff_rlp_slice_map e).1 he
  rw [← MorphismProperty.cancel_left_of_respectsIso
    (MorphismProperty.monomorphisms SSet.{u}).rlp
    (slice.map (p := yonedaEquiv.symm e.edge) (join.coneIso 0).hom (𝟙 X) (by simp)), slice.map_comp]
  have aux {q : Δ[0] ⟶ X} (hq : stdSimplex.δ 0 ≫ yonedaEquiv.symm e.edge ≫ 𝟙 X = q) :
      (MorphismProperty.monomorphisms SSet.{u}).rlp (slice.map (stdSimplex.δ 0) (𝟙 X) hq) := by
    obtain rfl : stdSimplex.δ 0 ≫ yonedaEquiv.symm e.edge = q := by rw [← hq, Category.comp_id]
    exact h
  simp only [join.inr_comp_coneIso_hom, Category.comp_id]
  exact aux _

/-- An equivalence is a limit cone over its target, viewed as a one-point diagram. -/
theorem isLimitCone_of_isEquivalence [Quasicategory X] {x y : X _⦋0⦌} (e : Edge x y)
    (he : e.IsEquivalence) :
    IsLimitCone ((join.coneIso 0).hom ≫ yonedaEquiv.symm e.edge) := by
  unfold IsLimitCone
  rw [slice.isLimit_iff, isTerminalVertex_iff_rlp_monomorphisms_π, ← slice.iteratedIso_hom_map_inr]
  refine MorphismProperty.comp_mem _ _ _ (MorphismProperty.rlp_of_isIso _ _)
    (rlp_map_inr e he ?_ _)
  have hv : ∀ {p : Δ[0] ⟶ X} (c : (slice p) _⦋0⦌),
      (slice.homEquiv (yonedaEquiv.symm c)).val = (slice.objEquiv c).val := fun c ↦ by
    have h := slice.objEquiv_app_coe (yonedaEquiv.symm c) (yonedaEquiv (𝟙 Δ[0]))
    rw [← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
      join.map_id, Category.id_comp] at h
    exact h.symm
  rw [hv, Equiv.apply_symm_apply]

end Point

section Constant

variable {K L M Y : SSet.{u}} (y : Y _⦋0⦌)

private theorem const_restrict (j : L ⟶ K) :
    j ≫ (SSet.const y : K ⟶ Y) ≫ 𝟙 Y = SSet.const y := by
  rw [Category.comp_id, comp_const]

/-- Restriction of cones over constant diagrams. -/
private noncomputable def res (j : L ⟶ K) :
    slice (SSet.const y : K ⟶ Y) ⟶ slice (SSet.const y : L ⟶ Y) :=
  slice.map j (𝟙 Y) (const_restrict y j)

private theorem res_comp (j : L ⟶ K) (i : M ⟶ L) : res y j ≫ res y i = res y (i ≫ j) := by
  simp [res, slice.map_comp]

private theorem res_id : res y (𝟙 K) = 𝟙 _ := slice.map_id _

/-- The constant cone. -/
private noncomputable def pt (K : SSet.{u}) : (slice (SSet.const y : K ⟶ Y)) _⦋0⦌ :=
  slice.objEquiv.symm ⟨SSet.const y, comp_const _ _⟩

private theorem res_pt (j : L ⟶ K) : (res y j).app _ (pt y K) = pt y L := by
  apply slice.objEquiv.injective
  apply Subtype.ext
  rw [res, slice.objEquiv_map_app_coe, pt, pt, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Category.comp_id, comp_const]

variable [Quasicategory Y]

private noncomputable abbrev Q (K : SSet.{u}) : QCat.{u} :=
  ⟨slice (SSet.const y : K ⟶ Y), inferInstance⟩

private noncomputable abbrev Res (j : L ⟶ K) : Q y K ⟶ Q y L := ObjectProperty.homMk (res y j)

private theorem Res_comp (j : L ⟶ K) (i : M ⟶ L) : Res y j ≫ Res y i = Res y (i ≫ j) :=
  ObjectProperty.hom_ext _ (res_comp y j i)

private theorem Res_id : Res y (𝟙 K) = 𝟙 _ := ObjectProperty.hom_ext _ (res_id y)

private theorem related_of_idempotent {A : QCat.{u}} {T : A ⟶ A}
    (hT : QCat.IsCategoricalEquivalence T) (h : T ≫ T = T) : Related T.hom (𝟙 A.obj) := by
  have := A.property
  obtain ⟨e, rfl⟩ := (QCat.isCategoricalEquivalence_iff_exists_equivalence T).1 hT
  obtain ⟨a, ha⟩ := QCat.exists_isEquivalence_of_iso
    ((Bicategory.rightUnitor e.hom).symm ≪≫ Bicategory.whiskerLeftIso e.hom e.unit ≪≫
      (Bicategory.associator _ _ _).symm ≪≫ eqToIso (by rw [h]) ≪≫ e.unit.symm)
  exact related_of_edge a ha

/-- **Limits of constant diagrams.** If the identity of `K` admits a natural transformation to the
constant map at `t`, the constant cone over each constant diagram on `K` is a limit cone. -/
theorem isLimitCone_const (H : K ⊗ Δ[1] ⟶ K) (t : K _⦋0⦌) (h₀ : ι₀ ≫ H = 𝟙 K)
    (h₁ : ι₁ ≫ H = SSet.const t) : IsLimitCone (SSet.const y : join Δ[0] K ⟶ Y) := by
  have e₀ : QCat.IsCategoricalEquivalence (Res y (ι₀ : K ⟶ K ⊗ Δ[1])) := by
    apply QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
    exact slice.rlp_map_of_leftAnodyneExtensions _ (leftAnodyneExtensions_ι₀ K)
  have sec (s : K ⊗ Δ[1] ⟶ K) (hs : ι₀ ≫ s = 𝟙 K) : QCat.IsCategoricalEquivalence (Res y s) := by
    refine .of_comp_right e₀ ?_
    rw [Res_comp, hs, Res_id]
    exact .id _
  have e₁ : QCat.IsCategoricalEquivalence (Res y (ι₁ : K ⟶ K ⊗ Δ[1])) := by
    refine .of_comp_left (sec (fst _ _) (ι₀_fst K)) ?_
    rw [Res_comp, ι₁_fst, Res_id]
    exact .id _
  have hT : QCat.IsCategoricalEquivalence (Res y (SSet.const t : K ⟶ K)) := by
    have := (sec H h₀).comp e₁
    rwa [Res_comp, h₁] at this
  have hr := related_of_idempotent hT (by rw [Res_comp, comp_const])
  have hf : (SSet.const t : K ⟶ K) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ yonedaEquiv.symm t := by
    rw [yonedaEquiv_symm_zero, comp_const]
  have hr' : Related (res y (yonedaEquiv.symm t) ≫ res y (SSet.const (stdSimplex.obj₀Equiv.symm 0)))
      (𝟙 (slice (SSet.const y : K ⟶ Y))) := by
    rw [res_comp, ← hf]
    exact hr
  suffices (slice (SSet.const y : K ⟶ Y)).IsTerminalVertex (pt y K) by
    have h := (isLimitCone_objEquiv (pt y K)).2 ((slice.isLimit_iff _).2 this)
    rwa [pt, Equiv.apply_symm_apply] at h
  refine isTerminalVertex_of_comp hr' ?_
  rw [res_pt]
  rw [← slice.isLimit_iff, ← isLimitCone_objEquiv, pt, Equiv.apply_symm_apply]
  have h := isLimitCone_of_isEquivalence (Edge.id y) (Edge.isEquivalence_id y)
  have hy : yonedaEquiv.symm (Edge.id y).edge = SSet.const y :=
    yonedaEquiv.injective (by
      rw [Equiv.apply_symm_apply, ← SSet.σ_zero_eq_yonedaEquiv_const, Edge.id_edge])
  rwa [hy, comp_const] at h

end Constant

section Terminal

variable {J : Type (max u v)} [Category.{v} J]

/-- The nerve of a category contracts to a terminal object. -/
theorem exists_contraction {t : J} (ht : Limits.IsTerminal t) :
    ∃ H : nerve J ⊗ Δ[1] ⟶ nerve J, ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = SSet.const (nerveEquiv.symm t) := by
  let α : 𝟭 J ⟶ (Functor.const J).obj t := { app j := ht.from j }
  let b : Δ[1] ⟶ (ihom (nerve J)).obj (nerve J) :=
    yonedaEquiv.symm (nerve.edgeMk α).edge ≫ TauCeti.nerveFunctorCategoryToIhom J J
  have key (F : J ⥤ J) : ihomObj₀Equiv _ _ ((TauCeti.nerveFunctorCategoryToIhom J J).app _
      (nerveEquiv.symm F)) = nerveMap F := by
    rw [← Equiv.eq_symm_apply, TauCeti.nerveFunctorCategoryToIhom_app_nerveEquiv_symm,
      ihomObj₀Equiv_symm_eq_unitHomEquiv]
    rfl
  refine ⟨MonoidalClosed.uncurry b, ?_, ?_⟩
  · rw [ι₀, ← ihomObj₀Equiv_app]
    exact key (𝟭 J)
  · rw [ι₁, ← ihomObj₀Equiv_app]
    exact key ((Functor.const J).obj t)

/-- The constant cone over a constant diagram is a limit cone whenever the index category has a
terminal object. -/
theorem isLimitCone_const_of_isTerminal {Y : SSet.{max u v}} [Quasicategory Y] {t : J}
    (ht : Limits.IsTerminal t) (y : Y _⦋0⦌) :
    IsLimitCone (SSet.const y : join Δ[0] (nerve J) ⟶ Y) := by
  obtain ⟨H, h₀, h₁⟩ := exists_contraction.{u, v} ht
  exact isLimitCone_const y H _ h₀ h₁

end Terminal

end Masullo.Complete.EInfinity.SectionLimit
