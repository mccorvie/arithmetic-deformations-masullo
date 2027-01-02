module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Cell
import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Cells

/-!
# Extending families of cones over a product

Families of cones over `F` parametrized by `Z` extend from a subobject, provided that the last
vertex of every new simplex carries a limit cone. For `Z = S ⊗ N` the relative join is the product
of `S` with the ordinary join of `N`, so such a family is a cone in the sections.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

section Extension

variable {A K X Z : SSet.{u}} {C : Type u} [Category.{u} C] {p : X ⟶ nerve C}
  {F : nerve C ⊗ K ⟶ X}

private theorem last_mem_boundary (n : ℕ) (v : (∂Δ[n] : SSet.{u}) _⦋0⦌) : n ≠ 0 := by
  rintro rfl
  exact ((le_of_eq boundary_zero) _ v.property).elim

/-- **Extending a family of cones.** Suppose that the last vertex of every simplex of `Z` which is
not in `A` satisfies `P`, that the given family over `A` consists of limit cones at the vertices
satisfying `P`, and that there is a limit cone in the fibre at every vertex not in `A`. Then the
family extends to `Z`, with limit cones at all vertices satisfying `P`. -/
theorem exists_cone_extension [CoCartesianFibration p] (hF : F ≫ p = fst _ _) (j : A ⟶ Z) [Mono j]
    (z : Z ⟶ nerve C) (c : Cones p F (j ≫ z)) (P : Z _⦋0⦌ → Prop)
    (hc : ∀ a, P (j.app _ a) → c.LimitAt hF a)
    (hP : ∀ (n : ℕ) (x : Δ[n] ⟶ Z), yonedaEquiv x ∉ (Subcomplex.range j).obj _ →
      P (x.app _ (stdSimplex.obj₀Equiv.symm (Fin.last n))))
    (h₀ : ∀ v, v ∉ (Subcomplex.range j).obj _ →
      ∃ d, slice.IsLimit (fibreDiagram hF (z.app _ v)) d) :
    ∃ c' : Cones p F z, c'.pull j rfl = c ∧ ∀ v, P v → c'.LimitAt hF v := by
  let a : (Subcomplex.range j : SSet) ⟶ relSlice p F := inv (Subcomplex.toRange j) ≫ classify c
  have ha : a ≫ relSlice.π p F = (Subcomplex.range j).ι ≫ z := by
    rw [Category.assoc, classify_π, IsIso.inv_comp_eq, Subcomplex.toRange_ι_assoc]
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_lift_of_cells (relSlice.π p F) z a ha P (IsLimitVertex hF)
    (by
      rintro _ ⟨v, rfl⟩ hv
      have h₁ : a.app _ ⟨j.app _ v, ⟨v, rfl⟩⟩ = (classify c).app _ v := by
        have h₂ : Subcomplex.toRange j ≫ a = classify c := IsIso.hom_inv_id_assoc _ _
        exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ _) v
      rw [h₁, isLimitVertex_app_iff hF _ (classify_π c), realize_classify]
      exact hc v hv)
    (fun n x hx t ht hPt ↦ by
      obtain ⟨c', hc'₁, hc'₂⟩ := exists_cell_fill hF (x ≫ z) (realize hF t ht)
        (fun hn ↦ by
          subst hn
          have hx' : x.app _ (stdSimplex.obj₀Equiv.symm (Fin.last 0)) = yonedaEquiv x := by
            have h₁ : stdSimplex.obj₀Equiv.symm (Fin.last 0) = yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
              stdSimplex.ext _ _ fun j ↦ Subsingleton.elim (α := Fin 1) _ _
            rw [h₁, ← SSet.yonedaEquiv_comp, Category.id_comp]
          have h₂ := h₀ _ hx
          rw [← hx'] at h₂
          exact h₂)
        (fun v hv ↦ by
          rw [← isLimitVertex_app_iff]
          refine hPt v ?_
          rw [hv]
          exact hP n x hx)
      have hs : ∂Δ[n].ι ≫ classify c' = t := by
        rw [comp_classify c' _ rfl, hc'₁, classify_realize]
      refine ⟨classify c', hs, classify_π _, fun v hv ↦ ?_⟩
      by_cases hn : n = 0
      · rw [isLimitVertex_app_iff hF _ (classify_π c'), realize_classify]
        exact hc'₂ hn v
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        have hv' : v ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj _ := by
          rw [boundary_obj_eq_univ 0 (n + 1)]
          trivial
        have h := hPt ⟨v, hv'⟩ hv
        rw [← hs] at h
        exact h)
  refine ⟨realize hF l hl₂, ?_, fun v hv ↦ (isLimitVertex_app_iff hF l hl₂ v).1 (hl₃ v hv)⟩
  have h₁ : j ≫ l = classify c := by
    calc j ≫ l = Subcomplex.toRange j ≫ (Subcomplex.range j).ι ≫ l :=
          (Subcomplex.toRange_ι_assoc _ _).symm
      _ = classify c := by rw [hl₁, IsIso.hom_inv_id_assoc]
  rw [realize_pull hF l hl₂ j rfl]
  have h₂ (φ : A ⟶ relSlice p F) (hφ : φ = classify c) (h) : realize hF φ (z := j ≫ z) h = c := by
    subst hφ
    exact realize_classify hF c h
  exact h₂ _ h₁ _

end Extension

section Product

variable {K S N N' Y : SSet.{u}}

variable (K S N) in
/-- The relative join of the projection `S ⊗ N ⟶ S` maps to the product of `S` with a join. -/
noncomputable def toProd : (relJoin K (fst S N) : SSet) ⟶ S ⊗ join N K :=
  lift (relJoin.base _) (relJoin.toJoin _ ≫ join.map (snd S N) (𝟙 K))

@[reassoc (attr := simp)]
theorem toProd_fst : toProd K S N ≫ fst _ _ = relJoin.base _ := lift_fst _ _

@[reassoc (attr := simp)]
theorem toProd_snd : toProd K S N ≫ snd _ _ = relJoin.toJoin _ ≫ join.map (snd S N) (𝟙 K) :=
  lift_snd _ _

private theorem exists_prod_lift (y : Y ⟶ S) (w : Y ⟶ join N K) :
    ∃ w' : Y ⟶ join (S ⊗ N) K, Fits (fst S N) y w' ∧ w' ≫ join.map (snd S N) (𝟙 K) = w := by
  obtain ⟨⟨q, l, r⟩, rfl⟩ := join.homEquiv.symm.surjective w
  refine ⟨join.homEquiv.symm ⟨q, lift ((joinFiber q 0).ι ≫ y) l, r⟩, fun T a n hn ↦ ?_, ?_⟩
  · have ha : Subcomplex.range a ≤ joinFiber q 0 := by
      rw [range_le_joinFiber_iff]
      refine (congrArg (a ≫ ·) (join.homEquiv_symm_comp_π
        ⟨q, lift ((joinFiber q 0).ι ≫ y) l, r⟩)).symm.trans ?_
      rw [reassoc_of% hn, join.inl_π, comp_const]
    rw [join.comp_homEquiv_symm_left ⟨q, lift ((joinFiber q 0).ι ≫ y) l, r⟩ ha,
      ← Category.assoc, cancel_mono] at hn
    rw [← hn, Category.assoc, lift_fst, Subcomplex.lift_ι_assoc]
  · apply join.homEquiv.injective
    rw [join.homEquiv_comp_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      JoinData.postcomp_mk, lift_snd, Category.comp_id]

private theorem prod_lift_unique {y : Y ⟶ S} {w w' : Y ⟶ join (S ⊗ N) K} (h : Fits (fst S N) y w)
    (h' : Fits (fst S N) y w')
    (hw : w ≫ join.map (snd S N) (𝟙 K) = w' ≫ join.map (snd S N) (𝟙 K)) : w = w' := by
  obtain ⟨⟨q, l, r⟩, rfl⟩ := join.homEquiv.symm.surjective w
  obtain ⟨⟨q', l', r'⟩, rfl⟩ := join.homEquiv.symm.surjective w'
  have h₁ := congrArg join.homEquiv hw
  rw [join.homEquiv_comp_map, join.homEquiv_comp_map, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, JoinData.postcomp_mk, JoinData.postcomp_mk, Category.comp_id,
    Category.comp_id] at h₁
  injection h₁ with h₂ h₃ h₄
  subst h₂
  obtain rfl := eq_of_heq h₄
  have h₃ := eq_of_heq h₃
  have h₅ := h _ _ (join.joinFiber_zero_ι_comp_homEquiv_symm ⟨q, l, r⟩)
  have h₆ := h' _ _ (join.joinFiber_zero_ι_comp_homEquiv_symm ⟨q, l', r⟩)
  obtain rfl := CartesianMonoidalCategory.hom_ext _ _ (h₅.trans h₆.symm) h₃
  rfl

instance isIso_toProd : IsIso (toProd K S N) := by
  obtain ⟨w, hw, hw'⟩ := exists_prod_lift (N := N) (K := K) (fst S (join N K)) (snd _ _)
  refine ⟨pair _ w hw, relJoin_ext ?_ ?_, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · rw [Category.assoc, pair_base, toProd_fst, Category.id_comp]
  · refine prod_lift_unique (y := relJoin.base _) ?_ ?_ ?_
    · have h := hw.comp (toProd K S N)
      rwa [toProd_fst, ← pair_toJoin _ w hw, ← Category.assoc] at h
    · have h := relJoin_fits (𝟙 (relJoin K (fst S N) : SSet))
      rwa [Category.id_comp] at h
    · rw [Category.id_comp, Category.assoc, Category.assoc, pair_toJoin_assoc, hw', toProd_snd]
  · rw [Category.assoc, toProd_fst, pair_base, Category.id_comp]
  · rw [Category.assoc, toProd_snd, pair_toJoin_assoc, hw', Category.id_comp]

@[reassoc]
theorem map_toProd (g : N ⟶ N') :
    relJoin.map (K := K) (S ◁ g) (whiskerLeft_fst _ _) ≫ toProd K S N' =
      toProd K S N ≫ S ◁ join.map g (𝟙 K) :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [← join.map_comp])

@[reassoc]
theorem side_toProd : relJoin.side _ ≫ toProd K S N = S ◁ join.inr N K :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [join.inr_map])

theorem ray_toProd (s : S _⦋0⦌) (n : N _⦋0⦌) :
    ray (K := K) (fst S N) (s, n) rfl ≫ toProd K S N =
      lift (SSet.const s) (join.map (SSet.const n) (𝟙 K)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, toProd_fst, ray_base, lift_fst]
    rfl
  · rw [Category.assoc, toProd_snd, ray_toJoin_assoc, ← join.map_comp, lift_snd, const_comp,
      Category.id_comp]
    rfl

end Product

end Masullo.Complete.EInfinity.SectionLimit
