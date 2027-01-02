module

public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# Extending a partial lift one cell at a time

A partial lift, defined on a subcomplex `A` of `B`, extends to all of `B` as soon as every simplex
of `B` outside `A` can be filled relative to its boundary. A predicate on the vertices may be
carried along: this is how a relative limit is used at the last vertex of a cell only.
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

section Cells

variable {B E T : SSet.{u}}

/-- The pairs `(x, y)` over `T` for which `y` agrees with the given partial lift on every face of
`x` in `A`, and carries the good vertices to good vertices. -/
private def partialLifts {A : B.Subcomplex} (q : E ⟶ T) (b : B ⟶ T) (a : (A : SSet) ⟶ E)
    (P : B _⦋0⦌ → Prop) (G : E _⦋0⦌ → Prop) :
    (MonoidalCategoryStruct.tensorObj B E).Subcomplex where
  obj n := {z | b.app n z.1 = q.app n z.2 ∧
    (∀ (m : SimplexCategoryᵒᵖ) (f : n ⟶ m) (h : B.map f z.1 ∈ A.obj m),
      E.map f z.2 = a.app m ⟨B.map f z.1, h⟩) ∧
    ∀ f : n ⟶ op ⦋0⦌, P (B.map f z.1) → G (E.map f z.2)}
  map {n m} g z hz := by
    refine ⟨?_, fun k f h ↦ ?_, fun f hf ↦ ?_⟩
    · change b.app m (B.map g z.1) = q.app m (E.map g z.2)
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hz.1]
    · change B.map f (B.map g z.1) ∈ A.obj k at h
      change E.map f (E.map g z.2) = a.app k ⟨B.map f (B.map g z.1), h⟩
      have h' : B.map (g ≫ f) z.1 ∈ A.obj k := by rwa [Functor.map_comp_apply]
      rw [← Functor.map_comp_apply, hz.2.1 k (g ≫ f) h']
      congr 2
      rw [Functor.map_comp_apply]
    · change P (B.map f (B.map g z.1)) at hf
      change G (E.map f (E.map g z.2))
      rw [← Functor.map_comp_apply] at hf ⊢
      exact hz.2.2 _ hf

/-- **Cellwise extension of a partial lift.** Let `a` be a lift of `b : B ⟶ T` through
`q : E ⟶ T` defined on the subcomplex `A`. Suppose that every simplex of `B` outside `A` can be
filled in `E` relative to its boundary, where the boundary, and the filler, carry the vertices in
`P` to vertices in `G`. Then `a` extends to a lift on `B` carrying `P` to `G`. -/
theorem exists_lift_of_cells {A : B.Subcomplex} (q : E ⟶ T) (b : B ⟶ T) (a : (A : SSet) ⟶ E)
    (ha : a ≫ q = A.ι ≫ b) (P : B _⦋0⦌ → Prop) (G : E _⦋0⦌ → Prop)
    (hG : ∀ (v : B _⦋0⦌) (hv : v ∈ A.obj _), P v → G (a.app _ ⟨v, hv⟩))
    (cell : ∀ (n : ℕ) (x : Δ[n] ⟶ B), yonedaEquiv x ∉ A.obj _ →
      ∀ t : (∂Δ[n] : SSet) ⟶ E, t ≫ q = ∂Δ[n].ι ≫ x ≫ b →
        (∀ v : (∂Δ[n] : SSet) _⦋0⦌, P (x.app _ v.val) → G (t.app _ v)) →
          ∃ s : Δ[n] ⟶ E, ∂Δ[n].ι ≫ s = t ∧ s ≫ q = x ≫ b ∧
            ∀ v, P (x.app _ v) → G (s.app _ v)) :
    ∃ l : B ⟶ E, A.ι ≫ l = a ∧ l ≫ q = b ∧ ∀ v, P v → G (l.app _ v) := by
  let W := partialLifts q b a P G
  let r : (W : SSet) ⟶ B := W.ι ≫ CartesianMonoidalCategory.fst B E
  have hr : (MorphismProperty.monomorphisms SSet.{u}).rlp r := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {t x} sq ↦ ?_⟩
    let t₂ : (∂Δ[n] : SSet) ⟶ E := t ≫ W.ι ≫ CartesianMonoidalCategory.snd B E
    have ht₁ (m) (z : (∂Δ[n] : SSet).obj m) : (t.app m z).val.1 = x.app m z.val := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w m) z
      exact h
    have key : ∃ s : Δ[n] ⟶ E, ∂Δ[n].ι ≫ s = t₂ ∧
        ∀ m (z : (Δ[n] : SSet).obj m), (x.app m z, s.app m z) ∈ W.obj m := by
      by_cases hx : yonedaEquiv x ∈ A.obj _
      · have hxA : Subcomplex.range x ≤ A := by
          rwa [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
        refine ⟨Subcomplex.lift x hxA ≫ a, ?_, fun m z ↦ ⟨?_, fun k f h ↦ ?_, fun f hf ↦ ?_⟩⟩
        · ext m z
          have h := (t.app m z).property.2.1 m (𝟙 m) (by
            rw [ht₁, Functor.map_id_apply]
            exact hxA _ ⟨z.val, rfl⟩)
          rw [Functor.map_id_apply] at h
          refine Eq.trans ?_ h.symm
          change a.app m ⟨x.app m z.val, _⟩ = _
          congr 2
          rw [ht₁, Functor.map_id_apply]
        · have h := ConcreteCategory.congr_hom (NatTrans.congr_app ha m)
            ⟨x.app m z, hxA _ ⟨z, rfl⟩⟩
          exact h.symm
        · change E.map f (a.app m ⟨x.app m z, _⟩) = _
          rw [← NatTrans.naturality_apply]
          rfl
        · change G (E.map f (a.app m ⟨x.app m z, _⟩))
          rw [← NatTrans.naturality_apply]
          exact hG _ _ hf
      · obtain ⟨s, hs₁, hs₂, hs₃⟩ := cell n x hx t₂ (by
          ext m z
          have h := (t.app m z).property.1
          rw [ht₁] at h
          exact h.symm) (fun v hv ↦ by
            have h := (t.app _ v).property.2.2 (𝟙 _)
            rw [Functor.map_id_apply, Functor.map_id_apply, ht₁] at h
            exact h hv)
        refine ⟨s, hs₁, fun m z ↦ ⟨?_, fun k f h ↦ ?_, fun f hf ↦ ?_⟩⟩
        · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hs₂ m) z).symm
        · change B.map f (x.app m z) ∈ A.obj k at h
          change E.map f (s.app m z) = _
          rw [← NatTrans.naturality_apply] at h ⊢
          by_cases hz : (Δ[n] : SSet).map f z ∈ (∂Δ[n]).obj k
          · have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hs₁ k) ⟨_, hz⟩
            refine h₁.trans ?_
            have h₂ := (t.app k ⟨_, hz⟩).property.2.1 k (𝟙 k) (by
              rw [ht₁, Functor.map_id_apply]
              exact h)
            rw [Functor.map_id_apply] at h₂
            refine h₂.trans ?_
            congr 2
            rw [ht₁, Functor.map_id_apply]
            exact NatTrans.naturality_apply x f z
          · exfalso
            apply hx
            induction k using Opposite.rec with | op k
            induction k using SimplexCategory.rec with | _ k
            -- A simplex outside the boundary is surjective, hence has a section.
            obtain ⟨g, hg⟩ : ∃ g : ⦋k⦌ ⟶ ⦋n⦌, stdSimplex.objEquiv.symm g =
                (Δ[n] : SSet).map f z := ⟨_, Equiv.symm_apply_apply _ _⟩
            have hsurj : Function.Surjective g.toOrderHom := by
              intro j
              by_contra hj
              refine hz ((mem_boundary_iff_notMem_range _).2 ⟨j, ?_⟩)
              rintro ⟨i, hi⟩
              exact hj ⟨i, by rw [← hi, ← hg]; rfl⟩
            have : Epi g := SimplexCategory.epi_iff_surjective.2 hsurj
            have := isSplitEpi_of_epi g
            have h₁ : x.app _ ((Δ[n] : SSet).map f z) = B.map g.op (yonedaEquiv x) := by
              rw [← hg]
              exact (yonedaEquiv_symm_app_objEquiv_symm (yonedaEquiv x) g ▸ by simp)
            rw [h₁] at h
            have h₂ : B.map (section_ g).op (B.map g.op (yonedaEquiv x)) ∈ A.obj _ :=
              A.map (section_ g).op h
            rw [← Functor.map_comp_apply, ← op_comp, IsSplitEpi.id, op_id,
              Functor.map_id_apply] at h₂
            exact h₂
        · change P (B.map f (x.app m z)) at hf
          change G (E.map f (s.app m z))
          rw [← NatTrans.naturality_apply] at hf ⊢
          exact hs₃ _ hf
    obtain ⟨s, hs₁, hs₂⟩ := key
    have hW : Subcomplex.range (CartesianMonoidalCategory.lift x s) ≤ W := by
      rintro m _ ⟨z, rfl⟩
      exact hs₂ m z
    have hι : Subcomplex.lift _ hW ≫ W.ι = _ := Subcomplex.lift_ι _ hW
    refine ⟨⟨{ l := Subcomplex.lift _ hW
               fac_left := ?_
               fac_right := ?_ }⟩⟩
    · rw [← cancel_mono W.ι, Category.assoc, hι]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← sq.w, Category.assoc]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, hs₁, Category.assoc]
    · rw [← Category.assoc, hι, CartesianMonoidalCategory.lift_fst]
  have := isSplitEpi_of_rlp_monomorphisms hr
  let s := section_ r
  have hs : s ≫ r = 𝟙 B := IsSplitEpi.id r
  have hs' (m) (z : B.obj m) : (s.app m z).val.1 = z := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hs m) z
    exact h
  refine ⟨s ≫ W.ι ≫ CartesianMonoidalCategory.snd B E, ?_, ?_, fun v hv ↦ ?_⟩
  · ext m z
    have h := (s.app m z.val).property.2.1 m (𝟙 m) (by
      rw [hs', Functor.map_id_apply]; exact z.property)
    rw [Functor.map_id_apply] at h
    exact h.trans (congrArg (a.app m) (Subtype.ext (by
      dsimp only
      rw [hs', Functor.map_id_apply])))
  · ext m z
    have h := (s.app m z).property.1
    rw [hs'] at h
    exact h.symm
  · have h := (s.app _ v).property.2.2 (𝟙 _)
    rw [Functor.map_id_apply, Functor.map_id_apply, hs'] at h
    exact h hv

end Cells

end Masullo.Complete.EInfinity.SectionLimit
