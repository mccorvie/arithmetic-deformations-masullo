module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Fibre
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Preorder

/-!
# Splitting a simplex along its map to a join

A simplex of `Δ[k] ⋆ L` whose first part hits every vertex of `Δ[k]` is a retract: its first part
has a section which picks the largest vertex in every fibre. A simplex of a strict Segal set which
factors over the first part is therefore recovered from its restriction along this section.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

section Descent

variable {K L : SSet.{u}} {P : Type u} [Preorder P]

open Classical in
private noncomputable def descVertex (a : K ⟶ nerve P) (b : L ⟶ nerve P)
    (v : (join K L) _⦋0⦌) : P :=
  if hv : v ∈ (joinFiber (join.univ K L).p 0).obj _ then
    nerveEquiv (a.app _ ((join.univ K L).left.app _ ⟨v, hv⟩))
  else nerveEquiv (b.app _ ((join.univ K L).right.app _
    ⟨v, (notMem_joinFiber_zero_iff_mem_one _).1 hv⟩))

private theorem descVertex_zero (a : K ⟶ nerve P) (b : L ⟶ nerve P) {v : (join K L) _⦋0⦌}
    (hv : v ∈ (joinFiber (join.univ K L).p 0).obj _) :
    descVertex a b v = nerveEquiv (a.app _ ((join.univ K L).left.app _ ⟨v, hv⟩)) := dite_eq_left hv

private theorem descVertex_one (a : K ⟶ nerve P) (b : L ⟶ nerve P) {v : (join K L) _⦋0⦌}
    (hv : v ∈ (joinFiber (join.univ K L).p 1).obj _) :
    descVertex a b v = nerveEquiv (b.app _ ((join.univ K L).right.app _ ⟨v, hv⟩)) :=
  dite_eq_right ((notMem_joinFiber_zero_iff_mem_one _).2 hv)

private theorem descVertex_le (a : K ⟶ nerve P) (b : L ⟶ nerve P)
    (h : ∀ (x : K _⦋0⦌) (y : L _⦋0⦌), nerveEquiv (a.app _ x) ≤ nerveEquiv (b.app _ y)) ⦃v w : (join K L) _⦋0⦌⦄
    (e : SSet.Edge v w) : descVertex a b v ≤ descVertex a b w := by
  by_cases hw : w ∈ (joinFiber (join.univ K L).p 0).obj _
  · have he := join.edge_mem_joinFiber_zero e hw
    have hv : v ∈ (joinFiber (join.univ K L).p 0).obj _ := by
      rw [← e.src_eq]
      exact (joinFiber (join.univ _ _).p 0).map (SimplexCategory.δ 1).op he
    rw [descVertex_zero a b hw, descVertex_zero a b hv]
    exact nerve.le_of_edge a ((e.toSubcomplex _ he).map (join.univ _ _).left)
  · have hw' := (notMem_joinFiber_zero_iff_mem_one _).1 hw
    rw [descVertex_one a b hw']
    by_cases hv : v ∈ (joinFiber (join.univ K L).p 0).obj _
    · rw [descVertex_zero a b hv]
      exact h _ _
    · have hv' := (notMem_joinFiber_zero_iff_mem_one _).1 hv
      rw [descVertex_one a b hv']
      exact nerve.le_of_edge b
        ((e.toSubcomplex _ (join.edge_mem_joinFiber_one e hv')).map (join.univ _ _).right)

/-- Maps to a preorder glue to the join when every value on the first factor is below every value
on the second. -/
private theorem exists_desc (a : K ⟶ nerve P) (b : L ⟶ nerve P)
    (h : ∀ (x : K _⦋0⦌) (y : L _⦋0⦌), nerveEquiv (a.app _ x) ≤ nerveEquiv (b.app _ y)) :
    ∃ s : join K L ⟶ nerve P, join.inl _ _ ≫ s = a ∧ join.inr _ _ ≫ s = b := by
  refine ⟨nerve.homOfVertex (descVertex a b) (descVertex_le a b h),
    nerve.hom_ext_of_preorder fun v ↦ ?_, nerve.hom_ext_of_preorder fun v ↦ ?_⟩
  · rw [comp_app, ConcreteCategory.comp_apply, nerve.nerveEquiv_homOfVertex_app,
      descVertex_zero a b (join.range_inl_le_joinFiber _ _ _ ⟨v, rfl⟩), join.univ_left_app_inl_app]
  · rw [comp_app, ConcreteCategory.comp_apply, nerve.nerveEquiv_homOfVertex_app,
      descVertex_one a b (join.range_inr_le_joinFiber _ _ _ ⟨v, rfl⟩), join.univ_right_app_inr_app]

private theorem exists_desc_stdSimplex {m : ℕ} (a : K ⟶ Δ[m]) (b : L ⟶ Δ[m])
    (h : ∀ x y, a.app (op ⦋0⦌) x 0 ≤ b.app (op ⦋0⦌) y 0) :
    ∃ s : join K L ⟶ Δ[m], join.inl _ _ ≫ s = a ∧ join.inr _ _ ≫ s = b := by
  obtain ⟨s, h₁, h₂⟩ := exists_desc (a ≫ (stdSimplex.isoNerve m).hom)
    (b ≫ (stdSimplex.isoNerve m).hom) (fun x y ↦ h x y)
  refine ⟨s ≫ (stdSimplex.isoNerve m).inv, ?_, ?_⟩
  · rw [← Category.assoc, h₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [← Category.assoc, h₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Descent

section Split

variable {S L : SSet.{u}} {k m : ℕ}

/-- The vertex of a standard simplex, as a map. -/
private def vtx (j : Fin (m + 1)) : (Δ[m] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm j

private theorem mem_vtx {q : (Δ[m] : SSet.{u}) ⟶ Δ[1]} {e : Fin 2} {j : Fin (m + 1)} :
    vtx j ∈ (joinFiber q e).obj _ ↔ yonedaEquiv q j = e := by
  rw [mem_joinFiber_iff]
  refine ⟨fun h ↦ (stdSimplex.hom_app_apply q _ 0).symm.trans (h 0), fun h i ↦ ?_⟩
  exact (stdSimplex.hom_app_apply q _ i).trans h

/-- The value of the first part of a simplex of a join on a vertex. -/
private def leftVal {q : (Δ[m] : SSet.{u}) ⟶ Δ[1]} (l : (joinFiber q 0 : SSet) ⟶ Δ[k])
    (j : Fin (m + 1)) (hj : yonedaEquiv q j = 0) : Fin (k + 1) :=
  l.app (op ⦋0⦌) ⟨vtx j, mem_vtx.2 hj⟩ 0

private theorem left_apply {q : (Δ[m] : SSet.{u}) ⟶ Δ[1]} (l : (joinFiber q 0 : SSet) ⟶ Δ[k])
    {a : ℕ} (y : Δ[m] _⦋a⦌) (hy : y ∈ (joinFiber q 0).obj _) (t : Fin (a + 1))
    (ht : yonedaEquiv q (y t) = 0) : l.app _ ⟨y, hy⟩ t = leftVal l (y t) ht :=
  stdSimplex.subcomplex_hom_app_apply l y hy t (mem_vtx.2 ht)

private theorem leftVal_mono {q : (Δ[m] : SSet.{u}) ⟶ Δ[1]} (l : (joinFiber q 0 : SSet) ⟶ Δ[k])
    {i j : Fin (m + 1)} (hij : i ≤ j) (hi : yonedaEquiv q i = 0) (hj : yonedaEquiv q j = 0) :
    leftVal l i hi ≤ leftVal l j hj := by
  have h : ∀ t, yonedaEquiv q (stdSimplex.edge.{u} m i j hij t) = 0 := by
    intro t
    fin_cases t
    · exact hi
    · exact hj
  have he : stdSimplex.edge m i j hij ∈ (joinFiber q 0).obj _ :=
    (mem_joinFiber_iff _ _ _).2 fun t ↦ (stdSimplex.hom_app_apply q _ t).trans (h t)
  have h₀ := left_apply l _ he 0 (h 0)
  have h₁ := left_apply l _ he 1 (h 1)
  have h₂ := stdSimplex.monotone_apply (l.app _ ⟨stdSimplex.edge m i j hij, he⟩) (Fin.zero_le 1)
  exact h₀.symm.le.trans (h₂.trans h₁.le)

/-- The map to a join whose second part is the identity. -/
@[expose] noncomputable def separate (q : (Δ[m] : SSet.{u}) ⟶ Δ[1])
    (l : (joinFiber q 0 : SSet) ⟶ Δ[k]) : Δ[m] ⟶ join Δ[k] (joinFiber q 1 : SSet) :=
  join.homEquiv.symm ⟨q, l, 𝟙 _⟩

private theorem exists_largest {q : (Δ[m] : SSet.{u}) ⟶ Δ[1]} (l : (joinFiber q 0 : SSet) ⟶ Δ[k])
    (hl : ∀ i, ∃ j hj, leftVal l j hj = i) :
    ∃ σ : Fin (k + 1) →o Fin (m + 1), (∀ i, ∃ h, leftVal l (σ i) h = i) ∧
      ∀ i j hj, leftVal l j hj = i → j ≤ σ i := by
  classical
  have h (i : Fin (k + 1)) : ∃ s, (∃ h, leftVal l s h = i) ∧
      ∀ j hj, leftVal l j hj = i → j ≤ s := by
    let A : Finset (Fin (m + 1)) := Finset.univ.filter fun j ↦ ∃ h, leftVal l j h = i
    have hA : A.Nonempty := by
      obtain ⟨j, hj⟩ := hl i
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    exact ⟨A.max' hA, (Finset.mem_filter.1 (A.max'_mem hA)).2, fun j hj h ↦
      A.le_max' j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, h⟩)⟩
  choose s hs₁ hs₂ using h
  refine ⟨⟨s, fun i i' hi ↦ ?_⟩, hs₁, hs₂⟩
  by_contra hlt
  obtain ⟨h₁, h₂⟩ := hs₁ i
  obtain ⟨h₃, h₄⟩ := hs₁ i'
  have h₅ := leftVal_mono l (not_le.1 hlt).le h₃ h₁
  rw [h₂, h₄] at h₅
  obtain rfl := le_antisymm hi h₅
  exact hlt le_rfl

private theorem eq_of_edges [S.IsStrictSegal] {y y' : Δ[m] ⟶ S}
    (h₀ : ∀ j : Fin (m + 1), SSet.yonedaEquiv.symm (vtx j) ≫ y = SSet.yonedaEquiv.symm (vtx j) ≫ y')
    (h : ∀ i : Fin m, stdSimplex.map (SimplexCategory.mkOfSucc i) ≫ y =
      stdSimplex.map (SimplexCategory.mkOfSucc i) ≫ y') : y = y' := by
  apply yonedaEquiv.injective
  apply (IsStrictSegal.segal (X := S) m).injective
  refine Path.ext ?_ ?_
  · funext j
    have h₁ := congrArg yonedaEquiv (h₀ j)
    have h₂ : SSet.yonedaEquiv.symm (vtx j) =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) := by
      rw [Equiv.symm_apply_eq]
      rfl
    rw [h₂, ← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality] at h₁
    exact h₁
  · funext i
    have h₁ := congrArg yonedaEquiv (h i)
    rw [← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality] at h₁
    exact h₁

private theorem leftVal_surjective {q : (Δ[m] : SSet.{u}) ⟶ Δ[1]}
    (l : (joinFiber q 0 : SSet) ⟶ Δ[k]) (hl : ¬ Subcomplex.range l ≤ ∂Δ[k]) (i : Fin (k + 1)) :
    ∃ j hj, leftVal l j hj = i := by
  by_contra h
  push Not at h
  apply hl
  rintro ⟨n⟩ _ ⟨⟨y, hy⟩, rfl⟩
  induction n using SimplexCategory.rec with | _ n
  rw [mem_boundary_iff_notMem_range]
  refine ⟨i, ?_⟩
  rintro ⟨t, ht⟩
  have h₁ : yonedaEquiv q (y t) = 0 :=
    (stdSimplex.hom_app_apply q _ t).symm.trans ((mem_joinFiber_iff _ _ _).1 hy t)
  exact h (y t) h₁ ((left_apply l y hy t h₁).symm.trans ht)

/-- **Splitting a simplex along its map to a join.** If the first part of the simplex hits every
vertex of `Δ[k]`, then `separate q l` has a section, and a simplex `y` of a strict Segal set whose
first part factors through `l` is recovered from its restriction to this section. -/
theorem exists_splitting {q : (Δ[m] : SSet.{u}) ⟶ Δ[1]}
    (l : (joinFiber q 0 : SSet) ⟶ Δ[k]) (hl : ¬ Subcomplex.range l ≤ ∂Δ[k]) :
    ∃ s : join Δ[k] (joinFiber q 1 : SSet) ⟶ Δ[m], s ≫ separate q l = 𝟙 _ ∧
      (∃ s₀ : Δ[k] ⟶ joinFiber q 0, s₀ ≫ l = 𝟙 _ ∧
        join.inl _ _ ≫ s = s₀ ≫ (joinFiber q 0).ι) ∧
      ∀ (S : SSet.{u}) [S.IsStrictSegal] (y : Δ[m] ⟶ S) (β : Δ[k] ⟶ S),
        (joinFiber q 0).ι ≫ y = l ≫ β → separate q l ≫ s ≫ y = y := by
  obtain ⟨σ, hσ₁, hσ₂⟩ := exists_largest l (leftVal_surjective l hl)
  let σ' : (Δ[k] : SSet.{u}) ⟶ Δ[m] := stdSimplex.map (SimplexCategory.mkHom σ)
  have hσ' {a : ℕ} (x : (Δ[k] : SSet.{u}) _⦋a⦌) (t : Fin (a + 1)) :
      σ'.app _ x t = σ (x t) := rfl
  have hr : Subcomplex.range σ' ≤ joinFiber q 0 := by
    rintro ⟨n⟩ _ ⟨x, rfl⟩
    induction n using SimplexCategory.rec with | _ n
    refine (mem_joinFiber_iff _ _ _).2 fun t ↦ (stdSimplex.hom_app_apply q _ t).trans ?_
    exact (hσ₁ (x t)).1
  let s₀ : Δ[k] ⟶ joinFiber q 0 := Subcomplex.lift σ' hr
  have hs₀ : s₀ ≫ l = 𝟙 _ := by
    refine stdSimplex.hom_ext fun x ↦ stdSimplex.ext _ _ fun t ↦ ?_
    obtain ⟨h₁, h₂⟩ := hσ₁ (x t)
    exact (left_apply l _ _ t h₁).trans h₂
  have hone {j : Fin (m + 1)} (hj : yonedaEquiv q j ≠ 0) : yonedaEquiv q j = 1 := by
    have := (yonedaEquiv q j).isLt
    generalize yonedaEquiv q j = a at *
    fin_cases a
    · exact (hj rfl).elim
    · rfl
  obtain ⟨s, hs₁, hs₂⟩ := exists_desc_stdSimplex σ' (joinFiber q 1).ι (fun x y ↦ by
    have h₁ := (hσ₁ (x 0)).1
    have h₂ : yonedaEquiv q (y.val 0) = 1 :=
      (stdSimplex.hom_app_apply q _ 0).symm.trans ((mem_joinFiber_iff _ _ _).1 y.property 0)
    by_contra h
    have h₃ := stdSimplex.monotone_apply (yonedaEquiv q) (not_le.1 h).le
    exact absurd (h₂.symm.le.trans (h₃.trans h₁.le)) (by decide))
  have h₀ : (joinFiber q 0).ι ≫ separate q l = l ≫ join.inl _ _ :=
    join.joinFiber_zero_ι_comp_homEquiv_symm ⟨q, l, 𝟙 _⟩
  have h₁ : (joinFiber q 1).ι ≫ separate q l = join.inr _ _ :=
    (join.joinFiber_one_ι_comp_homEquiv_symm ⟨q, l, 𝟙 _⟩).trans (Category.id_comp _)
  have hι : s₀ ≫ (joinFiber q 0).ι = σ' := Subcomplex.lift_ι _ _
  have hl' : join.inl _ _ ≫ s ≫ separate q l = join.inl _ _ := by
    rw [reassoc_of% hs₁, ← hι, Category.assoc, h₀, reassoc_of% hs₀]
  have hr' : join.inr _ _ ≫ s ≫ separate q l = join.inr _ _ := by
    rw [reassoc_of% hs₂, h₁]
  refine ⟨s, ?_, ⟨s₀, hs₀, by rw [hs₁, hι]⟩, fun S _ y β hy ↦ ?_⟩
  · refine join.hom_ext_of_comp_π (join.hom_ext_stdSimplex ?_ ?_) ?_ ?_
    · rw [← Category.assoc, hl']
    · rw [← Category.assoc, hr']
    · rw [hl', Category.comp_id]
    · rw [hr', Category.comp_id]
  · have hzero {T : SSet.{u}} (a : T ⟶ Δ[m]) (ha : Subcomplex.range a ≤ joinFiber q 0) :
        a ≫ separate q l ≫ s ≫ y = a ≫ y := by
      rw [← Subcomplex.lift_ι a ha, Category.assoc, Category.assoc, reassoc_of% h₀, reassoc_of% hs₁,
        ← hι, Category.assoc, hy, reassoc_of% hs₀]
    have hone' {T : SSet.{u}} (a : T ⟶ Δ[m]) (ha : Subcomplex.range a ≤ joinFiber q 1) :
        a ≫ separate q l ≫ s ≫ y = a ≫ y := by
      rw [← Subcomplex.lift_ι a ha, Category.assoc, Category.assoc, reassoc_of% h₁, reassoc_of% hs₂]
    have hrange {n : ℕ} (a : Δ[n] ⟶ (Δ[m] : SSet.{u})) (e : Fin 2)
        (ha : ∀ t, yonedaEquiv q (yonedaEquiv a t) = e) : Subcomplex.range a ≤ joinFiber q e := by
      rw [range_le_joinFiber_iff]
      refine stdSimplex.eq_const_of_forall_yonedaEquiv_apply fun t ↦ ?_
      rw [SSet.yonedaEquiv_comp, stdSimplex.hom_app_apply]
      exact ha t
    refine eq_of_edges (fun j ↦ ?_) (fun i ↦ ?_)
    · by_cases hj : yonedaEquiv q j = 0
      · exact hzero _ (hrange _ 0 fun t ↦ by rw [Equiv.apply_symm_apply]; exact hj)
      · exact hone' _ (hrange _ 1 fun t ↦ by rw [Equiv.apply_symm_apply]; exact hone hj)
    · by_cases hj : yonedaEquiv q i.succ = 0
      · refine hzero _ (hrange _ 0 fun t ↦ ?_)
        fin_cases t
        · exact le_antisymm ((stdSimplex.monotone_apply (yonedaEquiv q)
            (Fin.castSucc_lt_succ).le).trans hj.le) (Fin.zero_le _)
        · exact hj
      · by_cases hi : yonedaEquiv q i.castSucc = 0
        · suffices h : stdSimplex.map (SimplexCategory.mkOfSucc i) ≫ separate q l ≫ s =
              stdSimplex.map (SimplexCategory.mkOfSucc i) by rw [reassoc_of% h]
          have hv (j : Fin (m + 1)) (hj : yonedaEquiv q j = 0) :
              yonedaEquiv (separate q l ≫ s) j = σ (leftVal l j hj) := by
            have h₂ : (joinFiber q 0).ι ≫ separate q l ≫ s = l ≫ σ' := by
              rw [reassoc_of% h₀, hs₁]
            refine (stdSimplex.hom_app_apply _ (vtx j) 0).symm.trans ?_
            exact congrArg (fun z : Δ[m] _⦋0⦌ ↦ z 0) (ConcreteCategory.congr_hom
              (NatTrans.congr_app h₂ (op ⦋0⦌)) ⟨vtx j, mem_vtx.2 hj⟩)
          have hv' (j : Fin (m + 1)) (hj : yonedaEquiv q j ≠ 0) :
              yonedaEquiv (separate q l ≫ s) j = j := by
            have h₂ : (joinFiber q 1).ι ≫ separate q l ≫ s = (joinFiber q 1).ι := by
              rw [reassoc_of% h₁, hs₂]
            refine (stdSimplex.hom_app_apply _ (vtx j) 0).symm.trans ?_
            exact congrArg (fun z : Δ[m] _⦋0⦌ ↦ z 0) (ConcreteCategory.congr_hom
              (NatTrans.congr_app h₂ (op ⦋0⦌)) ⟨vtx j, mem_vtx.2 (hone hj)⟩)
          have hfix : yonedaEquiv (separate q l ≫ s) i.castSucc = i.castSucc := by
            rw [hv _ hi]
            refine le_antisymm ?_ (hσ₂ _ _ hi rfl)
            by_contra h
            have h₂ := (hσ₁ (leftVal l i.castSucc hi)).1
            have h₃ : i.succ ≤ σ (leftVal l i.castSucc hi) :=
              Fin.castSucc_lt_iff_succ_le.1 (not_le.1 h)
            exact hj (le_antisymm ((stdSimplex.monotone_apply (yonedaEquiv q) h₃).trans h₂.le)
              (Fin.zero_le _))
          apply yonedaEquiv.injective
          refine stdSimplex.ext _ _ fun t ↦ ?_
          rw [SSet.yonedaEquiv_comp, stdSimplex.hom_app_apply]
          fin_cases t
          · exact hfix
          · exact hv' _ hj
        · refine hone' _ (hrange _ 1 fun t ↦ ?_)
          fin_cases t
          · exact hone hi
          · exact hone hj

end Split

end Masullo.Complete.EInfinity.SectionLimit
