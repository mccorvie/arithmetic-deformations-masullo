module

public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction_Replacement
public import Mathlib.AlgebraicTopology.SimplexCategory.Rev

/-!
# The action of permutation words on strings of injections

The coefficient of the existing `replacement` is at the source of the
injections. In the reversed simplex convention this source is vertex k.
We keep the two conventions explicit.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.InjectionBar

open CategoryTheory Equiv BarrattEccles Opposite Masullo.ADII.Higher
open scoped Simplicial

namespace Flag

variable {s t : SimplexCategory} {r m : ℕ} {k : Fin r → ℕ}
local notation "V" s:max => Fin (SimplexCategory.len s + 1)
variable (F : Fin r → Flag s) (w : V s → Perm (Fin r))

/-- The ordered coordinates at a vertex of a permutation word. -/
@[expose] def order (v : V s) :
    (Σ i, Fin ((F i).size v)) ≃ Fin (∑ i, (F i).size v) :=
  let b := slots (fun i ↦ (F i).size v)
  b.trans (substitute b (w v) (fun _ ↦ 1))

/-- Conjugate the block injection by the orders at both endpoints. -/
@[expose] def blockArrow {v u : V s} (h : v ≤ u) :
    Fin (∑ i, (F i).size v) ↪ Fin (∑ i, (F i).size u) :=
  (order F w v).symm.toEmbedding.trans
    (((Function.Embedding.refl (Fin r)).sigmaMap
      (β := fun i ↦ Fin ((F i).size v)) (β' := fun i ↦ Fin ((F i).size u))
      (fun i ↦ (F i).arrow h)).trans (order F w u).toEmbedding)

theorem blockArrow_apply {v u : V s} (h : v ≤ u) (i : Fin r) (x : Fin ((F i).size v)) :
    blockArrow F w h (order F w v ⟨i,x⟩) = order F w u ⟨i,(F i).arrow h x⟩ := by
  simp only [blockArrow, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply]
  rfl

/-- Ordered disjoint union at every vertex, for all arities including zero. -/
@[expose] def collect : Flag s where
  size v := ∑ i, (F i).size v
  arrow h := blockArrow F w h
  refl v := by
    apply Function.Embedding.ext
    intro x
    obtain ⟨⟨i,x⟩,rfl⟩ := (order F w v).surjective x
    rw [blockArrow_apply, (F i).refl]
    rfl
  trans {v u z} h g := by
    apply Function.Embedding.ext
    intro x
    obtain ⟨⟨i,x⟩,rfl⟩ := (order F w v).surjective x
    rw [Function.Embedding.trans_apply, blockArrow_apply, blockArrow_apply,
      blockArrow_apply, (F i).trans h g]
    rfl

/-- All faces and degeneracies act by precomposing the word and the strings. -/
theorem collect_pull (f : t ⟶ s) :
    (collect F w).pull f = collect (fun i ↦ (F i).pull f) (w ∘ f.toOrderHom) := rfl

/-- A presentation of a string as the ordered union of the given strings.
Its coordinates need not be defined by the specific rank algorithm. -/
structure Layout (G : Flag s) where
  coord (v : V s) : (Σ i, Fin ((F i).size v)) ≃ Fin (G.size v)
  same (v : V s) (i : Fin r) (x y : Fin ((F i).size v)) :
    coord v ⟨i,x⟩ < coord v ⟨i,y⟩ ↔ x < y
  diff (v : V s) {i j : Fin r} (h : i ≠ j) (x : Fin ((F i).size v)) (y : Fin ((F j).size v)) :
    coord v ⟨i,x⟩ < coord v ⟨j,y⟩ ↔ w v i < w v j
  comm {v u : V s} (h : v ≤ u) (i : Fin r) (x : Fin ((F i).size v)) :
    G.arrow h (coord v ⟨i,x⟩) = coord u ⟨i,(F i).arrow h x⟩

/-- The rank construction gives such a presentation. -/
@[expose] def layout : Layout F w (collect F w) where
  coord := order F w
  same v i x y := substitute_same (slots (fun i ↦ (F i).size v)) (w v) (fun _ ↦ 1) i x y
  diff v _ _ h x y := substitute_diff (slots (fun i ↦ (F i).size v)) (w v) (fun _ ↦ 1) h x y
  comm h i x := blockArrow_apply F w h i x

variable {F w} {G H : Flag s}

section

private theorem rank_unique {U : Type} {n m : ℕ} (a : U ≃ Fin n) (b : U ≃ Fin m)
    (he : ∀ x y, a x < a y ↔ b x < b y) : HEq a b := by
  have hs : n = m := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (a.symm.trans b)
  subst m
  have h : StrictMono (fun x ↦ b (a.symm x)) := by
    intro x y hxy
    exact (he _ _).mp (by rwa [apply_symm_apply, apply_symm_apply])
  apply heq_of_eq
  ext x : 1
  simpa only [symm_apply_apply, id_eq] using (congrFun h.eq_id (a x)).symm

end

theorem Layout.coord_heq (L : Layout F w G) (M : Layout F w H) (v : V s) :
    HEq (L.coord v) (M.coord v) := by
  apply rank_unique
  rintro ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j
  · subst j
    rw [L.same, M.same]
  · rw [L.diff v h, M.diff v h]

/-- Ordered coordinates and the block arrow equations determine the entire string. -/
theorem Layout.unique (L : Layout F w G) (M : Layout F w H) : G = H := by
  have hs : G.size = H.size := by
    funext v
    simpa only [Fintype.card_fin] using
      Fintype.card_congr ((L.coord v).symm.trans (M.coord v))
  cases G with
  | mk g a ga gb =>
    cases H with
    | mk h b ha hb =>
      change g = h at hs
      subst h
      have he (v : V s) : L.coord v = M.coord v := eq_of_heq (L.coord_heq M v)
      have ab : @a = @b := by
        funext v u hv
        apply Function.Embedding.ext
        intro x
        obtain ⟨⟨i,x⟩,rfl⟩ := (L.coord v).surjective x
        have hx := M.comm hv i x
        rw [← he, ← he] at hx
        exact (L.comm hv i x).trans hx.symm
      subst b
      rfl

/-- Unary identity, witnessed on coordinates by dropping the singleton label. -/
@[expose] def singleton (G : Flag s) : Layout (fun _ : Fin 1 ↦ G) (fun _ ↦ 1) G where
  coord v := singleBlock (G.size v)
  same _ _ _ _ := Iff.rfl
  diff _ i j h _ _ := (h (Subsingleton.elim i j)).elim
  comm _ _ _ := rfl

theorem collect_unit (G : Flag s) : collect (fun _ : Fin 1 ↦ G) (fun _ ↦ 1) = G :=
  (layout _ _).unique (singleton G)

variable (F w)

/-- Reindexing the inputs and applying the right action compensate each other. -/
@[expose] def Layout.reindex (L : Layout F w G) (ρ : Perm (Fin r)) :
    Layout (F ∘ ρ) (fun v ↦ w v * ρ) G where
  coord v := (Equiv.sigmaCongrLeft ρ).trans (L.coord v)
  same v i x y := L.same v (ρ i) x y
  diff v _ _ h x y := L.diff v (ρ.injective.ne h) x y
  comm h i x := L.comm h (ρ i) x

theorem collect_act (ρ : Perm (Fin r)) :
    collect (F ∘ ρ) (fun v ↦ w v * ρ) = collect F w :=
  (layout _ _).unique (Layout.reindex F w (layout F w) ρ)

section Substitution

variable (b : (Σ i, Fin (k i)) ≃ Fin m) (Z : Fin m → Flag s)
  (τ : ∀ i, V s → Perm (Fin (k i)))
  (L : Layout F w G) (M : ∀ i, Layout (fun j ↦ Z (b ⟨i,j⟩)) (τ i) (F i))

/-- Coordinates for leaves of a two-level union. -/
@[expose] def nested (v : V s) : (Σ a, Fin ((Z a).size v)) ≃ Fin (G.size v) :=
  (Equiv.sigmaCongrLeft b).symm.trans
    ((Equiv.sigmaAssoc (fun i j ↦ Fin ((Z (b ⟨i,j⟩)).size v))).trans
      ((Equiv.sigmaCongrRight fun i ↦ (M i).coord v).trans (L.coord v)))

theorem nested_apply (v : V s) (i : Fin r) (j : Fin (k i)) (x : Fin ((Z (b ⟨i,j⟩)).size v)) :
    nested F w b Z τ L M v ⟨b ⟨i,j⟩,x⟩ = L.coord v ⟨i,(M i).coord v ⟨j,x⟩⟩ := by
  let e : (Σ y, Fin ((Z (b y)).size v)) ≃ (Σ a, Fin ((Z a).size v)) := sigmaCongrLeft (β := fun a ↦ Fin ((Z a).size v)) b
  change nested F w b Z τ L M v (e ⟨⟨i,j⟩,x⟩) = _
  unfold nested
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The composite of two ordered layouts is ordered by operadic substitution. -/
@[expose] def Layout.compose :
    Layout Z (fun v ↦ substitute b (w v) (fun i ↦ τ i v)) G where
  coord := nested F w b Z τ L M
  same v a x y := by
    obtain ⟨⟨i,j⟩,rfl⟩ := b.surjective a
    rw [nested_apply, nested_apply, L.same, (M i).same]
  diff v a a' h x y := by
    obtain ⟨⟨i,j⟩,rfl⟩ := b.surjective a
    obtain ⟨⟨i',j'⟩,rfl⟩ := b.surjective a'
    rw [nested_apply, nested_apply]
    by_cases hi : i = i'
    · subst i'
      have hj : j ≠ j' := by intro e; subst j'; exact h rfl
      rw [L.same, (M i).diff v hj, substitute_same]
    · rw [L.diff v hi, substitute_diff _ _ _ hi]
  comm h a x := by
    obtain ⟨⟨i,j⟩,rfl⟩ := b.surjective a
    rw [nested_apply, nested_apply, L.comm, (M i).comm]

theorem collect_substitute :
    collect Z (fun v ↦ substitute b (w v) (fun i ↦ τ i v)) =
      collect (fun i ↦ collect (fun j ↦ Z (b ⟨i,j⟩)) (τ i)) w :=
  (layout _ _).unique (Layout.compose _ w b Z τ (layout _ _) (fun _ ↦ layout _ _))

end Substitution

end Flag

section Orientation

variable {R : CommRingCat.{0}} (A : ChainAlgebra R) {n : ℕ}

/-- Reading the strings from right to left places the source coefficient
at the terminal vertex. This changes the indexing of faces as well. -/
@[expose] def terminalReplacement :
    SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ) :=
  SimplexCategory.rev.op ⋙ replacement A

/-- The last face in the terminal convention is exactly the face
transporting the coefficient by the first injection of the stored flag. -/
theorem terminal_last (F : Flag ⦋n+1⦌) :
    ι A F ≫ (terminalReplacement A).δ (Fin.last (n+1)) =
      transport A F (SimplexCategory.δ 0) ≫ ι A (F.pull (SimplexCategory.δ 0)) := by
  change ι A F ≫ restrict A (SimplexCategory.rev.map (SimplexCategory.δ (Fin.last (n+1)))) = _
  rw [SimplexCategory.rev_map_δ, Fin.rev_last, ι_restrict]

/-- In the original indexing the last face leaves the initial vertex fixed. -/
theorem original_last_vertex :
    (SimplexCategory.δ (Fin.last (n+1))).toOrderHom 0 = 0 := by
  change (Fin.last (n+1)).succAbove 0 = 0
  simp

/-- The original face zero advances the coefficient along the first arrow. -/
theorem original_zero_vertex :
    (SimplexCategory.δ (0 : Fin (n+2))).toOrderHom 0 = 1 := by
  change (0 : Fin (n+2)).succAbove 0 = 1
  simp

end Orientation

end Masullo.Complete.EInfinity.InjectionBar
