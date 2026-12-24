module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Flags
public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Product

/-!
# The simplicial operation on homogeneous summands

All arities and all internal degrees are allowed. We prove the action laws
in arbitrary ordered coordinates, so both sides of substitution land in
the same coefficient module even when block lengths differ.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.InjectionBar

open CategoryTheory Equiv BarrattEccles Opposite Masullo.ADII.Higher Labelled
open scoped Simplicial

variable {R : CommRingCat.{0}} {A B : ChainAlgebra R}
  {s t : SimplexCategory} {r m : ℕ} {k : Fin r → ℕ}

section Lists

variable {D : Type}

private theorem sum_range {M : Type} [AddCommMonoid M] (p : Fin r → M) :
    ((List.finRange r).map p).sum = ∑ i, p i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, List.sum_cons,
      Fin.sum_univ_succ, ih]; rfl

private theorem count_as_sum [DecidableEq D] (l : List D) (x : D) :
    l.count x = (l.map fun y ↦ if y = x then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [List.count_cons, ih, add_comm]

private theorem flat_sum (g : Fin r → List D) (p : D → ℕ) :
    (((List.finRange r).flatMap g).map p).sum = ∑ i, ((g i).map p).sum := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.map_append,
      List.sum_append, Fin.sum_univ_succ, ih]

/-- The order of the leaves obtained by concatenating the consecutive
lists of slots in each block. -/
@[expose] def leafOrder (b : (Σ i, Fin (k i)) ≃ Fin m) : List (Fin m) :=
  (List.finRange r).flatMap fun i ↦ (List.finRange (k i)).map fun j ↦ b ⟨i,j⟩

theorem leafOrder_perm (b : (Σ i, Fin (k i)) ≃ Fin m) :
    (List.finRange m).Perm (leafOrder b) := by
  apply List.perm_iff_count.mpr
  intro x
  rw [count_as_sum, count_as_sum, sum_range, leafOrder, flat_sum, ← b.sum_comp, Fintype.sum_sigma]
  simp only [List.map_map, sum_range, Function.comp_apply]

private theorem ascending (p : Fin m → ℤ) (g : Fin r → Fin m) (hg : StrictMono g) :
    inversionDegree p ((List.finRange r).map g) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, inversionDegree,
      ih (g ∘ Fin.succ) (fun _ _ h ↦ hg (Fin.succ_lt_succ_iff.mpr h)), List.map_map, sum_range, add_zero]
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (not_lt_of_ge (hg (Fin.succ_pos i)).le)

theorem inversionDegree_finRange (p : Fin m → ℤ) :
    inversionDegree p (List.finRange m) = 0 := by
  simpa only [List.map_id] using ascending p id strictMono_id

end Lists

namespace Flag.Layout

local notation "V" s:max => Fin (SimplexCategory.len s + 1)
variable {F : Fin r → Flag s} {w : V s → Perm (Fin r)} {G : Flag s}
    (L : Layout F w G) (x : ∀ i, Coeff A (F i).start)

/-- The injection of the i-th source into the ordered union at the
coefficient vertex. -/
@[expose] def leg (i : Fin r) : (F i).start ↪ G.start where
  toFun a := L.coord 0 ⟨i,a⟩
  inj' _ _ h := eq_of_heq (Sigma.mk.inj ((L.coord 0).injective h)).2

/-- Mark a coefficient by the positions occupied by its indexing set. -/
@[expose] def input (i : Fin r) : Labelled A G.start :=
  ⟨(F i).start,L.leg i,x i⟩

theorem label_injective :
    Function.Injective (fold (L.input x) (List.finRange r)).label :=
  fold_injective _ (L.coord 0).injective _ (List.nodup_finRange _)

/-- External multiplication in input order followed by the indicated
permutation of the indexing sets. -/
@[expose] def aggregate : Coeff A G.start :=
  (fold (L.input x) (List.finRange r)).place (L.label_injective x)

theorem aggregate_degree : (L.aggregate x).deg = ∑ i, (x i).deg := by
  change (fold (L.input x) (List.finRange r)).x.deg = _
  rw [fold_deg, sum_range]; rfl

theorem aggregate_unique (M : Layout F w G) : L.aggregate x = M.aggregate x := by
  have h : L.input x = M.input x := by
    funext i
    have e : L.leg i = M.leg i := by
      ext a
      exact DFunLike.congr_fun (eq_of_heq (L.coord_heq M 0)) ⟨i,a⟩
    rw [input, input, e]
  unfold aggregate
  simp only [h]

theorem aggregate_natural (f : A ⟶ B) :
    (L.aggregate x).map f = L.aggregate (fun i ↦ (x i).map f) := by
  have aux (P : Labelled A G.start) (h : Function.Injective P.label) :
      (P.place h).map f = (P.map f).place h := Coeff.map_rename _ _ _
  unfold aggregate
  rw [aux]
  simp only [fold_natural]
  rfl

/-- Pull back the layout over an arbitrary simplicial operator. -/
@[expose] def pull (g : t ⟶ s) :
    Layout (fun i ↦ (F i).pull g) (w ∘ g.toOrderHom) (G.pull g) where
  coord v := L.coord (g.toOrderHom v)
  same v := L.same (g.toOrderHom v)
  diff v := L.diff (g.toOrderHom v)
  comm h := L.comm (g.toOrderHom.monotone h)

/-- Transporting the ordered external product along a string agrees
with transporting each input, including when vertex zero is deleted. -/
theorem aggregate_pull (g : t ⟶ s) :
    (L.aggregate x).rename (J := (G.pull g).start) (G.arrow (Fin.zero_le (g.toOrderHom 0))) =
      (L.pull g).aggregate fun i ↦ (x i).rename (J := ((F i).pull g).start)
        ((F i).arrow (Fin.zero_le (g.toOrderHom 0))) := by
  let h := Fin.zero_le (g.toOrderHom 0)
  let u : G.start ↪ (G.pull g).start := G.arrow h
  let y := fun i ↦ (x i).rename (J := ((F i).pull g).start) ((F i).arrow h)
  have hxy (i : Fin r) :
      Rel 1 ((L.input x i).relabel u) ((L.pull g).input y i) :=
    ⟨(F i).arrow h, fun a ↦ (L.comm h i a).symm, (Coeff.sign_one (y i)).symm⟩
  have ht := fold_congr _ _ hxy (List.finRange r)
  rw [← fold_relabel] at ht
  have he := ht.place (u.injective.comp (L.label_injective x)) ((L.pull g).label_injective y)
  rw [Coeff.sign_one] at he
  unfold aggregate Labelled.place
  erw [← Coeff.rename_comp]
  exact he

theorem aggregate_unit (y : Coeff A G.start) :
    (Flag.singleton G).aggregate (fun _ ↦ y) = y := by
  let P : Labelled A G.start := ⟨G.start,id,y⟩
  have he := (Rel.right P).place (label_injective (Flag.singleton G) (fun _ ↦ y))
    (show Function.Injective P.label from Function.injective_id)
  rw [Coeff.sign_one] at he
  exact he.trans (Coeff.rename_id y)

/-- Reindexing the inputs produces exactly the signed symmetry on their
internal degrees. -/
theorem aggregate_act (ρ : Perm (Fin r)) :
    (Layout.reindex F w L ρ).aggregate (fun i ↦ x (ρ i)) =
      (L.aggregate x).sign (inversionDegree (fun i ↦ (x i).deg)
        ((List.finRange r).map ρ)).negOnePow := by
  have h := fold_perm (L.input x) ρ.map_finRange_perm
    (ρ.map_finRange_perm.nodup_iff.mpr (List.nodup_finRange _))
  dsimp only at h
  rw [inversionDegree_finRange, add_zero, fold_map] at h
  exact h.place ((Layout.reindex F w L ρ).label_injective (fun i ↦ x (ρ i)))
    (L.label_injective x)

section Substitution

variable (b : (Σ i, Fin (k i)) ≃ Fin m) (Z : Fin m → Flag s)
  (τ : ∀ i, V s → Perm (Fin (k i)))
  (M : ∀ i, Layout (fun j ↦ Z (b ⟨i,j⟩)) (τ i) (F i))
  (y : ∀ a, Coeff A (Z a).start)

private theorem inner (i : Fin r) :
    Rel 1
      (fold ((Layout.compose F w b Z τ L M).input y)
        ((List.finRange (k i)).map fun j ↦ b ⟨i,j⟩))
      (L.input (fun a ↦ (M a).aggregate (fun j ↦ y (b ⟨a,j⟩))) i) := by
  have h : (fun j ↦ (Layout.compose F w b Z τ L M).input y (b ⟨i,j⟩)) =
      (fun j ↦ ((M i).input (fun j ↦ y (b ⟨i,j⟩)) j).relabel (L.leg i)) := by
    funext j
    unfold input relabel
    congr 1
    funext a
    exact nested_apply F w b Z τ L M 0 i j a
  rw [fold_map, h, ← fold_relabel]
  exact ⟨⟨_,(M i).label_injective (fun j ↦ y (b ⟨i,j⟩))⟩, fun _ ↦ rfl,
    (Coeff.sign_one _).symm⟩

/-- Simultaneous block substitution. The only interchange on coefficients
comes from reading the leaves in block order. -/
theorem aggregate_substitute :
    (Layout.compose F w b Z τ L M).aggregate y =
      (L.aggregate (fun i ↦ (M i).aggregate (fun j ↦ y (b ⟨i,j⟩)))).sign
        (inversionDegree (fun a ↦ (y a).deg) (leafOrder b)).negOnePow := by
  let N := Layout.compose F w b Z τ L M
  have h := fold_perm (N.input y) (leafOrder_perm b) (List.nodup_finRange _)
  dsimp only at h
  rw [inversionDegree_finRange, zero_add] at h
  have g := fold_blocks (N.input y)
    (L.input (fun i ↦ (M i).aggregate (fun j ↦ y (b ⟨i,j⟩))))
    (fun i ↦ (List.finRange (k i)).map fun j ↦ b ⟨i,j⟩) (inner L b Z τ M y)
    (List.finRange r)
  have hx := h.trans g
  rw [mul_one] at hx
  exact hx.place (N.label_injective y) (L.label_injective _)

end Substitution

end Flag.Layout

end Masullo.Complete.EInfinity.InjectionBar
