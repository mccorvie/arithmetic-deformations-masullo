module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveTotalLocalization_Intervals_Imports

/-!
# Intervals in a simplex

The nerve of the poset of intervals has a subcomplex consisting of chains
of intervals with a common point. Even relative to all proper faces of
the indexing ordinal, this inclusion is inner anodyne.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.TotalLoc.Intervals

open CategoryTheory MonoidalCategory SSet Opposite
open scoped Simplicial

universe u

/-- Pairs of maps into the ordinal with the first pointwise below the second. -/
@[expose] def grid (n : ℕ) : (Δ[n] ⊗ Δ[n] : SSet.{u}).Subcomplex where
  obj _ := {x | ∀ i, stdSimplex.asOrderHom x.1 i ≤ stdSimplex.asOrderHom x.2 i}
  map f := fun _ h i ↦ h (f.unop.toOrderHom i)

/-- The rectangles where every left endpoint precedes every right endpoint. -/
@[expose] def rectangles (n : ℕ) : (grid.{u} n : SSet).Subcomplex where
  obj _ := {x | ∀ i j, stdSimplex.asOrderHom x.val.1 i ≤ stdSimplex.asOrderHom x.val.2 j}
  map f := fun _ h i j ↦ h (f.unop.toOrderHom i) (f.unop.toOrderHom j)

/-- The union of the interval grids of proper faces. -/
@[expose] def frame (n : ℕ) : (grid.{u} n : SSet).Subcomplex where
  obj _ := {x | ∃ a, ∀ i, stdSimplex.asOrderHom x.val.1 i ≠ a ∧ stdSimplex.asOrderHom x.val.2 i ≠ a}
  map f := by
    rintro x ⟨a, h⟩
    exact ⟨a, fun i ↦ h (f.unop.toOrderHom i)⟩

private def initial (n : ℕ) := rectangles.{u} n ⊔ frame n

section Pairing

variable {n d : ℕ}

local notation "Pt" => Fin (n+1) × Fin (n+1)

private def path (x : (grid.{u} n : SSet) _⦋d⦌) : Fin (d+1) →o Pt := prodStdSimplex.objEquiv x.val

private theorem nd (x : (grid.{u} n : SSet) _⦋d⦌) :
    x ∈ (grid.{u} n : SSet).nonDegenerate _ ↔ StrictMono (path x) := by
  rw [← nonDegenerate_iff_of_mono (grid n).ι]
  exact prodStdSimplex.nonDegenerate_iff_strictMono_objEquiv _

private def pts (x : (initial.{u} n).N) : Set (Pt) := Set.range (path x.simplex)

private theorem le_iff {x y : (initial.{u} n).N} : x ≤ y ↔ pts x ⊆ pts y := by
  change Subcomplex.ofSimplex x.simplex ≤ Subcomplex.ofSimplex y.simplex ↔ _
  rw [← Subcomplex.image_le_image_iff (grid n).ι, Subcomplex.image_ofSimplex,
    Subcomplex.image_ofSimplex]
  exact prodStdSimplex.ofSimplex_le_ofSimplex_iff _ _

private theorem ext_pts {x y : (initial.{u} n).N} (h : pts x = pts y) : x = y :=
  le_antisymm (le_iff.mpr h.le) (le_iff.mpr h.ge)

-- The pivot has first coordinate the least right endpoint and second
-- coordinate the right endpoint at the first interval strictly beyond it.
private def left (x : (initial.{u} n).N) := (path x.simplex 0).2

private theorem least (x : (initial.{u} n).N) {p : Pt} (h : p ∈ pts x) : left x ≤ p.2 := by
  obtain ⟨i,rfl⟩ := h
  exact ((path x.simplex).monotone (Fin.zero_le i)).2

private theorem crosses (x : (initial.{u} n).N) : ∃ i, left x < (path x.simplex i).1 := by
  by_contra! H
  exact x.notMem (Or.inl (fun i j ↦ (H i).trans (least x ⟨j,rfl⟩)))

private theorem cut_exists (x : (initial.{u} n).N) :
    ∃ i, left x < (path x.simplex i).1 ∧ ∀ j, left x < (path x.simplex j).1 → i ≤ j := by
  let s := Finset.univ.filter fun i ↦ left x < (path x.simplex i).1
  have hs : s.Nonempty := by
    obtain ⟨i,h⟩ := crosses x
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  exact ⟨s.min' hs, (Finset.mem_filter.mp (s.min'_mem hs)).2,
    fun j hj ↦ s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

private def cut (x : (initial.{u} n).N) := (cut_exists x).choose
private def right (x : (initial.{u} n).N) := (path x.simplex (cut x)).2
private def pivot (x : (initial.{u} n).N) : Pt := (left x, right x)

private theorem before (x : (initial.{u} n).N) : left x < (path x.simplex (cut x)).1 :=
  (cut_exists x).choose_spec.1

private theorem after (x : (initial.{u} n).N) {p : Pt} (h : p ∈ pts x) (hp : left x < p.1) :
    right x ≤ p.2 := by
  obtain ⟨i,rfl⟩ := h
  exact ((path x.simplex).monotone ((cut_exists x).choose_spec.2 i hp)).2

private theorem lt_right (x : (initial.{u} n).N) : left x < right x :=
  (before x).trans_le (x.simplex.property _)

private theorem cut_pos (x : (initial.{u} n).N) : cut x ≠ 0 := by
  intro h
  have H := before x
  rw [h] at H
  exact H.not_ge (x.simplex.property 0)

private theorem monotone_pivot {x y : (initial.{u} n).N} (h : pts x ⊆ pts y) :
    left y ≤ left x ∧ right y ≤ right x := by
  have hl : left y ≤ left x := least y (h ⟨0, rfl⟩)
  exact ⟨hl, after y (h ⟨cut x,rfl⟩) (hl.trans_lt (before x))⟩

private theorem same_pivot {x y : (initial.{u} n).N} (h : pts x ⊆ pts y)
    (k : pts y ⊆ insert (pivot x) (pts x)) : pivot y = pivot x := by
  obtain ⟨hl,hr⟩ := monotone_pivot h
  have e : left y = left x := by
    apply le_antisymm hl
    rcases k (show path y.simplex 0 ∈ pts y from ⟨0,rfl⟩) with a | a
    · exact (lt_right x).le.trans (congrArg Prod.snd a).symm.le
    · exact least x a
  refine Prod.ext e (le_antisymm hr ?_)
  rcases k (show path y.simplex (cut y) ∈ pts y from ⟨_,rfl⟩) with a | a
  · exact (congrArg Prod.snd a).symm.le
  · exact after (p := path y.simplex (cut y)) x a (e ▸ before y)

private def Missing (x : (initial.{u} n).N) := pivot x ∉ pts x

private theorem insert_aux {d : ℕ} {f : Fin (d+1) → Pt} (h : StrictMono f)
    (k : Fin (d+1)) (v : Pt) (hk : k ≠ 0) (ha : v < f k) (hb : ∀ j, j < k → f j < v) :
    StrictMono (Fin.insertNth (α := fun _ ↦ Pt) k.castSucc v f) := by
  obtain rfl | ⟨i,rfl⟩ := Fin.eq_zero_or_eq_succ k
  · contradiction
  exact Fin.strictMono_insertNth h i v (hb _ Fin.castSucc_lt_succ) ha

private theorem insert_exists (x : (initial.{u} n).N) (hx : Missing x) :
    ∃ (y : (grid.{u} n : SSet) _⦋x.dim+1⦌) (i : Fin (x.dim+2)),
      i ≠ 0 ∧ i ≠ Fin.last _ ∧ y ∈ (grid.{u} n : SSet).nonDegenerate _ ∧
      (grid.{u} n : SSet).δ i y = x.simplex ∧ path y i = pivot x := by
  let k := cut x
  have hk := cut_pos x
  let v := pivot x
  have hs : StrictMono (Fin.insertNth (α := fun _ ↦ Pt) k.castSucc v (path x.simplex)) := by
    have h := (nd _).mp x.nonDegenerate
    have ha : v < path x.simplex k := lt_of_le_of_ne ⟨(before x).le, le_rfl⟩
      (fun e ↦ (before x).ne (congrArg Prod.fst e))
    have hb (j : Fin (x.dim+1)) (hj : j < k) : path x.simplex j < v := by
      apply lt_of_le_of_ne _ (fun e ↦ hx ⟨j, e⟩)
      exact ⟨le_of_not_gt (fun hh ↦ hj.not_ge ((cut_exists x).choose_spec.2 j hh)),
        ((path x.simplex).monotone hj.le).2⟩
    have h0 : k ≠ 0 := hk
    exact insert_aux h k v h0 ha hb
  let t := prodStdSimplex.objEquiv.{u}.symm ⟨_, hs.monotone⟩
  have ht : t ∈ (grid n).obj _ := by
    intro i
    change (prodStdSimplex.objEquiv t i).1 ≤ (prodStdSimplex.objEquiv t i).2
    dsimp only [t, prodStdSimplex.objEquiv_apply_symm_apply, OrderHom.coe_mk]
    obtain rfl | ⟨j,rfl⟩ := k.castSucc.eq_self_or_eq_succAbove i
    · rw [Fin.insertNth_apply_same]
      exact (lt_right x).le
    · rw [Fin.insertNth_apply_succAbove]
      exact x.simplex.property j
  refine ⟨⟨t, ht⟩, k.castSucc, by simpa using hk, Fin.castSucc_ne_last k,
    (nd _).mpr hs, Subtype.ext (prodStdSimplex.objEquiv.injective ?_), ?_⟩
  · ext j : 2
    exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Pt) k.castSucc v (path x.simplex) j
  · exact Fin.insertNth_apply_same (α := fun _ ↦ Pt) k.castSucc v (path x.simplex)


private theorem erase_exists (x : (initial.{u} n).N) (hx : pivot x ∈ pts x) :
    ∃ y : (initial.{u} n).N, pts y = pts x \ {pivot x} := by
  obtain ⟨d,t,ht,ht',rfl⟩ := Subcomplex.N.mk_surjective x
  cases d with
  | zero => exact ((cut_pos _) (Fin.fin_one_eq_zero (cut (Subcomplex.N.mk t ht ht')))).elim
  | succ d =>
    let z := Subcomplex.N.mk (A := initial n) t ht ht'
    obtain ⟨i,hi⟩ := hx
    change path t i = pivot z at hi
    let s := (grid.{u} n : SSet).δ i t
    have hm (j : Fin (d+2)) (hj : path t j ≠ pivot z) :
        path t j ∈ Set.range (path s) := by
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (show j ≠ i from fun h ↦ hj (h ▸ hi))
      exact ⟨k,rfl⟩
    have h₀ := hm 0 (fun h ↦ (lt_right z).ne (by have he := congrArg Prod.snd h; exact he))
    have hc := hm (cut z) (fun h ↦ (before z).ne (by exact (congrArg Prod.fst h).symm))
    have hns : s ∉ (initial n).obj _ := by
      obtain ⟨a,ha⟩ := h₀
      obtain ⟨b,hb⟩ := hc
      rintro (h | ⟨w, h⟩)
      · have he : (path s b).1 ≤ (path s a).2 := h b a
        rw [hb,ha] at he
        exact (before z).not_ge he
      · apply z.notMem
        refine Or.inr ⟨w, fun j ↦ ?_⟩
        change (path t j).1 ≠ w ∧ (path t j).2 ≠ w
        by_cases he : path t j = pivot z
        · rw [he]
          exact ⟨fun hw ↦ (h a).2 ((congrArg Prod.snd ha).trans hw),
            fun hw ↦ (h b).2 ((congrArg Prod.snd hb).trans hw)⟩
        obtain ⟨k,hk⟩ := hm j he
        rw [← hk]
        exact h k
    refine ⟨Subcomplex.N.mk s (nonDegenerate_δ ht i) hns, Set.ext fun p ↦ ?_⟩
    change p ∈ Set.range (path s) ↔ p ∈ Set.range (path t) ∧ p ≠ pivot z
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨⟨i.succAbove j,rfl⟩, fun e ↦ Fin.succAbove_ne i j
        (((nd _).mp ht).injective (e.trans hi.symm))⟩
    · rintro ⟨⟨j,rfl⟩,hj⟩
      exact hm j hj

@[ext] private structure Low (n : ℕ) where
  val : (initial.{u} n).N
  property : Missing val

private structure Expansion (x : Low.{u} n) where
  top : (grid.{u} n : SSet) _⦋x.val.dim + 1⦌
  idx : Fin (x.val.dim + 2)
  pos : idx ≠ 0
  lt : idx ≠ Fin.last _
  regular : top ∈ (grid.{u} n : SSet).nonDegenerate _
  face : (grid.{u} n : SSet).δ idx top = x.val.simplex
  atIdx : path top idx = pivot x.val

private def expand (x : Low.{u} n) : Expansion x :=
  Classical.choice (show Nonempty (Expansion x) by
    obtain ⟨t,i,h0,h1,ht,he,hp⟩ := insert_exists x.val x.property
    exact ⟨⟨t,i,h0,h1,ht,he,hp⟩⟩)

private theorem top_notMem (x : Low.{u} n) : (expand x).top ∉ (initial n).obj _ :=
  fun h ↦ x.val.notMem ((expand x).face ▸ (initial n).map (SimplexCategory.δ (expand x).idx).op h)

private def high (x : Low.{u} n) : (initial.{u} n).N :=
  Subcomplex.N.mk (expand x).top (expand x).regular (top_notMem x)

private theorem pts_high (x : Low.{u} n) : pts (high x) = insert (pivot x.val) (pts x.val) := by
  let e := expand x
  have hh (j : Fin (x.val.dim+1)) :
      path e.top (e.idx.succAbove j) = path x.val.simplex j :=
    congrArg (fun t ↦ path t j) e.face
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    obtain rfl | ⟨j,rfl⟩ := e.idx.eq_self_or_eq_succAbove i
    · exact Or.inl e.atIdx
    · exact Or.inr ⟨j,(hh j).symm⟩
  · rintro (rfl | ⟨i,rfl⟩)
    · exact ⟨_,e.atIdx⟩
    · exact ⟨_,hh i⟩

private theorem pivot_high (x : Low.{u} n) : pivot (high x) = pivot x.val :=
  same_pivot (by rw [pts_high]; exact Set.subset_insert _ _) (pts_high x).le

private theorem pivot_mem (x : Low.{u} n) : pivot (high x) ∈ pts (high x) := by
  rw [pivot_high, pts_high]
  exact Set.mem_insert _ _

private theorem high_injective : Function.Injective (high.{u} (n := n)) := by
  have h (x : Low.{u} n) : pts (high x) \ {pivot (high x)} = pts x.val := by
    rw [pivot_high, pts_high]
    exact Set.insert_sdiff_self_of_notMem x.property
  intro x y e
  apply Low.ext
  apply ext_pts
  rw [← h x, ← h y, e]


private theorem covers (x : (initial.{u} n).N) (h : pivot x ∈ pts x) : ∃ y, high y = x := by
  obtain ⟨y,hy⟩ := erase_exists x h
  have hyx : pts y ⊆ pts x := hy.le.trans Set.sdiff_subset
  have hl : left y = left x := by
    refine le_antisymm (least y (p := path x.simplex 0) ?_) (monotone_pivot hyx).1
    rw [hy]
    exact ⟨⟨0,rfl⟩, fun e ↦ (lt_right x).ne (by
      have he := congrArg Prod.snd (show path x.simplex 0 = pivot x from e)
      exact he)⟩
  have hr : right y = right x := by
    refine le_antisymm (after y (p := path x.simplex (cut x)) ?_ (hl ▸ before x))
      (monotone_pivot hyx).2
    rw [hy]
    exact ⟨⟨_,rfl⟩, fun e ↦ (before x).ne (by
      have he := congrArg Prod.fst (show path x.simplex (cut x) = pivot x from e)
      exact he.symm)⟩
  have e : pivot y = pivot x := Prod.ext hl hr
  have hn : Missing y := by rw [Missing, e, hy]; simp
  refine ⟨⟨y,hn⟩, ext_pts ?_⟩
  rw [pts_high]
  change insert (pivot y) (pts y) = _
  rw [e,hy,Set.insert_sdiff_singleton,Set.insert_eq_of_mem h]

private def pairing (n : ℕ) : (initial.{u} n).PairingCore where
  ι := Low.{u} n
  dim x := x.val.dim
  simplex x := (expand x).top
  index x := (expand x).idx
  nonDegenerate₁ x := (expand x).regular
  nonDegenerate₂ x := (expand x).face.symm ▸ x.val.nonDegenerate
  notMem₁ := top_notMem
  notMem₂ x := (expand x).face.symm ▸ x.val.notMem
  injective_type₁' {x y} h := high_injective ((Subcomplex.N.eq_iff_sMk_eq _ _).mpr h)
  injective_type₂' {x y} h := by
    rw [(expand x).face, (expand y).face] at h
    exact Low.ext ((Subcomplex.N.eq_iff_sMk_eq _ _).mpr h)
  type₁_ne_type₂' x y h := by
    rw [(expand y).face] at h
    have he : high x = y.val := (Subcomplex.N.eq_iff_sMk_eq _ _).mpr h
    exact y.property (he ▸ pivot_mem x)
  surjective' x := by
    by_cases h : pivot x ∈ pts x
    · obtain ⟨y,rfl⟩ := covers x h
      exact ⟨y, Or.inl rfl⟩
    · let y : Low.{u} n := ⟨x,h⟩
      refine ⟨y, Or.inr ?_⟩
      rw [(expand y).face]

private theorem low_eq (x : Low.{u} n) : (pairing n).type₂ x = x.val :=
  (Subcomplex.N.eq_iff_sMk_eq _ _).mpr (congrArg S.mk (expand x).face)

private def rank (n : ℕ) : (pairing.{u} n).WeakRankFunction ℕ where
  rank x := (n - (left x.val).val) + (n - (right x.val).val)
  lt := by
    intro x y h hd
    change Low.{u} n at x y
    have hs := h.2.le
    change (pairing n).type₂ x ≤ high y at hs
    rw [low_eq] at hs
    obtain ⟨hl,hr⟩ := monotone_pivot (le_iff.mp hs)
    change left (high y) ≤ left x.val at hl
    have el : left (high y) = left y.val := congrArg Prod.fst (pivot_high y)
    have er : right (high y) = right y.val := by
      have ee := congrArg Prod.snd (pivot_high y)
      exact ee
    rw [el] at hl
    rw [er] at hr
    have hn : pivot x.val ≠ pivot y.val := by
      intro he
      apply h.1
      have le : x.val ≤ y.val := by
        apply le_iff.mpr
        intro p hp
        have hp' := le_iff.mp hs hp
        rw [pts_high, ← he] at hp'
        exact hp'.resolve_left (fun e ↦ x.property (e ▸ hp))
      apply Low.ext
      exact le.eq_or_lt.resolve_right (fun l ↦ (Nat.ne_of_lt (SSet.N.dim_lt_of_lt l)) hd)
    have : left x.val ≠ left y.val ∨ right x.val ≠ right y.val :=
      not_and_or.mp (fun a ↦ hn (Prod.ext a.1 a.2))
    omega

end Pairing

/-- Freely filling the interval grid from the rectangles, with the
restriction on all proper faces already fixed, needs only inner horns. -/
theorem inner (n : ℕ) :
    innerAnodyneExtensions (rectangles.{u} n ⊔ frame n).ι := by
  have : (pairing.{u} n).IsRegular := (rank n).isRegular
  have : (pairing.{u} n).IsInner :=
    ⟨fun x ↦ (expand x).pos, fun x ↦ (expand x).lt⟩
  exact (pairing n).pairing.innerAnodyneExtensions

end Masullo.Complete.EInfinity.TotalLoc.Intervals
