module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveTotalLocalization_Intervals
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveTotalLocalization_Extension_Imports

/-!
# Extending families of diagrams on interval grids

For a quasicategory the restriction from grids to rectangles has the right
lifting property against every monomorphism. The boundary datum is evaluated
on each grid simplex using the retraction to the labels of its endpoints.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.TotalLoc.Intervals

open CategoryTheory MonoidalCategory SSet Opposite MorphismProperty
open scoped Simplicial

universe u
variable {m n k : SimplexCategory}

/-- Relabel an interval grid by a monotone map. -/
@[expose] def relabel (f : m ⟶ n) : (grid.{u} m.len : SSet) ⟶ grid n.len where
  app _ := ↾fun z ↦ ⟨⟨(SSet.stdSimplex.map f).app _ z.val.1,
    (SSet.stdSimplex.map f).app _ z.val.2⟩, fun i ↦ f.toOrderHom.monotone (z.property i)⟩
  naturality _ _ _ := rfl

/-- Relabel intervals having a common point. -/
@[expose] def relabelRect (f : m ⟶ n) :
    (rectangles.{u} m.len : SSet) ⟶ rectangles n.len where
  app _ := ↾fun z ↦ ⟨(relabel f).app _ z.val, fun i j ↦ f.toOrderHom.monotone (z.property i j)⟩
  naturality _ _ _ := rfl

/-- The simplicial set of diagrams on grids of varying size. -/
@[expose] def grids (Y : SSet.{u}) : SSet.{u} where
  obj i := (grid i.unop.len : SSet) ⟶ Y
  map f := ↾fun t ↦ relabel f.unop ≫ t
  map_id i := by
    have h : relabel.{u} (𝟙 i.unop) = 𝟙 _ := by
      refine NatTrans.ext (funext fun j ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
      apply Subtype.ext
      apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> ext <;> rfl
    apply ConcreteCategory.hom_ext
    intro t
    exact (congrArg (· ≫ t) h).trans (Category.id_comp _)
  map_comp _ _ := rfl

/-- The analogous diagrams defined on rectangles only. -/
@[expose] def rects (Y : SSet.{u}) : SSet.{u} where
  obj i := (rectangles i.unop.len : SSet) ⟶ Y
  map f := ↾fun t ↦ relabelRect f.unop ≫ t
  map_id i := by
    have h : relabelRect.{u} (𝟙 i.unop) = 𝟙 _ := by
      refine NatTrans.ext (funext fun j ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> ext <;> rfl
    apply ConcreteCategory.hom_ext
    intro t
    exact (congrArg (· ≫ t) h).trans (Category.id_comp _)
  map_comp _ _ := rfl

/-- Restriction to rectangles. -/
@[expose] def res (Y : SSet.{u}) : grids Y ⟶ rects Y where
  app i := ↾fun t ↦ (rectangles i.unop.len).ι ≫ t
  naturality _ _ _ := rfl

/-- Restrict a grid diagram to its diagonal. -/
@[expose] def diag (Y : SSet.{u}) : grids Y ⟶ Y where
  app i := ↾fun (t : (grid i.unop.len : SSet) ⟶ Y) ↦ t.app i ⟨⟨stdSimplex.objEquiv.symm (𝟙 i.unop),
    stdSimplex.objEquiv.symm (𝟙 i.unop)⟩, fun _ ↦ le_rfl⟩
  naturality i j f := by
    apply ConcreteCategory.hom_ext
    intro t
    change (grid i.unop.len : SSet) ⟶ Y at t
    exact ConcreteCategory.congr_hom (t.naturality f)
      ⟨⟨stdSimplex.objEquiv.symm (𝟙 i.unop), stdSimplex.objEquiv.symm (𝟙 i.unop)⟩, fun _ ↦ le_rfl⟩

section Retraction

private theorem retract_exists (s : Finset (Fin (n.len+1))) (hs : s.Nonempty) :
    ∃ r : n ⟶ n, (∀ i ∈ s, r.toOrderHom i = i) ∧ ∀ i, r.toOrderHom i ∈ s := by
  let a := s.min' hs
  let t (i : Fin (n.len+1)) := insert a (s.filter (· ≤ i))
  have ht (i) : (t i).Nonempty := ⟨a, Finset.mem_insert_self _ _⟩
  have h (i) : (t i).max' (ht i) ∈ t i := Finset.max'_mem _ _
  have sub (i) : t i ⊆ s := Finset.insert_subset (s.min'_mem hs) (Finset.filter_subset _ _)
  have mono : Monotone fun i ↦ (t i).max' (ht i) := by
    intro i j hij
    apply Finset.le_max'
    obtain h1 | h1 := Finset.mem_insert.mp (h i)
    · exact Finset.mem_insert.mpr (Or.inl h1)
    obtain ⟨h2,h3⟩ := Finset.mem_filter.mp h1
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h2,h3.trans hij⟩)
  refine ⟨SimplexCategory.Hom.mk ⟨_,mono⟩, fun i hi ↦ le_antisymm ?_ ?_, fun i ↦ sub i (h i)⟩
  · rcases Finset.mem_insert.mp (h i) with he | he
    · exact he.le.trans (s.min'_le _ hi)
    · exact (Finset.mem_filter.mp he).2
  · exact Finset.le_max' (t i) i (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi, le_rfl⟩))

private def labels (x : (grid.{u} n.len : SSet).obj (op k)) :=
  Finset.univ.image (stdSimplex.asOrderHom x.val.1) ∪
    Finset.univ.image (stdSimplex.asOrderHom x.val.2)

private theorem mem_labels (x : (grid.{u} n.len : SSet).obj (op k)) (a : Fin (n.len+1)) :
    a ∈ labels x ↔ (∃ i, stdSimplex.asOrderHom x.val.1 i = a) ∨
      (∃ i, stdSimplex.asOrderHom x.val.2 i = a) := by
  simp only [labels, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]

private theorem data_exists (x : (grid.{u} n.len : SSet).obj (op k)) :
    ∃ r : n ⟶ n, (∀ i ∈ labels x, r.toOrderHom i = i) ∧ ∀ i, r.toOrderHom i ∈ labels x :=
  retract_exists _ ⟨_, (mem_labels x _).mpr (Or.inl ⟨0,rfl⟩)⟩

private def shrink (x : (grid.{u} n.len : SSet).obj (op k)) : n ⟶ n :=
  (data_exists x).choose

private theorem fixes (x : (grid.{u} n.len : SSet).obj (op k)) :
    (relabel (shrink x)).app _ x = x := by
  apply Subtype.ext
  apply Prod.ext <;> apply stdSimplex.objEquiv.injective <;> ext i
  · apply congrArg Fin.val
    exact (data_exists x).choose_spec.1 _ ((mem_labels x _).mpr (Or.inl ⟨i,rfl⟩))
  · apply congrArg Fin.val
    exact (data_exists x).choose_spec.1 _ ((mem_labels x _).mpr (Or.inr ⟨i,rfl⟩))

private theorem image (x : (grid.{u} n.len : SSet).obj (op k))
    (i : Fin (n.len+1)) : (shrink x).toOrderHom i ∈ labels x :=
  (data_exists x).choose_spec.2 i

private theorem omitted (x : (frame.{u} n.len : SSet).obj (op k)) :
    stdSimplex.objEquiv.symm (shrink x.val) ∈ (boundary.{u} n.len).obj (op n) := by
  obtain ⟨a,ha⟩ := x.property
  intro h
  obtain ⟨i,hi⟩ := h a
  have ht := image x.val i
  change (shrink x.val).toOrderHom i = a at hi
  rw [hi, mem_labels] at ht
  rcases ht with ⟨j,hj⟩ | ⟨j,hj⟩
  · exact (ha j).1 hj
  · exact (ha j).2 hj

private theorem absorb (f : m ⟶ n) (x : (grid.{u} m.len : SSet).obj (op k)) :
    shrink x ≫ f ≫ shrink ((relabel f).app _ x) = shrink x ≫ f := by
  ext i
  apply congrArg Fin.val
  apply (data_exists ((relabel f).app _ x)).choose_spec.1
  rw [mem_labels]
  have h := (mem_labels x _).mp (image x i)
  rcases h with ⟨j,h⟩ | ⟨j,h⟩
  · exact Or.inl ⟨j,congrArg f.toOrderHom h⟩
  · exact Or.inr ⟨j,congrArg f.toOrderHom h⟩

end Retraction

section Extension

variable {Y : SSet.{u}} {d : ℕ} (a : (∂Δ[d] : SSet) ⟶ grids Y)

private def read (x : (frame.{u} d : SSet).obj (op k)) : Y.obj (op k) :=
  let r : (grid d : SSet) ⟶ Y := a.app (op ⦋d⦌) ⟨_, omitted x⟩
  r.app _ x.val

private theorem read_relabel {f : m ⟶ ⦋d⦌}
    (hf : stdSimplex.objEquiv.symm f ∈ (boundary.{u} d).obj (op m))
    (x : (grid.{u} m.len : SSet).obj (op k)) (h) :
    read a ⟨(relabel f).app _ x,h⟩ =
      (a.app _ ⟨_,hf⟩ : (grid m.len : SSet) ⟶ Y).app _ x := by
  let y : (frame d : SSet).obj (op k) := ⟨_,h⟩
  let b : (∂Δ[d] : SSet.{u}).obj (op ⦋d⦌) := ⟨_,omitted y⟩
  have he : (∂Δ[d] : SSet).map (shrink x).op ((∂Δ[d] : SSet).map f.op b) =
      (∂Δ[d] : SSet).map (shrink x).op ⟨_,hf⟩ :=
    Subtype.ext (congrArg stdSimplex.objEquiv.symm (absorb f x))
  let u : (∂Δ[d] : SSet).obj (op m) := ⟨_,hf⟩
  have hh := (ConcreteCategory.congr_hom (a.naturality (shrink x ≫ f).op) b).symm.trans
    ((congrArg (a.app (op m)) he).trans
      (ConcreteCategory.congr_hom (a.naturality (shrink x).op) u))
  let p : (grid d : SSet) ⟶ Y := a.app _ b
  let q : (grid m.len : SSet) ⟶ Y := a.app _ u
  have hw : relabel (shrink x) ≫ relabel f ≫ p = relabel (shrink x) ≫ q := hh
  have e := ConcreteCategory.congr_hom (congr_app hw (op k)) x
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply (relabel (shrink x)), fixes] at e
  exact e

private def readFrame : (frame d : SSet) ⟶ Y where
  app _ := ↾fun x ↦ read a x
  naturality i j f := by
    apply ConcreteCategory.hom_ext
    intro x
    let b : (grid d : SSet) ⟶ Y := a.app _ ⟨_,omitted x⟩
    let t := (grid d : SSet).map f x.val
    have h : (relabel (shrink x.val)).app _ t = t :=
      (ConcreteCategory.congr_hom ((relabel (shrink x.val)).naturality f) x.val).trans
        (congrArg ((grid d : SSet).map f) (fixes x.val))
    have ht := (frame d).map f x.property
    have he := read_relabel a (omitted x) t (h.symm ▸ ht)
    have eq : (⟨(relabel (shrink x.val)).app _ t, h.symm ▸ ht⟩ : (frame d : SSet).obj j) =
        (frame d : SSet).map f x := Subtype.ext h
    exact (congrArg (read a) eq.symm).trans (he.trans (ConcreteCategory.congr_hom
      (b.naturality f) x.val))

private theorem compatible (b : (rectangles d : SSet) ⟶ Y)
    (h : a ≫ res Y = ∂Δ[d].ι ≫ SSet.yonedaEquiv.symm b) :
    Subcomplex.homOfLE (inf_le_left (b := frame d)) ≫ b =
      Subcomplex.homOfLE (inf_le_right (a := rectangles d)) ≫ readFrame a := by
  refine NatTrans.ext (funext fun i ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  let x : (frame d : SSet).obj i := ⟨z.val,z.property.2⟩
  let y : (rectangles d : SSet).obj i := ⟨z.val,z.property.1⟩
  have e : (relabelRect (shrink z.val)).app _ y = y := Subtype.ext (fixes z.val)
  let t : (grid d : SSet) ⟶ Y := a.app _ ⟨_,omitted x⟩
  have he : (rectangles d).ι ≫ t = relabelRect (shrink z.val) ≫ b :=
    ConcreteCategory.congr_hom (congr_app h (op ⦋d⦌)) ⟨_,omitted x⟩
  have hh := ConcreteCategory.congr_hom (congr_app he i) y
  rw [NatTrans.comp_app_apply (relabelRect _),e] at hh
  exact hh.symm

private theorem sideAt (l : (grid d : SSet) ⟶ Y)
    (h : (frame d).ι ≫ l = readFrame a) {f : m ⟶ ⦋d⦌}
    (hu : stdSimplex.objEquiv.symm f ∈ (boundary.{u} d).obj (op m)) :
    relabel f ≫ l = (a.app _ ⟨_,hu⟩ : (grid m.len : SSet) ⟶ Y) := by
  refine NatTrans.ext (funext fun ⟨j⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  have hm : (relabel f).app _ x ∈ (frame d).obj _ := by
    change ¬ Function.Surjective f.toOrderHom at hu
    unfold Function.Surjective at hu
    push Not at hu
    obtain ⟨w,hw⟩ := hu
    exact ⟨w, fun _ ↦ ⟨hw _,hw _⟩⟩
  let t : (frame d : SSet).obj (op j) := ⟨(relabel f).app _ x,hm⟩
  have e : l.app _ t.val = read a t := ConcreteCategory.congr_hom (congr_app h (op j)) t
  exact e.trans (read_relabel a (f := f) hu x hm)

private theorem side (l : (grid d : SSet) ⟶ Y)
    (h : (frame d).ι ≫ l = readFrame a) :
    ∂Δ[d].ι ≫ SSet.yonedaEquiv.symm (l : (grids Y) _⦋d⦌) = a := by
  refine NatTrans.ext (funext fun i ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  obtain ⟨u,hu⟩ := z
  obtain ⟨f,rfl⟩ := stdSimplex.objEquiv.symm.surjective u
  exact sideAt a l h (f := f) hu

end Extension

/-- Every compatible family on rectangles extends over the full grids. -/
theorem res_rlp (Z : SSet.{u}) [Quasicategory Z] :
    (monomorphisms SSet.{u}).rlp (res Z) := by
  rw [rlp_monomorphisms]
  rintro _Z _T _ ⟨d⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨b,rfl⟩ := SSet.yonedaEquiv.symm.surjective b
  change (rectangles d : SSet) ⟶ Z at b
  let A := rectangles.{u} d
  let B := frame.{u} d
  have po := (show Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) from ⟨rfl,rfl⟩).isPushout
  let g := po.desc b (readFrame a) (compatible a b sq.w)
  let p := stdSimplex.isTerminalObj₀.from Z
  have : InnerFibration p := (quasicategory_iff_of_isTerminal p stdSimplex.isTerminalObj₀).mp
    inferInstance
  have := inner d p (mem_innerFibrations p)
  have w : CommSq g (A ⊔ B).ι p (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hA : A.ι ≫ w.lift = b :=
    (congrArg (Subcomplex.homOfLE le_sup_left ≫ ·) w.fac_left).trans (po.inl_desc _ _ _)
  have hB : B.ι ≫ w.lift = readFrame a :=
    (congrArg (Subcomplex.homOfLE le_sup_right ≫ ·) w.fac_left).trans (po.inr_desc _ _ _)
  refine ⟨⟨{ l := SSet.yonedaEquiv.symm (w.lift : (grids Z) _⦋d⦌), fac_left := ?_, fac_right := ?_ }⟩⟩
  · exact side a w.lift hB
  erw [SSet.yonedaEquiv_symm_comp]
  exact congrArg (fun z : (rects Z) _⦋d⦌ ↦ SSet.yonedaEquiv.symm z) hA

end Masullo.Complete.EInfinity.TotalLoc.Intervals
