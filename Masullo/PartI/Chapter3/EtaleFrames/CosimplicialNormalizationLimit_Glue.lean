module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Diagram
public import TauCeti.Data.Finset.Basic

/-!
# Gluing two simplices of a differential graded nerve

A simplex of the product of an interval with a simplicial set is a simplex together with a cut of
its vertices. Two families of simplices of a differential graded nerve and mixed coherences from
the vertices of the first to the vertices of the second, subject to the equation of the nerve,
give a simplex for every cut.

Paper: Complete, I.1.6.4.3, p. 46.
-/

public section
noncomputable section

open CategoryTheory Finset TauCeti TauCeti.DGNerve

namespace Masullo.Complete.EInfinity.Holim

variable {R : Type} [CommRing R]

/-- Mixed coherences from the vertices of one simplex to those of another. -/
abbrev Mixed {k : ℕ} (w : Fin 2 → Simplex R (KInj R) k) : Type :=
  ∀ (i j : Fin (k + 1)) (_ : Finset (Fin (k + 1))) (d : ℤ), DGHom R d ((w 0).obj i) ((w 1).obj j)

/-- The composite through an interior vertex. -/
@[expose] def Mixed.through {k : ℕ} {w : Fin 2 → Simplex R (KInj R) k} (m : Mixed w)
    (i j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (d : ℤ) (hS : S ⊆ Ioo i j) (hd : d + #S = 0)
    (s : S) : Fin 2 → DGHom R (d + 1) ((w 0).obj i) ((w 1).obj j)
  | 0 => dgComp R ((w 0).coh i s {x ∈ S | x < s.val} (-#{x ∈ S | x < s.val})
      (mem_Ioo.1 (hS s.property)).1.le
      (fun x hx ↦ mem_Ioo.2 ⟨(mem_Ioo.1 (hS (mem_filter.1 hx).1)).1, (mem_filter.1 hx).2⟩)
      (neg_add_cancel _)) (m s j {x ∈ S | s.val < x} (-#{x ∈ S | s.val < x}))
      (by have := Finset.card_filter_lt_add_card_filter_gt_add_one s.property; omega)
  | 1 => dgComp R (m i s {x ∈ S | x < s.val} (-#{x ∈ S | x < s.val}))
      ((w 1).coh s j {x ∈ S | s.val < x} (-#{x ∈ S | s.val < x})
        (mem_Ioo.1 (hS s.property)).2.le
        (fun x hx ↦ mem_Ioo.2 ⟨(mem_filter.1 hx).2, (mem_Ioo.1 (hS (mem_filter.1 hx).1)).2⟩)
        (neg_add_cancel _))
      (by have := Finset.card_filter_lt_add_card_filter_gt_add_one s.property; omega)

/-- The equation of the nerve for mixed coherences and a cut of the vertices. -/
@[expose] def Mixed.IsCoherent {k : ℕ} {w : Fin 2 → Simplex R (KInj R) k} (m : Mixed w)
    (t : Fin (k + 1) →o Fin 2) : Prop :=
  ∀ (i j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (d : ℤ) (hS : S ⊆ Ioo i j) (hd : d + #S = 0),
    i < j → t i = 0 → t j = 1 →
      dgDifferential R d (m i j S d) = ∑ s ∈ S.attach, sg S s.val •
        (m i j (S.erase s) (d + 1) -
          (#{x ∈ S | x < s.val} * #{x ∈ S | s.val < x} : ℤ).negOnePow •
            m.through i j S d hS hd s (t s))

/-- The coherences between vertices on given sides of the cut. -/
@[expose] def Mixed.side {k : ℕ} {w : Fin 2 → Simplex R (KInj R) k} (m : Mixed w)
    (i j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (d : ℤ) (hij : i ≤ j) (hS : S ⊆ Ioo i j)
    (hd : d + #S = 0) : ∀ a b : Fin 2, DGHom R d ((w a).obj i) ((w b).obj j)
  | 0, 0 => (w 0).coh i j S d hij hS hd
  | 0, 1 => m i j S d
  | 1, 0 => 0
  | 1, 1 => (w 1).coh i j S d hij hS hd

variable {k : ℕ} {w : Fin 2 → Simplex R (KInj R) k} (m : Mixed w) (t : Fin (k + 1) →o Fin 2)

private theorem fin_two_le {a b : Fin 2} (h : a ≤ b) (ha : a = 1) : b = 1 := by omega

theorem Mixed.dgDifferential_side (hm : m.IsCoherent t) (i j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (d : ℤ) (hij : i ≤ j) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    dgDifferential R d (m.side i j S d hij hS hd (t i) (t j)) =
      boundary R (fun i j S d hij hS hd ↦ m.side i j S d hij hS hd (t i) (t j)) i j S d hij hS hd
          := by
  rw [boundary_def]
  have key : ∀ a b : Fin 2, t i = a → t j = b →
      dgDifferential R d (m.side i j S d hij hS hd a b) =
        ∑ s ∈ S.attach, (#{x ∈ S | s.val ≤ x} : ℤ).negOnePow •
          (m.side i j (S.erase s) (d + 1) hij ((erase_subset _ _).trans hS)
            (add_one_add_card_erase_eq_zero s.property hd) a b -
          (#{x ∈ S | x < s.val} * #{x ∈ S | s.val < x} : ℤ).negOnePow •
            dgComp R (m.side i s {x ∈ S | x < s.val} _ (mem_Ioo.1 (hS s.property)).1.le
                (filter_lt_subset_Ioo hS) (neg_add_cancel _) a (t s))
              (m.side s j {x ∈ S | s.val < x} _ (mem_Ioo.1 (hS s.property)).2.le
                (filter_gt_subset_Ioo hS) (neg_add_cancel _) (t s) b)
              (neg_card_filter_lt_add_neg_card_filter_gt s.property hd)) := by
    intro a b ha hb
    have hab : a ≤ b := ha ▸ hb ▸ t.monotone hij
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
      · refine ((w 0).dgDifferential_coh i j S d hij hS hd).trans ?_
        rw [boundary_def]
        refine sum_congr rfl fun s _ ↦ ?_
        have hs : t s = 0 := by
          have := t.monotone (mem_Ioo.1 (hS s.property)).2.le
          omega
        rw [hs]
        rfl
      · have hlt : i < j := lt_of_le_of_ne hij fun h ↦ by
          rw [h, hb] at ha
          exact absurd ha (by decide)
        refine (hm i j S d hS hd hlt ha hb).trans (sum_congr rfl fun s _ ↦ ?_)
        obtain hs | hs : t s = 0 ∨ t s = 1 := by omega
        · rw [hs]
          rfl
        · rw [hs]
          rfl
    · obtain rfl : b = 1 := fin_two_le hab rfl
      refine ((w 1).dgDifferential_coh i j S d hij hS hd).trans ?_
      rw [boundary_def]
      refine sum_congr rfl fun s _ ↦ ?_
      have hs : t s = 1 := fin_two_le (t.monotone (mem_Ioo.1 (hS s.property)).1.le) ha
      rw [hs]
      rfl
  exact key _ _ rfl rfl

/-- The simplex glued along a cut. -/
@[expose] def glue (hm : m.IsCoherent t) : Simplex R (KInj R) k where
  obj i := (w (t i)).obj i
  coh i j S d hij hS hd := m.side i j S d hij hS hd (t i) (t j)
  coh_self i := by
    have key : ∀ a : Fin 2, m.side i i ∅ 0 le_rfl (empty_subset _) (by simp) a a =
        dgId R ((w a).obj i) := by
      intro a
      obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
      · exact (w 0).coh_self i
      · exact (w 1).coh_self i
    exact key (t i)
  dgDifferential_coh i j S d hij hS hd := m.dgDifferential_side t hm i j S d hij hS hd

/-- A constant cut gives back the simplex on that side. -/
theorem glue_const (hm : m.IsCoherent t) (a : Fin 2) (ha : ∀ i, t i = a) :
    glue m t hm = w a := by
  refine Simplex.ext (funext fun i ↦ by rw [← ha i]; rfl) fun i j S d hij hS hd ↦ ?_
  change m.side i j S d hij hS hd (t i) (t j) ≍ _
  rw [ha i, ha j]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · rfl
  · rfl

/-- Reindexing a glued simplex. -/
theorem glue_map {l : ℕ} (hm : m.IsCoherent t) (α : Fin (l + 1) →o Fin (k + 1))
    {w' : Fin 2 → Simplex R (KInj R) l} {m' : Mixed w'} (t' : Fin (l + 1) →o Fin 2)
    (hm' : m'.IsCoherent t') (ht : ∀ i, t' i = t (α i)) (hw : ∀ a, (w a).map α = w' a)
    (h : ∀ (i j : Fin (l + 1)) (S : Finset (Fin (l + 1))) (d : ℤ), i < j → S ⊆ Ioo i j →
      d + #S = 0 → t' i = 0 → t' j = 1 →
        m' i j S d ≍ if Keeps α i j S then m (α i) (α j) (S.image α) d else 0) :
    (glue m t hm).map α = glue m' t' hm' := by
  obtain rfl : (fun a ↦ (w a).map α) = w' := funext hw
  obtain rfl : t' = t.comp α := OrderHom.ext _ _ (funext ht)
  refine Simplex.ext rfl fun i j S d hij hS hd ↦ heq_of_eq ?_
  have key : ∀ a b : Fin 2, t (α i) = a → t (α j) = b →
      (if h : Keeps α i j S then m.side (α i) (α j) (S.image α) d (α.monotone hij) h.2
          (by rw [h.1]; exact hd) a b else 0) =
        m'.side i j S d hij hS hd a b := by
    intro a b ha hb
    have hab : a ≤ b := ha ▸ hb ▸ t.monotone (α.monotone hij)
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
      · refine Eq.trans ?_ (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
          ((w 0).map_coh α) i) j) S) d) hij) hS) hd).symm
        split_ifs with hk
        · exact ((w 0).mapCoh_eq_coh α hk).symm
        · exact ((w 0).mapCoh_eq_zero α hk).symm
      · have hlt : i < j := lt_of_le_of_ne hij fun h ↦ by
          rw [h, hb] at ha
          exact absurd ha (by decide)
        refine Eq.trans ?_ (eq_of_heq (h i j S d hlt hS hd ha hb)).symm
        split_ifs <;> rfl
    · obtain rfl : b = 1 := fin_two_le hab rfl
      refine Eq.trans ?_ (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
          ((w 1).map_coh α) i) j) S) d) hij) hS) hd).symm
      split_ifs with hk
      · exact ((w 1).mapCoh_eq_coh α hk).symm
      · exact ((w 1).mapCoh_eq_zero α hk).symm
  refine Eq.trans ?_ (key _ _ rfl rfl)
  rw [Simplex.map_coh]
  split_ifs with hk
  · exact (glue m t hm).mapCoh_eq_coh α hk
  · exact (glue m t hm).mapCoh_eq_zero α hk

end Masullo.Complete.EInfinity.Holim
