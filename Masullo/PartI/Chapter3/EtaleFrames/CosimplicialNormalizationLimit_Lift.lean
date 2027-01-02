module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Initial

/-!
# Maps to the total complex from strictly compatible families

A family of maps from a complex to the complexes of a coherent system which commutes strictly
with the actions of the arrows, and is killed by the higher coherences, gives a map to the total
complex.

Paper: Complete, I.1.6.4.3, p. 46.
-/

public section
noncomputable section

open CategoryTheory Finset

namespace Masullo.Complete.EInfinity.Holim

variable {R : Type} [CommRing R]

/-- A chain map in degrees which need not be equal, extended by zero. -/
def offDegree {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) (m d : ℤ) :
    K.X m →ₗ[R] L.X d :=
  if h : m = d then ((K.XIsoOfEq h).hom ≫ f.f d).hom else 0

theorem offDegree_self {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) (m : ℤ)
    (x : K.X m) : offDegree f m m x = (f.f m).hom x := by
  rw [offDegree, dite_eq_left rfl, HomologicalComplex.XIsoOfEq_rfl]
  rfl

theorem offDegree_ne {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) {m d : ℤ}
    (h : m ≠ d) (x : K.X m) : offDegree f m d x = 0 := by
  rw [offDegree, dite_eq_right h]
  rfl

namespace System

variable {J : Type} [Category.{0} J] (P : System R J)
  {K : CochainComplex (ModuleCat.{0} R) ℤ}

/-- Strict compatibility of a family of maps with the actions of a coherent system. -/
structure Strict (f : ∀ j, K ⟶ P.A j) : Prop where
  /-- Compatibility with the arrows. -/
  act_empty {k : ℕ} (κ : ComposableArrows J k) (i j : Fin (k + 1)) (h : i ≤ j) (p : ℤ)
    (x : K.X p) : P.act κ i j ∅ p p (((f (κ.obj i)).f p).hom x) = ((f (κ.obj j)).f p).hom x
  /-- The higher coherences vanish on the images. -/
  act_of_nonempty {k : ℕ} (κ : ComposableArrows J k) (i j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (hS : S ⊆ Ioo i j) (h : S.Nonempty) (p q : ℤ) (hq : q + #S = p)
    (x : K.X p) : P.act κ i j S p q (((f (κ.obj i)).f p).hom x) = 0

variable {P} {f : ∀ j, K ⟶ P.A j}

/-- The family given by an element. -/
def liftFamily (f : ∀ j, K ⟶ P.A j) (m : ℤ) (x : K.X m) : P.Family := fun _ κ j S d ↦
  if S = ∅ then offDegree (f (κ.obj j)) m d x else 0

theorem liftFamily_empty (f : ∀ j, K ⟶ P.A j) (m : ℤ) (x : K.X m) {k : ℕ}
    (κ : ComposableArrows J k) (j : Fin (k + 1)) :
    liftFamily f m x k κ j ∅ m = ((f (κ.obj j)).f m).hom x :=
  (ite_eq_left rfl).trans (offDegree_self _ _ _)

theorem liftFamily_nonempty (f : ∀ j, K ⟶ P.A j) (m : ℤ) (x : K.X m) {k : ℕ}
    (κ : ComposableArrows J k) (j : Fin (k + 1)) {S : Finset (Fin (k + 1))} (h : S.Nonempty)
    (d : ℤ) : liftFamily f m x k κ j S d = 0 := ite_eq_right h.ne_empty

theorem liftFamily_mem (f : ∀ j, K ⟶ P.A j) (m : ℤ) (x : K.X m) :
    liftFamily f m x ∈ P.total m := by
  refine ⟨fun κ j S d h ↦ ?_, fun κ α j S d hS ↦ ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · exact (ite_eq_left rfl).trans (offDegree_ne _ (fun h' ↦ h ⟨empty_subset _, by simp [h']⟩) _)
    · exact liftFamily_nonempty f m x κ j hS d
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [ite_eq_left ⟨by rw [image_empty, card_empty, card_empty],
        by rw [image_empty]; exact empty_subset _⟩, image_empty]
      rfl
    · rw [liftFamily_nonempty f m x (pull κ α) j hS, liftFamily_nonempty f m x κ (α j) (hS.image α),
        ite_self]

theorem Strict.diffAt_liftFamily (hf : P.Strict f) (m : ℤ) (x : K.X m) {k : ℕ}
    (κ : ComposableArrows J k) (j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (q : ℤ)
    (hS : S ⊆ Iio j) (hq : q + #S = m + 1) :
    P.diffAt m (liftFamily f m x) κ j S q =
      liftFamily f (m + 1) ((K.d m (m + 1)).hom x) k κ j S q := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · obtain rfl : q = m + 1 := by simpa using hq
    rw [liftFamily_empty, diffAt, sum_empty, sub_zero, card_empty, Nat.cast_zero,
      Int.negOnePow_zero, one_smul]
    have hc := congrArg (fun z ↦ z.hom x) ((f (κ.obj j)).comm m (m + 1))
    refine Eq.trans ?_ hc
    have key : ∀ d, d = m → ((P.A (κ.obj j)).d d (m + 1)).hom (liftFamily f m x k κ j ∅ d) =
        ((P.A (κ.obj j)).d m (m + 1)).hom (((f (κ.obj j)).f m).hom x) := by
      rintro d rfl
      rw [liftFamily_empty]
    exact key _ (by omega)
  · rw [liftFamily_nonempty f (m + 1) _ κ j hne, diffAt, liftFamily_nonempty f m x κ j hne,
      map_zero, sum_eq_zero, sub_zero, smul_zero]
    intro t ht
    have h₂ : {s ∈ S | t < s} ⊆ Ioo t j := fun s hs ↦
      mem_Ioo.2 ⟨(mem_filter.1 hs).2, mem_Iio.1 (hS (mem_filter.1 hs).1)⟩
    rcases (S.filter (· < t)).eq_empty_or_nonempty with hl | hl
    · rw [hl, card_empty]
      have key : ∀ d, d = m → P.act κ t j {s ∈ S | t < s} d q
          (liftFamily f m x k κ t ∅ d) = P.act κ t j {s ∈ S | t < s} m q
            (((f (κ.obj t)).f m).hom x) := by
        rintro d rfl
        rw [liftFamily_empty]
      rw [key _ (by simp)]
      have he : S.erase t = S.filter (t < ·) := by
        ext y
        rw [mem_erase, mem_filter]
        refine ⟨fun h ↦ ⟨h.2, lt_of_le_of_ne (not_lt.1 fun h' ↦ ?_) h.1.symm⟩,
          fun h ↦ ⟨h.2.ne', h.1⟩⟩
        exact absurd (hl ▸ mem_filter.2 ⟨h.2, h'⟩) (notMem_empty y)
      have hc := card_erase_add_one ht
      rcases (S.filter (t < ·)).eq_empty_or_nonempty with hr | hr
      · rw [he, hr]
        rw [he, hr, card_empty] at hc
        obtain rfl : q = m := by omega
        rw [liftFamily_empty, hf.act_empty κ t j (mem_Iio.1 (hS ht)).le, sub_self, smul_zero]
      · rw [liftFamily_nonempty f m x κ j (he ▸ hr),
          hf.act_of_nonempty κ t j _ h₂ hr m q (by rw [he] at hc; omega), sub_self, smul_zero]
    · obtain ⟨y, hy⟩ := hl
      rw [liftFamily_nonempty f m x κ t ⟨y, hy⟩, map_zero, sub_zero, liftFamily_nonempty f m x κ j
        ⟨y, mem_erase.2 ⟨(mem_filter.1 hy).2.ne, (mem_filter.1 hy).1⟩⟩, smul_zero]

theorem liftFamily_add (m : ℤ) (a b : K.X m) :
    liftFamily f m (a + b) = liftFamily f m a + liftFamily f m b := by
  funext k κ j S d
  change _ = liftFamily f m a k κ j S d + liftFamily f m b k κ j S d
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact (ite_eq_left rfl).trans ((map_add _ _ _).trans
      (congrArg₂ (· + ·) (ite_eq_left rfl).symm (ite_eq_left rfl).symm))
  · exact (ite_eq_right hS.ne_empty).trans ((add_zero _).symm.trans
      (congrArg₂ (· + ·) (ite_eq_right hS.ne_empty).symm (ite_eq_right hS.ne_empty).symm))

theorem liftFamily_smul (m : ℤ) (r : R) (a : K.X m) :
    liftFamily f m (r • a) = r • liftFamily f m a := by
  funext k κ j S d
  change _ = r • liftFamily f m a k κ j S d
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact (ite_eq_left rfl).trans ((map_smul _ _ _).trans
      (congrArg (r • ·) (ite_eq_left rfl).symm))
  · exact (ite_eq_right hS.ne_empty).trans ((smul_zero r).symm.trans
      (congrArg (r • ·) (ite_eq_right hS.ne_empty).symm))

/-- **The map to the total complex** given by a strictly compatible family. -/
@[expose] def lift (hf : P.Strict f) : K ⟶ P.lim where
  f m := ModuleCat.ofHom
    { toFun := fun x ↦ (⟨liftFamily f m x, liftFamily_mem f m x⟩ : P.total m)
      map_add' := fun a b ↦ Subtype.ext (liftFamily_add m a b)
      map_smul' := fun r a ↦ Subtype.ext (liftFamily_smul m r a) }
  comm' m n h := by
    obtain rfl : m + 1 = n := h
    ext x
    refine total_ext _ fun k κ j S d hS hd ↦ ?_
    exact (P.lim_d_apply m _ κ j S d hS hd).trans (hf.diffAt_liftFamily m x κ j S d hS hd)

theorem lift_val (hf : P.Strict f) (m : ℤ) (x : K.X m) :
    (((lift hf).f m).hom x : P.total m).val = liftFamily f m x := rfl

theorem lift_evalAt (hf : P.Strict f) (j : J) : lift hf ≫ P.evalAt j = f j := by
  ext m x
  exact liftFamily_empty f m x (ComposableArrows.mk₀ j) 0

end System

end Masullo.Complete.EInfinity.Holim
