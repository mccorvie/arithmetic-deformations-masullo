module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_System
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Data.Finset.Basic

/-!
# Exactness of the total complex of a coherent system

A compatible family is determined by its values on whole strings, which can be prescribed freely
on nondegenerate strings. By recursion on the length of strings, a strict map of systems which is
a quasi-isomorphism at every object is a quasi-isomorphism on total complexes. In particular the
total complex of a system of acyclic complexes is acyclic.

Paper: Complete, I.1.6.4.3, p. 46.
-/

public section
noncomputable section

open CategoryTheory Finset

namespace Masullo.Complete.EInfinity.Holim

section Elements

variable {R : Type} [CommRing R]

private theorem short_iff {K Y : ShortComplex (ModuleCat.{0} R)} (g : K ⟶ Y) :
    ShortComplex.QuasiIso g ↔
    (∀ x, K.g x = 0 → g.τ₂ x ∈ LinearMap.range Y.f.hom → x ∈ LinearMap.range K.f.hom) ∧
    ∀ y, Y.g y = 0 → ∃ x, K.g x = 0 ∧ y - g.τ₂ x ∈ LinearMap.range Y.f.hom := by
  have lift (T : ShortComplex (ModuleCat.{0} R)) (x : T.X₂) (h : T.g x = 0) :
      ∃ a, T.iCycles a = x := by
    refine ⟨T.moduleCatCyclesIso.inv ⟨x, h⟩, ?_⟩
    rw [← ModuleCat.comp_apply, ShortComplex.moduleCatCyclesIso_inv_iCycles]
    rfl
  have rep (T : ShortComplex (ModuleCat.{0} R)) (a : T.cycles) :
      T.homologyι (T.homologyπ a) = T.pOpcycles (T.iCycles a) :=
    ConcreteCategory.congr_hom T.homology_π_ι a
  let f := ShortComplex.homologyMap g
  have act (a : K.cycles) :
      Y.homologyι (f (K.homologyπ a)) = Y.pOpcycles (g.τ₂ (K.iCycles a)) :=
    ConcreteCategory.congr_hom (ShortComplex.π_homologyMap_ι g) a
  have inj (T : ShortComplex (ModuleCat.{0} R)) : Function.Injective T.homologyι :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have surj (T : ShortComplex (ModuleCat.{0} R)) : Function.Surjective T.homologyπ :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hf : ShortComplex.QuasiIso g ↔ Function.Bijective f :=
    (ShortComplex.quasiIso_iff g).trans (ConcreteCategory.isIso_iff_bijective _)
  rw [hf]
  constructor
  · intro h
    constructor
    · intro x hx
      obtain ⟨a, rfl⟩ := lift K x hx
      rw [← Y.moduleCat_pOpcycles_eq_zero_iff, ← act, ← K.moduleCat_pOpcycles_eq_zero_iff,
        ← rep, map_eq_zero_iff _ (inj Y), map_eq_zero_iff _ h.injective]
      exact fun ha ↦ (congrArg K.homologyι ha).trans (map_zero K.homologyι.hom)
    intro y hy
    obtain ⟨b, rfl⟩ := lift Y y hy
    obtain ⟨a, ha⟩ := h.surjective (Y.homologyπ b)
    obtain ⟨a, rfl⟩ := surj K a
    refine ⟨K.iCycles a, ConcreteCategory.congr_hom K.iCycles_g a, ?_⟩
    rw [← Y.moduleCat_pOpcycles_eq_iff, ← act, ha, rep]
  · rintro ⟨h₁, h₂⟩
    constructor
    · refine (injective_iff_map_eq_zero f.hom).2 fun a ha ↦ ?_
      obtain ⟨a, rfl⟩ := surj K a
      refine inj K ?_
      rw [rep]
      refine ((K.moduleCat_pOpcycles_eq_zero_iff _).2 (h₁ _
        (ConcreteCategory.congr_hom K.iCycles_g a) ?_)).trans (map_zero K.homologyι.hom).symm
      refine (Y.moduleCat_pOpcycles_eq_zero_iff _).1 ((act a).symm.trans ?_)
      exact (congrArg Y.homologyι ha).trans (map_zero Y.homologyι.hom)
    · intro b
      obtain ⟨b, rfl⟩ := surj Y b
      obtain ⟨x, hx, hy⟩ := h₂ (Y.iCycles b) (ConcreteCategory.congr_hom Y.iCycles_g b)
      obtain ⟨a, rfl⟩ := lift K x hx
      refine ⟨K.homologyπ a, inj Y ?_⟩
      rw [act, rep]
      exact ((Y.moduleCat_pOpcycles_eq_iff _ _).2 hy).symm

/-- A chain map of complexes of modules is a quasi-isomorphism if and only if its mapping cone is
exact, expressed by elements. -/
theorem quasiIso_iff_exists {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) :
    QuasiIso f ↔ ∀ (m : ℤ) (x : K.X (m + 1)) (y : L.X m), (K.d (m + 1) (m + 1 + 1)).hom x = 0 →
      (f.f (m + 1)).hom x = (L.d m (m + 1)).hom y →
      ∃ (x' : K.X m) (y' : L.X (m - 1)), (K.d m (m + 1)).hom x' = x ∧
        (f.f m).hom x' = y + (L.d (m - 1) m).hom y' := by
  have key (i j k : ℤ) (hi : i + 1 = j) (hj : j + 1 = k) : QuasiIsoAt f j ↔
      (∀ x, (K.d j k).hom x = 0 → (∃ y, (L.d i j).hom y = (f.f j).hom x) →
        ∃ x', (K.d i j).hom x' = x) ∧ ∀ y, (L.d j k).hom y = 0 → ∃ x, (K.d j k).hom x = 0 ∧
          ∃ y', (L.d i j).hom y' = y - (f.f j).hom x := by
    rw [quasiIsoAt_iff' f i j k ((ComplexShape.up ℤ).prev_eq' hi)
      ((ComplexShape.up ℤ).next_eq' hj), short_iff]
    rfl
  have comm (i j : ℤ) (x : K.X i) : (f.f j).hom ((K.d i j).hom x) =
      (L.d i j).hom ((f.f i).hom x) := (ConcreteCategory.congr_hom (f.comm i j) x).symm
  constructor
  · intro h m x y hx hy
    have h' := (quasiIso_iff f).1 h
    obtain ⟨z, rfl⟩ := ((key m (m + 1) (m + 1 + 1) rfl rfl).1 (h' _)).1 x hx ⟨y, hy.symm⟩
    obtain ⟨w, hw, v, hv⟩ := ((key (m - 1) m (m + 1) (by ring) rfl).1 (h' _)).2
      (y - (f.f m).hom z) (by rw [map_sub, ← comm, hy, sub_self])
    refine ⟨z + w, -v, by rw [map_add, hw, add_zero], ?_⟩
    rw [map_neg, hv, map_add]
    abel
  · intro h
    refine (quasiIso_iff f).2 fun j ↦ ?_
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by ring⟩
    refine (key m (m + 1) (m + 1 + 1) rfl rfl).2 ⟨fun x hx ⟨y, hy⟩ ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨x', -, hx', -⟩ := h m x y hx hy.symm
      exact ⟨x', hx'⟩
    · obtain ⟨x', y', hx', hy'⟩ := h (m + 1) 0 y (map_zero _) (by rw [map_zero, hy])
      have aux (n : ℤ) (e : n = m) (v : L.X n) :
          ∃ w : L.X m, (L.d m (m + 1)).hom w = (L.d n (m + 1)).hom v := by
        subst e
        exact ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := aux _ (by ring) y'
      exact ⟨x', hx', -w, by rw [map_neg, hw, hy']; abel⟩

end Elements

section Pointwise

variable {R : Type} [CommRing R]

private theorem exists_lift {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) (h : QuasiIso f)
    {i j k k' : ℤ} (hi : i + 1 = j) (hj : j + 1 = k) (hk : k + 1 = k') (x : K.X k) (y : L.X j)
    (hx : (K.d k k').hom x = 0) (hy : (f.f k).hom x = (L.d j k).hom y) :
    ∃ (x' : K.X j) (y' : L.X i), (K.d j k).hom x' = x ∧ (f.f j).hom x' = y + (L.d i j).hom y' ∧
      (x = 0 → y = 0 → x' = 0 ∧ y' = 0) := by
  by_cases hz : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hz
    exact ⟨0, 0, map_zero _, by rw [map_zero, map_zero, add_zero], fun _ _ ↦ ⟨rfl, rfl⟩⟩
  · obtain rfl : i = j - 1 := by omega
    subst hj hk
    obtain ⟨x', y', h₁, h₂⟩ := (quasiIso_iff_exists f).1 h j x y hx hy
    exact ⟨x', y', h₁, h₂, fun h₃ h₄ ↦ absurd ⟨h₃, h₄⟩ hz⟩

end Pointwise

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J]

section Cells

variable {k : ℕ} {j : Fin (k + 1)} {S : Finset (Fin (k + 1))}

private theorem card_cell (hS : S ⊆ Iio j) : #(insert j S) = #S + 1 :=
  card_insert_of_notMem fun h ↦ (mem_Iio.1 (hS h)).ne rfl

/-- The increasing enumeration of a vertex and of a set of earlier vertices. -/
def cell (hS : S ⊆ Iio j) : Fin (#S + 1) →o Fin (k + 1) :=
  ((insert j S).orderEmbOfFin (card_cell hS)).toOrderHom

theorem cell_strictMono (hS : S ⊆ Iio j) : StrictMono (cell hS) :=
  OrderEmbedding.strictMono _

theorem cell_unique (hS : S ⊆ Iio j) (e : Fin (#S + 1) →o Fin (k + 1)) (he : StrictMono e)
    (h : ∀ i, e i ∈ insert j S) : e = cell hS :=
  OrderHom.ext _ _ (orderEmbOfFin_unique (card_cell hS) h he)

theorem cell_mem (hS : S ⊆ Iio j) (i : Fin (#S + 1)) : cell hS i ∈ insert j S :=
  orderEmbOfFin_mem _ (card_cell hS) i

theorem image_cell (hS : S ⊆ Iio j) : univ.image (cell hS) = insert j S :=
  image_orderEmbOfFin_univ _ (card_cell hS)

theorem cell_last (hS : S ⊆ Iio j) : cell hS (Fin.last _) = j := by
  obtain ⟨i, -, hi⟩ := mem_image.1 ((image_cell hS).symm ▸ mem_insert_self j S)
  have h : j ≤ cell hS (Fin.last _) := hi.symm.le.trans ((cell hS).monotone (Fin.le_last i))
  rcases mem_insert.1 (cell_mem hS (Fin.last _)) with h' | h'
  · exact h'
  · exact absurd h (not_le.2 (mem_Iio.1 (hS h')))

theorem image_cell_Iio (hS : S ⊆ Iio j) : (Iio (Fin.last _)).image (cell hS) = S := by
  have h : (Iio (Fin.last #S)) = univ.erase (Fin.last _) := by
    ext i
    rw [mem_Iio, mem_erase]
    exact ⟨fun h ↦ ⟨h.ne, mem_univ _⟩, fun h ↦ lt_of_le_of_ne (Fin.le_last i) h.1⟩
  rw [h, ← sdiff_singleton_eq_erase,
    image_sdiff_of_injOn (cell_strictMono hS).injective.injOn (subset_univ _), image_cell,
    image_singleton, cell_last, sdiff_singleton_eq_erase,
    erase_insert fun h ↦ (mem_Iio.1 (hS h)).ne rfl]

theorem keepsTo_iff_injective {l : ℕ} (α : Fin (k + 1) →o Fin (l + 1)) (hS : S ⊆ Iio j) :
    KeepsTo α j S ↔ Function.Injective (α ∘ cell hS) := by
  have hi : Function.Injective (α ∘ cell hS) ↔ Set.InjOn α (insert j S : Finset _) := by
    rw [← image_cell hS, coe_image, coe_univ, Set.image_univ]
    refine ⟨?_, fun h a b e ↦ (cell_strictMono hS).injective (h ⟨a, rfl⟩ ⟨b, rfl⟩ e)⟩
    rintro h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ e
    exact congrArg _ (h e)
  rw [hi]
  constructor
  · rintro ⟨h, h'⟩
    have h := card_image_iff.1 h
    have hj (a) (ha : a ∈ S) : α a ≠ α j := (mem_Iio.1 (h' (mem_image_of_mem α ha))).ne
    intro a ha b hb e
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd e.symm (hj _ hb)
    · exact absurd e (hj _ ha)
    · exact h ha hb e
  · intro h
    refine ⟨card_image_iff.2 (h.mono (by simp)), fun x hx ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    have hsj := mem_Iio.1 (hS hs)
    exact mem_Iio.2 (lt_of_le_of_ne (α.monotone hsj.le) fun e ↦
      hsj.ne (h (by simp [hs]) (by simp) e))

/-- A map which keeps all vertices apart is injective. -/
theorem keepsTo_last {l : ℕ} {α : Fin (k + 1) →o Fin (l + 1)}
    (hk : KeepsTo α (Fin.last k) (Iio (Fin.last k))) : Function.Injective α := by
  rw [keepsTo_iff_injective α subset_rfl] at hk
  intro a b hab
  have hs : univ.image (cell (subset_refl (Iio (Fin.last k)))) = univ := by
    rw [image_cell]
    ext i
    simp only [mem_insert, mem_Iio, mem_univ, iff_true]
    exact (Fin.le_last i).eq_or_lt
  obtain ⟨a, -, rfl⟩ := mem_image.1 (hs.symm ▸ mem_univ a)
  obtain ⟨b, -, rfl⟩ := mem_image.1 (hs.symm ▸ mem_univ b)
  exact congrArg _ (hk hab)

end Cells

namespace System

variable (P Q : System R J)

private theorem act_eq_of_eq (c : P.Family) {k : ℕ} (κ : ComposableArrows J k) {a b : Fin (k + 1)}
    (e : a = b) (T : Finset (Fin (k + 1))) {p q : ℤ} (h : p = q) :
    P.act κ a b ∅ p q (c k κ a T p) = c k κ b T q := by
  subst e h
  rw [P.act_self]
  rfl

/-- The value of a compatible family at a vertex and earlier vertices of a string is its value on
the string of these vertices. -/
theorem Compatible.eq_cell {P : System R J} {m : ℤ} {c : P.Family} (hc : P.Compatible m c) {k : ℕ}
    (κ : ComposableArrows J k) (j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (d d' : ℤ)
    (hS : S ⊆ Iio j) (hd : d' = d) :
    c k κ j S d = P.act κ (cell hS (Fin.last _)) j ∅ d' d
      (c _ (pull κ (cell hS)) (Fin.last _) (Iio (Fin.last _)) d') := by
  have hk : KeepsTo (cell hS) (Fin.last _) (Iio (Fin.last _)) := by
    refine ⟨card_image_of_injective _ (cell_strictMono hS).injective, fun x hx ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    exact mem_Iio.2 (cell_strictMono hS (mem_Iio.1 hs))
  have h := (hc.natural κ (cell hS) (Fin.last _) (Iio (Fin.last _)) d' subset_rfl).trans
    (ite_eq_left hk)
  rw [image_cell_Iio] at h
  exact ((congrArg _ h).trans (act_eq_of_eq P c κ (cell_last hS) S hd)).symm

/-- Compatible families with the same values on whole strings are equal. -/
theorem total_ext_last {m : ℤ} {a b : P.total m}
    (h : ∀ (k : ℕ) (κ : ComposableArrows J k), a.val k κ (Fin.last k) (Iio (Fin.last k)) (m - k) =
      b.val k κ (Fin.last k) (Iio (Fin.last k)) (m - k)) : a = b := by
  refine P.total_ext fun k κ j S d hS hd ↦ ?_
  rw [a.property.eq_cell κ j S d (m - #S) hS (by omega),
    b.property.eq_cell κ j S d (m - #S) hS (by omega), h]

/-- The compatible family with prescribed values on whole strings. -/
def build (m : ℤ) (g : ∀ (n : ℕ) (κ : ComposableArrows J n),
    (P.A (κ.obj (Fin.last n))).X (m - n)) : P.Family := fun _ κ j S d ↦
  if h : S ⊆ Iio j ∧ d + #S = m then
    P.act κ (cell h.1 (Fin.last _)) j ∅ (m - #S) d (g #S (pull κ (cell h.1)))
  else 0

private theorem build_zero (m : ℤ) (g : ∀ (n : ℕ) (κ : ComposableArrows J n),
    (P.A (κ.obj (Fin.last n))).X (m - n)) {k : ℕ} (κ : ComposableArrows J k) (j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (d : ℤ) (h : ¬ (S ⊆ Iio j ∧ d + #S = m)) :
    P.build m g k κ j S d = 0 := dite_eq_right h

variable {P} in
/-- The built family at a subset of vertices of a string is the prescribed value on the string of
these vertices. -/
theorem build_eq {m : ℤ} (g : ∀ (n : ℕ) (κ : ComposableArrows J n),
    (P.A (κ.obj (Fin.last n))).X (m - n)) {k n : ℕ} (κ : ComposableArrows J k)
    (e : Fin (n + 1) →o Fin (k + 1)) (he : StrictMono e) (j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (d : ℤ) (hj : e (Fin.last n) = j)
    (hS : (Iio (Fin.last n)).image e = S) (hd : d + n = m) :
    P.build m g k κ j S d = P.act κ (e (Fin.last n)) j ∅ (m - n) d (g n (pull κ e)) := by
  have hn : n = #S := by
    rw [← hS, card_image_of_injective _ he.injective, Fin.card_Iio, Fin.val_last]
  subst hn
  have hS' : S ⊆ Iio j := fun s hs ↦ by
    rw [← hS] at hs
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hs
    exact mem_Iio.2 (hj ▸ he (mem_Iio.1 hi))
  obtain rfl : e = cell hS' := cell_unique hS' e he fun i ↦ by
    rcases (Fin.le_last i).lt_or_eq with h | h
    · refine mem_insert_of_mem ?_
      exact hS.le (mem_image_of_mem e (mem_Iio.2 h))
    · rw [h, hj]
      exact mem_insert_self _ _
  exact dite_eq_left ⟨hS', hd⟩

/-- Prescribed values on whole strings which vanish on degenerate strings give a compatible
family. -/
theorem build_mem (m : ℤ) (g : ∀ (n : ℕ) (κ : ComposableArrows J n),
      (P.A (κ.obj (Fin.last n))).X (m - n))
    (hg : ∀ (l : ℕ) {_k : ℕ} (κ : ComposableArrows J _k) (α : Fin (l + 1) →o Fin (_k + 1)),
      ¬ Function.Injective α → g l (pull κ α) = 0) : P.build m g ∈ P.total m := by
  refine ⟨fun κ j S d h ↦ dite_eq_right h, fun κ α j S d hS ↦ ?_⟩
  by_cases hd : d + #S = m
  · refine (dite_eq_left (⟨hS, hd⟩ : S ⊆ Iio j ∧ d + #S = m)).trans ?_
    split_ifs with h
    · have hi := (keepsTo_iff_injective α hS).1 h
      have hm : StrictMono (α.comp (cell hS)) := (α.comp
          (cell hS)).monotone.strictMono_of_injective hi
      rw [build_eq g κ (α.comp (cell hS)) hm (α j) (S.image α) d
        (congrArg α (cell_last hS)) ((image_image (f := cell hS) (g := α)).symm.trans
          (congrArg (image α) (image_cell_Iio hS))) hd,
        P.act_pull κ α _ j ∅ (cell_last hS).le (empty_subset _) _ _ (by simp; omega),
        ite_eq_left (by simp [Keeps]), image_empty]
      rfl
    · have hz := hg _ κ (α.comp (cell hS)) (mt (keepsTo_iff_injective α hS).2 h)
      exact (congrArg _ hz).trans (map_zero _)
  · refine (dite_eq_right fun h ↦ hd h.2).trans ?_
    split_ifs with h
    · exact (build_zero P m g κ _ _ d fun h' ↦ hd (by rw [← h.1]; exact h'.2)).symm
    · rfl

/-- The prescribed values. -/
theorem build_last (m : ℤ) (g : ∀ (n : ℕ) (κ : ComposableArrows J n),
      (P.A (κ.obj (Fin.last n))).X (m - n)) (n : ℕ) (κ : ComposableArrows J n) :
    P.build m g n κ (Fin.last n) (Iio (Fin.last n)) (m - n) = g n κ := by
  rw [build_eq g κ OrderHom.id strictMono_id (Fin.last n) _ (m - n) rfl image_id (by ring)]
  exact LinearMap.congr_fun (P.act_self κ (Fin.last n) (m - n)) _

/-- The family vanishes on fewer than `n` earlier vertices. -/
def Below {P : System R J} (n : ℕ) (c : P.Family) : Prop :=
  ∀ (k : ℕ) (κ : ComposableArrows J k) (j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (d : ℤ),
    #S < n → c k κ j S d = 0

variable {P} in
private theorem below_iff {m : ℤ} {c : P.Family} (hc : P.Compatible m c) (n : ℕ) :
    Below n c ↔ ∀ (k : ℕ) (κ : ComposableArrows J k), k < n →
      c k κ (Fin.last k) (Iio (Fin.last k)) (m - k) = 0 := by
  constructor
  · intro h k κ hk
    exact h k κ _ _ _ (by rwa [Fin.card_Iio, Fin.val_last])
  · intro h k κ j S d hS
    by_cases h' : S ⊆ Iio j ∧ d + #S = m
    · rw [hc.eq_cell κ j S d (m - #S) h'.1 (by omega), h _ _ hS]
      exact map_zero _
    · exact hc.support κ j S d h'

variable {P} in
private theorem limit (m : ℤ) (a : ℕ → P.total m)
    (h : ∀ n, Below n (a (n + 1) - a n).val) :
    ∃ b : P.total m, ∀ (n k : ℕ) (κ : ComposableArrows J k) (j : Fin (k + 1))
      (S : Finset (Fin (k + 1))) (d : ℤ), #S < n → b.val k κ j S d = (a n).val k κ j S d := by
  refine ⟨⟨fun k κ j S d ↦ (a (#S + 1)).val k κ j S d,
    fun κ j S d h ↦ (a (#S + 1)).property.support κ j S d h, fun κ α j S d hS ↦ ?_⟩,
    fun n k κ j S d hn ↦ ?_⟩
  · rw [(a (#S + 1)).property.natural κ α j S d hS]
    split_ifs with hk
    · rw [hk.1]
    · rfl
  · change (a (#S + 1)).val k κ j S d = _
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (sub_eq_zero.1 (h n k κ j S d hn)).symm

variable {P} in
private theorem diffAt_congr (m : ℤ) (a b : P.Family) {k : ℕ} (κ : ComposableArrows J k)
    (j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (q : ℤ)
    (h : ∀ (j : Fin (k + 1)) (T : Finset (Fin (k + 1))) (d : ℤ), #T ≤ #S →
      a k κ j T d = b k κ j T d) : P.diffAt m a κ j S q = P.diffAt m b κ j S q := by
  rw [diffAt, diffAt, h j S _ le_rfl]
  congr 2
  refine sum_congr rfl fun t _ ↦ ?_
  rw [h j _ _ (card_le_card (erase_subset _ _)), h t _ _ (card_le_card (filter_subset _ _))]

variable {P} in
private theorem diffAt_below {m : ℤ} {a : P.Family} {n : ℕ} (h : Below n a) {k : ℕ}
    (κ : ComposableArrows J k) (j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (q q' : ℤ)
    (hq : q' + 1 = q) (hS : #S ≤ n) :
    P.diffAt m a κ j S q =
      (#S : ℤ).negOnePow • ((P.A (κ.obj j)).d q' q).hom (a k κ j S q') := by
  obtain rfl : q' = q - 1 := by omega
  rw [diffAt, sum_eq_zero, sub_zero]
  intro t ht
  have hc : #{s ∈ S | s < t} < n := (card_lt_card
    ((filter_ssubset (p := (· < t))).2 ⟨t, ht, lt_irrefl t⟩)).trans_le hS
  rw [h _ _ _ _ _ ((card_erase_lt_of_mem ht).trans_le hS), h _ _ _ _ _ hc, map_zero, sub_zero,
    smul_zero]

/-- A strict map of coherent systems: chain maps which commute with the coherences. -/
structure Hom where
  /-- The chain maps. -/
  app (j : J) : P.A j ⟶ Q.A j
  /-- The chain maps commute with the coherences. -/
  act {k : ℕ} (κ : ComposableArrows J k) (i j : Fin (k + 1)) (S : Finset (Fin (k + 1)))
    (hij : i ≤ j) (hS : S ⊆ Ioo i j) (p q : ℤ) (h : q + #S = p) (x : (P.A (κ.obj i)).X p) :
    ((app (κ.obj j)).f q).hom (P.act κ i j S p q x) =
      Q.act κ i j S p q (((app (κ.obj i)).f p).hom x)

variable {P Q} (φ : Hom P Q)

/-- A strict map of systems applied to families. -/
@[expose] def mapFamily (c : P.Family) : Q.Family := fun k κ j S d ↦
  ((φ.app (κ.obj j)).f d).hom (c k κ j S d)

theorem mapFamily_mem {m : ℤ} {c : P.Family} (hc : c ∈ P.total m) :
    mapFamily φ c ∈ Q.total m := by
  refine ⟨fun κ j S d h ↦ (congrArg _ (hc.support κ j S d h)).trans (map_zero _),
    fun κ α j S d hS ↦ (congrArg _ (hc.natural κ α j S d hS)).trans ?_⟩
  split_ifs
  · rfl
  · exact map_zero _

private theorem halves {k : ℕ} {S : Finset (Fin (k + 1))} {t : Fin (k + 1)} (ht : t ∈ S) :
    #S = #{s ∈ S | s < t} + #{s ∈ S | t < s} + 1 :=
  (Finset.card_filter_lt_add_card_filter_gt_add_one ht).symm

private theorem hom_d {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) (i j : ℤ)
    (x : K.X i) : (f.f j).hom ((K.d i j).hom x) = (L.d i j).hom ((f.f i).hom x) :=
  (ConcreteCategory.congr_hom (f.comm i j) x).symm

theorem diffAt_mapFamily (m : ℤ) (c : P.Family) {k : ℕ} (κ : ComposableArrows J k)
    (j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (q : ℤ) (hS : S ⊆ Iio j) (hq : q + #S = m + 1) :
    Q.diffAt m (mapFamily φ c) κ j S q = ((φ.app (κ.obj j)).f q).hom (P.diffAt m c κ j S q) := by
  simp only [diffAt, mapFamily]
  rw [map_zsmul_unit, map_sub, map_sum, hom_d]
  congr 2
  refine sum_congr rfl fun t ht ↦ ?_
  have hh := halves ht
  rw [map_zsmul_unit, map_sub, φ.act κ t j {s ∈ S | t < s} (mem_Iio.1 (hS ht)).le (fun s hs ↦
    mem_Ioo.2 ⟨(mem_filter.1 hs).2, mem_Iio.1 (hS (mem_filter.1 hs).1)⟩) _ _ (by omega)]

/-- A strict map of systems on total families. -/
@[expose] def mapHom (m : ℤ) : P.total m →ₗ[R] Q.total m where
  toFun c := ⟨mapFamily φ c.val, mapFamily_mem φ c.property⟩
  map_add' _ _ := Subtype.ext <| by
    funext k κ j S d
    exact map_add _ _ _
  map_smul' _ _ := Subtype.ext <| by
    funext k κ j S d
    exact map_smul _ _ _

theorem mapHom_val (m : ℤ) (c : P.total m) {k : ℕ} (κ : ComposableArrows J k) (j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (d : ℤ) :
    (mapHom φ m c).val k κ j S d = ((φ.app (κ.obj j)).f d).hom (c.val k κ j S d) := rfl

theorem mapHom_diffHom (m : ℤ) (c : P.total m) :
    Q.diffHom m (mapHom φ m c) = mapHom φ (m + 1) (P.diffHom m c) := by
  refine Q.total_ext fun k κ j S q hS hq ↦ ?_
  refine (Q.diff_apply m _ κ j S q hS hq).trans ?_
  rw [mapHom_val]
  exact (diffAt_mapFamily φ m c.val κ j S q hS hq).trans
    (congrArg _ (P.diff_apply m c.val κ j S q hS hq).symm)

/-- The map of total complexes induced by a strict map of systems. -/
@[expose] def limMap : P.lim ⟶ Q.lim where
  f m := ModuleCat.ofHom (mapHom φ m)
  comm' m n h := by
    obtain rfl : m + 1 = n := h
    rw [lim_d, lim_d]
    ext c : 2
    exact mapHom_diffHom φ m c

theorem limMap_f (m : ℤ) (c : P.total m) : ((limMap φ).f m).hom c = mapHom φ m c := rfl

private theorem below_add {n : ℕ} {a b : P.Family} (ha : Below n a) (hb : Below n b) :
    Below n (a + b) := fun k κ j S d h ↦
  (congrArg₂ (· + ·) (ha k κ j S d h) (hb k κ j S d h)).trans (add_zero _)

private theorem diffHom_last {m : ℤ} {n : ℕ} (a : P.total m) (h : Below n a.val) {k : ℕ}
    (κ : ComposableArrows J k) (hk : k ≤ n) (q q' : ℤ) (hq : q' + 1 = q) (hm : q + k = m + 1) :
    (P.diffHom m a).val k κ (Fin.last k) (Iio (Fin.last k)) q =
      (k : ℤ).negOnePow • ((P.A (κ.obj (Fin.last k))).d q' q).hom
        (a.val k κ (Fin.last k) (Iio (Fin.last k)) q') := by
  have hc : #(Iio (Fin.last k)) = k := by rw [Fin.card_Iio, Fin.val_last]
  refine (P.diff_apply m a.val κ _ _ q subset_rfl (by rw [hc, hm])).trans ?_
  rw [diffAt_below h κ _ _ q q' hq (hc.trans_le hk), hc]

private theorem correct (h : ∀ j, QuasiIso (φ.app j)) {l : ℤ} (n : ℕ) (x : P.total (l + 1 + 1))
    (y : Q.total (l + 1)) (hx : P.diffHom _ x = 0) (hy : mapHom φ _ x = Q.diffHom _ y)
    (hbx : Below n x.val) (hby : Below n y.val) :
    ∃ (u : P.total (l + 1)) (v : Q.total l), Below n u.val ∧ Below n v.val ∧
      Below (n + 1) (x - P.diffHom _ u).val ∧
      Below (n + 1) (y + Q.diffHom _ v - mapHom φ _ u).val := by
  have key (k : ℕ) (κ : ComposableArrows J k) :
      ∃ (u : (P.A (κ.obj (Fin.last k))).X (l + 1 - k)) (v : (Q.A (κ.obj (Fin.last k))).X (l - k)),
        (k = n → (k : ℤ).negOnePow • ((P.A (κ.obj (Fin.last k))).d (l + 1 - k) (l + 1 + 1 - k)).hom
            u =
            x.val k κ (Fin.last k) (Iio (Fin.last k)) (l + 1 + 1 - k) ∧
          ((φ.app (κ.obj (Fin.last k))).f _).hom u =
            y.val k κ (Fin.last k) (Iio (Fin.last k)) (l + 1 - k) + (k : ℤ).negOnePow •
              ((Q.A (κ.obj (Fin.last k))).d (l - k) (l + 1 - k)).hom v) ∧
        (k ≠ n → u = 0 ∧ v = 0) ∧
        (x.val k κ (Fin.last k) (Iio (Fin.last k)) (l + 1 + 1 - k) = 0 →
          y.val k κ (Fin.last k) (Iio (Fin.last k)) (l + 1 - k) = 0 → u = 0 ∧ v = 0) := by
    by_cases hk : k = n
    · have h₁ := diffHom_last x hbx κ hk.le (l + 1 + 1 + 1 - k) (l + 1 + 1 - k) (by ring) (by ring)
      have h₂ := diffHom_last y hby κ hk.le (l + 1 + 1 - k) (l + 1 - k) (by ring) (by ring)
      rw [hx] at h₁
      rw [← hy, mapHom_val] at h₂
      obtain ⟨u, v, hu, hv, hz⟩ := exists_lift (φ.app (κ.obj (Fin.last k))) (h _)
        (i := l - k) (j := l + 1 - k) (k := l + 1 + 1 - k) (k' := l + 1 + 1 + 1 - k)
        (by ring) (by ring) (by ring)
        ((k : ℤ).negOnePow • x.val k κ (Fin.last k) (Iio (Fin.last k)) (l + 1 + 1 - k))
        (y.val k κ (Fin.last k) (Iio (Fin.last k)) (l + 1 - k))
        (by rw [map_zsmul_unit, ← h₁]; rfl)
        (by rw [map_zsmul_unit, h₂, smul_smul, Int.units_mul_self, one_smul])
      refine ⟨u, (k : ℤ).negOnePow • v, fun _ ↦ ⟨?_, ?_⟩, fun h ↦ absurd hk h, fun h₃ h₄ ↦ ?_⟩
      · rw [hu, smul_smul, Int.units_mul_self, one_smul]
      · rw [hv, map_zsmul_unit, smul_smul, Int.units_mul_self, one_smul]
      · obtain ⟨rfl, rfl⟩ := hz (by rw [h₃, smul_zero]) h₄
        exact ⟨rfl, smul_zero _⟩
    · exact ⟨0, 0, fun h ↦ absurd h hk, fun _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  choose u v h₁ h₂ h₃ using key
  have hd (k k' : ℕ) (κ : ComposableArrows J k') (α : Fin (k + 1) →o Fin (k' + 1))
      (hα : ¬ Function.Injective α) : u k (pull κ α) = 0 ∧ v k (pull κ α) = 0 := by
    have hk := mt keepsTo_last hα
    exact h₃ k (pull κ α) ((x.property.natural κ α _ _ _ subset_rfl).trans (ite_eq_right hk))
      ((y.property.natural κ α _ _ _ subset_rfl).trans (ite_eq_right hk))
  let U : P.total (l + 1) := ⟨P.build _ u, P.build_mem _ u fun k _ κ α hα ↦ (hd k _ κ α hα).1⟩
  let V : Q.total l := ⟨Q.build _ v, Q.build_mem _ v fun k _ κ α hα ↦ (hd k _ κ α hα).2⟩
  have hU (k : ℕ) (κ : ComposableArrows J k) :
      U.val k κ (Fin.last k) (Iio (Fin.last k)) (l + 1 - k) = u k κ := P.build_last _ u k κ
  have hV (k : ℕ) (κ : ComposableArrows J k) :
      V.val k κ (Fin.last k) (Iio (Fin.last k)) (l - k) = v k κ := Q.build_last _ v k κ
  have hbU : Below n U.val := (below_iff U.property n).2 fun k κ hk ↦
    (hU k κ).trans (h₂ k κ hk.ne).1
  have hbV : Below n V.val := (below_iff V.property n).2 fun k κ hk ↦
    (hV k κ).trans (h₂ k κ hk.ne).2
  refine ⟨U, V, hbU, hbV, (below_iff (x - P.diffHom _ U).property _).2 fun k κ hk ↦ ?_,
    (below_iff (y + Q.diffHom _ V - mapHom φ _ U).property _).2 fun k κ hk ↦ ?_⟩
  · refine (congrArg (_ - ·) (diffHom_last U hbU κ (Nat.lt_succ_iff.1 hk)
      (l + 1 + 1 - k) (l + 1 - k) (by ring) (by ring))).trans ?_
    rw [hU]
    by_cases hkn : k = n
    · rw [(h₁ k κ hkn).1, sub_self]
    · rw [(h₂ k κ hkn).1, map_zero, smul_zero, sub_zero]
      exact hbx _ _ _ _ _ (by rw [Fin.card_Iio, Fin.val_last]; omega)
  · refine (congrArg₂ (fun a b ↦ _ + a - b) (diffHom_last V hbV κ (Nat.lt_succ_iff.1 hk)
      (l + 1 - k) (l - k) (by ring) (by ring)) ((mapHom_val φ _ U κ _ _ _).trans
          (congrArg _ (hU k κ)))).trans ?_
    rw [hV]
    by_cases hkn : k = n
    · rw [(h₁ k κ hkn).2, sub_self]
    · rw [(h₂ k κ hkn).1, (h₂ k κ hkn).2, map_zero, map_zero, smul_zero, sub_zero, add_zero]
      exact hby _ _ _ _ _ (by rw [Fin.card_Iio, Fin.val_last]; omega)

/-- A strict map of coherent systems which is a quasi-isomorphism at every object is a
quasi-isomorphism on total complexes. -/
theorem quasiIso_limMap (h : ∀ j, QuasiIso (φ.app j)) : QuasiIso (limMap φ) := by
  refine (quasiIso_iff_exists _).2 fun m x y hx hy ↦ ?_
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by ring⟩
  change P.total (l + 1 + 1) at x
  change Q.total (l + 1) at y
  rw [lim_d] at hx hy
  change P.diffHom _ x = 0 at hx
  change mapHom φ _ x = Q.diffHom _ y at hy
  let Good (n : ℕ) (s : P.total (l + 1) × Q.total l) : Prop :=
    Below n (x - P.diffHom _ s.1).val ∧ Below n (y + Q.diffHom _ s.2 - mapHom φ _ s.1).val
  have step (n : ℕ) (s : {s // Good n s}) : ∃ s' : {s // Good (n + 1) s},
      Below n (s'.val.1 - s.val.1).val ∧ Below n (s'.val.2 - s.val.2).val := by
    obtain ⟨⟨u, v⟩, h₁, h₂⟩ := s
    obtain ⟨u', v', h₃, h₄, h₅, h₆⟩ := correct φ h n (x - P.diffHom _ u)
      (y + Q.diffHom _ v - mapHom φ _ u) (by rw [map_sub, hx, diffHom_diffHom, sub_zero])
      (by rw [map_sub, map_sub, map_add, hy, diffHom_diffHom, add_zero, mapHom_diffHom]) h₁ h₂
    refine ⟨⟨(u + u', v + v'), ?_, ?_⟩, ?_, ?_⟩
    · rw [map_add, ← sub_sub]
      exact h₅
    · have e : y + Q.diffHom _ (v + v') - mapHom φ _ (u + u') =
          y + Q.diffHom _ v - mapHom φ _ u + Q.diffHom _ v' - mapHom φ _ u' := by
        rw [map_add, map_add]
        abel
      rw [e]
      exact h₆
    · rw [add_sub_cancel_left]
      exact h₃
    · rw [add_sub_cancel_left]
      exact h₄
  choose next hn₁ hn₂ using step
  let a (n : ℕ) : {s // Good n s} := Nat.rec ⟨(0, 0), fun _ _ _ _ _ h ↦ absurd h
      (Nat.not_lt_zero _),
    fun _ _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩ next n
  obtain ⟨u, hu⟩ := limit (l + 1) (fun n ↦ (a n).val.1) fun n ↦ hn₁ n (a n)
  obtain ⟨v, hv⟩ := limit l (fun n ↦ (a n).val.2) fun n ↦ hn₂ n (a n)
  have hdu : P.diffHom _ u = x := P.total_ext fun k κ j S d hS hd ↦ by
    refine (P.diff_apply _ u.val κ j S d hS hd).trans ?_
    rw [diffAt_congr _ _ (a (#S + 1)).val.1.val κ j S d fun j T d hT ↦
      hu (#S + 1) k κ j T d (Nat.lt_succ_of_le hT)]
    refine (P.diff_apply _ (a (#S + 1)).val.1.val κ j S d hS hd).symm.trans ?_
    exact (sub_eq_zero.1 ((a (#S + 1)).property.1 k κ j S d (Nat.lt_succ_self _))).symm
  have hdv : mapHom φ _ u = y + Q.diffHom _ v := Q.total_ext fun k κ j S d hS hd ↦ by
    have h₁ : (mapHom φ _ u).val k κ j S d = (mapHom φ _ (a (#S + 1)).val.1).val k κ j S d :=
      congrArg ((φ.app (κ.obj j)).f d).hom (hu (#S + 1) k κ j S d (Nat.lt_succ_self _))
    have h₂ : (Q.diffHom _ v).val k κ j S d = (Q.diffHom _ (a (#S + 1)).val.2).val k κ j S d := by
      refine (Q.diff_apply _ v.val κ j S d hS hd).trans ?_
      rw [diffAt_congr _ _ (a (#S + 1)).val.2.val κ j S d fun j T d hT ↦
        hv (#S + 1) k κ j T d (Nat.lt_succ_of_le hT)]
      exact (Q.diff_apply _ (a (#S + 1)).val.2.val κ j S d hS hd).symm
    refine h₁.trans (Eq.trans ?_ (congrArg (y.val k κ j S d + ·) h₂).symm)
    exact (sub_eq_zero.1 ((a (#S + 1)).property.2 k κ j S d (Nat.lt_succ_self _))).symm
  have aux (n : ℤ) (e : l = n) : ∃ w : Q.lim.X n, (Q.lim.d n (l + 1)).hom w = Q.diffHom _ v := by
    subst e
    exact ⟨v, by rw [lim_d]; rfl⟩
  obtain ⟨w, hw⟩ := aux (l + 1 - 1) (by ring)
  refine ⟨u, w, ?_, ?_⟩
  · rw [lim_d]
    exact hdu
  · rw [hw]
    exact hdv

/-- The total complex of a system of acyclic complexes is acyclic. -/
theorem lim_acyclic (P : System R J) (h : ∀ j, (P.A j).Acyclic) : P.lim.Acyclic := by
  let φ : Hom P P := ⟨fun _ ↦ 0, fun κ i j S _ _ p q _ x ↦ (map_zero (P.act κ i j S p q)).symm⟩
  have hz : QuasiIso (limMap φ) := quasiIso_limMap φ fun j ↦ by
    exact (quasiIso_iff _).2 fun i ↦ (quasiIsoAt_iff_exactAt _ i (h j i)).2 (h j i)
  have h0 : limMap φ = 0 := by
    ext m c : 3
    refine P.total_ext fun k κ j S d _ _ ↦ rfl
  rw [h0] at hz
  intro i
  have hi : IsIso (HomologicalComplex.homologyMap (0 : P.lim ⟶ P.lim) i) := inferInstance
  rw [HomologicalComplex.homologyMap_zero] at hi
  rw [HomologicalComplex.exactAt_iff_isZero_homology, Limits.IsZero.iff_id_eq_zero,
    ← IsIso.hom_inv_id (0 : P.lim.homology i ⟶ P.lim.homology i), Limits.zero_comp]

end System

namespace System

variable (P : System R J)

/-- Families take the same value on equal strings. -/
theorem heq_str {k : ℕ} (c : P.Family) {κ κ' : ComposableArrows J k} (h : κ = κ')
    (j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (d : ℤ) : c k κ j S d ≍ c k κ' j S d := by
  subst h
  rfl

section Evaluation

/-- The component of a family at an object. -/
@[expose] def evalHom (j : J) (m : ℤ) : P.total m →ₗ[R] (P.A j).X m where
  toFun c := c.val 0 (ComposableArrows.mk₀ j) 0 ∅ m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The projection of the total complex to the complex at an object. -/
@[expose] def evalAt (j : J) : P.lim ⟶ P.A j where
  f m := ModuleCat.ofHom (P.evalHom j m)
  comm' m n h := by
    obtain rfl : m + 1 = n := h
    ext c : 2
    have h := P.lim_d_apply m c (ComposableArrows.mk₀ j) 0 ∅ (m + 1) (empty_subset _) (by simp)
    refine Eq.trans ?_ h.symm
    have e (n : ℤ) (hn : n = m) (c : P.Family) :
        ((P.A j).d m (m + 1)).hom (c 0 (ComposableArrows.mk₀ j) 0 ∅ m) =
          ((P.A j).d n (m + 1)).hom (c 0 (ComposableArrows.mk₀ j) 0 ∅ n) := by
      subst hn
      rfl
    rw [diffAt, sum_empty, sub_zero, card_empty, Nat.cast_zero, Int.negOnePow_zero, one_smul]
    exact e _ (by ring) c.val

theorem evalAt_f (j : J) (m : ℤ) (c : P.total m) :
    ((P.evalAt j).f m).hom c = c.val 0 (ComposableArrows.mk₀ j) 0 ∅ m := rfl

/-- The projections are natural for restriction along a functor. -/
theorem restrict_evalAt {J' : Type} [Category.{0} J'] (u : J' ⥤ J) (j : J') :
    P.restrict u ≫ (P.comap u).evalAt j = P.evalAt (u.obj j) := by
  ext m c
  exact eq_of_heq (P.heq_str c.val (κ := ComposableArrows.mk₀ j ⋙ u)
    (κ' := ComposableArrows.mk₀ (u.obj j)) (ComposableArrows.ext₀ rfl) 0 ∅ m)

/-- The projections are natural for strict maps of systems. -/
theorem limMap_evalAt {P Q : System R J} (φ : Hom P Q) (j : J) :
    limMap φ ≫ Q.evalAt j = P.evalAt j ≫ φ.app j := rfl

end Evaluation

end System

section Strict

variable (F : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ)

/-- The coherences of a strict diagram: the maps of the diagram, and zero for interior vertices. -/
@[expose] def strictAct {k : ℕ} (κ : ComposableArrows J k) (i j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (p q : ℤ) :
    ((F.obj (κ.obj i)).X p) →ₗ[R] ((F.obj (κ.obj j)).X q) :=
  if h : (i ≤ j ∧ S = ∅) ∧ p = q then
    ((F.map (κ.map (homOfLE h.1.1))).f p ≫ ((F.obj (κ.obj j)).XIsoOfEq h.2).hom).hom
  else 0

theorem strictAct_empty {k : ℕ} (κ : ComposableArrows J k) {i j : Fin (k + 1)} (hij : i ≤ j)
    (p : ℤ) : strictAct F κ i j ∅ p p = ((F.map (κ.map (homOfLE hij))).f p).hom := by
  refine (dite_eq_left ⟨⟨hij, rfl⟩, rfl⟩).trans ?_
  rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]

theorem strictAct_of_ne {k : ℕ} (κ : ComposableArrows J k) (i j : Fin (k + 1))
    {S : Finset (Fin (k + 1))} (hS : S ≠ ∅) (p q : ℤ) : strictAct F κ i j S p q = 0 :=
  dite_eq_right fun h ↦ hS h.1.2

private theorem strictAct_comp {k : ℕ} (κ : ComposableArrows J k) {i t j : Fin (k + 1)}
    (hit : i ≤ t) (htj : t ≤ j) (p : ℤ) (x : (F.obj (κ.obj i)).X p) :
    strictAct F κ t j ∅ p p (strictAct F κ i t ∅ p p x) =
      strictAct F κ i j ∅ p p x := by
  rw [strictAct_empty F κ hit, strictAct_empty F κ htj, strictAct_empty F κ (hit.trans htj)]
  have h : F.map (κ.map (homOfLE (hit.trans htj))) =
      F.map (κ.map (homOfLE hit)) ≫ F.map (κ.map (homOfLE htj)) := by
    rw [← F.map_comp, ← κ.map_comp]
    rfl
  rw [h]
  rfl

/-- A strict diagram of complexes, as a coherent system. -/
@[expose] def System.ofFunctor : System R J where
  A := F.obj
  act := strictAct F
  act_self κ i p := by
    have h : κ.map (homOfLE (le_refl i)) = 𝟙 _ := κ.map_id i
    rw [strictAct_empty F κ le_rfl, h, F.map_id]
    rfl
  act_d κ i j S hij hS p p' q q' hp hq h x := by
    subst hp hq
    rcases S.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · obtain rfl : q' = p := by simpa using h
      rw [strictAct_empty F κ hij, strictAct_empty F κ hij, sum_empty, card_empty, Nat.cast_zero,
        zero_add, Int.negOnePow_one, Units.neg_smul, one_smul, ← sub_eq_add_neg, sub_eq_zero]
      exact ConcreteCategory.congr_hom ((F.map (κ.map (homOfLE hij))).comm q' (q' + 1)) x
    · rw [strictAct_of_ne F κ i j (ne_empty_of_mem ht), strictAct_of_ne F κ i j
          (ne_empty_of_mem ht),
        LinearMap.zero_apply, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
      symm
      by_cases h₁ : S = {t}
      · subst h₁
        obtain rfl : q' + 1 = p := by simpa using h
        have ht := mem_Ioo.1 (hS (mem_singleton_self t))
        rw [sum_singleton, erase_singleton, filter_singleton, filter_singleton,
          ite_eq_right (lt_irrefl t), card_empty, Nat.cast_zero, sub_zero,
          strictAct_comp F κ ht.1.le ht.2.le, sub_self, smul_zero]
      · refine sum_eq_zero fun s hs ↦ ?_
        have h₂ : S.erase s ≠ ∅ := fun h ↦ by
          rcases (erase_eq_empty_iff _ _).1 h with h | h
          · exact ne_empty_of_mem ht h
          · obtain rfl := mem_singleton.1 (h ▸ ht)
            exact h₁ h
        obtain ⟨u, hu⟩ := ne_empty_iff_nonempty.1 h₂
        obtain ⟨hus, hu⟩ := mem_erase.1 hu
        rw [strictAct_of_ne F κ i j h₂, LinearMap.zero_apply, zero_sub]
        rcases lt_or_gt_of_ne hus with h₃ | h₃
        · rw [strictAct_of_ne F κ i s (ne_empty_of_mem (mem_filter.2 ⟨hu, h₃⟩)),
            LinearMap.zero_apply, map_zero, neg_zero, smul_zero]
        · rw [strictAct_of_ne F κ s j (ne_empty_of_mem (mem_filter.2 ⟨hu, h₃⟩)),
            LinearMap.zero_apply, neg_zero, smul_zero]
  act_pull κ α i j S hij hS p q h := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · obtain rfl : q = p := by simpa using h
      rw [strictAct_empty F _ hij, ite_eq_left (by simp [Keeps]), image_empty,
        strictAct_empty F κ (α.monotone hij)]
    · rw [strictAct_of_ne F _ i j (ne_empty_of_mem ht)]
      split_ifs
      · rw [strictAct_of_ne F κ _ _ (ne_empty_of_mem (mem_image_of_mem α ht))]
      · rfl

theorem System.ofFunctor_act {k : ℕ} (κ : ComposableArrows J k) (i j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (p q : ℤ) :
    (System.ofFunctor F).act κ i j S p q = strictAct F κ i j S p q := rfl

/-- A natural transformation of strict diagrams, as a strict map of systems. -/
@[expose] def System.homOfNatTrans {F G : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ} (φ : F ⟶ G) :
    System.Hom (System.ofFunctor F) (System.ofFunctor G) where
  app j := φ.app j
  act κ i j S hij hS p q h x := by
    rw [System.ofFunctor_act, System.ofFunctor_act]
    rcases S.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · obtain rfl : q = p := by simpa using h
      rw [strictAct_empty F κ hij, strictAct_empty G κ hij]
      exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
        (φ.naturality (κ.map (homOfLE hij))) q) x
    · rw [strictAct_of_ne F κ i j (ne_empty_of_mem ht), strictAct_of_ne G κ i j
          (ne_empty_of_mem ht)]
      exact map_zero _

end Strict

end Masullo.Complete.EInfinity.Holim
