module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Gluing

/-!
# Increasing unions of adic open subspaces

Apply TauCeti's gluing theorem with overlap indexed by the smaller radius.
The maps of the colimit include all structure presheaf data.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.Analytification

open TauCeti CategoryTheory CategoryTheory.Limits

/-- An exhaustion by open subspaces, before taking the union. -/
structure Exhaustion where
  X : ℕ → AdicSpace.{0}
  inc : ∀ {i j : ℕ}, i ≤ j → (X i ⟶ X j)
  refl : ∀ i, inc (le_refl i) = 𝟙 _
  trans : ∀ {i j k} (h : i ≤ j) (g : j ≤ k), inc h ≫ inc g = inc (h.trans g)
  open_inc : ∀ {i j} (h : i ≤ j), PreAdicSpace.IsOpenImmersion (inc h).hom

attribute [instance] Exhaustion.open_inc

namespace Exhaustion

variable (E : Exhaustion) {i j k l : ℕ}

section Glue

private def up (h : i ≤ j) : (E.X i).obj ⟶ (E.X j).obj := (E.inc h).hom

private instance upOpen (h : i ≤ j) : PreAdicSpace.IsOpenImmersion (E.up h) := E.open_inc h

private theorem chain (h : i ≤ j) (g : j ≤ k) : E.up h ≫ E.up g = E.up (h.trans g) :=
  congrArg (fun f => f.hom) (E.trans h g)

private theorem same (i : ℕ) : E.up (le_refl i) = 𝟙 _ :=
  congrArg (fun f => f.hom) (E.refl i)

private theorem invertible (h : i ≤ j) (g : j ≤ i) : IsIso (E.up h) :=
  ⟨E.up g, (E.chain h g).trans (E.same _), (E.chain g h).trans (E.same _)⟩

local notation "leg" i:max j:max => up E (min_le_left i j)
local notation "swap" i:max j:max => up E (le_of_eq (min_comm i j))
local notation "overlap" i:max j:max k:max => pullback (leg i j) (leg i k)

/-- The two projections into a common larger chart agree. -/
private theorem equal_in (hi : i ≤ l) (hj : j ≤ l) (hk : k ≤ l) :
    pullback.fst (leg i j) (leg i k) ≫ E.up ((min_le_right _ _).trans hj) =
    pullback.snd (leg i j) (leg i k) ≫ E.up ((min_le_right _ _).trans hk) := by
  rw [← E.chain (min_le_left i j) hi, ← E.chain (min_le_left i k) hi,
    pullback.condition_assoc]

private theorem third (i j k : ℕ) :
    ∃ g : overlap i j k ⟶ (E.X (min j k)).obj,
      g ≫ leg j k = (pullback.fst (leg i j) (leg i k) ≫ swap i j) ≫ leg j i := by
  rcases le_total j k with h | h
  · refine ⟨pullback.fst _ _ ≫ E.up (le_min (min_le_right _ _) ((min_le_right _ _).trans h)),
      ?_⟩
    rw [Category.assoc, Category.assoc, chain, chain]
  · refine ⟨pullback.snd _ _ ≫ E.up (le_min ((min_le_right _ _).trans h) (min_le_right _ _)),
      ?_⟩
    rw [← cancel_mono (E.up (le_max_right i j)), Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, chain, chain, chain, chain]
    exact (E.equal_in (le_max_left i j) (le_max_right i j) (h.trans (le_max_right i j))).symm

private def rotate (i j k : ℕ) : overlap i j k ⟶ overlap j k i :=
  pullback.lift (E.third i j k).choose _ (E.third i j k).choose_spec

private theorem rotate_snd (i j k : ℕ) : E.rotate i j k ≫ pullback.snd _ _ =
    pullback.fst (leg i j) (leg i k) ≫ swap i j :=
  pullback.lift_snd _ _ _

private theorem rotate_in (hi : i ≤ l) (hj : j ≤ l) (hk : k ≤ l) :
    E.rotate i j k ≫ pullback.snd _ _ ≫ E.up ((min_le_right _ _).trans hi) =
      pullback.snd (leg i j) (leg i k) ≫ E.up ((min_le_right _ _).trans hk) := by
  rw [← Category.assoc, rotate_snd, Category.assoc, chain]
  exact E.equal_in hi hj hk

private theorem cycle (i j k : ℕ) :
    E.rotate i j k ≫ E.rotate j k i ≫ E.rotate k i j = 𝟙 _ := by
  let l := max i (max j k)
  have hi : i ≤ l := le_max_left _ _
  have hj : j ≤ l := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk : k ≤ l := le_trans (le_max_right _ _) (le_max_right _ _)
  rw [← cancel_mono (pullback.snd (leg i j) (leg i k) ≫ E.up ((min_le_right _ _).trans hk)),
    Category.id_comp, Category.assoc, Category.assoc, E.rotate_in hk hi hj,
    E.rotate_in hj hk hi, E.rotate_in hi hj hk]

private def glue : PreAdicSpace.GlueData.{0} where
  J := ℕ
  U i := (E.X i).obj
  V ij := (E.X (min ij.1 ij.2)).obj
  f i j := leg i j
  f_id i := E.invertible _ (le_min le_rfl le_rfl)
  t i j := swap i j
  t_id i := E.same _
  t' := E.rotate
  t_fac := E.rotate_snd
  cocycle := E.cycle
  f_open i j := E.upOpen _

local notation "G" => PreAdicSpace.GlueData.toGlueData (glue E)

/-- The glued adic space, with the descended structure sheaf and valuations. -/
def union : AdicSpace.{0} :=
  ⟨(G).glued, E.glue.isAdic_glued_iff.mpr (fun i => (E.X i).property)⟩

/-- The inclusion of a stage in the union. -/
def incl (i : ℕ) : E.X i ⟶ E.union := ObjectProperty.homMk ((G).ι i)

instance incl_open (i : ℕ) : PreAdicSpace.IsOpenImmersion (E.incl i).hom :=
  E.glue.ι_isOpenImmersion i

theorem incl_joint (x : E.union.obj) : ∃ i y, (E.incl i).hom.base y = x :=
  E.glue.ι_jointly_surjective x

theorem inc_incl (h : i ≤ j) : E.inc h ≫ E.incl j = E.incl i := by
  apply ObjectProperty.hom_ext
  change E.up h ≫ (E.incl j).hom = (E.incl i).hom
  have := E.invertible (min_le_left i j) (le_min le_rfl h)
  rw [← cancel_epi (leg i j), ← Category.assoc, chain]
  have hh : swap i j ≫ leg j i ≫ (E.incl j).hom = leg i j ≫ (E.incl i).hom := (G).glue_condition i j
  rw [← Category.assoc, chain] at hh
  exact hh

theorem ext {Y : AdicSpace.{0}} {f g : E.union ⟶ Y}
    (h : ∀ i, E.incl i ≫ f = E.incl i ≫ g) : f = g := by
  apply ObjectProperty.hom_ext
  apply Multicoequalizer.hom_ext (G).diagram
  exact fun i => congrArg (fun a => a.hom) (h i)

theorem descend {Y : AdicSpace.{0}} (f : ∀ i, E.X i ⟶ Y)
    (h : ∀ i j (hij : i ≤ j), E.inc hij ≫ f j = f i) :
    ∃ g : E.union ⟶ Y, ∀ i, E.incl i ≫ g = f i := by
  let u : ∀ i, (G).diagram.right i ⟶ Y.obj := fun i => (f i).hom
  have h0 (i j : ℕ) : leg i j ≫ (f i).hom = (swap i j ≫ leg j i) ≫ (f j).hom := by
    rw [chain]
    exact congrArg (fun a => a.hom)
      ((h _ _ (min_le_left i j)).trans (h _ _ (min_le_right i j)).symm)
  have hu : ∀ a, (G).diagram.fst a ≫ u a.1 = (G).diagram.snd a ≫ u a.2 :=
    fun a => h0 a.1 a.2
  refine ⟨ObjectProperty.homMk (Multicoequalizer.desc (G).diagram Y.obj u hu), fun i => ?_⟩
  apply ObjectProperty.hom_ext
  exact (Multicoequalizer.π_desc (G).diagram Y.obj u hu i)

end Glue

/-- A quasi-compact source lands in some stage. -/
theorem factor {Y : AdicSpace.{0}} [CompactSpace Y.obj] (f : Y ⟶ E.union) :
    ∃ (i : ℕ) (g : Y ⟶ E.X i), g ≫ E.incl i = f := by
  let U (i : ℕ) := Set.range (E.incl i).hom.base
  have ho (i) : IsOpen (U i) := (E.incl i).hom.isOpenEmbedding.isOpenMap.isOpen_range
  have hu : Set.range f.hom.base ⊆ ⋃ i, U i := by
    intro x _
    obtain ⟨i, y, hy⟩ := E.incl_joint x
    exact Set.mem_iUnion.mpr ⟨i, y, hy⟩
  have hm : Monotone U := by
    intro i j hij
    rintro x ⟨y, rfl⟩
    rw [← E.inc_incl hij]
    exact ⟨(E.inc hij).hom.base y, rfl⟩
  obtain ⟨i, hi⟩ := (isCompact_range (TopCat.Hom.hom f.hom.base).continuous).elim_directed_cover
    U ho hu hm.directed_le
  exact ⟨i, (AdicSpace.exists_comp_eq_iff_of_isOpenImmersion _ _).mpr hi⟩

end Exhaustion

end Masullo.Foundations.PrismaticSite.Analytification
