module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Opens
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Topology.LocallyConstant.Basic
public import StacksFrontier.CategoryTheory.Sites.LocallyBijectiveUniverse

/-!
# Values of constant sections on a local homeomorphism

Sections give locally constant functions on the total space. The
description holds on every object, including non-separated spaces.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Opposite TopologicalSpace EtaleToClassicalSite

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Loc(" T ")" => localHomeo.Over ⊤ T
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance high] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

variable {T : TopCat.{0}} {U V W : Loc(T)} (A : Ab₁)
local notation "K" => localTopology T
local notation "F" => Functor.obj (constantSheaf K Ab₁) A
local notation "p" => toSheafify K (Functor.obj (Functor.const (Loc(T))ᵒᵖ) A)

private theorem restrict_constant (i : V ⟶ U) (a : A) :
    (F).obj.map i.op ((p).app (op U) a) = (p).app (op V) a :=
  (ConcreteCategory.congr_hom ((p).naturality i.op) a).symm

/-- A point of the total space distinguishes constant sections. -/
theorem constant_injective (x : U.left) :
    Function.Injective ((p).app (op U)) := by
  intro a b h
  obtain ⟨V, f, hf, -⟩ := Presheaf.equalizerSieve_mem K (p) a b h x
  exact hf

private theorem restrict_eq (s : (F).obj.obj (op U)) {a : A}
    {i : V ⟶ U} (j : W ⟶ V) (h : (p).app (op V) a = (F).obj.map i.op s) :
    (p).app (op W) a = (F).obj.map (j ≫ i).op s := by
  rw [op_comp, (F).obj.map_comp, ConcreteCategory.comp_apply, ← h, restrict_constant]

private theorem agree (s : (F).obj.obj (op U)) {a b : A}
    {i : V ⟶ U} {j : W ⟶ U} {x : V.left} {y : W.left}
    (e : i.left x = j.left y)
    (ha : (p).app (op V) a = (F).obj.map i.op s)
    (hb : (p).app (op W) b = (F).obj.map j.op s) : a = b := by
  let G := MorphismProperty.Over.forget localHomeo ⊤ T
  have sq := (((IsPullback.of_hasPullback i j).map G).map (Over.forget T)).map (forget TopCat)
  obtain ⟨z, -, -⟩ := Types.exists_of_isPullback sq x y e
  apply constant_injective A (U := pullback i j) z
  exact (restrict_eq A s (pullback.fst i j) ha).trans
    (by rw [pullback.condition, ← restrict_eq A s (pullback.snd i j) hb])

private theorem exists_value (s : (F).obj.obj (op U)) (x : U.left) :
    ∃ a : A, ∃ (V : Loc(T)) (i : V ⟶ U) (v : V.left), i.left v = x ∧
      (p).app (op V) a = (F).obj.map i.op s := by
  obtain ⟨V, i, ⟨a, ha⟩, v, hv⟩ := Presheaf.imageSieve_mem K (p) s x
  exact ⟨a, V, i, v, hv, ha⟩

private theorem open_image (i : V ⟶ U) : IsOpen (Set.range i.left) := by
  have h : localHomeo i.left :=
    localHomeo.of_postcomp i.left U.hom U.prop (by rw [MorphismProperty.Over.w i]; exact V.prop)
  exact (show IsLocalHomeomorph i.left from h).isOpenMap.isOpen_range

/-- Reading sections pointwise detects equality with a constant after
restriction along any arrow, also when the source is empty. -/
theorem section_values (s : (F).obj.obj (op U)) :
    ∃ f : LocallyConstant U.left A, ∀ {V : Loc(T)} (i : V ⟶ U) (a : A),
      (∀ v : V.left, f (i.left v) = a) → (p).app (op V) a = (F).obj.map i.op s := by
  choose f hf using exists_value A s
  have val {W : Loc(T)} (j : W ⟶ U) (a : A)
      (h : (p).app (op W) a = (F).obj.map j.op s) (w : W.left) : f (j.left w) = a := by
    obtain ⟨V, i, v, hv, h₁⟩ := hf (j.left w)
    exact agree A s hv h₁ h
  have lc : IsLocallyConstant f := by
    apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr
    intro x
    refine isOpen_iff_forall_mem_open.mpr ?_
    intro y hy
    obtain ⟨W, j, w, hw, h⟩ := hf y
    refine ⟨Set.range j.left, ?_, open_image j, w, hw⟩
    rintro _ ⟨z, rfl⟩
    exact (val j _ h z).trans hy
  refine ⟨⟨f, lc⟩, ?_⟩
  intro V i a h
  have hs : Presieve.IsSeparated K ((F).obj ⋙ forget Ab₁) := by
    apply Presieve.IsSheaf.isSeparated
    rw [← isSheaf_iff_isSheaf_of_type]
    exact ((sheafCompose K (forget Ab₁)).obj F).property
  let S := Presheaf.equalizerSieve («F» := (F).obj) ((p).app (op V) a) ((F).obj.map i.op s)
  have hc : S ∈ (K) V := by
    intro v
    obtain ⟨W, j, ⟨b, hb⟩, w, hw⟩ := Presheaf.imageSieve_mem K (p) ((F).obj.map i.op s) v
    have he : (p).app (op W) b = (F).obj.map (j ≫ i).op s := by
      rw [op_comp, (F).obj.map_comp, ConcreteCategory.comp_apply]
      exact hb
    have eq : a = b := (h (j.left w)).symm.trans (val (j ≫ i) b he w)
    refine ⟨W, j, ?_, w, hw⟩
    exact (restrict_constant A j a).trans (eq.symm ▸ hb)
  exact (hs S hc).ext (fun _ _ hf => hf)

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
