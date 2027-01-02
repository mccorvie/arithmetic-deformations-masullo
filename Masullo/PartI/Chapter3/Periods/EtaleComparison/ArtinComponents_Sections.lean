module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Topology.Connected.Clopen

/-!
# Constant sheaves on a connected base

Paper: Complete I.3.5.3.2, p. 103. For both topologies used in the Artin
comparison, sections of a constant sheaf can be read on open images.
Over a connected space a section over the terminal object is constant.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinComponents

open CategoryTheory Limits Opposite
universe v u w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {Z : Type w} [TopologicalSpace Z] {T : C}

/-- Open images of objects. Only overlap of images, detection of covers
and the terminal object are used. -/
structure Images (T : C) (Z : Type w) [TopologicalSpace Z] where
  support : C → Set Z
  open_support (U : C) : IsOpen (support U)
  top : support T = Set.univ
  nonempty {U : C} (S : Sieve U) : S ∈ J U → (support U).Nonempty →
    ∃ (V : C) (f : V ⟶ U), S f
  cover (S : Sieve T) : S ∈ J T ↔
    ∀ x ∈ support T, ∃ (V : C) (f : V ⟶ T), S f ∧ x ∈ support V
  overlap {U V : C} {x : Z} : x ∈ support U → x ∈ support V →
    ∃ (W : C) (_ : W ⟶ U) (_ : W ⟶ V), (support W).Nonempty

namespace Images
local notation "Ab" => (AddCommGrpCat : Type 2)
variable {J} (D : Images J T Z)
  [HasWeakSheafify J Ab] [J.WEqualsLocallyBijective Ab]
  [J.HasSheafCompose (forget Ab)]
  (A : AddCommGrpCat.{1})

local notation "F" => Functor.obj (constantSheaf J Ab) A
local notation "p" => toSheafify J (Functor.obj (CategoryTheory.Functor.const Cᵒᵖ) A)

include D in
theorem constant_injective {U : C} (hu : (D.support U).Nonempty) :
    Function.Injective ((p).app (op U)) := by
  intro x y h
  obtain ⟨V, f, hf⟩ := D.nonempty _ (Presheaf.equalizerSieve_mem J p x y h) hu
  exact hf

private theorem restrict_constant {U V : C} (f : U ⟶ V) (x : A) :
    (F).obj.map f.op ((p).app _ x) = (p).app _ x :=
  (ConcreteCategory.congr_hom ((p).naturality f.op) x).symm

/-- The open image where a section takes the given constant value. -/
def locus (s : (F).obj.obj (op T)) (x : A) : Set Z :=
  {z | ∃ (U : C) (g : U ⟶ T), z ∈ D.support U ∧ (p).app _ x = (F).obj.map g.op s}

theorem locus_open (s : (F).obj.obj (op T)) (x : A) : IsOpen (D.locus A s x) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro z ⟨U, g, hz, h⟩
  exact ⟨D.support U, fun _ hy => ⟨U, g, hy, h⟩, D.open_support U, hz⟩

theorem locus_cover (s : (F).obj.obj (op T)) (z : Z) : ∃ x, z ∈ D.locus A s x := by
  obtain ⟨U, g, ⟨x, hx⟩, hz⟩ := (D.cover _).mp (Presheaf.imageSieve_mem J p s)
    z (D.top.symm ▸ Set.mem_univ _)
  exact ⟨x, U, g, hz, hx⟩

private theorem restrict_eq (s : (F).obj.obj (op T)) {x : A} {U V : C}
    {g : U ⟶ T} (f : V ⟶ U) (h : (p).app _ x = (F).obj.map g.op s) :
    (p).app _ x = (F).obj.map (f ≫ g).op s := by
  rw [op_comp, (F).obj.map_comp, ConcreteCategory.comp_apply, ← h, restrict_constant]

theorem locus_unique (hT : IsTerminal T) {s : (F).obj.obj (op T)} {x y : A} {z : Z}
    (hx : z ∈ D.locus A s x) (hy : z ∈ D.locus A s y) : x = y := by
  obtain ⟨U, g, hu, h⟩ := hx
  obtain ⟨V, f, hv, h'⟩ := hy
  obtain ⟨W, a, b, hw⟩ := D.overlap hu hv
  apply D.constant_injective A hw
  exact (restrict_eq A s a h).trans (by rw [hT.hom_ext (a ≫ g) (b ≫ f), ← restrict_eq A s b h'])

theorem locus_clopen (hT : IsTerminal T) (s : (F).obj.obj (op T)) (x : A) :
    IsClopen (D.locus A s x) := by
  refine ⟨isOpen_compl_iff.mp ?_, D.locus_open A s x⟩
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  obtain ⟨y, hy⟩ := D.locus_cover A s z
  refine ⟨D.locus A s y, fun w hw h => hz ?_, D.locus_open A s y, hy⟩
  exact (D.locus_unique A hT hw h) ▸ hy

theorem constant_of_locus (s : (F).obj.obj (op T)) {x : A}
    (hc : D.locus A s x = Set.univ) : (p).app (op T) x = s := by
  have hs : Presieve.IsSeparated J ((F).obj ⋙ forget Ab) := by
    apply Presieve.IsSheaf.isSeparated
    rw [← isSheaf_iff_isSheaf_of_type]
    exact ((sheafCompose J (forget Ab)).obj F).property
  let S := Presheaf.equalizerSieve («F» := (F).obj) ((p).app (op T) x) s
  have hS : S ∈ J T := by
    apply (D.cover S).mpr
    intro z _
    have hz : z ∈ D.locus A s x := hc.symm ▸ Set.mem_univ _
    obtain ⟨U, g, hu, he⟩ := hz
    exact ⟨U, g, (restrict_constant A g x).trans he, hu⟩
  exact (hs _ hS).ext (fun _ _ hf => hf)

include D in
theorem constant_bijective [ConnectedSpace Z] (hT : IsTerminal T) :
    Function.Bijective ((p).app (op T)) := by
  have hz : (D.support T).Nonempty := by rw [D.top]; exact Set.univ_nonempty
  refine ⟨D.constant_injective A hz, fun s => ?_⟩
  obtain ⟨z, -⟩ := hz
  obtain ⟨x, hx⟩ := D.locus_cover A s z
  exact ⟨x, D.constant_of_locus A s ((D.locus_clopen A hT s x).eq_univ ⟨z, hx⟩)⟩

/-- Connectedness implies full faithfulness of the constant sheaf functor. -/
def fullyFaithful [ConnectedSpace Z] (hT : IsTerminal T) (D : Images J T Z) :
    (constantSheaf J Ab).FullyFaithful := by
  let α := constantSheafAdj J Ab hT
  have : IsIso α.unit := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro B
    have h : α.unit.app B =
        (toSheafify J ((Functor.const Cᵒᵖ).obj B)).app (op T) :=
      Category.id_comp _
    rw [h, ConcreteCategory.isIso_iff_bijective]
    exact D.constant_bijective B hT
  exact α.fullyFaithfulLOfIsIsoUnit

end Images
end Masullo.Complete.BettiLattices.EtaleComparison.ArtinComponents
