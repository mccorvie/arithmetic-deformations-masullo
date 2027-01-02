module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofSequence
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofDiscs

/-!
# Acyclicity of disjoint unions and cohomology of two-open covers

A finite disjoint family of good contractible opens is acyclic in
positive degrees. If two such opens cover the chart and their overlap
also has this form, its cohomology vanishes above degree one.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite EtaleToClassicalSite TopologicalSpace
open Stacks.Cohomology.FreeYonedaUnivLE

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Loc(" X ")" => localHomeo.Over ⊤ X
attribute [local instance] HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance high] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

variable {T : TopCat.{0}} (U : Loc(T))
local notation "K" => localTopology T
local notation "J" => Opens.grothendieckTopology U.left
local notation "P" => MorphismProperty.Over.map ⊤ U.prop
local notation "Ab₀" => (AddCommGrpCat : Type 1)
local notation "L" => (AddCommGrpCat.uliftFunctor : Ab₀ ⥤ Ab₁)
local notation "F" => openFree U

section
variable (E : Sheaf (localTopology T) Ab₁)

/-- The empty open has zero object cohomology, including degree zero. -/
theorem empty_open (n : ℕ) : Subsingleton (Ext.{2} ((F).obj ⊥) E n) := by
  let D := (pieces U).obj ⊥
  let G := (F).obj ⊥
  have h : 𝟙 G = 0 := by
    apply (sectionsEquiv.{1} D G).injective
    have hs : Presieve.IsSeparated (K) (G.obj ⋙ forget Ab₁) := by
      apply Presieve.IsSheaf.isSeparated
      rw [← isSheaf_iff_isSheaf_of_type]
      exact ((sheafCompose (K) (forget Ab₁)).obj G).property
    have he : (⊥ : Sieve D) ∈ (K) D := by
      intro x
      exact False.elim (show False from (x : (⊥ : Opens U.left)).property)
    exact (hs _ he).ext (fun _ _ hf => False.elim hf)
  apply subsingleton_of_forall_eq 0
  intro x
  rw [← Ext.mk₀_id_comp x, h, Ext.mk₀_zero, Ext.zero_comp]

end

/-- An open decomposed as a finite disjoint union of contractible pieces. -/
@[expose] def DiscUnion (V : Opens U.left) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (O : ι → Opens U.left), V = ⨆ i ∈ s, O i ∧
    (∀ i ∈ s, SingularSheafComparison.Good (TopCat.of (O i)) ∧ ContractibleSpace (O i)) ∧
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (O i) (O j)

variable (B : Ab₀)
local notation "A" => Functor.obj (constantSheaf (K) Ab₁) (Functor.obj (L) B)

theorem DiscUnion.acyclic {V : Opens U.left} (h : DiscUnion U V) (n : ℕ) :
    Subsingleton (Ext.{2} ((F).obj V) (A) (n+1)) := by
  classical
  obtain ⟨ι, s, O, rfl, hc, hd⟩ := h
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot]
    exact empty_open U (A) (n+1)
  | @insert i s hi ih =>
    rw [Finset.iSup_insert]
    have h₀ := Finset.mem_insert_self i s
    obtain ⟨hg, he⟩ := hc i h₀
    have hh : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    apply vanish_union
    · have : ContractibleSpace ((pieces U).obj (O i)).left := he
      exact contractible_chart ((pieces U).obj (O i)) B n hg
    · exact ih (fun j hj => hc j (hh j hj))
        (fun j hj k hk => hd j (hh j hj) k (hh k hk))
    · have hdis : Disjoint (O i) (⨆ j ∈ s, O j) := by
        refine disjoint_iSup₂_iff.mpr fun j hj => ?_
        exact hd i h₀ j (hh j hj) (fun e => hi (e.symm ▸ hj))
      rw [hdis.eq_bot]
      exact empty_open U (A) n

/-- The two-open condition suffices for vanishing in degrees at least two. -/
theorem two_open_vanishing (V W : Opens U.left) (h : V ⊔ W = ⊤)
    (hv : DiscUnion U V) (hw : DiscUnion U W) (hi : DiscUnion U (V ⊓ W)) (n : ℕ) :
    Subsingleton (Ext.{2} ((freeYoneda.{1} (K)).obj U) (A) (n+2)) :=
  vanish_whole U _ (A) h _ (vanish_union U V W (A) (n+1)
    (DiscUnion.acyclic U B hv _) (DiscUnion.acyclic U B hw _) (DiscUnion.acyclic U B hi _))

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
