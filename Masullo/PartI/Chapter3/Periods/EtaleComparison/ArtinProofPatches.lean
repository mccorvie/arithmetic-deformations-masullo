module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofDifferences
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofDeck
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofCharacters

/-!
# The relative calculation on two contractible opens

A contractible pair whose overlap consists of n+1 contractible parts
supplies a cohomological dimension bound. A connected regular covering
with translations by n copies of the cyclic group kills degree one.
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


local notation "Ab₀" => (AddCommGrpCat : Type 1)
local notation "L" => (AddCommGrpCat.uliftFunctor : Ab₀ ⥤ Ab₁)

/-- Two contractible opens with a specified number of disjoint
contractible overlap pieces. -/
@[expose] def Patches (E : TopCat.{0}) (n : ℕ) : Prop :=
  ∃ (V W : Opens E) (O : Option (Fin n) → Opens E),
    V ⊔ W = ⊤ ∧ SingularSheafComparison.Good (TopCat.of V) ∧ ContractibleSpace V ∧
      SingularSheafComparison.Good (TopCat.of W) ∧ ContractibleSpace W ∧
      V ⊓ W = ⨆ i, O i ∧ (∀ i, SingularSheafComparison.Good (TopCat.of (O i))) ∧
      (∀ i, ContractibleSpace (O i)) ∧ Pairwise (fun i j => Disjoint (O i) (O j))

/-- A choice of one point per contractible piece detects equalities
of locally constant functions. -/
theorem detect_on_discs {E : TopCat.{0}} {I : Type} (Z : Opens E) (O : I → Opens E)
    (h : Z = ⨆ i, O i) (hc : ∀ i, ContractibleSpace (O i)) (A : Type*) :
    ∃ z : I → Z, ∀ f g : LocallyConstant Z A,
      (∀ j, f (z j) = g (z j)) → f = g := by
  have hh (i : I) : O i ≤ Z := h.symm ▸ le_iSup O i
  let x (i : I) : O i := Classical.arbitrary _
  let k (i : I) : C(O i, Z) :=
    ⟨fun w => ⟨w.val, hh i w.property⟩, continuous_subtypeVal.subtype_mk _⟩
  refine ⟨fun i => k i (x i), ?_⟩
  intro f g e
  ext w
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show w.val ∈ ⨆ i, O i from h ▸ w.property)
  exact ((f.comap (k i)).apply_eq_of_preconnectedSpace (⟨w.val, hi⟩ : O i) (x i)).trans
    ((e i).trans ((g.comap (k i)).apply_eq_of_preconnectedSpace (x i) (⟨w.val, hi⟩ : O i)))

variable {T : TopCat.{0}} {U Y : Loc(T)} {n : ℕ}
local notation "K" => localTopology T

private theorem single_disc (V : Opens U.left)
    (hg : SingularSheafComparison.Good (TopCat.of V)) (hc : ContractibleSpace V) :
    DiscUnion U V := by
  refine ⟨Unit, {()}, fun _ => V, by simp, fun _ _ => ⟨hg, hc⟩, ?_⟩
  intro i _ j _ h
  exact (h (Subsingleton.elim _ _)).elim

/-- Vanishing on a chart with the given two-open cover. -/
theorem Patches.higher (h : Patches U.left n) (B : Ab₀) (q : ℕ) :
    Subsingleton (Ext.{2} ((freeYoneda.{1} (K)).obj U)
      ((constantSheaf (K) Ab₁).obj ((L).obj B)) (q+2)) := by
  obtain ⟨V, W, O, e, hv, cv, hw, cw, ho, hg, hc, hd⟩ := h
  apply two_open_vanishing U B V W e (single_disc V hv cv) (single_disc W hw cw) _ q
  exact ⟨_, Finset.univ, O, by simpa using ho, fun i _ => ⟨hg i, hc i⟩, fun i _ j _ h => hd h⟩

/-- A connected regular covering with the indicated translations
annihilates all degree-one classes for the cyclic coefficient. -/
theorem Patches.first (i : Y ⟶ U) (h : Patches U.left n) (m : ℕ) [NeZero m]
    [PreconnectedSpace Y.left] (hi : Function.Surjective i.left)
    (tr : Translations i.left.hom (Fin n → ZMod m))
    (x : Ext.{2} ((freeYoneda.{1} (K)).obj U)
      ((constantSheaf (K) Ab₁).obj (AddCommGrpCat.of (ULift.{1} (ZMod m)))) 1) :
    (Ext.mk₀ ((freeYoneda.{1} (K)).map i)).comp x (zero_add 1) = 0 := by
  obtain ⟨V, W, O, e, hv, cv, hw, cw, ho, _, hc, _⟩ := h
  have hp : IsLocalHomeomorph i.left :=
    show localHomeo i.left from localHomeo.of_postcomp i.left U.hom U.prop
      (by rw [MorphismProperty.Over.w]; exact Y.prop)
  obtain ⟨z, hz⟩ := detect_on_discs (V ⊓ W) O ho hc (ULift.{1} (ZMod m))
  obtain ⟨χ⟩ := characters m n
  exact two_open_first i V W (AddCommGrpCat.of (ZMod m)) e
    (single_disc V hv cv) (single_disc W hw cw)
    (Translations.split (A := ULift.{1} (ZMod m)) _ _ V W χ hp hi tr e z hz) x

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
