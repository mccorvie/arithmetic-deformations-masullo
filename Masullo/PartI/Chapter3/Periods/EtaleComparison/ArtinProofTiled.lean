module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofTiles
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofPatches

/-!
# Two finite unions of discs and their intersection

The inequality counts the edges of the incidence graph against its
vertices and the number of independent characters.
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


/-- Two open partitions with a bound on the number of overlap pieces. -/
@[expose] def Tiled (X : Type) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∃ (I J E : Type) (V W : Opens X) (O : I → Opens X) (P : J → Opens X) (Q : E → Opens X),
    Finite I ∧ Finite J ∧ Finite E ∧ Nonempty I ∧ V ⊔ W = ⊤ ∧ Tiles V O ∧ Tiles W P ∧
    Tiles (V ⊓ W) Q ∧ Nat.card E + 1 ≤ n + (Nat.card I + Nat.card J)

/-- A condition automatically satisfied on products of a small
contractible base with a smooth complex curve. -/
@[expose] def GoodOpens (X : TopCat.{0}) : Prop :=
  ∀ V : Opens X, SingularSheafComparison.Good (TopCat.of V)

variable {T : TopCat.{0}} {U Y : Loc(T)} {n : ℕ}
local notation "K" => localTopology T


private theorem disc_tiles {I : Type} [Finite I] (h : GoodOpens U.left)
    {V : Opens U.left} {O : I → Opens U.left} (e : Tiles V O) : DiscUnion U V := by
  obtain ⟨he, hc, hd⟩ := e
  let := Fintype.ofFinite I
  exact ⟨_, Finset.univ, O, by simpa using he, fun i _ => ⟨h _, hc i⟩, fun i _ j _ h => hd h⟩

/-- The two partitions give a vanishing criterion in higher degrees. -/
theorem Tiled.higher (h : Tiled U.left n) (a : GoodOpens U.left) (B : Ab₀) (q : ℕ) :
    Subsingleton (Ext.{2} ((freeYoneda.{1} (K)).obj U)
      ((constantSheaf (K) Ab₁).obj ((L).obj B)) (q+2)) := by
  obtain ⟨I, J, E, V, W, O, P, Q, _, _, _, _, e, hv, hw, ho, _⟩ := h
  exact two_open_vanishing U B V W e (disc_tiles a hv) (disc_tiles a hw) (disc_tiles a ho) q

/-- A connected regular covering with the indicated translations
annihilates all degree-one classes for the cyclic coefficient. -/
theorem Tiled.first (i : Y ⟶ U) (h : Tiled U.left n) (a : GoodOpens U.left) (m : ℕ) [NeZero m]
    [PreconnectedSpace Y.left] (hi : Function.Surjective i.left)
    (tr : Translations i.left.hom (Fin n → ZMod m))
    (x : Ext.{2} ((freeYoneda.{1} (K)).obj U)
      ((constantSheaf (K) Ab₁).obj (AddCommGrpCat.of (ULift.{1} (ZMod m)))) 1) :
    (Ext.mk₀ ((freeYoneda.{1} (K)).map i)).comp x (zero_add 1) = 0 := by
  obtain ⟨I, J, E, V, W, O, P, Q, _, _, _, _, e, hv, hw, ho, hn⟩ := h
  have hp : IsLocalHomeomorph i.left :=
    show localHomeo i.left from localHomeo.of_postcomp i.left U.hom U.prop
      (by rw [MorphismProperty.Over.w]; exact Y.prop)
  obtain ⟨z, hz⟩ := detect_on_discs (V ⊓ W) Q ho.1 ho.2.1 (ULift.{1} (ZMod m))
  obtain ⟨χ⟩ := characters m n
  exact two_open_first i V W (AddCommGrpCat.of (ZMod m)) e
    (disc_tiles a hv) (disc_tiles a hw)
    (Translations.split_tiles (A := ULift.{1} (ZMod m)) _ _ V W χ hp hi tr hv hw e z hz hn) x

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
