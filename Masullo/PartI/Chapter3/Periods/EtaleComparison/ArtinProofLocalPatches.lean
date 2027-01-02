module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofTiled
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofAction

/-!
# Relative cohomology from local decompositions and a regular covering

These are classical neighbourhoods on the parameter space. The change
of total space must be supplied separately and will be an algebraic
étale morphism in the application.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite EtaleToClassicalSite
open Stacks.Cohomology.FreeYonedaUnivLE

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Loc(" X ")" => localHomeo.Over ⊤ X
attribute [local instance] HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

variable {T S : TopCat.{0}} (U : Loc(T)) (p : U.left ⟶ S)
local notation "K" => localTopology T
local notation "J" => localTopology S
local notation "Ab₀" => (AddCommGrpCat : Type 1)
local notation "L" => (AddCommGrpCat.uliftFunctor : Ab₀ ⥤ Ab₁)

/-- Locally on the classical base the total space has two open unions
of discs, with a bound on the number of discs in their intersection. -/
@[expose] def LocalPatches {E S : TopCat.{0}} (p : E ⟶ S) (n : ℕ) : Prop :=
  ∀ (V : Loc(S)) (x : V.left), ∃ (Z : Loc(S)) (j : Z ⟶ V), x ∈ Set.range j.left ∧
    PreconnectedSpace Z.left ∧ Tiled (pullback Z.hom p : TopCat.{0}) n ∧ GoodOpens (pullback Z.hom p)

/-- Higher-degree relative vanishing from a local two-open cover. -/
theorem above_patches {n : ℕ} (h : LocalPatches p n) (B : Ab₀) (d : ℕ) :
    AboveOne (J) (family U p) ((constantSheaf (K) Ab₁).obj ((L).obj B)) d := by
  intro k _ V a x
  obtain ⟨Z, j, hj, _, hz⟩ := h V x
  refine ⟨Z, j, ?_, hj⟩
  exact (Tiled.higher (U := (family U p).obj Z) hz.1 hz.2 B k).elim _ _

variable {U p} {W : Loc(T)} (i : W ⟶ U) {q : W.left ⟶ S}

/-- Degree-one relative annihilation. The second family has connected
fibres, and translations by n copies of the coefficient group. -/
theorem first_patches (e : i.left ≫ p = q) {n m : ℕ} [NeZero m]
    (h : LocalPatches p n) (hi : Function.Surjective i.left)
    (tr : Translations i.left.hom (Fin n → ZMod m))
    (hs : LocalSections q) (hc : ∀ x, IsPreconnected (q ⁻¹' {x})) :
    KillsFirst (J) (familyMap i e)
      ((constantSheaf (K) Ab₁).obj (AddCommGrpCat.of (ULift.{1} (ZMod m)))) := by
  intro V a x
  obtain ⟨Z, j, hj, hZ, hz⟩ := h V x
  refine ⟨Z, j, ?_, hj⟩
  let l := (familyMap i e).app Z
  have sq := family_square i e Z
  have hl : Function.Surjective l.left := by
    intro z
    obtain ⟨w, hw⟩ := hi (((project U p).app Z).left z)
    obtain ⟨y, hy, -⟩ := Types.exists_of_isPullback (sq.map (forget TopCat)) z w hw.symm
    exact ⟨y, hy⟩
  have := family_preconnected W q hs hc Z
  let y := (Ext.mk₀ ((freeYoneda.{1} (K)).map ((family U p).map j))).comp a (zero_add 1)
  have hy := Tiled.first l hz.1 hz.2 m hl (Translations.pullback tr sq) y
  change (Ext.mk₀ _).comp ((Ext.mk₀ _).comp a _) _ = 0
  rw [Ext.mk₀_comp_mk₀_assoc, ← Functor.map_comp, (familyMap i e).naturality,
    Functor.map_comp, ← Ext.mk₀_comp_mk₀_assoc]
  exact hy

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
