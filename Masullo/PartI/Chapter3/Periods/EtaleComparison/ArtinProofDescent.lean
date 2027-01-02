module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofDirect
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianSheaves

/-!
# A relative obstruction with constant coefficients

Apply dimension shifting and the direct image calculation to obtain
a class of the same degree on the base with unchanged coefficients.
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
variable {U p} {W : Loc(T)} (i : W ⟶ U) {q : W.left ⟶ S}
local notation "F(" A ")" => Functor.obj (constantSheaf (K) Ab₁) A

/-- A class on the total chart is killed by passing to a second
family and then making any base change killing the obstruction. -/
theorem family_descent (e : i.left ≫ p = q) (A : Ab₁) (n : ℕ)
    (h : LocalSections q) (c : ∀ x, IsPreconnected (q ⁻¹' {x}))
    (d : AboveOne (J) (family U p) F(A) (n+1))
    (k : KillsFirst (J) (familyMap i e) F(A))
    (a : Ext.{2} ((freeYoneda.{1} (K)).obj U) F(A) (n+1)) (V : Loc(S)) :
    ∃ b : Ext.{2} ((freeYoneda.{1} (J)).obj V) ((constantSheaf (J) Ab₁).obj A) (n+1),
      ∀ {Z : Loc(S)} (j : Z ⟶ V), (Ext.mk₀ ((freeYoneda.{1} (J)).map j)).comp b
        (zero_add (n+1)) = 0 →
          (Ext.mk₀ ((freeYoneda.{1} (K)).map ((project W q).app Z ≫ i))).comp a
            (zero_add (n+1)) = 0 := by
  have : IsGrothendieckAbelian.{1} (Sheaf (K) Ab₁) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall_of_hasSheafify _ _
  have := push_right (J) (K) (family U p)
  have := push_right (J) (K) (family W q)
  let x := (Ext.mk₀ ((freeYoneda.{1} (K)).map ((project U p).app V))).comp a (zero_add (n+1))
  obtain ⟨y, hy⟩ := relative_descent (J) (familyMap i e) n d k x
  obtain ⟨u⟩ := direct_constant W q A h c
  obtain ⟨b, hb⟩ := (postcomp_bijective.{2} u.hom ((freeYoneda.{1} (J)).obj V) (n+1)).2 y
  change b.comp (Ext.mk₀ u.hom) (add_zero (n+1)) = y at hb
  refine ⟨b, ?_⟩
  intro Z j hj
  have hz := hy j (by
    rw [← hb, ← Ext.comp_assoc _ _ _ (zero_add (n+1)) (add_zero (n+1)) (by
      rw [zero_add, add_zero]), hj, Ext.zero_comp])
  have hp := (project W q).naturality j
  erw [Functor.const_obj_map, Category.comp_id] at hp
  dsimp only [x] at hz
  rw [Ext.mk₀_comp_mk₀_assoc, ← Functor.map_comp, Category.assoc, familyMap_project,
    ← Category.assoc, hp] at hz
  exact hz

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
