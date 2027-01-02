module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofNaturality
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofDecomposition
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofFunctions

/-!
# An explicit criterion for killing degree one

Pullback of the boundary class is the boundary of the pulled-back
function. The latter class vanishes as soon as the function is a
difference of two locally constant functions.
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

variable {T : TopCat.{0}} {U Y : Loc(T)} (i : Y ⟶ U) (V W : Opens U.left)
local notation "K" => localTopology T
local notation "r" => Opens.comap i.left.hom
local notation "Ab₀" => (AddCommGrpCat : Type 1)
local notation "L" => (AddCommGrpCat.uliftFunctor : Ab₀ ⥤ Ab₁)

section
variable {C : Type*} [Category* C] [Abelian C] [HasExt.{2} C]
  {S D : ShortComplex C} {E : C}

private theorem kill_boundary (hs : S.ShortExact) (hd : D.ShortExact)
    (φ : S ⟶ D) (f : D.X₁ ⟶ E) (g : S.X₂ ⟶ E) (h : φ.τ₁ ≫ f = S.f ≫ g) :
    (Ext.mk₀.{2} φ.τ₃).comp (hd.extClass.comp (Ext.mk₀ f) (add_zero 1)) (zero_add 1) = 0 := by
  rw [← Ext.comp_assoc_of_third_deg_zero, ← hs.extClass_naturality hd φ,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, h, ← Ext.mk₀_comp_mk₀]
  exact hs.extClass_comp_assoc _

end

/-- Every function on the overlap becomes a difference on the two
inverse images. This condition is purely topological. -/
@[expose] def SplitsFunctions (A : Ab₁) : Prop :=
  ∀ f : LocallyConstant (V ⊓ W : Opens U.left) A, ∃ (g : LocallyConstant ((r) V) A)
    (k : LocallyConstant ((r) W) A), ∀ x : ((r) V ⊓ (r) W : Opens Y.left),
      f ⟨i.left x.val, x.property⟩ = g ⟨x.val, x.property.1⟩ - k ⟨x.val, x.property.2⟩

private theorem split_boundary (A : Ab₁) (d : SplitsFunctions i V W A)
    (f : (openFree U).obj (V ⊓ W) ⟶ (constantSheaf (K) Ab₁).obj A) :
    ∃ g : (unionComplex Y ((r) V) ((r) W)).X₂ ⟶ (constantSheaf (K) Ab₁).obj A,
      (unionMap i V W).τ₁ ≫ f = (unionComplex Y ((r) V) ((r) W)).f ≫ g := by
  let l := (pieces Y).map (homOfLE (inf_le_left : (r) V ⊓ (r) W ≤ (r) V))
  let m := (pieces Y).map (homOfLE (inf_le_right : (r) V ⊓ (r) W ≤ (r) W))
  obtain ⟨a, b, h⟩ := difference_sections A (onPart i (V ⊓ W)) l m f d
  refine ⟨biprod.desc a b, ?_⟩
  dsimp only [unionComplex]
  erw [biprod.lift_desc, Preadditive.neg_comp, ← sub_eq_add_neg]
  exact h

/-- All degree-one classes are killed on the indicated chart. -/
theorem two_open_first (B : Ab₀) (h : V ⊔ W = ⊤) (hv : DiscUnion U V) (hw : DiscUnion U W)
    (d : SplitsFunctions i V W ((L).obj B))
    (x : Ext.{2} ((freeYoneda.{1} (K)).obj U)
      ((constantSheaf (K) Ab₁).obj ((L).obj B)) 1) :
    (Ext.mk₀ ((freeYoneda.{1} (K)).map i)).comp x (zero_add 1) = 0 := by
  let E := (constantSheaf (K) Ab₁).obj ((L).obj B)
  let y := (Ext.mk₀ ((freeYoneda.{1} (K)).map (inc U (V ⊔ W)))).comp x (zero_add 1)
  obtain ⟨f, hf⟩ := origin_one U V W E
    (DiscUnion.acyclic U B hv 0) (DiscUnion.acyclic U B hw 0) y
  obtain ⟨g, hg⟩ := split_boundary i V W _ d f
  have hk := kill_boundary (union_exact Y ((r) V) ((r) W))
    (union_exact U V W) (unionMap i V W) f g hg
  have := whole_iso Y ((r) (V ⊔ W)) (by rw [h, map_top])
  apply (precomp_bijective.{2}
    ((freeYoneda.{1} (K)).map (inc Y ((r) (V ⊔ W)))) E 1).1
  rw [map_zero]
  change (Ext.mk₀ ((freeYoneda.{1} (K)).map (inc Y ((r) (V ⊔ W))))).comp
    ((Ext.mk₀ ((freeYoneda.{1} (K)).map i)).comp x (zero_add 1)) (zero_add 1) = 0
  rw [Ext.mk₀_comp_mk₀_assoc, ← Functor.map_comp, ← onPart_inc,
    Functor.map_comp, ← Ext.mk₀_comp_mk₀_assoc]
  rw [hf] at hk
  exact hk

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
