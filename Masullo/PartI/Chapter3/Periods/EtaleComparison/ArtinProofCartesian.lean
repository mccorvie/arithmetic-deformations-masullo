module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofFibre
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# From an obstruction on the classical base to an algebraic refinement

The actual realization isomorphism for étale base change identifies
the pullback of the base chart with the object of the second family.
The pullback scheme contains points above every compatible pair of
underlying scheme points.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite AlgebraicGeometry TopologicalSpace
open Masullo.ADI.Scholze EtaleToClassicalSite Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "C(" s ")" => complexPointSpace s
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance high] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

open Stacks.Cohomology.FreeYonedaUnivLE
local notation "Loc(" T ")" => localHomeo.Over ⊤ T

variable {X S : Scheme.{0}} (s : X ⟶ pt) (t : S ⟶ pt) {W : X.Etale}
  (g : W.left ⟶ S)
local notation "G" => realize s
local notation "R" => realize t
local notation "K" => localTopology C(s)
local notation "J" => localTopology C(t)

/-- Realize an algebraic base change in the original ambient site. -/
theorem factor_family (e : g ≫ t = W.hom ≫ s) (V : S.Etale)
    (w : W.left) (hw : g w ∈ Set.range V.hom) :
    ∃ (Y : X.Etale) (j : Y ⟶ W), w ∈ Set.range j.left ∧
      ∃ l : (G).obj Y ⟶ (family ((G).obj W) (pointMap g e)).obj ((R).obj V),
        l ≫ (project ((G).obj W) (pointMap g e)).app ((R).obj V) = (G).map j := by
  obtain ⟨z, hz⟩ := hw
  obtain ⟨u, -, hu⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback V.hom g) z w hz
  let i := (realizeBaseChangeIso g e).hom.app V
  let D := (family ((G).obj W) (pointMap g e)).obj ((R).obj V)
  let p : D ⟶ (G).obj W := (project ((G).obj W) (pointMap g e)).app ((R).obj V)
  have h : i.left ≫ p.left = pointMap (pullback.snd V.hom g) (t := W.hom ≫ s) rfl :=
    MorphismProperty.Over.w i
  obtain ⟨l, hl⟩ := factor_realization s W D p (pullback.snd V.hom g) i.left h
  exact ⟨Scheme.Etale.mk (pullback.snd V.hom g ≫ W.hom),
    MorphismProperty.Over.homMk (pullback.snd V.hom g) rfl trivial, ⟨u, hu⟩, l, hl⟩

section
variable {U : X.Etale} (i : W ⟶ U) (A : Ab₁)

/-- Killing the obstruction étale locally on the base kills the
original class étale locally above the image of the second family. -/
theorem lift_obstruction (e : g ≫ t = W.hom ≫ s) (n : ℕ)
    (a : Ext.{2} ((freeYoneda.{1} (K)).obj ((G).obj U)) ((constantSheaf (K) Ab₁).obj A) n)
    (h : ∀ V : S.Etale, ∃ b : Ext.{2} ((freeYoneda.{1} (J)).obj ((R).obj V))
      ((constantSheaf (J) Ab₁).obj A) n, ∀ {Z : Loc(C(t))} (j : Z ⟶ (R).obj V),
        (Ext.mk₀ ((freeYoneda.{1} (J)).map j)).comp b (zero_add n) = 0 →
          (Ext.mk₀ ((freeYoneda.{1} (K)).map
            ((project ((G).obj W) (pointMap g e)).app Z ≫ (G).map i))).comp a (zero_add n) = 0)
    (base : LocalVanishing t A n) (hn : 0 < n) (w : W.left) :
    ∃ (Y : X.Etale) (j : Y ⟶ U), killingSieve (G) a j ∧ i.left w ∈ Set.range j.left := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n =>
    let V := Scheme.Etale.mk (𝟙 S)
    obtain ⟨b, hb⟩ := h V
    have hv := base n (Nat.lt_succ_self n) V b
    obtain ⟨Z, j, hj, z, hz⟩ := (mem_smallEtaleTopology_iff _).mp hv (g w)
    have hz₁ : g w ∈ Set.range Z.hom := by
      refine ⟨z, ?_⟩
      rw [← MorphismProperty.Over.w j]
      exact hz
    obtain ⟨Y, k, ⟨y, hy⟩, l, hl⟩ := factor_family s t g e Z w hz₁
    refine ⟨Y, k ≫ i, ?_, y, congrArg i.left hy⟩
    change (Ext.mk₀ ((freeYoneda.{1} (K)).map ((G).map (k ≫ i)))).comp a _ = 0
    rw [Functor.map_comp, ← hl, Category.assoc, Functor.map_comp,
      ← Ext.mk₀_comp_mk₀_assoc, hb ((R).map j) hj, Ext.comp_zero]

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
