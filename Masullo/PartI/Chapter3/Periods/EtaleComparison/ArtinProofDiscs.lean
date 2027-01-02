module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofOpens
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.SingularSheafComparison
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofAcyclic
import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Universe
import TauCeti.AlgebraicTopology.Cohomology.Point
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianSheaves

/-!
# Vanishing on contractible classical charts

Use the comparison with singular cohomology on the opens of the total
space. Restriction to those opens is exact and preserves injectives.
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
local notation "R" => Functor.sheafPushforwardContinuous (pieces U) Ab₁ (J) (K)
local notation "Z₁" => AddCommGrpCat.of (ULift ℤ : Type 1)
local notation "Ab₀" => (AddCommGrpCat : Type 1)
local notation "L" => (AddCommGrpCat.uliftFunctor : Ab₀ ⥤ Ab₁)

section
attribute [local instance] HasDerivedCategory.standard

private theorem on_opens (B : Ab₀) (n : ℕ) (h : SingularSheafComparison.Good T)
    [ContractibleSpace T] :
    Subsingleton (Sheaf.H.{2} ((constantSheaf (Opens.grothendieckTopology T) Ab₁).obj
      ((L).obj B)) (n+1)) := by
  let M := ModuleCat.of ℤ B
  have := ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularCohomology_of_contractibleSpace
      (ModuleCat.of ℤ ℤ) ℤ M T (Nat.succ_ne_zero n))
  have hs := (SingularSheafComparison.comparison h M (n+1)).surjective.subsingleton
  have : Subsingleton (Sheaf.H.{0}
      ((constantSheaf (Opens.grothendieckTopology T) Ab₀).obj B) (n+1)) := hs
  exact (liftComparison T B (n+1)).surjective.subsingleton

private def top_piece : (pieces U).obj ⊤ ≅ U :=
  MorphismProperty.Over.isoMk (Opens.inclusionTopIso U.left) rfl

private theorem on_pieces (F : Sheaf (K) Ab₁) (n : ℕ)
    (v : Subsingleton (Sheaf.H.{2} ((R).obj F) (n+1))) :
    Subsingleton (Ext.{2} ((freeYoneda.{1} (K)).obj U) F (n+1)) := by
  have : IsGrothendieckAbelian.{1} (Sheaf (K) Ab₁) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall_of_hasSheafify _ _
  have : (R).IsRightAdjoint := (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (pieces U) Ab₁ (J) (K)).isRightAdjoint
  suffices Subsingleton (Ext.{2} ((freeYoneda.{1} (K)).obj ((pieces U).obj ⊤)) F (n+1)) by
    exact Function.Injective.subsingleton (precomp_bijective.{2}
      ((freeYoneda.{1} (K)).map (top_piece U).hom) F (n+1)).1
  refine vanishing_by_restriction (R) _ ((constantSheaf (J) Ab₁).obj Z₁)
    (fun A => (extSectionsAddEquiv ((pieces U).obj ⊤) A).toEquiv.trans
      (Sheaf.H.equiv₀ ((R).obj A) isTerminalTop).symm.toEquiv) ?_ F n v
  intro A B f a
  apply (Sheaf.H.equiv₀ ((R).obj B) isTerminalTop).injective
  let u := (pieces U).obj ⊤
  let g := (R).map f
  let z := (Sheaf.H.equiv₀ ((R).obj A) isTerminalTop).symm (extSectionsAddEquiv u A a)
  change (Sheaf.H.equiv₀ ((R).obj B) isTerminalTop)
      ((Sheaf.H.equiv₀ ((R).obj B) isTerminalTop).symm
        (extSectionsAddEquiv u B (a.comp (Ext.mk₀ f) (add_zero 0)))) =
    (Sheaf.H.equiv₀ ((R).obj B) isTerminalTop) (Sheaf.H.map g 0 z)
  refine (AddEquiv.apply_symm_apply _ _).trans ((extSectionsAddEquiv_naturality u a f).trans ?_)
  refine Eq.trans ?_ (Sheaf.H.equiv₀_naturality isTerminalTop g z)
  exact congrArg (g.hom.app (op ⊤)) (AddEquiv.apply_symm_apply
    (Sheaf.H.equiv₀ ((R).obj A) isTerminalTop) (extSectionsAddEquiv u A a)).symm

end

/-- Positive-degree cohomology of a good contractible chart vanishes
with any small abelian group in the étale coefficient universe. -/
theorem contractible_chart (B : Ab₀) (n : ℕ) (h : SingularSheafComparison.Good U.left)
    [ContractibleSpace U.left] :
    Subsingleton (Ext.{2} ((freeYoneda.{1} (K)).obj U)
      ((constantSheaf (K) Ab₁).obj ((L).obj B)) (n+1)) := by
  apply on_pieces
  obtain ⟨u⟩ := pieces_constant U ((L).obj B)
  have := on_opens B n h
  exact (postcomp_bijective.{2} u.hom ((constantSheaf (J) Ab₁).obj Z₁) (n+1)).2.subsingleton

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
