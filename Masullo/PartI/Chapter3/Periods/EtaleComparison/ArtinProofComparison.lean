module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofConstants
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Cohomology
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianSheaves

/-!
# Application to the named comparison on complex schemes

First use the site of local homeomorphisms, on which direct image is
precomposition. Restriction to the open basis is an exact equivalence.
Finally transport the integer endpoint by the original identification.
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

section
variable {D E F : Type 2} [Category.{1} D] [Category.{1} E] [Category.{1} F]
  [Abelian D] [Abelian E] [Abelian F] [EnoughInjectives E]
  (L : D ⥤ E) (R : E ⥤ F)
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [R.IsEquivalence] [R.Additive] [PreservesFiniteLimits (L ⋙ R)]
  [PreservesFiniteColimits (L ⋙ R)]

private theorem compose_bijective (X Y : D) (n : ℕ)
    (h : Function.Bijective (L.mapExtAddHom.{2,2} X Y n)) :
    Function.Bijective ((L ⋙ R).mapExtAddHom.{2,2} X Y n) := by
  have eq : ⇑((L ⋙ R).mapExtAddHom.{2,2} X Y n) =
      R.mapExtAddHom.{2,2} (L.obj X) (L.obj Y) n ∘ L.mapExtAddHom.{2,2} X Y n := by
    funext x
    exact Ext.comp_mapExactFunctor x L R
  rw [eq]
  exact (R.mapExt_bijective_of_preservesInjectiveObjects _ _ _).comp h

end

variable {X : Scheme.{0}} (s : X ⟶ pt) (A : Ab₁)
local notation "J" => Scheme.smallEtaleTopology X
local notation "K" => localTopology C(s)
local notation "L" => Functor.sheafPullbackConstruction.sheafPullback (realize s) Ab₁ J K
local notation "R" => Functor.sheafPushforwardContinuous (openBasis C(s)) Ab₁
  (Opens.grothendieckTopology C(s)) K
local notation "Z₁" => AddCommGrpCat.of (ULift ℤ : Type 1)

/-- The positive-degree condition is local vanishing of the classical
cohomology of realized étale objects for the small étale topology. -/
@[expose] def LocalVanishing (n : ℕ) : Prop :=
  Effaces J (realize s) ((constantSheaf K Ab₁).obj A) n

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A local criterion for the
actual Artin map at a fixed degree and coefficient. -/
theorem imageClass_of_local (n : ℕ)
    (z : (J).W (constants K (realize s) A)) (e : LocalVanishing s A n) :
    Function.Bijective (imageClass s ((constantSheaf J Ab₁).obj A) n) := by
  have : PreservesFiniteLimits ((L) ⋙ (R)) := inverseLimits s
  have : PreservesFiniteColimits ((L) ⋙ (R)) := inverseColimits s
  have : PreservesFiniteLimits L := preservesFiniteLimits_of_reflects_of_preserves (L) (R)
  have : PreservesFiniteColimits L := preservesFiniteColimits_of_reflects_of_preserves (L) (R)
  have : (L).Additive := by
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (L)
    exact Functor.additive_of_preservesBinaryBiproducts _
  have : (R).Additive := ⟨by intros; rfl⟩
  have : IsGrothendieckAbelian.{1} (Sheaf K Ab₁) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall_of_hasSheafify _ _
  let a := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (realize s) Ab₁ J K
  let t := etaleTerminal X
  have h := constant_mapExt_bijective A a t (t.isTerminalObj (realize s) _)
    ((constantSheaf J Ab₁).obj Z₁) n z e
  exact (precomp_bijective.{2} ((constantIso s).inv.app Z₁) _ n).comp
    (compose_bijective (L) (R) _ _ n h)

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
