module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Geometric
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Absolute
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Topology.Constructible
public import StacksFrontier.CategoryTheory.Sites.LocallyConstant.Defs
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsion.DerivedCategoryOfTorsionSheaves

/-!
# The relative comparison morphism

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. The abelian case of
SGA 4, Exposé XVI, Théorème 4.1 (pp. 232–233) concerns the base change
map for the square of sites. Follow the construction of StacksFrontier
`BaseChangeHigher/BaseChangeCondition` with the two vertical direct images
on different sites. The horizontal inverse images are exact.
-/

noncomputable section
namespace Masullo.Complete.EtaleToClassicalSite
open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
open Masullo.ADI.Scholze Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "J(" T ")" => Opens.grothendieckTopology T
local notation "C(" s ")" => complexPointSpace s

attribute [local instance] HasDerivedCategory.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

section Relative

variable {X Y : Scheme.{0}} {s : X ⟶ pt} {t : Y ⟶ pt}

local notation "E(" g ")" => smallEtalePushforwardAb g
local notation "P(" g "," hg ")" => TopCat.Sheaf.pushforward Ab₁ (pointMap g hg)
local notation "S(" X ")" => DerivedCategory.Plus.singleFunctor
  (Sheaf (Scheme.smallEtaleTopology X) Ab₁) 0
local notation "H(" t "," q ")" => DerivedCategory.Plus.homologyFunctor
  (Sheaf J(C(t)) Ab₁) (q : ℤ)

/-- Base change in degree zero, the mate of the geometric direct-image square. -/
public def baseChange (g : X ⟶ Y) (hg : g ≫ t = s) :
    E(g) ⋙ inverseImage t ⟶ inverseImage s ⋙ P(g,hg) :=
  Stacks.Cohomology.BaseChange.mate (adjunction t) (adjunction s)
    E(g) P(g,hg) (directImageIso g hg).symm

/-- The canonical derived base change morphism on bounded below complexes. -/
public def derivedBaseChange (g : X ⟶ Y) (hg : g ≫ t = s) :
    E(g).rightDerivedFunctorPlus ⋙ (inverseImage t).rightDerivedFunctorPlus ⟶
      (inverseImage s).rightDerivedFunctorPlus ⋙ P(g,hg).rightDerivedFunctorPlus :=
  have : IsIso (inverseImage t).rightDerivedFunctorPlusUnith :=
    Stacks.Cohomology.BaseChange.exactUnit_isIso (inverseImage t)
  Stacks.Cohomology.BaseChange.derived E(g) P(g,hg) (inverseImage t) (inverseImage s)
    (baseChange g hg) (asIso (inverseImage t).rightDerivedFunctorPlusUnith)

private def sourceIso (g : X ⟶ Y) (t : Y ⟶ pt) (q : ℕ) :
    E(g).rightDerived q ⋙ inverseImage t ≅
      S(X) ⋙ E(g).rightDerivedFunctorPlus ⋙ (inverseImage t).rightDerivedFunctorPlus ⋙ H(t,q) :=
  Functor.isoWhiskerRight (Stacks.DerivedIndexing.rightDerivedIso E(g) q) (inverseImage t) ≪≫
    Functor.isoWhiskerLeft (S(X) ⋙ E(g).rightDerivedFunctorPlus)
      (Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso (inverseImage t) (q : ℤ)).symm

private def targetIso (g : X ⟶ Y) (hg : g ≫ t = s) (q : ℕ) :
    inverseImage s ⋙ P(g,hg).rightDerived q ≅
      S(X) ⋙ (inverseImage s).rightDerivedFunctorPlus ⋙ P(g,hg).rightDerivedFunctorPlus ⋙ H(t,q) :=
  Functor.isoWhiskerLeft (inverseImage s) (Stacks.DerivedIndexing.rightDerivedIso P(g,hg) q) ≪≫
    Functor.isoWhiskerRight
      (Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso (inverseImage s) 0)
      (P(g,hg).rightDerivedFunctorPlus ⋙ H(t,q))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The base change morphism of
SGA 4 XVI, Théorème 4.1 for our comparison of sites. -/
public def relativeComparison (g : X ⟶ Y) (hg : g ≫ t = s) (q : ℕ) :
    E(g).rightDerived q ⋙ inverseImage t ⟶ inverseImage s ⋙ P(g,hg).rightDerived q :=
  (sourceIso g t q).hom ≫
    Functor.whiskerLeft S(X) (Functor.whiskerRight (derivedBaseChange g hg) H(t,q)) ≫
    (targetIso g hg q).inv

end Relative

/-- The affine-local constructibility condition on the small étale site.
Use finite partitions into locally closed constructible strata carrying
finite locally constant abelian sheaves, as in Stacks, Tag 03RW. -/
@[expose] public def constructible {X : Scheme.{0}} (F : Sheaf X.smallEtaleTopology Ab₁) : Prop :=
  ∀ U : X.affineOpens, ∃ (n : ℕ) (Z : Fin n → Scheme.{0}) (i : ∀ a, Z a ⟶ X),
    (∀ a, IsImmersion (i a)) ∧
    (∀ a, Topology.IsConstructible (U.val.ι.base ⁻¹' Set.range (i a).base)) ∧
    (∀ a b, a ≠ b → Disjoint (Set.range (i a).base) (Set.range (i b).base)) ∧
    (U.val : Set X) = ⋃ a, Set.range (i a).base ∧
    ∀ a, Stacks.ConstantSheaf.IsFiniteLocallyConstant (Z a).smallEtaleTopology
      ((smallEtalePullbackAb (i a)).obj F)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. SGA 4 XVI, Théorème
4.1, pp. 232–233, abelian torsion case. The schemes are locally of finite
type over ℂ and the morphism is of finite type. This is a proposition
about the specified morphism, with no assumption of its truth. -/
@[expose] public def ClassicalSiteComparisonIso : Prop :=
  ∀ {X Y : Scheme.{0}} (s : X ⟶ pt) (t : Y ⟶ pt) [LocallyOfFiniteType s]
    [LocallyOfFiniteType t] (g : X ⟶ Y) (hg : g ≫ t = s) [LocallyOfFiniteType g]
    [QuasiCompact g] (F : Sheaf X.smallEtaleTopology Ab₁),
    Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F →
      (IsProper g ∨ constructible F) → ∀ q : ℕ, IsIso ((relativeComparison g hg q).app F)

/-- Specialization of the relative assertion to proper structure morphisms. -/
public theorem relativeComparison_proper (h : ClassicalSiteComparisonIso)
    {X : Scheme.{0}} (s : X ⟶ pt) [IsProper s]
    (F : Sheaf X.smallEtaleTopology Ab₁)
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) (q : ℕ) :
    IsIso ((relativeComparison s (t := 𝟙 pt) (s := s) (Category.comp_id s) q).app F) :=
  h s (𝟙 pt) s (Category.comp_id s) F hF (.inl inferInstance) q

end Masullo.Complete.EtaleToClassicalSite
