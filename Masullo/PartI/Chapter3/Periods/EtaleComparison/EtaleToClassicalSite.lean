module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Relative
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Split
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Higher
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Naturality

/-!
# The comparison on the complex fibre

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. The absolute isomorphism
assertion gives additive equivalences on the finite levels. The geometric
pullback square is a separate input to the passage to the natural comparison
used by `IntegralEtaleBetti`. Compatibility with every coefficient reduction
is proved directly from the inverse image on extensions.
-/

noncomputable section
namespace Masullo.Complete.EtaleToClassicalSite
open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace HomologicalComplex
open Masullo.ADI.Scholze BettiLattices BettiLattices.EtaleComparison

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))
local notation "M(" p "," k ")" => ZMod (Subtype.val (p : Nat.Primes) ^ k)

variable {N : ℕ+} {X Y : Over Base(N)}

/-- Bijectivity of the map to classical sheaf cohomology on a proper complex
fibre, assuming the absolute higher direct image assertion. -/
public theorem etaleToClassical_bijective (h : AbsoluteComparisonIso)
    (X : Over Base(N)) [IsProper X.hom] (p : Nat.Primes) (k n : ℕ) :
    Function.Bijective (etaleToClassical X p k n) :=
  (liftComparison (complexPoints X.hom) (AddCommGrpCat.of M(p,k)) n).symm.bijective.comp
    (comparisonMap_bijective (pullback.snd X.hom (complexSpec N)) n h (coeff p k)
      (coeff_torsion p k _))

/-- The resulting bijective comparison to actual finite singular cohomology. -/
public theorem etaleToSingular_bijective (h : AbsoluteComparisonIso)
    (X : Over Base(N)) [Smooth X.hom] [IsProper X.hom] (p : Nat.Primes) (k n : ℕ) :
    Function.Bijective (etaleToSingular X p k n) :=
  (SingularSheafComparison.finite X p n k).symm.bijective.comp
    (etaleToClassical_bijective h X p k n)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Package the finite maps
for `etaleBetti` given the isomorphism assertion and the classical pullback
square. The reduction square uses the actual transition of the tower. -/
public def artinFiniteComparison (h : AbsoluteComparisonIso) (p : Nat.Primes)
    (hnat : ClassicalNaturality p) : ArtinFiniteComparison p where
  artinFinite {N Z g} hg hp k n :=
    let : Smooth (Over.mk g).hom := hg
    let : IsProper (Over.mk g).hom := hp
    AddEquiv.ofBijective (etaleToSingular (Over.mk g) p k n)
      (etaleToSingular_bijective h (Over.mk g) p k n)
  artinFinite_reduce {N Z g} hg hp k n x := by
    let : Smooth (Over.mk g).hom := hg
    let : IsProper (Over.mk g).hom := hp
    exact etaleToSingular_transition (Over.mk g) p k n x
  artinFinite_pullback _ _ _ _ f k n x :=
    etaleToSingular_naturality p hnat f k n x

section Evaluation

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)

attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

/-- Compatibility to be checked between the derived mate and the exact
inverse-image formula on extensions. The source and target are evaluated
using the terminal-object identifications. -/
@[expose] public def AbsoluteEvaluation : Prop :=
  ∀ {Z : Scheme.{0}} (s : Z ⟶ pt) [IsProper s] (n : ℕ)
    (F : Sheaf Z.smallEtaleTopology Ab₁),
    (higherSourceIso s n).inv.app F ≫
        evaluate.map ((relativeComparison s (t := 𝟙 pt) (s := s) (Category.comp_id s) n).app F) ≫
        (higherTargetIso s n).hom.app F = (imageTransformation s n).app F

/-- Evaluation is faithful, so checking the formula on sections suffices to
identify the two morphisms of sheaves on the one-point base. -/
public theorem relativeComparison_eq_higherComparison (he : AbsoluteEvaluation)
    {Z : Scheme.{0}} (s : Z ⟶ pt) [IsProper s] (n : ℕ)
    (F : Sheaf Z.smallEtaleTopology Ab₁) :
    (relativeComparison s (t := 𝟙 pt) (s := s) (Category.comp_id s) n).app F =
      (higherComparison s n).app F := by
  apply evaluate.map_injective
  apply (cancel_mono ((higherTargetIso s n).hom.app F)).mp
  apply (cancel_epi ((higherSourceIso s n).inv.app F)).mp
  exact (he s n F).trans (higherComparison_evaluate s n F).symm

/-- The proper absolute isomorphism assertion follows from the relative
assertion once the two constructions on sections agree. -/
public theorem absolute_of_relative (he : AbsoluteEvaluation)
    (h : ClassicalSiteComparisonIso) : AbsoluteComparisonIso := by
  intro Z s _ F hF n
  rw [← relativeComparison_eq_higherComparison he]
  exact relativeComparison_proper h s F hF n

/-- Reduction of the finite comparison to the relative SGA assertion,
the formula on sections, and geometric naturality on the classical site. -/
public def artinFiniteComparisonOfRelative (p : Nat.Primes) (he : AbsoluteEvaluation)
    (hnat : ClassicalNaturality p) (h : ClassicalSiteComparisonIso) :
    ArtinFiniteComparison p :=
  artinFiniteComparison (absolute_of_relative he h) p hnat

end Evaluation

end Masullo.Complete.EtaleToClassicalSite
