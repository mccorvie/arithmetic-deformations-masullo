module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteDirectFamily_Etale

/-!
# The direct comparison with prismatic cohomology on charts

Paper: Complete Theorem II.3.7.1.4, pp. 205–206, Equation (II.3.7.1.10). The equivalences
`directEtaleIso` and `directEtaleComparison` are the two arrows of the theorem. Their composite is the
comparison `siteComparison` of the uncompleted site. On the image of `C_A^fac(X)` the second arrow is
the joint completion at the last vertex of every string of charts, and it is the only map with this
property. It does not depend on the joint completion of the base. For the two choices of the algebra of
fractions, the arrows correspond under the identification `fractionChange` of the complexes `K_p(X)`.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory Opposite TauCeti
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements PrimeComparison UncompletedSiteCompletion StringCobar
open Masullo.ADIV.PrimeComparison.Prismatic PrimewiseComparisonUncompleted
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
attribute [local instance] SmoothOver.smooth

universe u

section Categories

variable {C D : Type*} [Category* C] [Category* D]

private theorem map_then (P : C ⥤ D) {X Y Z : C} {W : D} {i : X ⟶ Y} {e : Y ⟶ Z} {a : X ⟶ Z}
    (h : i ≫ e = a) (t : P.obj Z ⟶ W) : P.map i ≫ P.map e ≫ t = P.map a ≫ t := by
  rw [← h, P.map_comp, Category.assoc]

end Categories

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))))

local notation "Λ" => completeAtPrime G p
local notation "f" => SmoothOver.structureMap X
local notation "ι" => DerivedCategory.Plus.ι
local notation "S₀" => Functor.obj ι (siteCohomology f N k)
local notation "E₀" => Functor.obj ι (etaleCohomology f N k)

/-- The equivalence `directEtaleIso` is the only map which on the smooth tests is the map to the étale
hypersheaf. -/
theorem directEtaleIso_hom_unique
    (t : (Λ).obj (siteCohomology f N k) ⟶ (Λ).obj (etaleCohomology f N k))
    (ht : (Λ).map (directToSite N k X) ≫ t = (Λ).map (testsToEtale N k X)) :
    t = (directEtaleIso N k p X).hom := by
  have := completeAtPrime_directToSite_isIso N k p X
  exact (cancel_epi _).mp (ht.trans (directEtaleIso_tests N k p X).symm)

/-- The unit of the étale side, restricted to the uncompleted site along `directFacToEt`. -/
theorem directEtale_unit :
    (ι).map (directFacToEt f N k) ≫ (primeCompletionUnitO G p).app E₀ =
      (primeCompletionUnitO G p).app S₀ ≫ (directEtaleIso N k p X).hom :=
  ((primeCompletionUnitO G p).naturality ((ι).map (directFacToEt f N k))).trans
    (congrArg (_ ≫ ·) (directEtaleIso_hom N k p X).symm)

variable [Fact p.val.Prime] (J : JointCompletion N)

local notation "Â" => AdicCompletion (AllOrders.Prism.I G) A
local notation "V" => restrictAdicRaised G
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "Δ₀" => RGammaDelta (completedBP p (JointCompletion.normalization J))
  (adamsOver p (JointCompletion.normalization J) (JointCompletion.structureMap J f))

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206, Equation (II.3.7.1.10). The composite of the two
equivalences is the comparison `siteComparison` of the uncompleted site. -/
theorem directEtaleComparison_factorial :
    (raise A).map (directEtaleIso N k p X).hom ≫ (directEtaleComparison N k p X J).hom =
      (siteComparison f N k p J).hom :=
  ((raise A).mapIso (directEtaleIso N k p X)).hom_inv_id_assoc _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Followed by the primewise comparison of Theorem
II.3.7.1.2, the second equivalence is the inverse of the first one and the identification with
`K_p(X)`. -/
theorem directEtaleComparison_alpha :
    (directEtaleComparison N k p X J).hom ≫ (V).map (adamsAlpha f N k p J).hom =
      (raise A).map (directEtaleIso N k p X).inv ≫ (raisedSiteIso f N k p).hom :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (siteComparison_alpha f N k p J))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The second equivalence, restricted along
`C_A^fac(X) → C_A^et(X) → LΛ_(p,I) C_A^et(X)` and evaluated on marked charts, is the joint completion
at the last vertex of every string of charts. -/
theorem directEtaleComparison_charts :
    (raise A).map ((ι).map (directFacToEt f N k) ≫ (primeCompletionUnitO G p).app E₀) ≫
      (directEtaleComparison N k p X J).hom ≫ (V).map ((Rs).map (adamsAlphaB f N k p J).hom) =
      (siteStrings f N k).hom ≫
        (stringTotal A).map (stringMap (jointMap f N k p J (markedCharts f N k p J))) ≫
          (markedValue f N k p J).hom := by
  have h := (Category.assoc _ _ _).symm.trans (congrArg
    (· ≫ (V).map ((Rs).map (adamsAlphaB f N k p J).hom)) (directEtaleComparison_factorial N k p X J))
  exact (map_then (raise A) (directEtale_unit N k p X).symm _).symm.trans
    ((congrArg (_ ≫ ·) h).trans (siteComparison_charts f N k p J))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The second equivalence is the only map which,
restricted along `C_A^fac(X) → C_A^et(X) → LΛ_(p,I) C_A^et(X)`, is the joint completion of strings of
charts. -/
theorem directEtaleComparison_hom_unique
    (t : (raise A).obj ((Λ).obj (etaleCohomology f N k)) ⟶ (V).obj ((Rs).obj Δ₀))
    (ht : (raise A).map ((ι).map (directFacToEt f N k) ≫ (primeCompletionUnitO G p).app E₀) ≫
        t ≫ (V).map ((Rs).map (adamsAlphaB f N k p J).hom) =
      (siteStrings f N k).hom ≫
        (stringTotal A).map (stringMap (jointMap f N k p J (markedCharts f N k p J))) ≫
          (markedValue f N k p J).hom) :
    t = (directEtaleComparison N k p X J).hom := by
  have h := siteComparison_hom_unique f N k p J ((raise A).map (directEtaleIso N k p X).hom ≫ t)
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      ((map_then (raise A) (directEtale_unit N k p X).symm _).trans ht))
  exact (Iso.eq_inv_comp ((raise A).mapIso (directEtaleIso N k p X))).mpr h

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The second equivalence does not depend on the joint
completion of the base. -/
theorem directEtaleComparison_joint (J₁ : JointCompletion N) :
    (directEtaleComparison N k p X J).hom ≫ (V).map (eqToHom (source_eq f p J J₁)) =
      (directEtaleComparison N k p X J₁).hom :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (siteComparison_joint f N k p J J₁))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, with Definition II.1.3.1.1. For the two choices of the
algebra of fractions, the second equivalences with the same prismatic cohomology correspond under the
canonical identification `fractionChange` of the complexes `K_p(X)`. -/
theorem directEtaleComparison_fractions (k₁ k₂ : AllOrders.Choice) :
    (directEtaleComparison N k₁ p X J).hom ≫ (V).map (canonicalAlpha f N k₂ p J).hom =
      (raise A).map (directEtaleIso N k₁ p X).inv ≫ (raisedSiteIso f N k₁ p).hom ≫
        (V).map (fractionChange f N p J k₁ k₂).hom :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (siteComparison_fractions f N p J k₁ k₂))

end Masullo.ADIV.CompletedEtaleComparison
