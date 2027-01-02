module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteDirectFamily_Ideal
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteDirectFamily_Prismatic

/-!
# The prismatic comparison after completion, for one pair of equivalences

Paper: Complete Theorem II.3.7.1.4, pp. 205–206, Equation (II.3.7.1.10):

`LΛ_(p,I) C_A^fac(X) ≃ LΛ_(p,I) C_A^et(X) ≃ RΓ_Δ(X_p^(1)/B)`.

For a normalized global prism and every smooth `A₀`-scheme `X` the two arrows are `directEtaleIso` and
`directEtaleComparison`. The theorem `directFamily` states for this one pair:

* c1, c2: the first arrow is the derived completion of a map of complexes `directFacToEt`, the second is
  the joint completion of strings of charts and is determined by this, and their composite is the
  comparison of the uncompleted site;
* c3: the two arrows are natural for arbitrary maps of smooth `A₀`-schemes, for pullbacks which respect
  identities and composition;
* c5: along étale maps these pullbacks are the derived completions of the restrictions of the two sites;
* c6: the same holds for the ideal `(p, J_p)`, and the canonical isomorphism of the two completions
  carries one pair to the other.

Scope. The statements concern the underlying objects of the derived categories of `A`-modules, after the
fully faithful functor `raise` where prismatic cohomology occurs. Multiplicativity (c4) is not part of
the theorem. The pullback on `C_A^fac` along a map which is not étale is constructed after completion.
The base is not assumed complete or `I`-crystalline, and both choices of fractions are covered.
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

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "Sm" => SmoothOver (Spec (CommRingCat.of (A ⧸ AllOrders.Prism.I G)))
local notation "Λ" => completeAtPrime G p
local notation "Λ₁" => completeAtCartier G p
local notation "χ(" K ")" => NatTrans.app (Iso.hom (completeAtChange G p)) K
local notation "ι" => DerivedCategory.Plus.ι
local notation "Fac(" X ")" => siteCohomology (SmoothOver.structureMap X) N k
local notation "Et(" X ")" => etaleCohomology (SmoothOver.structureMap X) N k
local notation "VR(" m ")" => CategoryTheory.Functor.map (restrictAdicRaised G)
  (CategoryTheory.Functor.map (restrictBase (JointCompletion.prism J) p) m)
local notation "strings(" X ")" => CategoryStruct.comp
  (Iso.hom (siteStrings (SmoothOver.structureMap X) N k)) (CategoryStruct.comp
    (CategoryTheory.Functor.map (stringTotal A) (stringMap (jointMap (SmoothOver.structureMap X) N k p J
      (markedCharts (SmoothOver.structureMap X) N k p J))))
    (Iso.hom (markedValue (SmoothOver.structureMap X) N k p J)))

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206, clauses c1 and c2, Equation (II.3.7.1.10), for the
pair `(directEtaleIso, directEtaleComparison)`. -/
structure DirectArrows : Prop where
  /-- c1. The first equivalence is the derived completion of `directFacToEt : C_A^fac(X) → C_A^et(X)`. -/
  first (X : Sm) : (directEtaleIso N k p X).hom = (Λ).map (directFacToEt X.structureMap N k)
  /-- c2. On the image of `C_A^fac(X)` the second equivalence, evaluated on marked charts, is the joint
  completion at the last vertex of every string of charts. -/
  second (X : Sm) : (raise A).map ((ι).map (directFacToEt X.structureMap N k) ≫
      (primeCompletionUnitO G p).app ((ι).obj Et(X))) ≫ (directEtaleComparison N k p X J).hom ≫
        VR((adamsAlphaB X.structureMap N k p J).hom) = strings(X)
  /-- c2. This property determines the second equivalence. -/
  second_unique (X : Sm) (t : (raise A).obj ((Λ).obj Et(X)) ⟶ (restrictAdicRaised G).obj
      ((restrictBase J.prism p).obj (RGammaDelta (completedBP p J.normalization)
        (adamsOver p J.normalization (J.structureMap X.structureMap))))) :
    (raise A).map ((ι).map (directFacToEt X.structureMap N k) ≫
      (primeCompletionUnitO G p).app ((ι).obj Et(X))) ≫ t ≫
        VR((adamsAlphaB X.structureMap N k p J).hom) = strings(X) →
      t = (directEtaleComparison N k p X J).hom
  /-- The composite of the two equivalences is the comparison of the uncompleted site. -/
  composite (X : Sm) : (raise A).map (directEtaleIso N k p X).hom ≫
    (directEtaleComparison N k p X J).hom = (siteComparison X.structureMap N k p J).hom

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206, clause c3, for the same pair and arbitrary maps of
smooth `A₀`-schemes. -/
structure DirectNatural : Prop where
  /-- The pullback on `LΛ_(p,I) C_A^fac` respects identities. -/
  site_id (X : Sm) : directPullbackAt N k p (𝟙 X) = 𝟙 _
  /-- The pullback on `LΛ_(p,I) C_A^fac` respects composition. -/
  site_comp {X Y Z : Sm} (g : Z ⟶ Y) (h : Y ⟶ X) :
    directPullbackAt N k p (g ≫ h) = directPullbackAt N k p h ≫ directPullbackAt N k p g
  /-- The pullback on `LΛ_(p,I) C_A^et` respects identities. -/
  etale_id (X : Sm) : etalePullbackAt N k p (𝟙 X) = 𝟙 _
  /-- The pullback on `LΛ_(p,I) C_A^et` respects composition. -/
  etale_comp {X Y Z : Sm} (g : Z ⟶ Y) (h : Y ⟶ X) :
    etalePullbackAt N k p (g ≫ h) = etalePullbackAt N k p h ≫ etalePullbackAt N k p g
  /-- The geometric pullback on prismatic cohomology respects identities. -/
  prismatic_id (X : Sm) : prismaticPullback N p J (𝟙 X) = 𝟙 _
  /-- The geometric pullback on prismatic cohomology respects composition. -/
  prismatic_comp {X Y Z : Sm} (g : Z ⟶ Y) (h : Y ⟶ X) :
    prismaticPullback N p J (g ≫ h) = prismaticPullback N p J h ≫ prismaticPullback N p J g
  /-- The first equivalence is natural. -/
  first {X Y : Sm} (g : Y ⟶ X) : (directEtaleIso N k p X).hom ≫ etalePullbackAt N k p g =
    directPullbackAt N k p g ≫ (directEtaleIso N k p Y).hom
  /-- The second equivalence is natural. -/
  second {X Y : Sm} (g : Y ⟶ X) :
    (directEtaleComparison N k p X J).hom ≫ VR(prismaticPullback N p J g) =
      (raise A).map (etalePullbackAt N k p g) ≫ (directEtaleComparison N k p Y J).hom
  /-- The composite is natural. -/
  composite {X Y : Sm} (g : Y ⟶ X) :
    (siteComparison X.structureMap N k p J).hom ≫ VR(prismaticPullback N p J g) =
      (raise A).map (directPullbackAt N k p g) ≫ (siteComparison Y.structureMap N k p J).hom

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206, clause c5, for the same pair. Here `g : Y ⟶ X` is a
morphism of smooth `A₀`-schemes whose underlying map is étale. -/
structure DirectEtale : Prop where
  /-- The restriction of the two sites commutes with `directFacToEt`, before completion. -/
  before {X : Sm} {Y : Scheme.{u}} (π : Y ⟶ X.scheme) [Etale π] :
    directFacToEt X.structureMap N k ≫ etaleRestriction π X.structureMap N k =
      siteRestriction π X.structureMap N k ≫ directFacToEt (π ≫ X.structureMap) N k
  /-- The pullback on `LΛ_(p,I) C_A^fac` is the completion of the restriction of the uncompleted site. -/
  site {X Y : Sm} (g : Y ⟶ X) [Etale (SmoothOver.map g)] :
    directPullbackAt N k p g = (Λ).map (siteRestrictionOver N k g)
  /-- The pullback on `LΛ_(p,I) C_A^et` is the completion of the restriction of the étale hypersheaf. -/
  etale {X Y : Sm} (g : Y ⟶ X) [Etale (SmoothOver.map g)] :
    etalePullbackAt N k p g = (Λ).map (etaleRestrictionOver N k g)
  /-- The first equivalence commutes with restriction to étale schemes. -/
  first {X Y : Sm} (g : Y ⟶ X) [Etale (SmoothOver.map g)] :
    (directEtaleIso N k p X).hom ≫ (Λ).map (etaleRestrictionOver N k g) =
      (Λ).map (siteRestrictionOver N k g) ≫ (directEtaleIso N k p Y).hom
  /-- The second equivalence commutes with restriction to étale schemes. -/
  second {X Y : Sm} (g : Y ⟶ X) [Etale (SmoothOver.map g)] :
    (directEtaleComparison N k p X J).hom ≫ VR(prismaticPullback N p J g) =
      (raise A).map ((Λ).map (etaleRestrictionOver N k g)) ≫ (directEtaleComparison N k p Y J).hom

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence, clause c6, for the same pair. -/
structure DirectIdeal : Prop where
  /-- The two ideals have the same radical. -/
  radical : (Ideal.span {(p.val : A)} ⊔ G.I).radical = (Ideal.span {(p.val : A)} ⊔ G.J p.val).radical
  /-- The change of ideal is the only map which carries the unit of `LΛ_(p,I)` to that of
  `LΛ_(p,J_p)`. -/
  unit (K : DerivedCategory.Plus (ModuleCat.{u} A)) (t : (Λ).obj K ⟶ (Λ₁).obj K) :
    (primeCompletionUnitO G p).app ((ι).obj K) ≫ t = (cartierCompletionUnitO G p).app ((ι).obj K) ↔
      t = χ(K)
  /-- The first equivalence for `(p, J_p)` is the completion of `directFacToEt`. -/
  first (X : Sm) : (directEtaleCartierIso N k p X).hom = (Λ₁).map (directFacToEt X.structureMap N k)
  /-- On the image of `C_A^fac(X)` the second equivalence for `(p, J_p)` is the joint completion of strings
  of charts. -/
  second (X : Sm) : (raise A).map ((ι).map (directFacToEt X.structureMap N k) ≫
      (cartierCompletionUnitO G p).app ((ι).obj Et(X))) ≫
        (directEtaleComparisonCartier N k p X J).hom ≫
          VR((adamsAlphaB X.structureMap N k p J).hom) = strings(X)
  /-- This property determines the second equivalence for `(p, J_p)`, without reference to `(p, I)`. -/
  second_unique (X : Sm) (t : (raise A).obj ((Λ₁).obj Et(X)) ⟶ (restrictAdicRaised G).obj
      ((restrictBase J.prism p).obj (RGammaDelta (completedBP p J.normalization)
        (adamsOver p J.normalization (J.structureMap X.structureMap))))) :
    (raise A).map ((ι).map (directFacToEt X.structureMap N k) ≫
      (cartierCompletionUnitO G p).app ((ι).obj Et(X))) ≫ t ≫
        VR((adamsAlphaB X.structureMap N k p J).hom) = strings(X) →
      t = (directEtaleComparisonCartier N k p X J).hom
  /-- The change of ideal carries the first equivalence for `(p, I)` to that for `(p, J_p)`. -/
  first_change (X : Sm) : (directEtaleIso N k p X).hom ≫ χ(Et(X)) =
    χ(Fac(X)) ≫ (directEtaleCartierIso N k p X).hom
  /-- The change of ideal carries the second equivalence for `(p, I)` to that for `(p, J_p)`. -/
  second_change (X : Sm) : (raise A).map χ(Et(X)) ≫ (directEtaleComparisonCartier N k p X J).hom =
    (directEtaleComparison N k p X J).hom
  /-- The change of ideal carries the pullback on the uncompleted site to that for `(p, J_p)`. -/
  site_change {X Y : Sm} (g : Y ⟶ X) : directPullbackAt N k p g ≫ χ(Fac(Y)) =
    χ(Fac(X)) ≫ directPullbackAtCartier N k p g
  /-- The change of ideal carries the pullback of the étale hypersheaf to that for `(p, J_p)`. -/
  etale_change {X Y : Sm} (g : Y ⟶ X) : etalePullbackAt N k p g ≫ χ(Et(Y)) =
    χ(Et(X)) ≫ etalePullbackAtCartier N k p g
  /-- The first equivalence for `(p, J_p)` is natural for arbitrary maps. -/
  first_natural {X Y : Sm} (g : Y ⟶ X) :
    (directEtaleCartierIso N k p X).hom ≫ etalePullbackAtCartier N k p g =
      directPullbackAtCartier N k p g ≫ (directEtaleCartierIso N k p Y).hom
  /-- The second equivalence for `(p, J_p)` is natural for arbitrary maps. -/
  second_natural {X Y : Sm} (g : Y ⟶ X) :
    (directEtaleComparisonCartier N k p X J).hom ≫ VR(prismaticPullback N p J g) =
      (raise A).map (etalePullbackAtCartier N k p g) ≫ (directEtaleComparisonCartier N k p Y J).hom
  /-- Along étale maps the pullback on the uncompleted site is the completion of restriction. -/
  site_etale {X Y : Sm} (g : Y ⟶ X) [Etale (SmoothOver.map g)] :
    directPullbackAtCartier N k p g = (Λ₁).map (siteRestrictionOver N k g)
  /-- Along étale maps the pullback of the étale hypersheaf is the completion of restriction. -/
  etale_etale {X Y : Sm} (g : Y ⟶ X) [Etale (SmoothOver.map g)] :
    etalePullbackAtCartier N k p g = (Λ₁).map (etaleRestrictionOver N k g)

/-- Clauses c1 and c2 for the direct pair. -/
theorem directArrows : DirectArrows N k p J where
  first := directEtaleIso_hom N k p
  second X := directEtaleComparison_charts N k p X J
  second_unique X := directEtaleComparison_hom_unique N k p X J
  composite X := directEtaleComparison_factorial N k p X J

/-- Clause c3 for the direct pair. -/
theorem directNatural : DirectNatural N k p J where
  site_id _ := directPullbackAt_id N k p
  site_comp := directPullbackAt_comp N k p
  etale_id _ := etalePullbackAt_id N k p
  etale_comp := etalePullbackAt_comp N k p
  prismatic_id _ := prismaticPullback_id N p J
  prismatic_comp := prismaticPullback_comp N p J
  first := directEtaleIso_natural N k p
  second := directEtaleComparison_natural N k p J
  composite := siteComparison_direct_natural N k p J

/-- Clause c5 for the direct pair. -/
theorem directEtale : DirectEtale N k p J where
  before π _ := directFacToEt_restrict π _ N k
  site g _ := directPullbackAt_etale N k p g
  etale g _ := etalePullbackAt_etale N k p g
  first g _ := by
    rw [← etalePullbackAt_etale, ← directPullbackAt_etale]
    exact directEtaleIso_natural N k p g
  second g _ := by
    rw [← etalePullbackAt_etale]
    exact directEtaleComparison_natural N k p J g

/-- Clause c6 for the direct pair. -/
theorem directIdeal : DirectIdeal N k p J where
  radical := prime_radical_eq G p
  unit K t := ⟨completeAtChange_hom_unique G p K t, fun h => h ▸ completeAtChange_unit G p K⟩
  first := directEtaleCartierIso_hom N k p
  second X := directEtaleComparisonCartier_charts N k p X J
  second_unique X := directEtaleComparisonCartier_hom_unique N k p X J
  first_change := directEtaleIso_change N k p
  second_change X := directEtaleComparison_change N k p X J
  site_change := directPullbackAt_change N k p
  etale_change := etalePullbackAt_change N k p
  first_natural := directEtaleCartierIso_natural N k p
  second_natural := directEtaleComparisonCartier_natural N k p J
  site_etale g _ := directPullbackAtCartier_etale N k p g
  etale_etale g _ := etalePullbackAtCartier_etale N k p g

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206, clauses c1, c2, c3, c5 and c6, for the one pair
`(directEtaleIso, directEtaleComparison)`. The global prism is normalized and otherwise arbitrary, `p` is
any prime, and the statement holds for both choices of the algebra of fractions. The last two clauses
compare the second equivalences for two choices of fractions, at `(p, I)` and at `(p, J_p)`: with the same
prismatic cohomology they correspond under the canonical identification `fractionChange` of the complexes
`K_p(X)`. Multiplicativity (c4) is not included. -/
theorem directFamily :
    (∀ k : AllOrders.Choice, DirectArrows N k p J ∧ DirectNatural N k p J ∧ DirectEtale N k p J ∧
      DirectIdeal N k p J) ∧
    (∀ (k₁ k₂ : AllOrders.Choice) (X : Sm),
      (directEtaleComparison N k₁ p X J).hom ≫
          (restrictAdicRaised G).map (canonicalAlpha X.structureMap N k₂ p J).hom =
        (raise A).map (directEtaleIso N k₁ p X).inv ≫ (raisedSiteIso X.structureMap N k₁ p).hom ≫
          (restrictAdicRaised G).map (fractionChange X.structureMap N p J k₁ k₂).hom) ∧
    ∀ (k₁ k₂ : AllOrders.Choice) (X : Sm),
      (directEtaleComparisonCartier N k₁ p X J).hom ≫
          (restrictAdicRaised G).map (canonicalAlpha X.structureMap N k₂ p J).hom =
        (raise A).map (directEtaleCartierIso N k₁ p X).inv ≫
          ((raise A).map (completedSiteCartierIso X.structureMap N k₁ p).hom ≫
            (restrictRaise (algebraMap A (AdicCompletion G.I A))).hom.app (Kp X.structureMap N k₁ p)) ≫
              (restrictAdicRaised G).map (fractionChange X.structureMap N p J k₁ k₂).hom :=
  ⟨fun k => ⟨directArrows N k p J, directNatural N k p J, directEtale N k p J, directIdeal N k p J⟩,
    fun k₁ k₂ X => directEtaleComparison_fractions N p X J k₁ k₂,
    fun k₁ k₂ X => directEtaleComparisonCartier_fractions N p X J k₁ k₂⟩

end Masullo.ADIV.CompletedEtaleComparison
