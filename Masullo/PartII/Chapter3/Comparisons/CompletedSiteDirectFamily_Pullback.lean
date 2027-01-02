module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteDirectFamily_Etale

/-!
# Functoriality of the direct pullback and its value on étale maps

Paper: Complete Theorem II.3.7.1.4, pp. 205–206, Equation (II.3.7.1.10). The pullback
`directPullbackAt` on `LΛ_(p,I) C_A^fac` along arbitrary maps of smooth `A₀`-schemes respects
identities and composition. For an étale map it is the derived completion of the restriction
`siteRestriction` of the uncompleted site, and the pullback `etalePullbackAt` is that of
`etaleRestriction`. We record both facts for a map `etaleMap X π` out of a scheme étale over `X`, and for
every morphism `g : Y ⟶ X` of smooth `A₀`-schemes whose underlying map is étale. In the latter case the
structure map of `Y` is only propositionally equal to the composite `Y ⟶ X ⟶ Spec A₀`, and the
identification of the cohomology along this equation appears in `siteRestrictionOver` and
`etaleRestrictionOver`.

The squares of `directEtaleIso` and `directEtaleComparison` for these restriction maps follow.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements PrimeComparison UncompletedSiteCompletion PrimewiseComparisonUncompleted
open Masullo.ADIV.PrimeComparison.Prismatic PrimewiseComparisonUncompleted.AdamsPullback
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
attribute [local instance] SmoothOver.smooth

universe u

section Laws

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes)
  {X Y Z : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))}

local notation "Λ" => completeAtPrime G p

/-- The pullback `directPullbackAt` is the only map induced by composition of smooth tests. -/
theorem directPullbackAt_unique (g : Y ⟶ X)
    (t : (Λ).obj (siteCohomology X.structureMap N k) ⟶ (Λ).obj (siteCohomology Y.structureMap N k))
    (ht : (Λ).map (directToSite N k X) ≫ t =
      (Λ).map ((testRestriction g).app (beforeCompletion N k)) ≫ (Λ).map (directToSite N k Y)) :
    t = directPullbackAt N k p g := by
  have := completeAtPrime_directToSite_isIso N k p X
  exact (cancel_epi _).mp (ht.trans (directPullbackAt_tests N k p g).symm)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The pullback `directPullbackAt` along the identity is
the identity. -/
theorem directPullbackAt_id : directPullbackAt N k p (𝟙 X) = 𝟙 _ := by
  refine (directPullbackAt_unique N k p (𝟙 X) (𝟙 _) ?_).symm
  rw [testRestriction_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The pullback `directPullbackAt` along a composite is the
composite of the pullbacks. -/
theorem directPullbackAt_comp (g : Z ⟶ Y) (h : Y ⟶ X) :
    directPullbackAt N k p (g ≫ h) = directPullbackAt N k p h ≫ directPullbackAt N k p g := by
  refine (directPullbackAt_unique N k p (g ≫ h) _ ?_).symm
  rw [testRestriction_comp, Functor.map_comp, ← Category.assoc, directPullbackAt_tests,
    Category.assoc, directPullbackAt_tests, Category.assoc]

end Laws

section Etale

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))))
  {Y : Scheme.{u}} (π : Y ⟶ X.scheme) [Etale π]

local notation "Λ" => completeAtPrime G p

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Along an étale map the pullback `directPullbackAt` is
the derived completion of the restriction `siteRestriction` of the uncompleted site. -/
theorem directPullbackAt_etaleMap : directPullbackAt N k p (etaleMap X π) =
    (Λ).map (siteRestriction π X.structureMap N k) :=
  (directPullbackAt_unique N k p (etaleMap X π) _ (((Λ).map_comp _ _).symm.trans
    ((congrArg (Λ).map (directToSite_siteRestriction N k X π)).trans ((Λ).map_comp _ _)))).symm

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The first equivalence `directEtaleIso` commutes with the
restrictions of the two sites along an étale map. -/
theorem directEtaleIso_restrict :
    (directEtaleIso N k p X).hom ≫ (Λ).map (etaleRestriction π X.structureMap N k) =
      (Λ).map (siteRestriction π X.structureMap N k) ≫
        (directEtaleIso N k p (etaleSource X π)).hom := by
  rw [← etalePullbackAt_etaleMap, ← directPullbackAt_etaleMap]
  exact directEtaleIso_natural N k p (etaleMap X π)

variable [Fact p.val.Prime] (J : JointCompletion N)

local notation "V" => restrictAdicRaised G
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "d" => deltaPullback (completedBP p (JointCompletion.normalization J))
  (overMap π (SmoothOver.structureMap X) N p J)

/-- For an étale map the geometric pullback `prismaticPullback` is the one used for étale
restriction. -/
theorem prismaticPullback_etaleMap : prismaticPullback N p J (etaleMap X π) = d := rfl

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The second equivalence `directEtaleComparison`
commutes with restriction to étale schemes: with `etaleRestriction` on the étale cohomology and the
geometric pullback on prismatic cohomology. -/
theorem directEtaleComparison_restrict :
    (directEtaleComparison N k p X J).hom ≫ (V).map ((Rs).map d) =
      (raise A).map ((Λ).map (etaleRestriction π X.structureMap N k)) ≫
        (directEtaleComparison N k p (etaleSource X π) J).hom :=
  (directEtaleComparison_natural N k p J (etaleMap X π)).trans (congrArg (· ≫ _)
    (congrArg (raise A).map (etalePullbackAt_etaleMap N k p X π)))

end Etale

section Over

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes)
  {X Y : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))} (g : Y ⟶ X) [Etale (SmoothOver.map g)]

local notation "Λ" => completeAtPrime G p

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The restriction `siteRestriction` of the uncompleted
site along a morphism `g : Y ⟶ X` of smooth `A₀`-schemes whose underlying map is étale. -/
@[expose] def siteRestrictionOver :
    siteCohomology X.structureMap N k ⟶ siteCohomology Y.structureMap N k :=
  siteRestriction (SmoothOver.map g) X.structureMap N k ≫
    eqToHom (congrArg (fun f => siteCohomology f N k) (SmoothOver.map_structureMap g))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The restriction `etaleRestriction` of the étale
hypersheaf along a morphism `g : Y ⟶ X` of smooth `A₀`-schemes whose underlying map is étale. -/
@[expose] def etaleRestrictionOver :
    etaleCohomology X.structureMap N k ⟶ etaleCohomology Y.structureMap N k :=
  etaleRestriction (SmoothOver.map g) X.structureMap N k ≫
    eqToHom (congrArg (fun f => etaleCohomology f N k) (SmoothOver.map_structureMap g))

-- Replace the structure map of the source by the composite with the structure map of `X`.
private theorem over_source {W : Scheme.{u}} (π : W ⟶ X.scheme) [Etale π]
    (f : W ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (hf : Smooth f) (w : π ≫ X.structureMap = f) :
    let Y' : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))) := ⟨Over.mk f, hf⟩
    let g' : Y' ⟶ X := ObjectProperty.homMk (Over.homMk π w)
    directPullbackAt N k p g' = (Λ).map (siteRestriction π X.structureMap N k ≫
        eqToHom (congrArg (fun f => siteCohomology f N k) w)) ∧
      etalePullbackAt N k p g' = (Λ).map (etaleRestriction π X.structureMap N k ≫
        eqToHom (congrArg (fun f => etaleCohomology f N k) w)) := by
  subst w
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id]
  exact ⟨directPullbackAt_etaleMap N k p X π, etalePullbackAt_etaleMap N k p X π⟩

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. For every morphism `g : Y ⟶ X` of smooth `A₀`-schemes
whose underlying map is étale, the pullback `directPullbackAt` is the derived completion of the
restriction of the uncompleted site. -/
theorem directPullbackAt_etale :
    directPullbackAt N k p g = (Λ).map (siteRestrictionOver N k g) :=
  (over_source N k p (SmoothOver.map g) Y.structureMap Y.smooth (SmoothOver.map_structureMap g)).1

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. For every morphism `g : Y ⟶ X` of smooth `A₀`-schemes
whose underlying map is étale, the pullback `etalePullbackAt` is the derived completion of the
restriction of the étale hypersheaf. -/
theorem etalePullbackAt_etale :
    etalePullbackAt N k p g = (Λ).map (etaleRestrictionOver N k g) :=
  (over_source N k p (SmoothOver.map g) Y.structureMap Y.smooth (SmoothOver.map_structureMap g)).2

end Over

end Masullo.ADIV.CompletedEtaleComparison
