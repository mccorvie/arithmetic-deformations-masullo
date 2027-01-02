module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteNaturality_Etale

/-!
# The direct pullback along étale maps

Paper: Complete Theorem II.3.7.1.4, pp. 205–206, compatibility with restriction to étale schemes.

The pullback `directPullbackAt` is defined on the completed cohomology by composition of smooth tests,
through the comparison `universalWitness` chosen for all diagrams of rings. Here `π : Y ⟶ X` is étale.
The naturality of `universalWitness` along the restriction of charts `restrictChart π` shows that the
automorphism `witnessDefect` commutes with the restriction `siteRestriction` of the uncompleted site
(`witnessDefect_restrict`). Hence `directToSite` carries composition of smooth tests to
`siteRestriction` before completion (`directToSite_siteRestriction`), and `directPullbackAt` is the
completion of `siteRestriction` (`directPullbackAt_etaleMap`, `directPullbackAt_etale`).

The first equivalence `directEtaleIso` is the completion of one map `directFacToEt` from `C_A^fac(X)`
to `C_A^et(X)`, given by the formula of `facToEt` with `universalWitness` in place of the other choice.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements UncompletedSiteCompletion PrimewiseComparisonUncompleted
attribute [local instance] HasDerivedCategory.standard

universe u

section Paste

variable {C D : Type*} [Category* C] [Category* D]

-- Pass from one map of tests to the other through the automorphisms `d` and `d'`.
private theorem defect_square {T T' S S' : C} {t : T ⟶ S} {t' : T' ⟶ S'} {d : S ⟶ S} {d' : S' ⟶ S'}
    {r : S ⟶ S'} {q : T ⟶ T'} (h : t ≫ r = q ≫ t') (hd : d ≫ r = r ≫ d') :
    (t ≫ d) ≫ r = q ≫ t' ≫ d' := by
  rw [Category.assoc, hd, ← Category.assoc, h, Category.assoc]

private theorem defect_cancel {S S' E E' : C} (d : S ≅ S) (d' : S' ≅ S') {r : S ⟶ S'} {m m₀ : S ⟶ E}
    {m' m₀' : S' ⟶ E'} {e : E ⟶ E'} (hd : d.hom ≫ r = r ≫ d'.hom) (h : d.hom ≫ m = m₀)
    (h' : d'.hom ≫ m' = m₀') (h₀ : m₀ ≫ e = r ≫ m₀') : m ≫ e = r ≫ m' := by
  rw [← cancel_epi d.hom, ← Category.assoc, h, h₀, ← h', ← Category.assoc, ← Category.assoc, hd]

private theorem map_square (P : C ⥤ D) {X Y X' Y' : C} {a : X ⟶ Y} {a' : X' ⟶ Y'} {r : X ⟶ X'}
    {s : Y ⟶ Y'} (h : a ≫ s = r ≫ a') : P.map a ≫ P.map s = P.map r ≫ P.map a' := by
  rw [← P.map_comp, h, P.map_comp]

end Paste

section Witness

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (N : AllOrders.Normalized G) (k : AllOrders.Choice)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159, with the restriction maps of Theorem II.3.7.1.4,
p. 205. For `π : Y ⟶ X` étale the comparison `universalWitness` commutes with restriction of charts:
on the site it is `siteRestriction`, and on the derived limits of the Čech–Alexander complexes it is
restriction along `restrictChart π`. -/
theorem universalWitness_restrict :
    (universalWitness N k f).hom ≫ (limitPullback A (restrictChart π f)).app (cechDiagram f N k) ≫
        (derivedLimit A (Chart (π ≫ f))).map (DerivedCategory.Plus.Q.map
          (cechPull (restrictChart π f) (levelFunctorIso N k π f))) =
      siteRestriction π f N k ≫ (universalWitness N k (π ≫ f)).hom :=
  universalComparison_reindex (restrictChart π f) (levelFunctorIso N k π f)
    (levelFunctor_surjectivePrecision f N k) (levelFunctor_surjectivePrecision (π ≫ f) N k)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The automorphism `witnessDefect` of `C_A^fac`
commutes with étale restriction, before completion. -/
theorem witnessDefect_restrict :
    (witnessDefect N k f).hom ≫ siteRestriction π f N k =
      siteRestriction π f N k ≫ (witnessDefect N k (π ≫ f)).hom := by
  obtain ⟨r, hr, -, -⟩ := exists_presentationRestriction (D := levelFunctor f N k)
    (D' := levelFunctor (π ≫ f) N k) (restrictChart π f) (levelFunctorIso N k π f)
  exact (congrArg ((witnessDefect N k f).hom ≫ ·) hr).symm.trans
    (((witnessDefect_spec N k).2 f (π ≫ f) r).trans
      (congrArg (· ≫ (witnessDefect N k (π ≫ f)).hom) hr))

end Witness

section Map

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (N : AllOrders.Normalized G) (k : AllOrders.Choice)

/-- Paper: Complete §II.2.3.1, p. 164, and Theorem II.3.7.1.4, p. 205. The map
`C_A^fac(X) → C_A^et(X)` before completion, by the formula of `facToEt` with the comparison
`universalWitness` chosen for all diagrams of rings. -/
@[expose] def directFacToEt : siteCohomology f N k ⟶ etaleCohomology f N k :=
  haveI := etaleToPresentations_isIso f N k
  (universalWitness N k f).hom ≫
    (derivedLimit A (Chart f)).map (DerivedCategory.Plus.Q.map (chartsToDerivedSections f N k)) ≫
      inv (etaleToPresentations f N k)

/-- The maps `directFacToEt` and `facToEt` differ by the automorphism `witnessDefect`. -/
theorem witnessDefect_directFacToEt :
    (witnessDefect N k f).hom ≫ directFacToEt f N k = facToEt f N k := by
  refine (Category.assoc _ _ _).trans (congrArg ((siteWitness N k f).hom ≫ ·) ?_)
  exact (universalWitness N k f).inv_hom_id_assoc _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The map `directFacToEt` commutes with étale
restriction, before completion. -/
theorem directFacToEt_restrict :
    directFacToEt f N k ≫ etaleRestriction π f N k =
      siteRestriction π f N k ≫ directFacToEt (π ≫ f) N k :=
  defect_cancel (witnessDefect N k f) (witnessDefect N k (π ≫ f)) (witnessDefect_restrict π f N k)
    (witnessDefect_directFacToEt f N k) (witnessDefect_directFacToEt (π ≫ f) N k)
    (facToEt_restrict π f N k)

end Map

section Tests

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))))
  {Y : Scheme.{u}} (π : Y ⟶ X.scheme) [Etale π]

attribute [local instance] SmoothOver.smooth

local notation "Λ" => completeAtPrime G p

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. On the smooth tests of `X` the map `directFacToEt` is
the map from smooth tests to the étale hypersheaf, before completion. -/
theorem directToSite_directFacToEt :
    directToSite N k X ≫ directFacToEt X.structureMap N k = testsToEtale N k X := by
  rw [← testsToSite_witnessDefect, Category.assoc, witnessDefect_directFacToEt, testsToSite_facToEt]

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10). The first equivalence
`directEtaleIso` is the derived `(p, I)`-completion of the map `directFacToEt`. -/
theorem directEtaleIso_hom :
    (directEtaleIso N k p X).hom = (Λ).map (directFacToEt X.structureMap N k) := by
  have h₀ := completeAtPrime_directToSite_isIso N k p X
  refine h₀.epi_of_iso.left_cancellation _ _ ((directEtaleIso_tests N k p X).trans ?_)
  exact (congrArg (Λ).map (directToSite_directFacToEt N k X)).symm.trans ((Λ).map_comp _ _)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. For `π : Y ⟶ X` étale, composition of smooth tests
with `π` induces the restriction `siteRestriction` of the uncompleted site under `directToSite`,
before completion. -/
theorem directToSite_siteRestriction :
    directToSite N k X ≫ siteRestriction π X.structureMap N k =
      (testRestriction (etaleMap X π)).app (beforeCompletion N k) ≫
        directToSite N k (etaleSource X π) := by
  have h := defect_square (testsToSite_siteRestriction N k X π)
    (witnessDefect_restrict π X.structureMap N k)
  refine (congrArg (· ≫ _) (testsToSite_witnessDefect N k X)).symm.trans (h.trans ?_)
  exact congrArg (_ ≫ ·) (testsToSite_witnessDefect N k (etaleSource X π))

end Tests

end Masullo.ADIV.CompletedEtaleComparison
