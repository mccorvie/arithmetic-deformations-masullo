module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasLevelsNaturality
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteNaturality_Etale

/-!
# Étale restriction of the explicit comparisons

Paper: Complete Theorem II.3.7.1.4, pp. 205–206: the equivalences are compatible with restriction to
étale schemes. Let `π : U ⟶ X` be étale. The explicit map `viaLevels` commutes with the restriction
maps of `C_A^fac` and `C_A^et` before completion (`viaLevels_restrict`). Along `π` the pullback
`directPullbackAt`, which is defined by smooth tests, is the completion of the restriction map of the
uncompleted site (`directPullbackAt_etaleMap`). So the naturality of `levelsEtaleIso` and
`levelsEtaleComparison` for maps of smooth schemes specializes to the restriction maps of the small
étale sites.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.LevelsNaturality

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.CompletedFunctoriality
open Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison PrimewiseComparisonUncompleted UncompletedSiteCompletion
open CompletedEtaleComparison

universe u

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
attribute [local instance] SmoothOver.smooth

section Paste

variable {T : Type*} [Category* T]

-- Cancel an automorphism which commutes with restriction.
private theorem cancel_defect {S S' E E' : T} (d : S ≅ S) (d' : S' ≅ S') {v : S ⟶ E} {v' : S' ⟶ E'}
    {φ : S ⟶ E} {φ' : S' ⟶ E'} {s : S ⟶ S'} {r : E ⟶ E'} (h : d.hom ≫ v = φ) (h' : d'.hom ≫ v' = φ')
    (hd : d.hom ≫ s = s ≫ d'.hom) (hφ : φ ≫ r = s ≫ φ') : v ≫ r = s ≫ v' := by
  rw [← cancel_epi d.hom, ← Category.assoc, h, hφ, ← h', reassoc_of% hd]

private theorem paste_defect {K K' S S' : T} (d : S ≅ S) (d' : S' ≅ S') {t : K ⟶ S} {t' : K' ⟶ S'}
    {σ : K ⟶ S} {σ' : K' ⟶ S'} {s : S ⟶ S'} {q : K ⟶ K'} (h : t ≫ d.hom = σ) (h' : t' ≫ d'.hom = σ')
    (hd : d.hom ≫ s = s ≫ d'.hom) (ht : t ≫ s = q ≫ t') : σ ≫ s = q ≫ σ' := by
  rw [← h, Category.assoc, hd, reassoc_of% ht, h']

private theorem defect_follow {S P E R : T} (c e : S ≅ P) {a : P ⟶ R} {b : R ⟶ E} {φ : S ⟶ E}
    (h : (c.hom ≫ a) ≫ b = φ) : (c ≪≫ e.symm).hom ≫ e.hom ≫ a ≫ b = φ := by
  rw [← h]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

private theorem defect_precede {S P L K : T} (c e : S ≅ P) {l : L ⟶ K} {r : K ⟶ P} :
    (l ≫ r ≫ c.inv) ≫ (c ≪≫ e.symm).hom = l ≫ r ≫ e.inv := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

end Paste

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes)
  (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))) {U : Scheme.{u}} (π : U ⟶ X.scheme) [Etale π]

local notation "Λ" => completeAtPrime G p

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. Before completion the explicit map `viaLevels`
from `C_A^fac` to `C_A^et` commutes with restriction along an étale map. -/
theorem viaLevels_restrict :
    viaLevels N k X ≫ etaleRestriction π X.structureMap N k =
      siteRestriction π X.structureMap N k ≫ viaLevels N k (etaleSource X π) :=
  cancel_defect (EtaleNorm.siteDefect X.structureMap N k)
    (EtaleNorm.siteDefect (π ≫ X.structureMap) N k)
    (defect_follow _ _ (EtaleNorm.facToEt_affine X.structureMap N k))
    (defect_follow _ _ (EtaleNorm.facToEt_affine (π ≫ X.structureMap) N k))
    (EtaleNorm.siteDefect_restrict π X.structureMap N k) (facToEt_restrict π X.structureMap N k)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The map `stringsToSite` from the smooth tests commutes
with restriction along an étale map, before completion. -/
theorem stringsToSite_restrict :
    stringsToSite N k X ≫ siteRestriction π X.structureMap N k =
      (testRestriction (etaleMap X π)).app (beforeCompletion N k) ≫
        stringsToSite N k (etaleSource X π) :=
  paste_defect (EtaleNorm.siteDefect X.structureMap N k)
    (EtaleNorm.siteDefect (π ≫ X.structureMap) N k) (defect_precede _ _) (defect_precede _ _)
    (EtaleNorm.siteDefect_restrict π X.structureMap N k) (testsToSite_siteRestriction N k X π)

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. Along an étale map the pullback
`directPullbackAt`, defined by composition of smooth tests, is the completion of the restriction map
of the uncompleted site. -/
theorem directPullbackAt_etaleMap : directPullbackAt N k p (etaleMap X π) =
    (Λ).map (siteRestriction π X.structureMap N k) :=
  (directPullbackAt_strings_unique N k p (etaleMap X π) _ (((Λ).map_comp _ _).symm.trans
    ((congrArg (Λ).map (stringsToSite_restrict N k X π)).trans ((Λ).map_comp _ _)))).symm

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206, Equation (II.3.7.1.10). The first equivalence
`levelsEtaleIso` is compatible with restriction to étale schemes. -/
theorem levelsEtaleIso_restrict :
    (levelsEtaleIso N k p X).hom ≫ (Λ).map (etaleRestriction π X.structureMap N k) =
      (Λ).map (siteRestriction π X.structureMap N k) ≫
        (levelsEtaleIso N k p (etaleSource X π)).hom :=
  ((Λ).map_comp _ _).symm.trans ((congrArg (Λ).map (viaLevels_restrict N k X π)).trans
    ((Λ).map_comp _ _))

variable [Fact p.val.Prime] (J : JointCompletion N)

local notation "V" => restrictAdicRaised G
local notation "Rs" => restrictBase (JointCompletion.prism J) p

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206, Equation (II.3.7.1.10). The second equivalence
`levelsEtaleComparison` is compatible with restriction to étale schemes. -/
theorem levelsEtaleComparison_restrict :
    (levelsEtaleComparison N k p X J).hom ≫
        (V).map ((Rs).map (prismaticPullback N p J (etaleMap X π))) =
      (raise A).map ((Λ).map (etaleRestriction π X.structureMap N k)) ≫
        (levelsEtaleComparison N k p (etaleSource X π) J).hom :=
  (levelsEtaleComparison_natural N k p J (etaleMap X π)).trans
    (congrArg (fun t => (raise A).map t ≫ (levelsEtaleComparison N k p (etaleSource X π) J).hom)
      (etalePullbackAt_etaleMap N k p X π))

end Masullo.ADIV.CompletedSiteAlgebras.LevelsNaturality
