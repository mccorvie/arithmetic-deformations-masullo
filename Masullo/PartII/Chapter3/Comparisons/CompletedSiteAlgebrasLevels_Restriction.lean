module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasLevels_Arrow
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Naturality
import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Restriction

/-!
# Étale restriction of the comparisons through strings

Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206: the equivalences are
compatible with restriction to étale schemes. Let `π : Y ⟶ X` be étale. The map
`viaLevels : C_A^fac ⟶ C_A^et` commutes with the restriction maps along `π`. Hence so do its
completions at `(p, I)` and `(p, J_p)` and the two comparisons of the completed étale site with
prismatic cohomology. For the identification `etaleAffineIso` with the étale algebra this is
`etaleAffineIso_restrict`.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.ViaLevels

open AlgebraicGeometry CategoryTheory
open Masullo.PartII.Chapter2 CompletedSupplements PrimeComparison
open UncompletedSiteCompletion UncompletedProper Masullo.PartII.Chapter3.EtaleRestriction
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct
open PrimewiseComparisonUncompleted.AdamsPullback
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimeComparison.Prismatic
open CompletedEtaleComparison

universe u

attribute [local instance] HasDerivedCategory.standard

section General
variable {C D : Type*} [Category* C] [Category* D]

private theorem cancel_defect {S S' E E' : C} {s : S ≅ S} {s' : S' ⟶ S'} {v : S ⟶ E} {v' : S' ⟶ E'}
    {c : S ⟶ E} {c' : S' ⟶ E'} {r : S ⟶ S'} {t : E ⟶ E'} (h : s.hom ≫ v = c) (h' : s' ≫ v' = c')
    (hs : s.hom ≫ r = r ≫ s') (hc : c ≫ t = r ≫ c') : v ≫ t = r ≫ v' := by
  rw [← cancel_epi s.hom, ← Category.assoc, h, hc, ← h', ← Category.assoc, ← Category.assoc, hs]

private theorem map_square (P : C ⥤ D) {X Y X' Y' : C} {a : X ⟶ Y} {a' : X' ⟶ Y'} {r : X ⟶ X'}
    {s : Y ⟶ Y'} (h : a ≫ s = r ≫ a') : P.map a ≫ P.map s = P.map r ≫ P.map a' := by
  rw [← P.map_comp, h, P.map_comp]

private theorem inverse_square {X Y X' Y' : C} (a : X ≅ Y) (a' : X' ≅ Y') {r : X ⟶ X'}
    {s : Y ⟶ Y'} (h : a.hom ≫ s = r ≫ a'.hom) : a.inv ≫ r = s ≫ a'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem paste {X Y Z X' Y' Z' : C} {a : X ⟶ Y} {c : Y ⟶ Z} {a' : X' ⟶ Y'} {c' : Y' ⟶ Z'}
    {r : X ⟶ X'} {s : Y ⟶ Y'} {t : Z ⟶ Z'} (h : a ≫ s = r ≫ a') (h' : c ≫ t = s ≫ c') :
    (a ≫ c) ≫ t = r ≫ a' ≫ c' := by
  rw [Category.assoc, h', ← Category.assoc, h, Category.assoc]

end General

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}} (π : Y ⟶ X)
  [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N) [Smooth f]

local notation "Ra" => raise A
local notation "Λ" => completeAtPrime G p
local notation "ΛJ" => completeAtCartier G p

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The map `C_A^fac → C_A^et` through strings of
charts commutes with étale restriction. -/
theorem viaLevels_restrict :
    viaLevels f N k ≫ etaleRestriction π f N k =
      siteRestriction π f N k ≫ viaLevels (π ≫ f) N k :=
  cancel_defect (siteDefect_viaLevels f N k) (siteDefect_viaLevels (π ≫ f) N k)
    (EtaleNorm.siteDefect_restrict π f N k) (facToEt_restrict π f N k)

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The first equivalence through strings commutes
with étale restriction. -/
theorem levelsIso_restrict :
    (levelsIso f N k p).hom ≫ (Λ).map (etaleRestriction π f N k) =
      (Λ).map (siteRestriction π f N k) ≫ (levelsIso (π ≫ f) N k p).hom :=
  map_square (Λ) (viaLevels_restrict π f N k)

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The first equivalence through strings for
`(p, J_p)` commutes with étale restriction. -/
theorem levelsCartierIso_restrict :
    (levelsCartierIso f N k p).hom ≫ (ΛJ).map (etaleRestriction π f N k) =
      (ΛJ).map (siteRestriction π f N k) ≫ (levelsCartierIso (π ≫ f) N k p).hom :=
  map_square (ΛJ) (viaLevels_restrict π f N k)

variable [Fact p.val.Prime]

local notation "V" => restrictAdicRaised G
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "d" => deltaPullback (completedBP p (JointCompletion.normalization J))
  (overMap π f N p J)

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The second equivalence through strings commutes
with étale restriction and the geometric pullback of prismatic cohomology. -/
theorem levelsEtaleComparison_restrict :
    (levelsEtaleComparison f N k p J).hom ≫ (V).map ((Rs).map d) =
      (Ra).map ((Λ).map (etaleRestriction π f N k)) ≫
        (levelsEtaleComparison (π ≫ f) N k p J).hom :=
  paste (map_square (Ra) (inverse_square (levelsIso f N k p) (levelsIso (π ≫ f) N k p)
    (levelsIso_restrict π f N k p))) (siteComparison_restrict π f N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The second equivalence through strings for
`(p, J_p)` commutes with étale restriction and the geometric pullback of prismatic cohomology. -/
theorem levelsEtaleComparisonCartier_restrict :
    (levelsEtaleComparisonCartier f N k p J).hom ≫ (V).map ((Rs).map d) =
      (Ra).map ((ΛJ).map (etaleRestriction π f N k)) ≫
        (levelsEtaleComparisonCartier (π ≫ f) N k p J).hom :=
  paste (map_square (Ra) (inverse_square (levelsCartierIso f N k p)
    (levelsCartierIso (π ≫ f) N k p) (levelsCartierIso_restrict π f N k p)))
    (siteComparisonCartier_restrict π f N k p J)

end Masullo.ADIV.CompletedSiteAlgebras.ViaLevels
