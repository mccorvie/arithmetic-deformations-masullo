module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Completion
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_EtaleRings
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Pull
import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Restriction

/-!
# Étale restriction of the comparison with the étale algebra

Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206, and Equation (II.3.1.1.11),
p. 168. Let `π : Y ⟶ X` be étale. The cosimplicial algebra of `X` restricts to the one of `Y`
(`etaleAlgebraRestriction`), and the map `etaleFromSite` from the factorial site commutes with
restriction (`etaleFromSite_restrict`). Hence the isomorphisms `etaleAlgebraIso` and
`etaleAffineIso` between the completion of `C_A^et` and the underlying complex of the étale algebra
both commute with the restriction map `etaleRestriction` of `C_A^et`.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter2 StringCobar CompletedSupplements PrimeComparison
open UncompletedSiteCompletion UncompletedProper Masullo.PartII.Chapter3.EtaleRestriction
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct

universe u

attribute [local instance] HasDerivedCategory.standard

section General
variable {D : Type*} [Category* D]

private theorem paste_from {S S' O O' E E' F F' : D} {a : S ⟶ O} {b : O ⟶ E} {c : E ⟶ F}
    {a' : S' ⟶ O'} {b' : O' ⟶ E'} {c' : E' ⟶ F'} {s : S ⟶ S'} {o : O ⟶ O'} {e : E ⟶ E'}
    {r : F ⟶ F'} (h₁ : a ≫ o = s ≫ a') (h₂ : b ≫ e = o ≫ b') (h₃ : c ≫ r = e ≫ c') :
    (a ≫ b ≫ c) ≫ r = s ≫ a' ≫ b' ≫ c' := by
  simp only [Category.assoc]
  rw [h₃, reassoc_of% h₂, reassoc_of% h₁]

private theorem paste_iso {S S' K K' F F' : D} {u : S ⟶ K} {u' : S' ⟶ K'} {w : S ⟶ F}
    {w' : S' ⟶ F'} {d : S ⟶ S} {d' : S' ⟶ S'} {s : S ⟶ S'} {r : K ⟶ K'} {t : F ⟶ F'} {e : K ⟶ F}
    {e' : K' ⟶ F'} (h₁ : u ≫ r = s ≫ u') (h₂ : u ≫ e = d ≫ w) (h₃ : u' ≫ e' = d' ≫ w')
    (h₄ : d ≫ s = s ≫ d') (h₅ : w ≫ t = s ≫ w') : u ≫ r ≫ e' = u ≫ e ≫ t := by
  rw [reassoc_of% h₁, h₃, reassoc_of% h₂, h₅, reassoc_of% h₄]

end General

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}} (π : Y ⟶ X)
  [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N) [Smooth f]

local notation "v₁" => Functor.prod (restrictChart π f) (𝟭 SimplexCategory)
local notation "B" => CompletedBase J.prism p
local notation "TC" => total B
local notation "Rs" => restrictBase J.prism p
local notation "V" => restrictAdicRaised G
local notation "Ra" => raise A
local notation "Λ" => completeAtPrime G p
local notation "ι" => DerivedCategory.Plus.ι
local notation "St" => stringTotal A
local notation "η(" M ")" => NatTrans.app (primeCompletionUnitO G p)
  (Functor.obj DerivedCategory.Plus.ι M)

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (setup). Restriction along an étale map of the
cosimplicial commutative algebras over `B` of the completed étale sites. -/
@[expose] def etaleAlgebraRestriction :
    etaleSiteAlgebra f N k p J ⟶ etaleSiteAlgebra (π ≫ f) N k p J :=
  replacementPull v₁ (jointPull v₁ (etaleRingsRestriction π f N k) N p J)

/-- Restriction of the underlying complexes of the étale algebras, in the original scalars. -/
@[expose] def etaleTotalRestriction :
    (V).obj ((Rs).obj ((TC).obj (etaleSiteAlgebra f N k p J))) ⟶
      (V).obj ((Rs).obj ((TC).obj (etaleSiteAlgebra (π ≫ f) N k p J))) :=
  (V).map ((Rs).map ((TC).map (etaleAlgebraRestriction π f N k p J)))

/-- The completion of cochains with values in the étale rings commutes with étale restriction. -/
theorem stringsToAlgebra_restrict :
    stringsToAlgebra f N k p J ≫ etaleTotalRestriction π f N k p J =
      (St).map (stringPull v₁ (etaleModulesRestriction π f N k)) ≫
        stringsToAlgebra (π ≫ f) N k p J :=
  jointCompletion_pull v₁ (etaleRingsRestriction π f N k) N p J

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The map from the cohomology of the factorial
site to the étale algebra commutes with étale restriction. -/
theorem etaleFromSite_restrict :
    etaleFromSite f N k p J ≫ etaleTotalRestriction π f N k p J =
      (Ra).map ((ι).map (siteRestriction π f N k)) ≫ etaleFromSite (π ≫ f) N k p J :=
  paste_from (siteStrings_restrict π f N k)
    (stringMap_pull v₁ (origRestriction π f N k) (etaleModulesRestriction π f N k)
      (etaleModuleUnit f N k) (etaleModuleUnit (π ≫ f) N k) (etaleModuleUnit_restrict π f N k))
    (stringsToAlgebra_restrict π f N k p J)

/-- Restriction of the derived completion of `C_A^et` along an étale map. -/
@[expose] def completionRestriction :
    (Ra).obj ((Λ).obj (etaleCohomology f N k)) ⟶ (Ra).obj ((Λ).obj (etaleCohomology (π ≫ f) N k)) :=
  (Ra).map ((Λ).map (etaleRestriction π f N k))

/-- The map from the factorial site to the completion of `C_A^et` commutes with étale
restriction. -/
theorem facToEt_completion_restrict :
    (Ra).map ((ι).map (facToEt f N k) ≫ η(etaleCohomology f N k)) ≫
        completionRestriction π f N k p =
      (Ra).map ((ι).map (siteRestriction π f N k)) ≫
        (Ra).map ((ι).map (facToEt (π ≫ f) N k) ≫ η(etaleCohomology (π ≫ f) N k)) := by
  refine ((Ra).map_comp _ _).symm.trans ((congrArg (Ra).map ?_).trans ((Ra).map_comp _ _))
  have h₁ := (primeCompletionUnitO G p).naturality ((ι).map (etaleRestriction π f N k))
  have h₂ := ((ι).map_comp _ _).symm.trans
    ((congrArg (ι).map (facToEt_restrict π f N k)).trans ((ι).map_comp _ _))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁.symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _))

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206, and Equation (II.3.1.1.11), p. 168. The
isomorphism `etaleAlgebraIso`, normalized on the factorial site, commutes with étale
restriction. -/
theorem etaleAlgebraIso_restrict :
    completionRestriction π f N k p ≫ (etaleAlgebraIso (π ≫ f) N k p J).hom =
      (etaleAlgebraIso f N k p J).hom ≫ etaleTotalRestriction π f N k p J :=
  (etale_universal f N k p (etaleSiteAlgebra_complete (π ≫ f) N k p J)).injective
    (paste_iso (facToEt_completion_restrict π f N k p)
      ((etaleAlgebraIso_unit f N k p J).trans (Category.id_comp _).symm)
      ((etaleAlgebraIso_unit (π ≫ f) N k p J).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      (etaleFromSite_restrict π f N k p J))

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206, and Equation (II.3.1.1.11), p. 168. The
isomorphism `etaleAffineIso`, normalized on the affine complexes, commutes with étale
restriction. -/
theorem etaleAffineIso_restrict :
    completionRestriction π f N k p ≫ (etaleAffineIso (π ≫ f) N k p J).hom =
      (etaleAffineIso f N k p J).hom ≫ etaleTotalRestriction π f N k p J := by
  have h : (Ra).map ((ι).map (siteDefect f N k).hom) ≫
      (Ra).map ((ι).map (siteRestriction π f N k)) =
        (Ra).map ((ι).map (siteRestriction π f N k)) ≫
          (Ra).map ((ι).map (siteDefect (π ≫ f) N k).hom) :=
    ((ι ⋙ Ra).map_comp _ _).symm.trans ((congrArg (ι ⋙ Ra).map
      (siteDefect_restrict π f N k)).trans ((ι ⋙ Ra).map_comp _ _))
  exact (etale_universal f N k p (etaleSiteAlgebra_complete (π ≫ f) N k p J)).injective
    (paste_iso (facToEt_completion_restrict π f N k p) (etaleAffineIso_site f N k p J)
      (etaleAffineIso_site (π ≫ f) N k p J) h (etaleFromSite_restrict π f N k p J))

end Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm
