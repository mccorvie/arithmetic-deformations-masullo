module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebras_FirstArrow
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteEtaleComparison

/-!
# The completions of the two sites and their algebras

Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206. Over the original base `A`
the derived `(p, I)`-completions of `C_A^fac(X)` and `C_A^et(X)` are identified with the complexes
underlying the two cosimplicial algebras. Each identification is the only one compatible with the
completion maps on the cohomology of the factorial site. They carry the completion of
`C_A^fac(X) → C_A^et(X)` to the map of algebras `firstCochains`.

The identification of the étale side is normalized on the cohomology of the factorial site, through
`facToEt`. No statement is made here about its restriction to the sections of the étale
hypersheaf on affine objects.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction StringCobar
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct
open CompletedEtaleComparison
attribute [local instance] HasDerivedCategory.standard

universe u

private theorem cancel_follow {C : Type*} [Category* C] {X Y Z W : C} {s : X ⟶ Y} (e : Y ≅ Z)
    {u : X ⟶ Z} (h : s ≫ e.hom = u) (q : Y ⟶ W) : s ≫ q = u ≫ e.inv ≫ q := by
  rw [← h, Category.assoc, Iso.hom_inv_id_assoc]

private theorem injective_follow {C : Type*} [Category* C] {X Y Z W : C} {s : X ⟶ Y} (e : Y ≅ Z)
    {u : X ⟶ Z} (h : s ≫ e.hom = u) (hu : Function.Bijective fun q : Z ⟶ W => u ≫ q) :
    Function.Bijective fun q : Y ⟶ W => s ≫ q := by
  have he : (fun q : Y ⟶ W => s ≫ q) = (fun q => u ≫ q) ∘ e.homFromEquiv :=
    funext fun q => cancel_follow e h q
  exact he ▸ hu.comp e.homFromEquiv.bijective

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N) [Smooth f]

local notation "base" => (Ideal.span (singleton (p.val : A) : Set A) ⊔ G.I)
local notation "B" => CompletedBase J.prism p
local notation "TC" => total B
local notation "Rs" => restrictBase J.prism p
local notation "V" => restrictAdicRaised G
local notation "FS" => siteAlgebra f N k p J
local notation "FE" => etaleSiteAlgebra f N k p J
local notation "Ra" => raise A
local notation "Λ" => completeAtPrime G p
local notation "Cf" => siteCohomology f N k
local notation "Ce" => etaleCohomology f N k
local notation "η(" M ")" => NatTrans.app (primeCompletionUnitO G p)
  (Functor.obj DerivedCategory.Plus.ι M)
local notation "first" => CategoryTheory.Functor.map TC (firstCochains f N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The completion of the factorial site over the
original base is the complex underlying its algebra. -/
@[expose] def siteAlgebraIso : (Ra).obj ((Λ).obj Cf) ≅ (V).obj ((Rs).obj ((TC).obj FS)) :=
  raisedSiteIso f N k p ≪≫ (V).mapIso (siteIso f N k p J)

/-- The identification extends the completion on strings of charts. -/
theorem siteAlgebraIso_unit :
    (Ra).map η(Cf) ≫ (siteAlgebraIso f N k p J).hom = fromSite f N k p J :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (V).map (siteIso f N k p J).hom)
    (raisedSiteIso_unit f N k p)).trans (siteIso_unit f N k p J))

/-- The first arrow over `B`, as an isomorphism of the underlying complexes. -/
@[expose] def firstIso : (TC).obj FS ≅ (TC).obj FE :=
  haveI := firstCochains_isIso f N k p J
  asIso first

theorem firstIso_hom : (firstIso f N k p J).hom = first := by rfl

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The completion of the étale site over the
original base is the complex underlying the étale algebra. By `etaleAlgebraIso_unique` this is the
only map whose restriction to the cohomology of the factorial site is `etaleFromSite`. -/
@[expose] def etaleAlgebraIso : (Ra).obj ((Λ).obj Ce) ≅ (V).obj ((Rs).obj ((TC).obj FE)) :=
  (Ra).mapIso (factorialEtaleIso f N k p).symm ≪≫ siteAlgebraIso f N k p J ≪≫
    (V).mapIso ((Rs).mapIso (firstIso f N k p J))

/-- Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206. The completion of
`C_A^fac(X) → C_A^et(X)` is the map underlying the first arrow of algebras. -/
theorem etaleAlgebraIso_first :
    (Ra).map (factorialEtaleIso f N k p).hom ≫ (etaleAlgebraIso f N k p J).hom =
      (siteAlgebraIso f N k p J).hom ≫ (V).map ((Rs).map first) :=
  ((Ra).mapIso (factorialEtaleIso f N k p)).hom_inv_id_assoc _

/-- The identification of the étale side extends the map from the original factorial site to the
strings of completed étale rings. -/
theorem etaleAlgebraIso_unit :
    (Ra).map (DerivedCategory.Plus.ι.map (facToEt f N k) ≫ η(Ce)) ≫
      (etaleAlgebraIso f N k p J).hom = etaleFromSite f N k p J := by
  have : Fact (Nat.Prime p.val) := ⟨p.property⟩
  have h : (Ra).map (DerivedCategory.Plus.ι.map (facToEt f N k) ≫ η(Ce)) =
      (Ra).map η(Cf) ≫ (Ra).map (factorialEtaleIso f N k p).hom :=
    (congrArg (Ra).map (etale_unit f N k p)).trans ((Ra).map_comp _ _)
  refine (congrArg (· ≫ (etaleAlgebraIso f N k p J).hom) h).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (etaleAlgebraIso_first f N k p J)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ _) (siteAlgebraIso_unit f N k p J)).trans (fromSite_first f N k p J)

/-- The completion of the factorial site is universal for complexes over `A` in the universe of
the algebras. -/
theorem site_universal {T : DerivedCategory (ModuleCat.{u+1} A)}
    (hT : _root_.IsDerivedComplete base T) :
    Function.Bijective fun q : (Ra).obj ((Λ).obj Cf) ⟶ T => (Ra).map η(Cf) ≫ q := by
  obtain ⟨J⟩ := exists_jointCompletion N
  exact injective_follow (siteAlgebraIso f N k p J) (siteAlgebraIso_unit f N k p J)
    (fromSite_universal f N k p J hT)

/-- Maps from the completion of the étale site to a complete object are determined on the
cohomology of the factorial site. -/
theorem etale_universal {T : DerivedCategory (ModuleCat.{u+1} A)}
    (hT : _root_.IsDerivedComplete base T) :
    Function.Bijective fun q : (Ra).obj ((Λ).obj Ce) ⟶ T =>
      (Ra).map (DerivedCategory.Plus.ι.map (facToEt f N k) ≫ η(Ce)) ≫ q := by
  obtain ⟨J⟩ := exists_jointCompletion N
  exact injective_follow (etaleAlgebraIso f N k p J) (etaleAlgebraIso_unit f N k p J)
    (etaleFromSite_universal f N k p J hT)

/-- The identification of the factorial side is determined by the completion map. -/
theorem siteAlgebraIso_unique (t : (Ra).obj ((Λ).obj Cf) ⟶ (V).obj ((Rs).obj ((TC).obj FS)))
    (ht : (Ra).map η(Cf) ≫ t = fromSite f N k p J) : t = (siteAlgebraIso f N k p J).hom :=
  (site_universal f N k p (siteAlgebra_complete f N k p J)).injective
    (ht.trans (siteAlgebraIso_unit f N k p J).symm)

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The identification of the étale side is
determined by its restriction to the cohomology of the factorial site. -/
theorem etaleAlgebraIso_unique (t : (Ra).obj ((Λ).obj Ce) ⟶ (V).obj ((Rs).obj ((TC).obj FE)))
    (ht : (Ra).map (DerivedCategory.Plus.ι.map (facToEt f N k) ≫ η(Ce)) ≫ t =
      etaleFromSite f N k p J) : t = (etaleAlgebraIso f N k p J).hom :=
  (etale_universal f N k p (etaleSiteAlgebra_complete f N k p J)).injective
    (ht.trans (etaleAlgebraIso_unit f N k p J).symm)

end Masullo.ADIV.CompletedSiteAlgebras
