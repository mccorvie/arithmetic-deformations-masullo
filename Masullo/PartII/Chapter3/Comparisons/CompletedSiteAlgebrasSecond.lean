module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebras
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.FactorialProduct_Alpha

/-!
# The second arrow on derived commutative algebras

Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206. The second equivalence of
(II.3.7.1.10) goes from the completed étale site to prismatic cohomology. Here it is an edge of the
quasicategory of commutative algebras in the derived category of `B`, from the algebra built from
the étale rings to the algebra of prismatic cochains. It is the inverse of the first arrow, then
the comparison of the factorial site with the marked charts, then the inverse of the primewise
comparison. After the product is forgotten and scalars are restricted to `A`, it is the map
`etaleComparison` of the underlying complexes.

Scope: the étale algebra is normalized on the cohomology of the factorial site, as in
`etaleAlgebraUnderlying`. Its restriction to sections of the étale hypersheaf is not treated.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras

open AlgebraicGeometry CategoryTheory Opposite TauCeti SSet SSet.HomotopyCategory
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.DiscreteResolution
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.SectionLimit
open scoped Simplicial
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.ADIV.CompletedSupplements PrimeComparison
open Masullo.ADIV.PrimeComparison.Prismatic Masullo.ADIV.SmallModel
open UncompletedSiteCompletion UncompletedProper CompletedEtaleComparison
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct
attribute [local instance] HasDerivedCategory.standard uliftCategory

section Categories

private theorem second_exists {C : Type*} [Category* C] {S E P K : C} {a : S ⟶ E} {b : S ⟶ K}
    {c : P ⟶ K} (ha : IsIso a) (hb : IsIso b) (hc : IsIso c) :
    ∃ s : E ⟶ P, IsIso s ∧ a ≫ s ≫ c = b :=
  ⟨inv a ≫ b ≫ inv c, inferInstance, by simp only [Category.assoc, IsIso.inv_hom_id,
    Category.comp_id, IsIso.hom_inv_id_assoc]⟩

private theorem second_formula {C : Type*} [Category* C] {S E P K : C} {a : S ⟶ E} {b : S ⟶ K}
    {c : P ⟶ K} {s : E ⟶ P} (ha : IsIso a) (hc : IsIso c) (h : a ≫ s ≫ c = b) :
    s = inv a ≫ b ≫ inv c := by
  rw [← h, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
    IsIso.inv_hom_id_assoc]

private theorem second_unique {C : Type*} [Category* C] {S E P K : C} {a : S ⟶ E} {b : S ⟶ K}
    {c : P ⟶ K} {s t : E ⟶ P} (ha : IsIso a) (hc : IsIso c) (h : a ≫ s ≫ c = b)
    (h' : a ≫ t ≫ c = b) : s = t :=
  (second_formula ha hc h).trans (second_formula ha hc h').symm

private theorem second_factor {C : Type*} [Category* C] {S E P K : C} {a : S ⟶ E} {b : S ⟶ K}
    {c : P ⟶ K} {s : E ⟶ P} {d : P ⟶ S} (hb : IsIso b) (h : a ≫ s ≫ c = b) (hd : d ≫ b = c) :
    a ≫ s ≫ d = 𝟙 S := by
  rw [← cancel_mono b, Category.assoc, Category.assoc, hd, h, Category.id_comp]

/-- The underlying map of an arrow `s` with `a ≫ s ≫ d = 𝟙`, from those of `a` and `d`. -/
private theorem second_underlying {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {S E P : C} {a : S ⟶ E} {s : E ⟶ P} {d : P ⟶ S} (ha : IsIso a) (h : a ≫ s ≫ d = 𝟙 S)
    {S' E' P' K' : D} {u : F.obj S ≅ S'} {v : F.obj E ≅ E'} {w : F.obj P ≅ P'}
    {a' : S' ≅ E'} {r : S' ≅ K'} {c : P' ≅ K'} (h₁ : F.map a ≫ v.hom = u.hom ≫ a'.hom)
    (h₂ : F.map d ≫ u.hom ≫ r.hom = w.hom ≫ c.hom) :
    F.map s ≫ w.hom = v.hom ≫ a'.inv ≫ r.hom ≫ c.inv := by
  have e : F.map s ≫ F.map d = inv (F.map a) := by
    rw [← Functor.map_comp, ← Functor.map_inv]
    exact congrArg F.map (IsIso.eq_inv_of_hom_inv_id h)
  have h₃ : v.hom ≫ a'.inv = inv (F.map a) ≫ u.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, ← h₁, IsIso.inv_hom_id_assoc]
  rw [← Category.assoc v.hom, h₃, ← e, Category.assoc, Category.assoc, ← Category.assoc u.hom,
    ← Category.assoc (F.map d), h₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Categories

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)
  [Smooth f]

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "Bc" => CommRingCat.of B
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "V" => restrictAdicRaised G
local notation "under" => algebraToDerived Bc
local notation "SA" => KpSiteAlgebra f N k p J
local notation "EA" => etaleAlgebra f N k p J
local notation "PA" => prismaticAlgebra f N p J
local notation "KA" => KpDerivedAlgebra f N k p J
local notation "hF" => homMk (firstArrow f N k p J)
local notation "hS" => homMk (siteEquivalence f N k p J)
local notation "hα" => homMk (alphaDerived f N k p J)
local notation "Fo" => ((under ⋙ raise B) ⋙ Rs) ⋙ V

/-- The first arrow is invertible in the homotopy category of algebras. -/
theorem firstArrow_isIso : IsIso hF := by
  have := (TotalLoc.derivedAlgebras Bc).property
  exact (firstArrow_isEquivalence f N k p J).isIso_homotopyCategoryHomMk

/-- The comparison of the factorial site with the marked charts is invertible in the homotopy
category of algebras. -/
theorem siteEquivalence_isIso : IsIso hS := by
  have := (TotalLoc.derivedAlgebras Bc).property
  exact (siteEquivalence_isEquivalence f N k p J).isIso_homotopyCategoryHomMk

/-- The primewise comparison is invertible in the homotopy category of algebras. -/
theorem alphaDerived_isIso : IsIso hα := by
  have := (TotalLoc.derivedAlgebras Bc).property
  exact (alphaDerived_isEquivalence f N k p J).isIso_homotopyCategoryHomMk

/-- There is an equivalence from the étale algebra to the prismatic algebra whose composite with the
first arrow and the primewise comparison is the comparison of the factorial site with `K_p`. -/
theorem exists_secondArrow :
    ∃ e : Edge EA PA, e.IsEquivalence ∧ hF ≫ homMk e ≫ hα = hS := by
  have : Quasicategory (TotalLoc.derivedAlgebras Bc).obj := (TotalLoc.derivedAlgebras Bc).property
  obtain ⟨s, hs, h⟩ := second_exists (firstArrow_isIso f N k p J) (siteEquivalence_isIso f N k p J)
    (alphaDerived_isIso f N k p J)
  obtain ⟨e, rfl⟩ := homMk_surjective s
  exact ⟨e, (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).mpr hs, h⟩

/-- Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206. The second arrow, from
the derived commutative algebra of the completed étale site to that of prismatic cohomology, over
`B`. -/
def secondArrow : Edge EA PA := (exists_secondArrow f N k p J).choose

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The second arrow is an equivalence of derived
commutative algebras. -/
theorem secondArrow_isEquivalence : (secondArrow f N k p J).IsEquivalence :=
  (exists_secondArrow f N k p J).choose_spec.1

/-- The second arrow is invertible in the homotopy category of algebras. -/
theorem secondArrow_isIso : IsIso (homMk (secondArrow f N k p J)) := by
  have := (TotalLoc.derivedAlgebras Bc).property
  exact (secondArrow_isEquivalence f N k p J).isIso_homotopyCategoryHomMk

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. In the homotopy category of algebras, the first
arrow, the second arrow and the primewise comparison compose to the comparison of the factorial site
with the marked charts. -/
theorem secondArrow_comp : hF ≫ homMk (secondArrow f N k p J) ≫ hα = hS :=
  (exists_secondArrow f N k p J).choose_spec.2

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. In the homotopy category of algebras, the
second arrow is the inverse of the first arrow, then the comparison of the factorial site with the
marked charts, then the inverse of the primewise comparison. -/
theorem secondArrow_eq :
    homMk (secondArrow f N k p J) =
      haveI := firstArrow_isIso f N k p J
      haveI := alphaDerived_isIso f N k p J
      inv hF ≫ hS ≫ inv hα :=
  second_formula (firstArrow_isIso f N k p J) (alphaDerived_isIso f N k p J)
    (secondArrow_comp f N k p J)

/-- The composite equation determines the second arrow in the homotopy category of algebras. -/
theorem secondArrow_unique (e : Edge EA PA) (he : hF ≫ homMk e ≫ hα = hS) :
    homMk e = homMk (secondArrow f N k p J) :=
  second_unique (firstArrow_isIso f N k p J) (alphaDerived_isIso f N k p J) he
    (secondArrow_comp f N k p J)

/-- Going once around the three algebras, of the factorial site, of the étale site and of
prismatic cohomology, gives the identity. -/
theorem secondArrow_cycle :
    hF ≫ homMk (secondArrow f N k p J) ≫ homMk (alphaOnSite f N k p J) = 𝟙 _ :=
  second_factor (siteEquivalence_isIso f N k p J) (secondArrow_comp f N k p J)
    (alphaOnSite_marked f N k p J)

private theorem alpha_base :
    (Fo).map (homMk (alphaOnSite f N k p J)) ≫ (siteAlgebraUnderlying f N k p J).hom ≫
        (raisedSiteIso f N k p).hom =
      (V).map ((Rs).map (prismaticAlgebraUnderlying f N p J).hom) ≫
        (V).map (canonicalAlpha f N k p J).hom :=
  (congrArg (_ ≫ ·) (siteAlgebraUnderlying_Kp f N k p J)).trans
    (((V).map_comp _ _).symm.trans ((congrArg (V).map (alphaOnSite_underlying f N k p J)).trans
      ((V).map_comp _ _)))

/-- Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206. After the product is
forgotten and scalars are restricted to `A`, the second arrow is the comparison `etaleComparison`
from the derived `(p, I)`-completion of `C_A^et(X)` to prismatic cohomology. -/
theorem secondArrow_underlying :
    (V).map ((Rs).map ((raise B).map ((under).map (homMk (secondArrow f N k p J))))) ≫
        (V).map ((Rs).map (prismaticAlgebraUnderlying f N p J).hom) =
      (etaleAlgebraUnderlying f N k p J).hom ≫ (etaleComparison f N k p J).hom :=
  second_underlying (Fo) (firstArrow_isIso f N k p J) (secondArrow_cycle f N k p J)
    (w := (V).mapIso ((Rs).mapIso (prismaticAlgebraUnderlying f N p J)))
    (a' := (raise A).mapIso (factorialEtaleIso f N k p))
    (c := (V).mapIso (canonicalAlpha f N k p J))
    (firstArrow_underlying f N k p J) (alpha_base f N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206. The two arrows together
are, on underlying complexes over `A`, the comparison of the factorial site with prismatic
cohomology. -/
theorem firstArrow_secondArrow_underlying :
    (V).map ((Rs).map ((raise B).map ((under).map
        (hF ≫ homMk (secondArrow f N k p J))))) ≫
        (V).map ((Rs).map (prismaticAlgebraUnderlying f N p J).hom) =
      (siteAlgebraUnderlying f N k p J).hom ≫ (siteComparison f N k p J).hom := by
  have h := (Fo).map_comp hF (homMk (secondArrow f N k p J))
  refine (congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (secondArrow_underlying f N k p J)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (firstArrow_underlying f N k p J)).trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg (_ ≫ ·) (etaleComparison_factorial f N k p J)

end Masullo.ADIV.CompletedSiteAlgebras
