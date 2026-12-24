module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Finite

/-!
# The Milnor triangle on the analytic étale site

The coefficients in this computation are abelian groups, in precisely
the universe of Sch1 comparison. The analytic integral module is
characterized by all its finite projections.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification AOmega AOmega.InvertMu AOmega.ConstantsAssembly
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "L(" N ")" => LaurentSeries B(N)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)

local notation "Tₚ" => Localization.Away d.μ
local notation "Oₚ" => (Masullo.ADII.Scholze.valuationRing ℂ_[p.val])
local notation "Rₚ" => (ULift ℤ_[p.val] : Type 1)
local notation "H₁(" R "," i ")" => DerivedCategory.homologyFunctor (ModuleCat R : Type 2) i

open CategoryTheory.Limits DerivedCategory Opposite ProperBeta IntegralEtale AnalyticSite
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard

section Site

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    (U : C) (t : IsTerminal U)

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Z₁" => AddCommGrpCat.of (ULift ℤ : Type 1)
local notation "K" => constantSheaf J Ab₁
local notation "Γ₀" => Functor.obj (sheafSections J Ab₁) (op U)
local notation "RΓ" => ProperBeta.derivedSections Γ₀

local instance enough : EnoughInjectives (Sheaf J Ab₁) := by
  have : IsGrothendieckAbelian.{1} (Sheaf J Ab₁) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _
  exact IsGrothendieckAbelian.enoughInjectives.{1}

local instance constLimits : PreservesFiniteLimits K := by
  unfold constantSheaf
  apply comp_preservesFiniteLimits

local instance constColimits : PreservesFiniteColimits K := by
  unfold constantSheaf
  apply comp_preservesFiniteColimits

variable (p : Nat.Primes)
local notation "C₀(" k ")" => Functor.obj K (coefficients p k)
local notation "adj" => constantSheafAdj J Ab₁ t

/-- The derived limit of sections on a site, in abelian groups. -/
@[expose] def siteMilnor :
    Milnor (X := fun k => (RΓ).obj C₀(k))
      (fun k => (RΓ).map ((K).map (reduce p k))) :=
  sectionsMilnor Γ₀ (B := fun k => C₀(k)) (fun k => (K).map (reduce p k))

/-- The representable cohomology of the Milnor triangle. -/
@[expose] def siteContinuous (n : ℕ) : AddCommGrpCat.{2} :=
  AddCommGrpCat.of ((singleFunctor _ n).obj Z₁ ⟶ (siteMilnor J U p).obj)

variable (n : ℕ)

/-- The projection at precision k. -/
def sitePi (k : ℕ) : siteContinuous J U p n →+ (siteH J n).obj (coefficients p k) where
  toFun x := sectionsExt adj Z₁ C₀(k) n (x ≫ (siteMilnor J U p).π k)
  map_zero' := by
    change sectionsExt adj Z₁ C₀(k) n (0 ≫ _) = 0
    rw [Limits.zero_comp, map_zero]
  map_add' x y := by
    change sectionsExt adj Z₁ C₀(k) n ((x + y) ≫ _) = _
    erw [Preadditive.add_comp, map_add]
    rfl

theorem sitePi_reduce (k : ℕ) (x : siteContinuous J U p n) :
    (siteH J n).map (reduce p k) (sitePi J U t p n (k+1) x) = sitePi J U t p n k x := by
  change (sectionsExt adj Z₁ C₀(k+1) n (x ≫ (siteMilnor J U p).π (k+1))).comp
    (Abelian.Ext.mk₀ ((K).map (reduce p k))) (add_zero n) =
    sectionsExt adj Z₁ C₀(k) n (x ≫ (siteMilnor J U p).π k)
  erw [← sectionsExt_map, Category.assoc, (siteMilnor J U p).compatible k]

/-- Finiteness in the preceding degree implies uniqueness. -/
theorem sitePi_ext (hf : ∀ k m, Finite ((siteH J m).obj (coefficients p k)))
    {x y : siteContinuous J U p n}
    (h : ∀ k, sitePi J U t p n k x = sitePi J U t p n k y) : x = y := by
  refine (siteMilnor J U p).ext (A := (singleFunctor _ n).obj Z₁)
    (fun k => previous_sections_finite adj Z₁ C₀(k) n (hf k)) (x := x) (y := y) ?_
  intro k
  exact (sectionsExt adj Z₁ C₀(k) n).injective (h k)

/-- Lifting compatible finite cohomology classes through the Milnor triangle. -/
theorem sitePi_lift (y : ∀ k, (siteH J n).obj (coefficients p k))
    (hy : ∀ k, (siteH J n).map (reduce p k) (y (k+1)) = y k) :
    ∃ x, ∀ k, sitePi J U t p n k x = y k := by
  let a (k : ℕ) := (sectionsExt adj Z₁ C₀(k) n).symm (y k)
  have ha (k : ℕ) : a (k+1) ≫ (RΓ).map ((K).map (reduce p k)) = a k := by
    apply (sectionsExt adj Z₁ C₀(k) n).injective
    rw [sectionsExt_map]
    unfold a
    erw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact hy k
  obtain ⟨x,hx⟩ := (siteMilnor J U p).lift a ha
  refine ⟨x, fun k => ?_⟩
  change sectionsExt adj Z₁ C₀(k) n (x ≫ (siteMilnor J U p).π k) = _
  rw [hx]
  exact AddEquiv.apply_symm_apply _ _

end Site

section Analytic

variable {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g)
local notation "F(" g "," n ")" => etaleFunctor (padicFiber p g) n
local notation "A(" g "," s "," n ")" => siteH
  (AnalyticEtale.topology (SchemeCover.space (ModelCover.genericCover (model d g s)))) n
local notation "J(" g "," s "," k "," n ")" =>
  (Functor.obj (A(g,s,n)) (coefficients p k) : (AddCommGrpCat : Type 3))

local notation "J₀" => AnalyticEtale.topology (SchemeCover.space
  (ModelCover.genericCover (model d g s)))
local notation "t₀" => AnalyticEtale.baseIsTerminal
  (locallyNoetherian (ModelCover.genericCover (model d g s)))

/-- Continuous cohomology on the analytic étale site of the generic cover. -/
@[expose] def genericH (n : ℕ) : AddCommGrpCat.{2} :=
  siteContinuous J₀ (AnalyticEtale.base (locallyNoetherian (model d g s).genericCover)) p n

/-- Its canonical maps to analytic cohomology with finite coefficients. -/
@[expose] def genericPi (n k : ℕ) : genericH d g s n →+ J(g,s,k,n) :=
  sitePi J₀ _ t₀ p n k

variable (n : ℕ)

private theorem uniqueLift (h : IsProper g) (x : etaleCohomology p g n) :
    ∃! y, ∀ k, genericPi d g s n k y = analyticPi d g s k n x := by
  obtain ⟨y,hy⟩ := sitePi_lift J₀ _ t₀ p n (fun k => analyticPi d g s k n x)
    (fun k => analyticPi_reduce d g s k n x)
  exact ⟨y,hy,fun z hz => sitePi_ext J₀ _ t₀ p n (finite_stage d g s h)
    fun k => (hz k).trans (hy k).symm⟩

private theorem uniqueBack (h : IsProper g) (y : genericH d g s n) :
    ∃! x, ∀ k, analyticPi d g s k n x = genericPi d g s n k y :=
  analyticPi_lift d g s h n (fun k => genericPi d g s n k y)
    (fun k => sitePi_reduce J₀ _ t₀ p n k y)

theorem genericPi_ext (h : IsProper g) {x y : genericH d g s n}
    (hxy : ∀ k, genericPi d g s n k x = genericPi d g s n k y) : x = y :=
  sitePi_ext J₀ _ t₀ p n (finite_stage d g s h) hxy

/-- Paper: Complete I.3.5.3.2, p. 103. Sch1 at every level and the
vanishing Milnor kernel give the integral analytic identification. -/
def genericEquiv (h : IsProper g) :
    etaleCohomology p g n ≃+ genericH d g s n where
  toFun x := (uniqueLift d g s n h x).choose
  invFun y := (uniqueBack d g s n h y).choose
  left_inv x := by
    let y := (uniqueLift d g s n h x).choose
    exact (uniqueBack d g s n h y).unique (uniqueBack d g s n h y).choose_spec.1
      fun k => ((uniqueLift d g s n h x).choose_spec.1 k).symm
  right_inv y := by
    let x := (uniqueBack d g s n h y).choose
    exact (uniqueLift d g s n h x).unique (uniqueLift d g s n h x).choose_spec.1
      fun k => ((uniqueBack d g s n h y).choose_spec.1 k).symm
  map_add' x y := by
    refine (uniqueLift d g s n h (x+y)).unique (uniqueLift d g s n h (x+y)).choose_spec.1 ?_
    intro k
    rw [map_add, map_add, (uniqueLift d g s n h x).choose_spec.1,
      (uniqueLift d g s n h y).choose_spec.1]

theorem genericEquiv_pi (h : IsProper g) (k : ℕ) (x : etaleCohomology p g n) :
    genericPi d g s n k (genericEquiv d g s n h x) = analyticPi d g s k n x :=
  (uniqueLift d g s n h x).choose_spec.1 k

end Analytic

end Masullo.Complete.BettiLattices.ProperBetaBMS57
