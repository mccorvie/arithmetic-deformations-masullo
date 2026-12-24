module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Realization
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Resolution

/-!
# Reduction to comparison with finite coefficients

The finite comparison here is between derived evaluation at a precision
on the rigid site and the corresponding abelian sheaf cohomology group of
the generic cover. The passage to the inverse limit is proved below.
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

open CategoryTheory.Limits DerivedCategory.Plus Opposite ConstantsArrow AnalyticSite
open ProperBeta IntegralEtale
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] ConstantsArrow.enoughTowers enoughModuleTowers HasExt.standard

section Tower

variable {Y : Scheme.{0}} {a : Y ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
  (D : ModelCover a)

private theorem sectionTowerGE {C : Type 2} [Category.{1} C] [Abelian C] [EnoughInjectives C]
    {A : Type 1} [CommRing A] (F : C ⥤ ℕᵒᵖ ⥤ ModuleCat.{1} A) [F.Additive] (X : C) :
    ((ConstantsArrow.derivedSections F).obj X).IsGE 0 := by
  have h₀ : (Q.obj ((inDegreeZero C).obj X)).IsGE 0 := by
    have : ((inDegreeZero C).obj X).obj.IsStrictlyGE 0 :=
      inferInstanceAs (((CochainComplex.singleFunctor C 0).obj X).IsStrictlyGE 0)
    exact Functor.isGE_Q_obj _ _
  exact F.isGE_rightDerivedFunctorPlus_obj (Q.obj ((inDegreeZero C).obj X)) 0

theorem stage_negative (i : ℤ) (hi : i < 0) (k : ℕ) :
    IsZero (stage d D i k) := by
  let := AnalyticEtale.finiteLimits (ProEtale.rigid_analytic D)
  let S := ProEtale.analyticData D.rigid (ProEtale.rigid_analytic D)
  have : (sectionsTower d D).IsGE 0 :=
    sectionTowerGE (levelwise (global S Rₚ)) (constantTower S p.val)
  let E := (evaluation ℕᵒᵖ (ModuleCat.{1} Rₚ)).obj (op k)
  have : (ι.obj (E.rightDerivedFunctorPlus.obj (sectionsTower d D))).IsGE 0 := by
    rw [isGE_ι_obj_iff]
    exact E.isGE_rightDerivedFunctorPlus_obj (sectionsTower d D) 0
  have : (lower p).PreservesZeroMorphisms := by unfold lower; infer_instance
  exact (lower p).map_isZero (DerivedCategory.isZero_of_isGE
    (ι.obj (E.rightDerivedFunctorPlus.obj (sectionsTower d D))) 0 i hi)

/-- The actual derived limit has the expected universal property on cohomology. -/
theorem projection_lift (n : ℕ) (h : ∀ k m : ℕ, Finite (stage d D m k))
    (y : ∀ k, stage d D n k) (hy : ∀ k, stageReduce d D n k (y (k+1)) = y k) :
    ∃! x : analyticH d D n, ∀ k, projection d D n k x = y k := by
  have hf (k : ℕ) : Finite (stage d D (n-1) k) := by
    cases n with
    | zero =>
      have := ModuleCat.subsingleton_of_isZero (stage_negative d D (0-1) (by decide) k)
      exact Finite.of_subsingleton
    | succ n =>
      rw [Nat.cast_succ, add_sub_cancel_right]
      exact h k n
  exact derivedProject_lift (sectionsTower d D) n hf y hy

end Tower

variable {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g)
local notation "A(" g "," s "," n ")" => siteH
  (AnalyticEtale.topology (SchemeCover.space (ModelCover.genericCover (model d g s)))) n
local notation "J(" g "," s "," k "," n ")" =>
  (Functor.obj (A(g,s,n)) (coefficients p k) : (AddCommGrpCat : Type 3))
local notation "S(" g "," s "," k "," n ")" => stage d (model d g s) n k
local notation "π(" g "," s "," k "," n ")" => projection d (model d g s) n k
local notation "J₀" => AnalyticEtale.topology (SchemeCover.space
  (ModelCover.genericCover (model d g s)))
local notation "t₀" => AnalyticEtale.baseIsTerminal
  (locallyNoetherian (ModelCover.genericCover (model d g s)))

/-- The change from module coefficients to abelian group coefficients and
the change of site along the proper generic isomorphism, at finite levels. -/
structure FiniteComparison where
  atLevel : ∀ {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g), IsProper g → ∀ k n : ℕ,
    S(g,s,k,n) ≃+ J(g,s,k,n)
  reduction : ∀ {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (s : Smooth g)
    (h : IsProper g) (k n : ℕ) (x : S(g,s,k+1,n)),
    (A(g,s,n)).map (IntegralEtale.reduce p k) (atLevel g s h (k+1) n x) =
      atLevel g s h k n (stageReduce d (model d g s) n k x)
  natural : ∀ {X Y : Over Base(N)} (u : Smooth X.hom) (v : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y) (k n : ℕ)
    (x : S(Y.hom,v,k,n)),
    letI := properStructure d Y.hom hY
    atLevel X.hom u hX k n (stagePull d (model d X.hom u) (model d Y.hom v)
      (modelMap d f) (modelMap_over d f) n k x) =
    finitePullback d u v f k n (atLevel Y.hom v hY k n x)

variable (C : FiniteComparison d)

/-- The finite projection with values on the generic cover. -/
def rigidPi (h : IsProper g) (n k : ℕ) :
    integralH d g s n →+ J(g,s,k,n) :=
  (C.atLevel g s h k n).toAddMonoidHom.comp (π(g,s,k,n)).hom.toAddMonoidHom

private theorem genericPreimage (h : IsProper g) (n : ℕ) (x : integralH d g s n) :
    ∃! y, ∀ k, genericPi d g s n k y = rigidPi d g s C h n k x := by
  obtain ⟨y,hy⟩ := sitePi_lift J₀ _ t₀ p n (fun k => rigidPi d g s C h n k x)
    (fun k => (C.reduction g s h k n _).trans (congrArg (C.atLevel g s h k n)
      (ConcreteCategory.congr_hom (projection_reduce d (model d g s) n k) x)))
  exact ⟨y,hy,fun z hz => genericPi_ext d g s n h fun k => (hz k).trans (hy k).symm⟩

private theorem rigidPreimage (h : IsProper g) (n : ℕ) (y : genericH d g s n) :
    ∃! x, ∀ k, rigidPi d g s C h n k x = genericPi d g s n k y := by
  have hf (k m : ℕ) : Finite S(g,s,k,m) :=
    @Finite.of_equiv _ _ (finite_stage d g s h k m) (C.atLevel g s h k m).symm.toEquiv
  let z (k : ℕ) := (C.atLevel g s h k n).symm (genericPi d g s n k y)
  have hz (k : ℕ) : stageReduce d (model d g s) n k (z (k+1)) = z k := by
    apply (C.atLevel g s h k n).injective
    rw [← C.reduction]
    simp only [z, AddEquiv.apply_symm_apply]
    exact sitePi_reduce J₀ _ t₀ p n k y
  obtain ⟨x,hx,hu⟩ := projection_lift d (model d g s) n hf z hz
  refine ⟨x, fun k => ?_, fun w hw => hu w fun k => ?_⟩
  · exact (congrArg (C.atLevel g s h k n) (hx k)).trans (AddEquiv.apply_symm_apply _ _)
  · exact (C.atLevel g s h k n).eq_symm_apply.mpr (hw k)

/-- Comparison of the two analytic constructions from finite stages. -/
def stageEquiv (h : IsProper g) (n : ℕ) :
    integralH d g s n ≃+ genericH d g s n where
  toFun x := (genericPreimage d g s C h n x).choose
  invFun y := (rigidPreimage d g s C h n y).choose
  left_inv x := by
    let y := (genericPreimage d g s C h n x).choose
    exact (rigidPreimage d g s C h n y).unique (rigidPreimage d g s C h n y).choose_spec.1
      fun k => ((genericPreimage d g s C h n x).choose_spec.1 k).symm
  right_inv y := by
    let x := (rigidPreimage d g s C h n y).choose
    exact (genericPreimage d g s C h n x).unique (genericPreimage d g s C h n x).choose_spec.1
      fun k => ((rigidPreimage d g s C h n y).choose_spec.1 k).symm
  map_add' x y := by
    refine (genericPreimage d g s C h n (x+y)).unique
      (genericPreimage d g s C h n (x+y)).choose_spec.1 ?_
    intro k
    rw [map_add, map_add, (genericPreimage d g s C h n x).choose_spec.1,
      (genericPreimage d g s C h n y).choose_spec.1]

theorem stageEquiv_pi (h : IsProper g) (n k : ℕ) (x : integralH d g s n) :
    genericPi d g s n k (stageEquiv d g s C h n x) = rigidPi d g s C h n k x :=
  (genericPreimage d g s C h n x).choose_spec.1 k

/-- The finite comparison suffices for the natural integral realization. -/
@[expose] def realization : Realization d where
  identify g s h n := stageEquiv d g s C h n
  natural {X Y} u v hX hY f n k x := by
    have := properStructure d Y.hom hY
    rw [stageEquiv_pi, stageEquiv_pi]
    exact (congrArg (C.atLevel X.hom u hX k n) (ConcreteCategory.congr_hom
      (projection_natural d (model d X.hom u) (model d Y.hom v)
        (modelMap d f) (modelMap_over d f) n k) x)).trans
        (C.natural u v hX hY f k n (π(Y.hom,v,k,n) x))

/-- The scalar extension comparison uses the actual projections. -/
theorem projection_etaleToIntegral (h : IsProper g) (n k : ℕ) (x : etaleCohomology p g n) :
    C.atLevel g s h k n (π(g,s,k,n) (etaleToIntegral d g s (realization d C) h n x)) =
      finiteMap d g s k n (actualPi p g n k x) :=
  (stageEquiv_pi d g s C h n k _).symm.trans
    ((etaleToIntegral_pi d g s (realization d C) h n k x).trans (analyticPi_apply d g s k n x))

end Masullo.Complete.BettiLattices.ProperBetaBMS57
