module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsUnit

/-!
# The chart comparison for the cohomology of the site

Complete, Theorem II.3.7.1.2, pp. 202–204. `site_chart_comparison` collects the properties of the
map `chartMap` from the derived extension of scalars of `RΓ(X, O_fac)` to the marked cochains `K_p`:
it is an equivalence modulo `I` and `p`, it preserves the unit classes, its finite reductions are
the canonical projections of the site (`raisedProjection`), and it commutes with étale restriction.
The choice `k : AllOrders.Choice` is arbitrary, and no hypothesis on `I` is made.

`ThetaUnit` states that the completion map `completionTheta` preserves the unit classes. It is used
only in `extendedUnit_completion` and `IsSiteChartMap.unit_completion`, as an explicit hypothesis.
It is reduced to two defining equations in `PrimewiseComparisonStructure_ChartStringsThetaUnit`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper StringCobar
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase J.prism p
local notation "R" => restrictBase J.prism p
local notation "Orig(" f ")" => Functor.obj (raise Â) (Functor.obj (derivedBaseChange (algebraMap A Â))
  (Functor.obj DerivedCategory.Plus.ι (siteCohomology f N k)))
local notation "L(" f ")" => Functor.obj R (KpB f N k p J)
local notation "M(" f ")" => markedCharts f N k p J
local notation "ℭ" => Masullo.PartII.Chapter2.Chart f
local notation "b₀" => algebraMap A Â (UncompletedSiteCompletion.generator N)
local notation "pull(" π "," f ")" => CategoryTheory.Functor.map (raise Â)
  (CategoryTheory.Functor.map (derivedBaseChange (algebraMap A Â))
    (CategoryTheory.Functor.map DerivedCategory.Plus.ι (siteRestriction π f N k)))
local notation "F(" i ")" => (AllOrders.adams N
  (Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))) k
  (Masullo.PartII.Chapter2.Chart.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The unit class `Â[0] → C_A(X)` of the
cohomology of the completed structure sheaf, in the unbounded derived category. -/
@[expose] def completedUnit : (DerivedCategory.singleFunctor (ModuleCat.{u} Â) 0).obj
    (ModuleCat.of Â Â) ⟶ DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k) :=
  (DerivedCategory.Plus.singleFunctorιIso (ModuleCat.{u} Â) 0).inv.app (ModuleCat.of Â Â) ≫
    DerivedCategory.Plus.ι.map ((qSingleIso (ModuleCat.of Â Â)).inv ≫ completedUnitClass f N k)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The compatibility of the completion map
`RΓ(O_fac) → RΓ(Ô_P)` with the unit classes: the structure map `A → Â` followed by the unit class of
`C_A(X)` is the unit class of the site followed by `completionTheta`. -/
@[expose] def ThetaUnit : Prop :=
  siteUnit f N k ≫ DerivedCategory.Plus.ι.map (completionTheta f N k) =
    baseClass A Â ≫ (restrictAdic G).map (completedUnit f N k)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). If the completion map preserves the unit
classes, then so does its adjoint `completionMap`. -/
theorem extendedUnit_completion (h : ThetaUnit f N k) :
    extendedUnit f N k ≫ completionMap f N k = completedUnit f N k := by
  let ad := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
    (algebraMap A Â)).adjunction
  have hθ : ad.unit.app _ ≫ (restrictAdic G).map (completionMap f N k) =
      DerivedCategory.Plus.ι.map (completionTheta f N k) :=
    (ad.homEquiv_unit _ _ _).symm.trans ((ad.homEquiv _ _).apply_symm_apply _)
  refine (baseClass_universal (completedBase_flat N)).ext ?_
  refine (congrArg (_ ≫ ·) ((restrictAdic G).map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (extendedUnit_def f N k)).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hθ).trans h)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The square of a map `t` with the projection
to the marked ring at `i`, modulo the `m`-th power of the joint ideal, and the canonical projection
of the site to the factorial order `(m + 1) p`. -/
@[expose] def SiteFiniteSquare [Smooth f] (t : Orig(f) ⟶ L(f)) (i : ℭ × SimplexCategory) (m : ℕ)
    (q : (ModuleCat.uliftFunctor.{u + 1, u} A).obj
        ((levelModules f N k).obj (i, OrderDual.toDual (chartOrder p m))) ⟶
      (ModuleCat.uliftFunctor.{u + 1, u} A).obj (ModuleCat.of A (F(i) ⧸ H(i) ^ m))) : Prop :=
  scalarUnit f N k ≫ (restrictAdicRaised G).map (t ≫ (R).map (chartValue f N k p J i) ≫
        ((ModuleCat.restrictScalars.{u + 1}
          (toCompletedBase J.prism p)).mapDerivedCategorySingleFunctor 0).hom.app _) ≫
      ((ModuleCat.restrictScalars.{u + 1} (algebraMap A Â)).mapDerivedCategorySingleFunctor
        0).hom.app _ ≫
      (DerivedCategory.singleFunctor _ 0).map (chartReduction f N k p J M(f) i m).d =
    raisedProjection f N k (i, OrderDual.toDual (chartOrder p m)) ≫
      (DerivedCategory.singleFunctor _ 0).map q

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The map `t` carries the extended unit class
of the site to the unit of the marked cochains. -/
@[expose] def SiteUnitSquare [Smooth f] (t : Orig(f) ⟶ L(f)) : Prop :=
  (raise Â).map (extendedUnit f N k) ≫ t =
    degreeZeroBaseMap J.prism p (baseUnitMap J.prism p) ≫ (R).map (totalUnit (KpAlgebra f N k p J))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The square at `i` and `m`, with the bottom
map given by the factorial chart map: a compatible family of classes goes to the reduction modulo
the `m`-th power of its image in the completed divided-power ring. -/
@[expose] def SiteFactorialSquare [Smooth f] (t : Orig(f) ⟶ L(f)) (i : ℭ × SimplexCategory)
    (m : ℕ) : Prop :=
  let T := Classical.choice (factorialChartMap_nonempty f N k p J M(f) i)
  let r := chartOrder p m
  ∃ q : (ModuleCat.uliftFunctor.{u + 1, u} A).obj
        ((levelModules f N k).obj (i, OrderDual.toDual r)) ⟶
      (ModuleCat.uliftFunctor.{u + 1, u} A).obj (ModuleCat.of A (F(i) ⧸ H(i) ^ m)),
    (∀ x : T.S.limit,
      q.hom (ULift.up (Ideal.Quotient.factor (T.level r).le (x.val r.natPred))) =
        ULift.up (AdicCompletion.evalₐ H(i) m (T.t x))) ∧
    SiteFiniteSquare f N k p J t i m q

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–203. The properties of a map from the derived
extension of scalars of the cohomology of the site to the marked cochains used in the comparison: it
is an equivalence modulo `I` and `p`, it preserves the unit class, and its finite reductions are the
canonical projections of the site, at every chart and in every simplicial degree. -/
structure IsSiteChartMap [Smooth f] (t : Orig(f) ⟶ L(f)) : Prop where
  fibre : ClosedFibreIso b₀ (p.val : Â) t
  unit : SiteUnitSquare f N k p J t
  factorial : ∀ i m, SiteFactorialSquare f N k p J t i m

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–203. The chart comparison `chartMap` is an
equivalence modulo `I` and `p`, preserves the unit class and has the canonical projections of the
site as its finite reductions. -/
theorem chartMap_isSiteChartMap [Smooth f] : IsSiteChartMap f N k p J (chartMap f N k p J) where
  fibre := chartMap_fibre f N k p J
  unit := chartMap_one f N k p J
  factorial i m := ⟨(chartReduction f N k p J M(f) i m).q,
    jointMap_factor f N k p J M(f) i _ m, chartMap_vertex f N k p J i m⟩

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–203. The derived extension of scalars of the
cohomology of the uncompleted site maps to the marked cochains `K_p`, for all smooth `X` at once.
The maps are equivalences modulo `I` and `p`, they preserve the unit classes, their reductions at
every chart are the canonical projections of the site, and they commute with étale restriction. -/
theorem site_chart_comparison :
    ∃ b : ∀ {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth g],
      Orig(g) ⟶ L(g),
    (∀ {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth g],
      IsSiteChartMap g N k p J (b g)) ∧
    ∀ {X Y : Scheme.{u}} (π : Y ⟶ X) [Etale π]
      (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
      let ρ := (marked_restriction_iso π f N k p J M(f) M(π ≫ f)).choose
      let r := (marked_pullback π f N k p J M(f) M(π ≫ f) ρ).choose
      b f ≫ (R).map ((total B).map r) = pull(π,f) ≫ b (π ≫ f) :=
  ⟨fun g _ => chartMap g N k p J, fun g _ => chartMap_isSiteChartMap g N k p J, fun π _ f _ => chartMap_restrict π f N k p J⟩

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–203. If the completion map preserves the unit
classes, then the unit class preserved by an `IsSiteChartMap` maps to the unit class of `C_A(X)`. -/
theorem IsSiteChartMap.unit_completion [Smooth f] {t : Orig(f) ⟶ L(f)}
    (b : IsSiteChartMap f N k p J t) (h : ThetaUnit f N k) :
    ∃ a : (raise Â).obj ((DerivedCategory.singleFunctor (ModuleCat.{u} Â) 0).obj
        (ModuleCat.of Â Â)) ⟶ Orig(f),
      a ≫ (raise Â).map (completionMap f N k) = (raise Â).map (completedUnit f N k) ∧
      a ≫ t = degreeZeroBaseMap J.prism p (baseUnitMap J.prism p) ≫
        (R).map (totalUnit (KpAlgebra f N k p J)) :=
  ⟨(raise Â).map (extendedUnit f N k), ((raise Â).map_comp _ _).symm.trans
    (congrArg (raise Â).map (extendedUnit_completion f N k h)), b.unit⟩

end Masullo.ADIV.PrimewiseComparisonUncompleted
