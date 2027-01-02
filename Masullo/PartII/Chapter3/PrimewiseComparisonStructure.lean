module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartsBase
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.ChoiceIndependence_Realization
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsThetaClose
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Imports

/-!
# Primewise comparison on the uncompleted site

Complete, Theorem II.3.7.1.2, pp. 202–204. Use the chart comparison with the
canonical precision projections and the unit of the completion map.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u v


section

private theorem pcs_base_square {C D E F : Type*} [Category* C] [Category* D]
    [Category* E] [Category* F] (P : C ⥤ D) (Q : E ⥤ F) (L : E ⥤ C) (T : F ⥤ D)
    (e : L ⋙ P ≅ Q ⋙ T) {X : C} {Y Z : E} (f : X ⟶ L.obj Y) (g : Y ⟶ Z) :
    P.map (f ≫ L.map g) ≫ e.hom.app Z =
      (P.map f ≫ e.hom.app Y) ≫ T.map (Q.map g) := by
  rw [P.map_comp, Category.assoc, Category.assoc]
  exact congrArg (P.map f ≫ ·) (e.hom.naturality g)

private theorem pcs_trans_square {C : Type*} [Category* C] {W X Y A B Z : C}
    {a : W ⟶ X} {b : X ⟶ Y} {c : W ⟶ A} {d : A ⟶ B}
    {x : X ⟶ B} {y : Y ⟶ Z} {z : B ⟶ Z}
    (h : a ≫ x = c ≫ d) (h' : b ≫ y = x ≫ z) : (a ≫ b) ≫ y = c ≫ d ≫ z := by
  rw [Category.assoc, h', ← Category.assoc, h, Category.assoc]

private theorem pcs_bijective_comp {C : Type*} [Category* C] {W X Y Z : C}
    {a : W ⟶ X} {b : X ⟶ Y}
    (ha : Function.Bijective (fun q : X ⟶ Z => a ≫ q))
    (hb : Function.Bijective (fun q : Y ⟶ Z => b ≫ q)) :
    Function.Bijective (fun q : Y ⟶ Z => (a ≫ b) ≫ q) := by
  simp only [Category.assoc]
  exact ha.comp hb

private theorem pcs_map_follow {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D)
    {W : D} {X Y Z : C} {a : W ⟶ P.obj Y} {d : W ⟶ P.obj X}
    {b : X ⟶ Y} (h : a = d ≫ P.map b) (c : Y ⟶ Z) :
    a ≫ P.map c = d ≫ P.map (b ≫ c) := by rw [h, Category.assoc, Functor.map_comp]

private theorem pcs_unit_descent {C : Type*} [Category* C] {W X Y Z : C}
    {a : W ⟶ X} {b : X ⟶ Y} {u : W ⟶ Y} {t : Y ⟶ Z} {s : X ⟶ Z} {e : W ⟶ Z}
    (h : a ≫ b = u) (ht : b ≫ t = s) (ha : a ≫ s = e) : u ≫ t = e := by
  rw [← h, Category.assoc, ht, ha]

private theorem pcs_nat {C D : Type*} [Category* C] [Category* D] {P : C ⥤ C}
    (Q : C ⥤ D) (η₀ : 𝟭 C ⟶ P) {X Y : C} (f : X ⟶ Y) :
    Q.map (η₀.app X) ≫ Q.map (P.map f) = Q.map f ≫ Q.map (η₀.app Y) := by
  rw [← Q.map_comp, ← Q.map_comp]
  exact congrArg Q.map (η₀.naturality f).symm

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase J.prism p
local notation "C(" f ")" => DerivedCategory.Plus.ι.obj (completedSiteCohomology f N k)
local notation "U" => raise Â
local notation "V" => restrictAdicRaised G
local notation "R" => restrictBase J.prism p
local notation "L(" f ")" => Functor.obj R (KpB f N k p J)
local notation "M(" f ")" => markedCharts f N k p J
local notation "η" => completionUnit (Ideal.span {(p.val : Â)}) (Submodule.fg_span_singleton _)
local notation "Ib" => Ideal.map (toCompletedBase J.prism p) (Ideal.span {(p.val : Â)} ⊔ J.prism.I)
local notation "ℭ" => Masullo.PartII.Chapter2.Chart f

private theorem pcs_dc_marked [Smooth f] (a : SimplexCategory) :
    TauCeti.IsDerivedComplete Ib ((KpAlgebra f N k p J).obj a) :=
  TauCeti.IsDerivedComplete.pi (fun s : Fin (a.len + 1) ⥤ ℭ × SimplexCategory =>
    test_ring_complete ((M(f)).test.obj (s.obj (Fin.last a.len))))

private theorem pcs_dc_restricted [Smooth f] : IsDerivedCompleteAt L(f) (p.val : Â) :=
  restricted_total_complete (toCompletedBase J.prism p)
    (Ideal.span {(p.val : Â)} ⊔ J.prism.I) (KpAlgebra f N k p J)
    (pcs_dc_marked f N k p J) (p.val : Â)
    (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))

local notation "Site(" f ")" => DerivedCategory.Plus.ι.obj (siteCohomology f N k)
local notation "Ext" => derivedBaseChange (algebraMap A Â)
local notation "Orig(" f ")" => Functor.obj U (Functor.obj Ext Site(f))
local notation "μ(" f ")" => CategoryTheory.Functor.map U (completionMap f N k)
local notation "ξ(" f ")" => μ(f) ≫ CategoryTheory.Functor.map U (NatTrans.app η C(f))
local notation "b₀" => algebraMap A Â (UncompletedSiteCompletion.generator N)
local notation "pull(" π "," f ")" => CategoryTheory.Functor.map U
  (CategoryTheory.Functor.map Ext (CategoryTheory.Functor.map DerivedCategory.Plus.ι (siteRestriction π f N k)))

private theorem pcs_b_generator : completedIdeal G = Ideal.span {b₀} := by
  rw [completedIdeal, (UncompletedSiteCompletion.generator_spec N).1, Ideal.map_span, Set.image_singleton]

private theorem pcs_dc_divisor [Smooth f] : IsDerivedCompleteAt L(f) b₀ :=
  restricted_total_complete (toCompletedBase J.prism p)
    (Ideal.span {(p.val : Â)} ⊔ J.prism.I) (KpAlgebra f N k p J)
    (pcs_dc_marked f N k p J) b₀ (Ideal.mem_sup_right (by
      rw [J.ideal_eq]
      exact Ideal.mem_map_of_mem _ (by
        rw [(UncompletedSiteCompletion.generator_spec N).1]
        exact Ideal.mem_span_singleton_self _)))

private theorem pcs_reflect [Smooth f] :
    IsDerivedCompleteAt ((U).obj C(f)) b₀ ∧
    ∀ E, IsDerivedCompleteAt E b₀ → Function.Bijective
      fun q : (U).obj C(f) ⟶ E => μ(f) ≫ q :=
  raised_completion_reflection (hI := completedIdeal_fg) (pcs_b_generator N) (completionMap f N k)
    (completedSiteCohomology_iso_completedSiteComplex f N k).exists.choose
    (completedSiteCohomology_iso_completedSiteComplex f N k).exists.choose_spec

private def pcs_scalar_unit : Site(f) ⟶ (restrictAdic G).obj (Functor.obj Ext Site(f)) :=
  (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
    (algebraMap A Â)).adjunction.unit.app _

private theorem pcs_scalar_fac :
    DerivedCategory.Plus.ι.map (completionTheta f N k) =
      pcs_scalar_unit f N k ≫ (restrictAdic G).map (completionMap f N k) := by
  let ad := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
    (algebraMap A Â)).adjunction
  exact ((ad.homEquiv _ _).apply_symm_apply
    (DerivedCategory.Plus.ι.map (completionTheta f N k))).symm

private def pcs_to_factorial :
    (raise A).obj Site(f) ⟶ (V).obj Orig(f) :=
  (raise A).map (pcs_scalar_unit f N k) ≫
    (restrictRaise (algebraMap A Â)).hom.app (Functor.obj Ext Site(f))

private theorem pcs_to_factorial_fac :
    siteToKp f N k p = pcs_to_factorial f N k ≫ (V).map (ξ(f)) := by
  have h : DerivedCategory.Plus.ι.map (completionTheta f N k) ≫
      (restrictAdic G).map ((η).app C(f)) =
        pcs_scalar_unit f N k ≫ (restrictAdic G).map (completionMap f N k ≫ (η).app C(f)) := by
    exact pcs_map_follow (restrictAdic G) (pcs_scalar_fac f N k) _
  unfold siteToKp
  erw [h, ← CategoryTheory.Functor.map_comp (U)]
  exact pcs_base_square (raise A) (U) (restrictAdic G) (V)
    (restrictRaise (algebraMap A Â)) (pcs_scalar_unit f N k)
    (completionMap f N k ≫ (η).app C(f))

private def pcs_completed_unit :
    (DerivedCategory.singleFunctor (ModuleCat.{u} Â) 0).obj (ModuleCat.of Â Â) ⟶ C(f) :=
  (DerivedCategory.Plus.singleFunctorιIso (ModuleCat.{u} Â) 0).inv.app (ModuleCat.of Â Â) ≫
    DerivedCategory.Plus.ι.map ((qSingleIso (ModuleCat.of Â Â)).inv ≫ completedUnitClass f N k)

private theorem pcs_unit_fac :
    KpUnit f N k p = pcs_completed_unit f N k ≫ (η).app C(f) :=
  (Category.assoc _ _ _).symm

private theorem pcs_prime_natural [Smooth f] :
    (U).map ((η).app C(f)) ≫ (U).map (KpRestriction π f N k p) =
      (U).map (completedRestriction π f N k) ≫ (U).map ((η).app C(π ≫ f)) := by
  exact pcs_nat (U) (η) (completedRestriction π f N k)

private theorem pcs_both_natural [Smooth f] :
    (ξ(f)) ≫ (U).map (KpRestriction π f N k p) = pull(π,f) ≫ (ξ(π ≫ f)) := by
  have hμ : μ(f) ≫ (U).map (completedRestriction π f N k) = pull(π,f) ≫ μ(π ≫ f) := by
    rw [← Functor.map_comp, ← Functor.map_comp, completedRestriction_comm]
  exact pcs_trans_square hμ (pcs_prime_natural π f N k p)

private theorem pcs_joint_universal [Smooth f] :
    Function.Bijective (fun q : (U).obj (Kp f N k p) ⟶ L(π ≫ f) => (ξ(f)) ≫ q) := by
  exact pcs_bijective_comp ((pcs_reflect f N k).2 _ (pcs_dc_divisor (π ≫ f) N k p J))
    (raised_prime_bijective C(f) (p.val : Â) _ (pcs_dc_restricted (π ≫ f) N k p J))

local notation "F(" i ")" => (AllOrders.adams N
  (Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))) k
  (Masullo.PartII.Chapter2.Chart.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)

private def pcs_finite_square [Smooth f] (t : Orig(f) ⟶ L(f))
    (i : ℭ × SimplexCategory) (m : ℕ)
    (q : (ModuleCat.uliftFunctor.{u+1,u} A).obj ((levelModules f N k).obj (i, OrderDual.toDual (chartOrder p m))) ⟶
      (ModuleCat.uliftFunctor.{u+1,u} A).obj (ModuleCat.of A (F(i) ⧸ H(i) ^ m))) : Prop :=
  let R₀ := ModuleCat.restrictScalars.{u+1} (toCompletedBase J.prism p)
  let V₀ := ModuleCat.restrictScalars.{u+1} (algebraMap A Â)
  let W := ModuleCat.uliftFunctor.{u+1,u} A
  let Z := (structureModules (J.structureMap f) J.normalization p).obj ((M(f)).test.obj i)
  let a := chartReduction f N k p J (M(f)) i m
  pcs_to_factorial f N k ≫ (V).map
      (t ≫ (R).map (chartValue f N k p J i) ≫
        (R₀.mapDerivedCategorySingleFunctor 0).hom.app Z) ≫
      (V₀.mapDerivedCategorySingleFunctor 0).hom.app (R₀.obj Z) ≫
      (DerivedCategory.singleFunctor _ 0).map a.d =
    (raise A).map (levelProjection f N k (i, OrderDual.toDual (chartOrder p m))) ≫
      (W.mapDerivedCategorySingleFunctor 0).hom.app _ ≫
      (DerivedCategory.singleFunctor _ 0).map q

private def pcs_vertex_compat [Smooth f] (t : Orig(f) ⟶ L(f)) (C : ℭ) (m : ℕ) : Prop :=
    let i := (C, SimplexCategory.mk 0)
    let T := Classical.choice (factorialChartMap_nonempty f N k p J (M(f)) i)
    let r := chartOrder p m
    ∃ q : (ModuleCat.uliftFunctor.{u+1,u} A).obj ((levelModules f N k).obj (i, OrderDual.toDual r)) ⟶
        (ModuleCat.uliftFunctor.{u+1,u} A).obj (ModuleCat.of A (F(i) ⧸ H(i) ^ m)),
      (∀ x : T.S.limit, q.hom (ULift.up (Ideal.Quotient.factor (T.level r).le (x.val r.natPred))) =
        ULift.up (AdicCompletion.evalₐ H(i) m (T.t x))) ∧
      pcs_finite_square f N k p J t i m q

/-- A chart map on the original factorial cohomology after scalar
extension. Its cone is tested only on the closed fibre. The unit
comes from the same class before both completions. The comparison of
projections only tests the zeroth simplex of a presentation. -/
private structure PcsFactorialMap [Smooth f] where
  t : Orig(f) ⟶ L(f)
  fibre : ClosedFibreIso b₀ (p.val : Â) t
  unit : ∃ a : (U).obj ((DerivedCategory.singleFunctor (ModuleCat.{u} Â) 0).obj
      (ModuleCat.of Â Â)) ⟶ Orig(f),
    a ≫ μ(f) = (U).map (pcs_completed_unit f N k) ∧
    a ≫ t = degreeZeroBaseMap J.prism p (baseUnitMap J.prism p) ≫
      (R).map (totalUnit (KpAlgebra f N k p J))
  compat (C : ℭ) (m : ℕ) : pcs_vertex_compat f N k p J t C m

private theorem pcs_chart_natural [Smooth f] {i j : ℭ × SimplexCategory} (g : i ⟶ j) :
    let Z := (M(f)).test ⋙ structureModules (J.structureMap f) J.normalization p
    chartValue f N k p J i ≫ (DerivedCategory.singleFunctor _ 0).map (Z.map g) =
      chartValue f N k p J j :=
  replacement_vertex ((M(f)).test ⋙ PrismTest.rings (J.structureMap f) J.normalization p) g

private theorem pcs_pre_vertex {C : Type*} [Category* C] {W X Y Z : C}
    (u : W ⟶ X) {a : X ⟶ Y} {b : X ⟶ Z} {r : Y ⟶ Z} (h : a ≫ r = b) :
    (u ≫ a) ≫ r = u ≫ b := by rw [Category.assoc, h]

private theorem pcs_level_natural [Smooth f] {i j : Index f} (g : i ⟶ j) :
    levelProjection f N k i ≫ (DerivedCategory.singleFunctor _ 0).map ((levelModules f N k).map g) =
      levelProjection f N k j :=
  siteProjection_map f N k g

-- Pull the two coefficient maps back to a vertex. The simplex operator
-- gives an edge in the replacement and an arrow of the factorial diagram.
private theorem pcs_compat_vertex [Smooth f] (b : PcsFactorialMap f N k p J)
    (i : ℭ × SimplexCategory) (m : ℕ) :
    pcs_finite_square f N k p J b.t i m (chartReduction f N k p J (M(f)) i m).q := by
  let R₀ := ModuleCat.restrictScalars.{u+1} (toCompletedBase J.prism p)
  let V₀ := ModuleCat.restrictScalars.{u+1} (algebraMap A Â)
  let W := ModuleCat.uliftFunctor.{u+1,u} A
  let r := chartOrder p m
  let j := (i.1, SimplexCategory.mk 0)
  let g : j ⟶ i := (𝟙 i.1, SimplexCategory.Hom.mk (OrderHom.const _ 0))
  let g' : (j, OrderDual.toDual r) ⟶ (i, OrderDual.toDual r) := (g, 𝟙 _)
  let z := (M(f)).test ⋙ structureModules (J.structureMap f) J.normalization p
  let u := (levelModules f N k).map g'
  let a := chartReduction f N k p J (M(f)) j m
  let a' := chartReduction f N k p J (M(f)) i m
  obtain ⟨v, hd, hq⟩ := marked_reduction_naturality f N k p J (M(f)) g m r
    a.bound a'.bound a.d a'.d a.q a'.q a.hd a'.hd a.hq a'.hq
  have hv := pcs_pre_vertex b.t (transport_projection (R₀.mapDerivedCategorySingleFunctor 0).hom
    (z.map g) (pcs_chart_natural f N k p J g))
  have hl := transport_projection (W.mapDerivedCategorySingleFunctor 0).hom u
    (pcs_level_natural f N k g')
  refine Eq.trans (compare_projections (V₀.mapDerivedCategorySingleFunctor 0).hom
    (R₀.map (z.map g)) hv (pcs_to_factorial f N k) a'.d a'.q (W.map u) hl v hd hq ?_)
    (Category.assoc _ _ _)
  obtain ⟨q, hq₀, he⟩ := b.compat i.1 m
  have h := factorialChartMap_unique f N k p J (M(f)) j m
    (Classical.choice (factorialChartMap_nonempty f N k p J (M(f)) j)) q hq₀
  subst q
  exact he.trans (Category.assoc _ _ _).symm

private def factorialMapOfSite [Smooth f] {t : Orig(f) ⟶ L(f)}
    (a : IsSiteChartMap f N k p J t) : PcsFactorialMap f N k p J where
  t := t
  fibre := a.fibre
  unit := IsSiteChartMap.unit_completion f N k p J a (thetaUnit f N k)
  compat C m := by
    obtain ⟨q, hq, hs⟩ := a.factorial (C, SimplexCategory.mk 0) m
    refine ⟨q, hq, ?_⟩
    unfold SiteFiniteSquare at hs
    unfold raisedProjection at hs
    exact hs.trans (Category.assoc _ _ _)

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–203. The map out of the
original factorial cohomology to the marked cochains commutes with
étale restriction and is an equivalence modulo I and p. -/
private theorem pcs_chart_comparison :
    ∃ b : ∀ {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth g],
      PcsFactorialMap g N k p J,
    ∀ {X Y : Scheme.{u}} (π : Y ⟶ X) [Etale π]
      (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
      let ρ := (marked_restriction_iso π f N k p J (M(f)) (M(π ≫ f))).choose
      let r := (marked_pullback π f N k p J (M(f)) (M(π ≫ f)) ρ).choose
      (b f).t ≫ (R).map ((total B).map r) = pull(π,f) ≫ (b (π ≫ f)).t := by
  obtain ⟨b,hb,hres⟩ := site_chart_comparison N k p J
  exact ⟨fun g _ => factorialMapOfSite g N k p J (hb g), fun π _ g _ => hres π g⟩

private theorem pcs_precomp {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D)
    {W X Y : C} {Z : D} {u : W ⟶ Y} {w : W ⟶ X} {t : X ⟶ Y} (h : u = w ≫ t)
    {e : P.obj Y ⟶ Z} {m : P.obj X ⟶ Z} (he : P.map t ≫ e = m) :
    P.map u ≫ e = P.map w ≫ m := by rw [h, P.map_comp, Category.assoc, he]

private theorem pcs_compat {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D)
    {W X Y Z : C} {A B₀ : D} {u : A ⟶ P.obj X} {w : A ⟶ P.obj W}
    {t : W ⟶ X} (h : u = w ≫ P.map t) {e : X ⟶ Y} {m : W ⟶ Y}
    (he : t ≫ e = m) {g : Y ⟶ Z} {q : P.obj Z ⟶ B₀} :
    u ≫ P.map (e ≫ g) ≫ q = w ≫ P.map (m ≫ g) ≫ q := by
  rw [h, Category.assoc, ← Category.assoc (P.map t), ← P.map_comp, ← Category.assoc t, he]

private theorem pcs_at_scheme [Smooth f] (b : PcsFactorialMap f N k p J) :
    ∃ e : SiteRealization f N k p J, (ξ(f)) ≫ e.iso.hom = b.t := by
  obtain ⟨hy, hu⟩ := pcs_reflect f N k
  obtain ⟨t, ht, hp⟩ := extend_closed_fibre b.fibre μ(f) hu hy (pcs_dc_divisor f N k p J)
  obtain ⟨e, he⟩ := prime_iso_of_cone C(f) (p.val : Â) t (pcs_dc_restricted f N k p J) hp
  have he' : (ξ(f)) ≫ e.hom = b.t :=
    (Category.assoc _ _ _).trans ((congrArg (μ(f) ≫ ·) he).trans ht)
  obtain ⟨a, ha, ha'⟩ := b.unit
  refine ⟨⟨e, (pcs_precomp (U) (pcs_unit_fac f N k p) he).trans ?_, ?_⟩, he'⟩
  · exact pcs_unit_descent ha ht ha'
  intro i m
  let a := chartReduction f N k p J (M(f)) i m
  refine ⟨chartOrder p m, a.bound, a.d, a.q, a.hd, a.hq, ?_⟩
  exact (pcs_compat (V) (pcs_to_factorial_fac f N k p) he').trans
    (pcs_compat_vertex f N k p J b i m)

private theorem pcs_naturality {C : Type*} [Category* C] {X X' Y Y' Z Z' : C}
    {u : X ⟶ Y} {v : X' ⟶ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}
    {e : Y ⟶ Z} {e' : Y' ⟶ Z'} {a : X ⟶ Z} {b : X' ⟶ Z'}
    (h₀ : Function.Bijective fun t : Y ⟶ Z' => u ≫ t)
    (h₁ : u ≫ g = f ≫ v) (h₂ : u ≫ e = a) (h₃ : v ≫ e' = b) (h₄ : a ≫ h = f ≫ b) :
    e ≫ h = g ≫ e' := by
  apply h₀.injective
  change u ≫ e ≫ h = u ≫ g ≫ e'
  rw [← Category.assoc, h₂, h₄, ← Category.assoc, h₁, Category.assoc, h₃]

end

section Natural

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase J.prism p
local notation "M(" g ")" => markedCharts g N k p J

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Realizing the site on
marked charts commutes with restriction. The vertical map on cochains
pulls back strings of charts and uses the identification of the same
marked envelope viewed over X and over Y. -/
structure SiteRealizations where
  atScheme {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth g] :
    SiteRealization g N k p J
  restrict {X Y : Scheme.{u}} (π : Y ⟶ X) [Etale π]
      (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] :
    let v := (restrictChart π f).prod (𝟭 SimplexCategory)
    ∃ (ρ : v ⋙ (M(f)).test ≅ (M(π ≫ f)).test ⋙ includeTests π f N p J)
      (r : KpAlgebra f N k p J ⟶ KpAlgebra (π ≫ f) N k p J),
      (∀ i x, (PrismTest.Hom.ring (ρ.hom.app i)).hom ((M(f)).poly (v.obj i) x) =
        (M(π ≫ f)).poly i x) ∧
      (∀ a (x : (KpAlgebra f N k p J).obj a)
        (s : Fin (a.len+1) ⥤ Masullo.PartII.Chapter2.Chart (π ≫ f) × SimplexCategory),
        (r.app a).hom x s =
          (PrismTest.Hom.ring (ρ.hom.app (s.obj (Fin.last a.len)))).hom (x (s ⋙ v))) ∧
      (atScheme f).iso.hom ≫ (restrictBase J.prism p).map ((total B).map r) =
        (raise Â).map (KpRestriction π f N k p) ≫ (atScheme (π ≫ f)).iso.hom

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The canonical identifications form a
simultaneous realization on all smooth schemes. -/
@[expose] def canonicalRealizations : SiteRealizations N k p J where
  atScheme g _ := canonicalRealization g N k p J
  restrict π _ f _ :=
    ⟨(marked_restriction_iso π f N k p J M(f) M(π ≫ f)).choose,
      (marked_pullback π f N k p J M(f) M(π ≫ f) _).choose,
      (marked_restriction_iso π f N k p J M(f) M(π ≫ f)).choose_spec,
      (marked_pullback π f N k p J M(f) M(π ≫ f) _).choose_spec,
      canonicalUnderlying_restrict π f N k p J⟩

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The identification with
the completed site can be made simultaneously on all smooth schemes,
using the same chart projection at every factorial order. -/
theorem siteRealizations_nonempty : Nonempty (SiteRealizations N k p J) := by
  obtain ⟨b, hb⟩ := pcs_chart_comparison N k p J
  let e {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth g] :=
    (pcs_at_scheme g N k p J (b g)).choose
  refine ⟨⟨e, ?_⟩⟩
  intro X Y π _ f _ v
  have hρ := marked_restriction_iso π f N k p J (M(f)) (M(π ≫ f))
  have hr := marked_pullback π f N k p J (M(f)) (M(π ≫ f)) hρ.choose
  refine ⟨hρ.choose, hr.choose, hρ.choose_spec, hr.choose_spec, ?_⟩
  exact pcs_naturality
    (pcs_joint_universal π f N k p J)
    (pcs_both_natural π f N k p)
    (pcs_at_scheme f N k p J (b f)).choose_spec
    (pcs_at_scheme (π ≫ f) N k p J (b (π ≫ f))).choose_spec (hb π f)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The underlying complex
of the B-algebra is Kₚ of the uncompleted site. We use the unique realization
extending the map on strings of charts before completion. -/
@[expose] def KpUnderlying [Smooth f] :
    (raise Â).obj (Kp f N k p) ≅ (restrictBase J.prism p).obj (KpB f N k p J) :=
  ((canonicalRealizations N k p J).atScheme f).iso

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The B-algebra unit
restricts to the given unit class of the completed structure sheaf. -/
theorem KpUnderlying_unit [Smooth f] :
    (raise Â).map (KpUnit f N k p) ≫ (KpUnderlying f N k p J).hom =
      degreeZeroBaseMap J.prism p (baseUnitMap J.prism p) ≫
        (restrictBase J.prism p).map (totalUnit (KpAlgebra f N k p J)) :=
  ((canonicalRealizations N k p J).atScheme f).unit

local notation "P(" g ")" => Functor.obj (prismaticSections (JointCompletion.structureMap J g)
  J.normalization p)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The named comparison
(II.3.7.1.6) over B evaluates prismatic cochains on all the marked
diagonals of (II.3.7.1.7). -/
@[expose] def alphaB [Smooth f] :
    P(f) (wholeSpace X) ⟶ KpB f N k p J :=
  (testTotal_exists f N p J).choose.hom ≫ (total B).map (alphaAlgebra f N k p J)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Equation (II.3.7.1.6)
with target the original Kₚ after forgetting scalars and lifting universes. -/
@[expose] def alpha [Smooth f] :
    (restrictBase J.prism p).obj (P(f) (wholeSpace X)) ⟶ (raise Â).obj (Kp f N k p) :=
  (restrictBase J.prism p).map (alphaB f N k p J) ≫ (KpUnderlying f N k p J).inv

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Restriction of prismatic
sections by precomposition of cochains with the inclusion of tests over Y. -/
@[expose] def prismaticRestriction :
    P(f) (wholeSpace X) ⟶ P(π ≫ f) (wholeSpace Y) :=
  (testTotal_exists f N p J).choose.hom ≫
    (total B).map (restrictTests π f N p J) ≫ (testTotal_exists (π ≫ f) N p J).choose.inv

end Natural


section TotalMaps

open AlgebraicTopology
open scoped Simplicial

variable {R : Type u} [CommRing R] {C D : CosimplicialObject (CommAlgCat.{u+1} R)}
local notation "U" => (forget₂ (CommAlgCat R) (AlgCat R) ⋙ forget₂ (AlgCat R) (ModuleCat R))

/-- Morphisms of cosimplicial algebras preserve the derived unit. -/
theorem totalUnit_map (g : C ⟶ D) :
    totalUnit C ≫ (total R).map g = totalUnit D := by
  let f := AlternatingCofaceMapComplex.map (Functor.whiskerRight g U)
  change _ ≫ DerivedCategory.Q.map (HomologicalComplex.extendMap f
    ComplexShape.embeddingUpNat) = _
  unfold totalUnit degreeZeroClass
  rw [← Functor.map_comp, Category.assoc, ← HomologicalComplex.extendMap_comp]
  congr 3
  apply (CochainComplex.fromSingle₀Equiv _ _).injective
  apply Subtype.ext
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => (g.app ⦋0⦌).hom.commutes x.down

/-- Evaluation of a map of cosimplicial algebras at degree zero. -/
theorem total_map_projection (g : C ⟶ D) {M : ModuleCat.{u+1} R}
    (m : (D ⋙ U).obj ⦋0⦌ ⟶ M) :
    (total R).map g ≫ totalProjection D m = totalProjection C ((U).map (g.app ⦋0⦌) ≫ m) := by
  let f := AlternatingCofaceMapComplex.map (Functor.whiskerRight g U)
  change DerivedCategory.Q.map (HomologicalComplex.extendMap f
    ComplexShape.embeddingUpNat) ≫ _ = _
  unfold totalProjection degreeZeroProjection
  rw [← Functor.map_comp, ← Category.assoc, ← HomologicalComplex.extendMap_comp]
  congr 3
  apply (CochainComplex.toSingle₀Equiv _ _).injective
  rfl

end TotalMaps

section
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)
  [Smooth f]

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase J.prism p
local notation "M" => markedCharts f N k p J
local notation "T" => PrismTest (JointCompletion.structureMap J f) J.normalization p
local notation "D" => PrismTest.rings (JointCompletion.structureMap J f) J.normalization p
local notation "Ib" => Ideal.map (toCompletedBase J.prism p) (Ideal.span {(p.val : Â)} ⊔ J.prism.I)
local notation "ℭ" => Masullo.PartII.Chapter2.Chart f
local notation "P(" i ")" => MvPolynomial
  (Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))) A
local notation "c" => RingHom.comp (toCompletedBase J.prism p) (algebraMap A Â)
local notation "t₁" => CategoryTheory.Functor.map (testCochains B)
  (alphaAlgebra f N AllOrders.Choice.primePower p J)

omit [Smooth f] in
private theorem pcs_dc_source (a : SimplexCategory) :
    TauCeti.IsDerivedComplete Ib ((replacement D).obj a) :=
  TauCeti.IsDerivedComplete.pi (fun s : Fin (a.len + 1) ⥤ T =>
    test_ring_complete (s.obj (Fin.last a.len)))

private theorem pcs_regular_marked (x : A) (hx : IsLeftRegular x) (i : ℭ × SimplexCategory) :
    IsSMulRegular (((M).test.obj i).ring) ((c) x) := by
  let e := (M).ring i
  have he : e.symm (algebraMap B ((M).test.obj i).ring ((c) x)) = _ :=
    (congrArg e.symm (((M).base i x).symm.trans
      ((M).poly_eq i (algebraMap A P(i) x)))).trans (e.symm_apply_apply _)
  intro y z h
  change (c) x • y = (c) x • z at h
  rw [Algebra.smul_def, Algebra.smul_def] at h
  have h' := congrArg e.symm h
  rw [map_mul, map_mul, he] at h'
  exact e.symm.injective (jointAdams_regular_base f N k p i x hx h')

private theorem pcs_regular_cochains (x : A) (hx : IsLeftRegular x) (a : SimplexCategory) :
    IsSMulRegular ((KpAlgebra f N k p J).obj a) ((c) x) := by
  intro y z h
  change (c) x • y = (c) x • z at h
  exact funext fun s => pcs_regular_marked f N k p J x hx (s.obj (Fin.last a.len)) (congrFun h s)

private theorem pcs_pair_marked (x : A) (hx : IsLeftRegular x)
    (hI : G.I = Ideal.span {x}) (i : ℭ × SimplexCategory)
    (y z : ((M).test.obj i).ring) (h : (p.val : B) • y = (c) x • z) :
    ∃ w, y = (c) x • w := by
  let e := (M).ring i
  have he : e.symm (algebraMap B ((M).test.obj i).ring ((c) x)) = _ :=
    (congrArg e.symm (((M).base i x).symm.trans
      ((M).poly_eq i (algebraMap A P(i) x)))).trans (e.symm_apply_apply _)
  rw [Algebra.smul_def, Algebra.smul_def] at h
  have h' := congrArg e.symm h
  rw [map_mul, map_mul, map_natCast, map_natCast, he] at h'
  obtain ⟨w, hw⟩ := jointAdams_pair f N k p i x hx hI (e.symm y) (e.symm z) h'
  refine ⟨e w, e.symm.injective ?_⟩
  rw [Algebra.smul_def, map_mul, he, e.symm_apply_apply]
  exact hw

private theorem pcs_pair_cochains (x : A) (hx : IsLeftRegular x)
    (hI : G.I = Ideal.span {x}) (a : SimplexCategory)
    (y z : (KpAlgebra f N k p J).obj a) (h : (p.val : B) • y = (c) x • z) :
    ∃ w, y = (c) x • w := by
  choose w hw using fun s : Fin (a.len + 1) ⥤ ℭ × SimplexCategory =>
    pcs_pair_marked f N k p J x hx hI (s.obj (Fin.last a.len)) (y s) (z s) (congrFun h s)
  exact ⟨w, funext hw⟩

include N in
private theorem pcs_regular_prime : IsLeftRegular (p.val : A) := by
  have := N.torsionFree
  rw [isLeftRegular_iff_right_eq_zero_of_mul]
  intro y hy
  exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (Int.natCast_ne_zero.mpr p.property.ne_zero)).mp
    (by simpa only [zsmul_eq_mul, Int.cast_natCast] using hy)

/-- Paper: Complete Theorem II.3.7.1.2, pp. 203–204. Evaluation from
the derived closed fibre of the full test cochains to the ordinary
closed fibre of the prime-power marked cochains. Reduce by a regular
generator of I when present, then by p. -/
private theorem pcs_fibre_evaluation :
    (G.I = ⊥ → QuasiIso (quotientEvaluation (p.val : B) t₁)) ∧
    ∀ x : A, IsLeftRegular x → G.I = Ideal.span {x} →
      QuasiIso (quotientEvaluation (p.val : B) (quotientEvaluation ((c) x) t₁)) := by
  exact FibreEval.marked_fibre_evaluation f N .primePower p J (markedCharts f N .primePower p J)

private theorem pcs_evaluation : QuasiIso t₁ := by
  have hp : (p.val : B) ∈ Ib := by
    rw [← map_natCast (toCompletedBase J.prism p)]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  rcases N.principal with hI | ⟨x, hx, hI⟩
  · have hreg := pcs_regular_cochains f N .primePower p J _ (pcs_regular_prime N p)
    rw [map_natCast] at hreg
    exact lift_quotient_evaluation _ (pcs_dc_source f N p J) (pcs_dc_marked f N .primePower p J)
      hp hreg ((pcs_fibre_evaluation f N p J).1 hI)
  · have h : (c) x ∈ Ib := by
      apply Ideal.mem_map_of_mem
      apply Ideal.mem_sup_right
      rw [J.ideal_eq]
      exact Ideal.mem_map_of_mem _ (hI.symm ▸ Ideal.mem_span_singleton_self x)
    exact lift_closed_evaluation _ (pcs_dc_source f N p J) (pcs_dc_marked f N .primePower p J)
      h hp (pcs_regular_cochains f N .primePower p J x hx) (pcs_pair_cochains f N .primePower p J x hx hI)
      ((pcs_fibre_evaluation f N p J).2 x hx hI)

end

section Comparison

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase J.prism p
local notation "M" => markedCharts f N k p J
local notation "D" => PrismTest.rings (JointCompletion.structureMap J f) J.normalization p
local notation "E" => testTotal_exists f N p J

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Evaluation on the full
diagram of marked envelopes is a quasi-isomorphism. -/
theorem alphaAlgebra_isIso [Smooth f] :
    IsIso ((total B).map (alphaAlgebra f N k p J)) := by
  let M₀ := markedCharts f N .primePower p J
  obtain ⟨ρ⟩ := marked_choices_iso f N .primePower p J M₀ k M
  obtain ⟨e, he⟩ := replacement_change (Functor.isoWhiskerRight ρ D)
  let e' : KpAlgebra f N .primePower p J ≅ KpAlgebra f N k p J := e
  have h : (total B).map (alphaAlgebra f N .primePower p J ≫ e'.hom) =
      (total B).map (alphaAlgebra f N k p J) :=
    evaluateStrings_iso D M₀.test (M).test ρ _ fun a x s =>
      he a (((alphaAlgebra f N .primePower p J).app a).hom x) s
  have : IsIso ((total B).map (alphaAlgebra f N .primePower p J)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat.{u+1} B)
      ((testCochains B).map (alphaAlgebra f N .primePower p J))).mpr (pcs_evaluation f N p J)
  rw [← h, Functor.map_comp]
  infer_instance

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Clause c2. The comparison
is an equivalence over B represented by a map of cosimplicial commutative
B-algebras. It induces α on the original Kₚ and carries the unit to KpUnit. -/
theorem alpha_multiplicative [Smooth f] :
    IsIso (alphaB f N k p J) ∧ IsIso (alpha f N k p J) ∧
    prismaticUnit (J.structureMap f) J.normalization p (wholeSpace X) ≫ alphaB f N k p J =
      totalUnit (KpAlgebra f N k p J) ∧
    (∀ a (x y : (replacement D).obj a),
      ((alphaAlgebra f N k p J).app a).hom (x * y) =
        ((alphaAlgebra f N k p J).app a).hom x * ((alphaAlgebra f N k p J).app a).hom y) ∧
    alpha f N k p J ≫ (KpUnderlying f N k p J).hom =
      (restrictBase J.prism p).map ((E).choose.hom ≫ (total B).map (alphaAlgebra f N k p J)) ∧
    degreeZeroBaseMap J.prism p (baseUnitMap J.prism p) ≫
        (restrictBase J.prism p).map
          (prismaticUnit (J.structureMap f) J.normalization p (wholeSpace X)) ≫
          alpha f N k p J = (raise Â).map (KpUnit f N k p) := by
  have : IsIso (alphaB f N k p J) :=
    IsIso.comp_isIso' (E).choose.isIso_hom (alphaAlgebra_isIso f N k p J)
  have hu : prismaticUnit (J.structureMap f) J.normalization p (wholeSpace X) ≫
      alphaB f N k p J = totalUnit (KpAlgebra f N k p J) := by
    unfold alphaB
    erw [← Category.assoc, (E).choose_spec.1]
    exact totalUnit_map (alphaAlgebra f N k p J)
  refine ⟨inferInstance, ?_, hu, fun _ _ _ => map_mul _ _ _, ?_, ?_⟩
  · unfold alpha
    infer_instance
  · simp only [alpha, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  · apply (cancel_mono (KpUnderlying f N k p J).hom).mp
    rw [KpUnderlying_unit]
    simp only [alpha, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    erw [← Functor.map_comp, hu]
    rfl

local notation "𝒞" => Masullo.PartII.Chapter2.Chart f × SimplexCategory
local notation "P(" i ")" => MvPolynomial
  (Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))) A

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Clause c4. In every degree
α is evaluated simultaneously on all affine étale charts and all finite
generating sets. For any two changes to a common presentation the marked
values of any two polynomial lifts of the same section agree modulo J.
No I-crystalline hypothesis enters. -/
theorem alpha_charts [Smooth f] :
    alpha f N k p J ≫ (KpUnderlying f N k p J).hom =
      (restrictBase J.prism p).map ((E).choose.hom ≫ (total B).map (alphaAlgebra f N k p J)) ∧
    (∀ i : 𝒞,
      let S := (M).test.obj i
      alphaB f N k p J ≫ chartValue f N k p J i =
        (prismaticSections (J.structureMap f) J.normalization p).map
          (Quiver.Hom.op (MorphismProperty.Over.homMk S.space.hom
            (Category.comp_id _) : S.space ⟶ (wholeSpace X).unop)) ≫
          prismaticProjection (J.structureMap f) J.normalization p S) ∧
    (∀ a (x : (replacement D).obj a) (s : Fin (a.len + 1) ⥤ 𝒞),
      ((alphaAlgebra f N k p J).app a).hom x s = x (s ⋙ (M).test)) ∧
    ∀ (i j t : 𝒞) (g : i ⟶ t) (h : j ⟶ t) (x : P(i)) (y : P(j)),
      g.1.base.left.unop (i.1.evaluation i.2.len x) =
        h.1.base.left.unop (j.1.evaluation j.2.len y) →
      Ideal.Quotient.mk (cartierIdeal J.prism p ((M).test.obj t).ring)
        ((PrismTest.Hom.ring ((M).test.map g)).hom
          ((M).poly i (AllOrders.polyPsi G _ p.val p.property.ne_zero x))) =
      Ideal.Quotient.mk (cartierIdeal J.prism p ((M).test.obj t).ring)
        ((PrismTest.Hom.ring ((M).test.map h)).hom
          ((M).poly j (AllOrders.polyPsi G _ p.val p.property.ne_zero y))) := by
  refine ⟨?_, ?_, fun _ _ _ => rfl, ?_⟩
  · simp only [alpha, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  · intro i
    refine Eq.trans ?_ ((E).choose_spec.2 ((M).test.obj i))
    unfold alphaB chartValue
    erw [Category.assoc, total_map_projection]
    unfold testProjection
    apply congrArg ((E).choose.hom ≫ ·)
    apply congrArg (totalProjection _)
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    have hi : (Functor.const (Fin 1)).obj i ⋙ (M).test =
        (Functor.const (Fin 1)).obj ((M).test.obj i) := by
      refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
      intro a b g
      simp only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact (M).test.map_id i
    have hh : ∀ s t : Fin 1 ⥤ PrismTest (J.structureMap f) J.normalization p,
        s = t → HEq (x s) (x t) := by
      rintro s _ rfl
      rfl
    exact congrArg ULift.up (eq_of_heq (hh _ _ hi))
  · intro i j t g h x y hxy
    rw [(M).substitution, (M).substitution, AllOrders.rename_polyPsi,
      AllOrders.rename_polyPsi, ← (M).residue, ← (M).residue,
      Masullo.PartII.Chapter2.Chart.evaluation_substitute,
      Masullo.PartII.Chapter2.Chart.evaluation_substitute, hxy]

end Comparison

section RestrictComparison

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase J.prism p

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Clause c3. The comparison
commutes with restriction to every étale X-scheme, on the actual Kₚ. -/
theorem alpha_restrict [Smooth f] :
    alpha f N k p J ≫ (raise Â).map (KpRestriction π f N k p) =
      (restrictBase J.prism p).map (prismaticRestriction π f N p J) ≫
        alpha (π ≫ f) N k p J := by
  obtain ⟨ρ, r, _, hr, comm⟩ :=
    (canonicalRealizations N k p J).restrict π f
  change (KpUnderlying f N k p J).hom ≫ (restrictBase J.prism p).map ((total B).map r) =
    (raise Â).map (KpRestriction π f N k p) ≫ (KpUnderlying (π ≫ f) N k p J).hom at comm
  have h : (total B).map (alphaAlgebra f N k p J ≫ r) =
      (total B).map (restrictTests π f N p J ≫ alphaAlgebra (π ≫ f) N k p J) := by
    refine evaluateStrings_iso (PrismTest.rings (J.structureMap f) J.normalization p)
      _ _ ρ (alphaAlgebra f N k p J ≫ r) ?_
    exact fun a x s => hr a (((alphaAlgebra f N k p J).app a).hom x) s
  rw [Functor.map_comp, Functor.map_comp] at h
  apply (cancel_mono (KpUnderlying (π ≫ f) N k p J).hom).mp
  simp only [alpha, Category.assoc, ← comm, Iso.inv_hom_id, Category.comp_id]
  erw [Iso.inv_hom_id_assoc (KpUnderlying f N k p J), ← Functor.map_comp, ← Functor.map_comp]
  apply congrArg (restrictBase J.prism p).map
  unfold alphaB prismaticRestriction
  erw [Category.assoc, h, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc (testTotal_exists (π ≫ f) N p J).choose]
  rfl

end RestrictComparison

section Semilinear

open AlgebraicTopology
open scoped Simplicial

variable {R : Type u} [CommRing R]
local notation "U" => (forget₂ (CommAlgCat R) (AlgCat R) ⋙ forget₂ (AlgCat R) (ModuleCat R))

private theorem kp346_semilinear {C D : CosimplicialObject (CommAlgCat.{u+1} R)}
    (g : C ⟶ D) (σ : R →+* R)
    (φ : C ⋙ U ⟶ (C ⋙ U) ⋙ ModuleCat.restrictScalars σ)
    (ψ : D ⋙ U ⟶ (D ⋙ U) ⋙ ModuleCat.restrictScalars σ)
    (h : ∀ a, (U).map (g.app a) ≫ ψ.app a =
      φ.app a ≫ (ModuleCat.restrictScalars σ).map ((U).map (g.app a))) :
    (total R).map g ≫ totalSemilinear D σ ψ =
      totalSemilinear C σ φ ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map ((total R).map g) := by
  let V := ModuleCat.restrictScalars.{u+1} σ
  let f := AlternatingCofaceMapComplex.map (Functor.whiskerRight g U)
  let t := HomologicalComplex.extendMap f ComplexShape.embeddingUpNat
  have hn := V.mapDerivedCategoryFactors.inv.naturality t
  simp only [Functor.comp_map] at hn
  change DerivedCategory.Q.map t ≫ _ = _ ≫ V.mapDerivedCategory.map (DerivedCategory.Q.map t)
  unfold totalSemilinear
  dsimp only
  erw [Category.assoc, ← hn, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp]
  apply congrArg (· ≫ _)
  apply congrArg DerivedCategory.Q.map
  let e := ComplexShape.embeddingUpNat
  apply (cancel_mono (HomologicalComplex.mapHomologicalComplexExtendIso V _ e).inv).mp
  erw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc,
    HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality,
    Category.assoc, Iso.hom_inv_id_assoc, ← HomologicalComplex.extendMap_comp,
    ← HomologicalComplex.extendMap_comp]
  apply congrArg (HomologicalComplex.extendMap · _)
  ext n : 1
  exact h ⦋n⦌

end Semilinear

section ComparisonFrobenius

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "B" => CompletedBase J.prism p
local notation "D" => PrismTest.rings (JointCompletion.structureMap J f) J.normalization p
local notation "σ" => completedFrobenius p J.normalization
local notation "E" => testTotal_exists f N p J

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Frobenius on prismatic
sections before crystalline base change, via the δ-rings of the tests. -/
@[expose] def prismaticFrobenius :
    let K := (prismaticSections (J.structureMap f) J.normalization p).obj (wholeSpace X)
    K ⟶ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.obj K :=
  (E).choose.hom ≫ totalSemilinear (replacement D) σ
    (frobeniusCochains (𝟭 (PrismTest (J.structureMap f) J.normalization p))) ≫
      (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map (E).choose.inv

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Before base change to S,
evaluation intertwines the Frobenius on the test prisms and that on the
completed Adams envelopes, with the coefficient twist on the target. -/
theorem alphaB_frobenius [Smooth f] :
    alphaB f N k p J ≫ KpBFrobenius f N k p J =
      prismaticFrobenius f N p J ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map (alphaB f N k p J) := by
  have h := kp346_semilinear (alphaAlgebra f N k p J) σ
    (frobeniusCochains (𝟭 (PrismTest (J.structureMap f) J.normalization p)))
    (frobeniusCochains (markedCharts f N k p J).test) (fun _ => rfl)
  unfold alphaB KpBFrobenius prismaticFrobenius
  erw [Category.assoc, h]
  simp only [Category.assoc]
  erw [← Functor.map_comp, Iso.inv_hom_id_assoc (E).choose]
  rfl

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Frobenius on the original
Kₚ after the same universe lift as in α. Restriction of scalars changes
the twist from the completed Frobenius to ψᵖ on Â. -/
@[expose] def KpFrobenius [Smooth f] :
    (raise (AdicCompletion G.I A)).obj (Kp f N k p) ⟶
      (ModuleCat.restrictScalars.{u+1} (J.prism.phi p)).mapDerivedCategory.obj
        ((raise (AdicCompletion G.I A)).obj (Kp f N k p)) :=
  let b := toCompletedBase J.prism p
  have h : (completedFrobenius p J.normalization).comp b = b.comp (J.prism.phi p) := by
    ext1 a
    have : Fact p.val.Prime := ⟨p.property⟩
    let F := completedBaseEquiv J.prism p
    let := J.prism.completedDeltaRing p (J.normalization.bounded p)
    apply F.injective
    change F (F.symm (DeltaRing.frobenius p.val _ (F (algebraMap _ _ a)))) =
      F (algebraMap _ _ (J.prism.phi p a))
    rw [F.apply_symm_apply, F.commutes, F.commutes, DeltaRing.frobenius_apply,
      J.prism.completedDeltaRing_apply p (J.normalization.bounded p) a]
    simp only [GlobalPrism.phi, J.prism.special.coe_adamsRingHom,
      adams_eq_pow_add_delta J.prism.lambda J.prism.special p a,
      map_add, map_pow, map_mul, map_natCast]
  let t := (ModuleCat.restrictScalarsComp.{u+1} b (completedFrobenius p J.normalization)).symm ≪≫
    ModuleCat.restrictScalarsComp' (J.prism.phi p) b _ h
  (KpUnderlying f N k p J).hom ≫ (restrictBase J.prism p).map (KpBFrobenius f N k p J) ≫
    (Functor.mapDerivedCategorySquareIso t).hom.app (KpB f N k p J) ≫
    (ModuleCat.restrictScalars.{u+1} (J.prism.phi p)).mapDerivedCategory.map
      (KpUnderlying f N k p J).inv

-- TODO(later): §II.3.8.2 requires the two global comparison maps over S
-- and the Frobenius on the structure crystal to state the specialized square.

end ComparisonFrobenius

section Witness

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Joint witness on Spec ℤ
and its proper open Spec ℤ[1/2], for either system of fractions. The
coefficient completion at 3 and the original factorial level are nonzero. -/
theorem comparison_witness (k : AllOrders.Choice) :
    let p : Nat.Primes := ⟨3, Nat.prime_three⟩
    ∃ (G : AllOrders.Prism ℤ) (_ : G.I = ⊥) (N : AllOrders.Normalized G)
      (J : JointCompletion N)
      (f : Spec (CommRingCat.of (ℤ ⧸ G.I)) ⟶ Spec (CommRingCat.of (ℤ ⧸ G.I)))
      (_ : Smooth f)
      (π : Spec (CommRingCat.of (Localization.Away (2 : ℤ ⧸ G.I))) ⟶
        Spec (CommRingCat.of (ℤ ⧸ G.I))) (_ : Etale π)
      (C : Masullo.PartII.Chapter2.Chart (π ≫ f)),
      ¬ IsIso π ∧ Nontrivial C.U.left.unop ∧
      Nontrivial (((restrictChart π f).obj C).Level N k 0 1) ∧
      Nontrivial (CompletedBase J.prism p) ∧
      Nonempty (MarkedCharts (π ≫ f) N k p J) ∧ Nonempty (SiteRealizations N k p J) ∧
      IsIso (alpha f N k p J) ∧
      alpha f N k p J ≫ (raise (AdicCompletion G.I ℤ)).map (KpRestriction π f N k p) =
        (restrictBase J.prism p).map (prismaticRestriction π f N p J) ≫
          alpha (π ≫ f) N k p J := by
  intro p
  obtain ⟨G, hi, N, f, π, hπ, C, hf, hne, hC, hL⟩ := etaleRestrictionWitness
  obtain ⟨J⟩ := exists_jointCompletion N
  refine ⟨G, hi, N, J, f, hf, π, hπ, C, hne, hC, hL k, ?_,
    markedCharts_nonempty _ _ _ _ _, siteRealizations_nonempty _ _ _ _,
    (alpha_multiplicative f N k p J).2.1, alpha_restrict π f N k p J⟩
  obtain ⟨e, _⟩ := comparison_base_eq N p J
  let I := Ideal.span {(p.val : ℤ)} ⊔ G.I
  have : Nontrivial (ℤ ⧸ I ^ 1) := by
    rw [pow_one, Ideal.Quotient.nontrivial_iff, ne_eq]
    simp only [I, hi, sup_bot_eq, Ideal.span_singleton_eq_top]
    exact (Int.prime_iff_natAbs_prime.mpr (by simpa only [Int.natAbs_natCast] using
      p.property)).not_isUnit
  exact ((AdicCompletion.evalₐ I 1).toRingHom.comp e.toRingHom).domain_nontrivial

open Polynomial in
/-- Paper: Complete Example II.1.2.2.1, p. 141. At each prime the
cyclotomic base has a genuinely nonidentity scalar twist. This example
uses the noncomplete base ℤ[q] and the smooth identity over its residue. -/
theorem frobenius_witness (p : Nat.Primes) (k : AllOrders.Choice) :
    ∃ (G : AllOrders.Prism (Polynomial ℤ)) (N : AllOrders.Normalized G)
      (J : JointCompletion N) (q : CompletedBase J.prism p),
      completedFrobenius p J.normalization q = q ^ p.val ∧ q ^ p.val ≠ q ∧
      Nonempty (SiteRealizations N k p J) ∧
      IsIso (alphaB (𝟙 (Spec (CommRingCat.of (Polynomial ℤ ⧸ G.I)))) N k p J) := by
  obtain ⟨G, hj, hψ, ⟨N⟩⟩ := exists_cyclotomicPrism
  obtain ⟨J⟩ := exists_jointCompletion N
  have : Fact p.val.Prime := ⟨p.property⟩
  let I := Ideal.span {(p.val : Polynomial ℤ)} ⊔ G.I
  let u := (Int.castRingHom (ZMod p.val)).comp (evalRingHom (1 : ℤ))
  have hI : I ≤ RingHom.ker u := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) ?_
    · rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    · rw [← G.J_one, hj, cyclotomic_one, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simp only [u, RingHom.comp_apply, map_sub, coe_evalRingHom, eval_X, map_one, sub_self]
  have : IsHausdorff I (Polynomial ℤ) :=
    IsHausdorff.of_isDomain I (ne_top_of_le_ne_top (RingHom.ker_ne_top u) hI)
  obtain ⟨e, he, hd⟩ := comparison_base_eq N p J
  let q := algebraMap _ (CompletedBase J.prism p)
    (algebraMap (Polynomial ℤ) (AdicCompletion G.I (Polynomial ℤ)) X)
  refine ⟨G, N, J, q, ?_, ?_, siteRealizations_nonempty _ _ _ _,
    (alpha_multiplicative _ _ _ _ _).1⟩
  · let F := completedBaseEquiv J.prism p
    let := J.prism.completedDeltaRing p (J.normalization.bounded p)
    apply e.injective
    change e (F.symm (DeltaRing.frobenius p.val _ (F q))) = _
    rw [DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast, F.symm_apply_apply,
      map_add, map_pow, map_mul, map_natCast]
    have hx := hψ p.val p.property.ne_zero
    rw [G.special.coe_adamsRingHom, adams_eq_pow_add_delta G.lambda G.special p X] at hx
    dsimp only [q, F]
    rw [hd X, he X]
    simpa only [map_add, map_pow, map_mul, map_natCast] using
      congrArg (algebraMap (Polynomial ℤ) (AdicCompletion I (Polynomial ℤ))) hx
  · intro heq
    have hq := congrArg e heq
    dsimp only [q] at hq
    rw [map_pow, he, ← map_pow] at hq
    have hx := AdicCompletion.of_injective I (Polynomial ℤ) hq
    change (X : Polynomial ℤ) ^ p.val = X at hx
    have hdeg := congrArg natDegree hx
    rw [natDegree_X_pow, natDegree_X] at hdeg
    exact p.property.ne_one hdeg

end Witness

end Masullo.ADIV.PrimewiseComparisonUncompleted
