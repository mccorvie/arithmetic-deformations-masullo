module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateAdamsOverlap

/-!
# Independence of the integral logarithm from the marked presentation

Complete II.3.8.1.2, p. 207. Evaluate the cocycle on a common refinement
and use the compatibility of the integral comparison with restriction.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.TateAdamsLog

open CategoryTheory AlgebraicGeometry Opposite DerivedCategory TauCeti
open Masullo.Foundations.PrismaticSite SectionModels
open Masullo.Foundations.PrismaticSite.HodgeTate
open Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.ADIV.CompletedSupplements Masullo.ADIV.TateTransversalLift
open Prismatic HodgeTateChart HodgeTateCup TateDiagonalUnits TateTwist TateBoundedLine
open SiteSquare TateUniversalLog LineCohomology.TwoCharts
open scoped Simplicial TensorProduct PowerSeries
attribute [local instance] HasDerivedCategory.standard instTermDelta

universe u

section Charts

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  [Smooth f] (U : X.AffineEtale)
  (M Q : Presentation N p (chartRing f U))

local notation "B" => CompletedBase G p
local notation "R" => chartRing f U

private theorem refine_chart (h : M.V.generators ⊆ Q.V.generators) :
    ∃ (r : adamsPullback G R p →ₐ[B ⧸ Ideal.map (algebraMap A B) (G.J p)] adamsPullback G R p)
      (d : M.D.algebras ⟶ Q.D.algebras),
      Restricts (AlgHom.id _ R) (fun _ hx => h hx) r M.D Q.D d ∧
      (chartIntegralClasses p N f U Q).hom = (chartIntegralClasses p N f U M).hom ≫
        (ModuleCat.uliftFunctor.{u + 1, u} B).map
          (HomologicalComplex.homologyMap ((affineCochains B).map d) 1) := by
  obtain ⟨r, d, hd, he⟩ := diagonalSections_restrict M Q (chartRing_spec f U)
    (chartRing_spec f U) (AlgHom.id _ R) (spec_id («R» := (chartRing f U))) (covers_id («R» := (chartRing f U))) (fun _ hx => h hx)
  erw [deltaPullback_id, Category.id_comp] at he
  refine ⟨r, d, hd, ?_⟩
  have hi : (chartIntegral p N f U Q).hom =
      (chartIntegral p N f U M).hom ≫ realMor (cechLin d) := by
    let s := sectionDiagramAt (completedBP p N) (forgetEt (adamsOver p N f)).op
      (op ((adamsCharts p N f).obj U))
    exact (congrArg (s.hom ≫ ·) he).trans (Category.assoc _ _ _).symm
  let H := homologyFunctor (ModuleCat.{u + 1} B) 1
  have hn := liftedHomology_natural ((affineCochains B).map d) 1
  refine (congrArg (· ≫ (liftedHomology ((affineCochains B).obj Q.D.algebras) 1).hom)
    ((congrArg H.map hi).trans (H.map_comp _ _))).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (H.map (chartIntegral p N f U M).hom ≫ ·)
    hn).trans (Category.assoc _ _ _).symm)

private theorem compare_inv {S : Type u} [CommRing S] {V : ModuleCat.{u + 1} S}
    {E F : ModuleCat.{u} S} (i : V ≅ (ModuleCat.uliftFunctor.{u + 1, u} S).obj E)
    (j : V ≅ (ModuleCat.uliftFunctor.{u + 1, u} S).obj F)
    (d : E ⟶ F) (he : j.hom = i.hom ≫ (ModuleCat.uliftFunctor.{u + 1, u} S).map d)
    (x : E) (y : F) (hd : d x = y) : i.inv (ULift.up x) = j.inv (ULift.up y) := by
  apply (ModuleCat.mono_iff_injective j.hom).mp inferInstance
  have h := congrArg (i.inv ≫ ·) he
  rw [← Category.assoc, i.inv_hom_id, Category.id_comp] at h
  exact (ConcreteCategory.congr_hom h (ULift.up x)).trans ((congrArg ULift.up hd).trans
    (ConcreteCategory.congr_hom j.inv_hom_id _).symm)

end Charts

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {N : AllOrders.Normalized G}
  (J : JointCompletion N) (p : Nat.Primes) [Fact p.val.Prime]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (AdicCompletion G.I A ⧸ J.prism.I)))
  [Smooth f] (U : X.AffineEtale) (M Q : Presentation J.normalization p (chartRing f U))
  (T : M.V.generators)

local notation "B" => CompletedBase J.prism p
local notation "K" => completedCover J p
local notation "L" => ModuleCat.of B (CompletedLine J p)
local notation "F" => frame (Cover.transversal K) (Cover.orientation K)
local notation "Y" => adamsOver p J.normalization f
local notation "Z" => Functor.obj (adamsCharts p J.normalization f) U

attribute [local instance] instClassDelta instClassNoeth instLogLine instClassInvertible
  instLogClassInvertible

private theorem enlarged_class {R₀ : CommAlgCat.{u} (AdicCompletion G.I A ⧸ J.prism.I)}
    (M Q : Presentation J.normalization p R₀) (T : M.V.generators)
    (h : M.V.generators ⊆ Q.V.generators)
    {r : adamsPullback J.prism R₀ p →ₐ[B ⧸ Ideal.map (algebraMap (AdicCompletion G.I A) B)
      (J.prism.J p)] adamsPullback J.prism R₀ p}
    {d : M.D.algebras ⟶ Q.D.algebras}
    (hd : Restricts (AlgHom.id _ R₀) (fun _ hx => h hx) r M.D Q.D d)
    (hT : IsUnit T.val) (x : linePower L (-1)) :
    HomologicalComplex.homologyMap ((affineCochains B).map d) 1
      (completedClass J p M T hT x) = completedClass J p Q ⟨T.val, h T.property⟩ hT x := by
  apply (ModuleCat.mono_iff_injective
    (((affineCochains B).obj Q.D.algebras).homologyι 1)).mp inferInstance
  refine (representative_map M.D.algebras d 1 _ _ (completedClass_apply J p M T hT x)).trans ?_
  refine Eq.trans ?_ (completedClass_apply J p Q ⟨T.val, h T.property⟩ hT x).symm
  exact congrArg (project Q.D.algebras 1) (edge_restrict M.D T L x (completedOperation J p M)
    Q.D (AlgHom.id _ _) _ hd (completedOperation J p Q)
    (operation_map M.D (K).hom F Q.D M.hD Q.hD (d.app ⦋1⦌) (hd ⦋1⦌).1) M.hD Q.hD hT)

private theorem enlarge (h : M.V.generators ⊆ Q.V.generators) (hT : IsUnit T.val) :
    overlapClass J p f U M T hT =
      overlapClass J p f U Q ⟨T.val, h T.property⟩ hT := by
  obtain ⟨r, d, hd, he⟩ := refine_chart p J.normalization f U M Q h
  apply LinearMap.ext
  intro x
  exact compare_inv (chartIntegralClasses p J.normalization f U M)
    (chartIntegralClasses p J.normalization f U Q) _ he _ _
    (enlarged_class J p M Q T h hd hT x)

/-- Paper: Complete II.3.8.1.2, p. 207. The actual overlap class is
independent of the choice of presentation containing its label. -/
theorem overlapClass_independent (t : Q.V.generators) (hT : IsUnit T.val)
    (ht : IsUnit t.val) (w : T.val = t.val) :
    overlapClass J p f U M T hT = overlapClass J p f U Q t ht := by
  classical
  obtain ⟨R, h⟩ := labelled p J.normalization (chartRing_smooth f U)
    (M.V.generators ∪ Q.V.generators)
  have hm := Finset.subset_union_left.trans h
  have hq := Finset.subset_union_right.trans h
  refine (enlarge J p f U M R T hm hT).trans (Eq.trans ?_
    (enlarge J p f U Q R t hq ht).symm)
  obtain ⟨s, hs⟩ := T
  obtain ⟨r, hr⟩ := t
  change s = r at w
  subst r
  rfl

variable (t : (chartRing f U)ˣ)

/-- An Adams presentation containing a given unit. -/
theorem marked_unit : ∃ M : Presentation J.normalization p (chartRing f U),
    t.val ∈ M.V.generators := by
  classical
  obtain ⟨R, h⟩ := labelled p J.normalization (chartRing_smooth f U) {t.val}
  exact ⟨R, h (Finset.mem_singleton_self _)⟩

/-- The integral overlap logarithm, depending only on a unit. -/
@[expose] def overlapLog :
    linePower L (-1) →ₗ[B]
      (homologyFunctor (ModuleCat.{u + 1} B) 1).obj ((evalDerived (op Z)).obj (chartDiagram Y)) :=
  overlapClass J p f U (marked_unit J p f U t).choose
    ⟨t.val, (marked_unit J p f U t).choose_spec⟩ t.isUnit

theorem overlapLog_eq (hT : IsUnit T.val) (w : t.val = T.val) :
    overlapLog J p f U t = overlapClass J p f U M T hT :=
  overlapClass_independent J p f U _ M _ T t.isUnit hT w

local notation "C₀" => B ⧸ Ideal.map (toCompletedBase J.prism p) (J.prism.J p)
local notation "π" => baseQuotient N p J
local notation "δ" => reductionToSheaf Y π
local notation "ν" => conormalFibrePower N p J (completedFibre N p J) (-1)

/-- The logarithm of an arbitrary unit reduces to its logarithmic form
with the specified coefficient in the inverse conormal line. -/
theorem overlapLog_section (x : linePower L (-1)) :
    letI := (π).toAlgebra
    (adamsToCohomologySheaf p J.normalization f 1).app (op Z)
      (reduceAt π δ Z 1 (overlapLog J p f U t x)) =
    (adamsHodgeTateIso p J.normalization f 1).hom.hom.app (op Z)
      (adamsTwistedSections p J.normalization f 1 U
        (chartLogForm p J.normalization f U t (ν ((1 : C₀) ⊗ₜ[B] x)))) := by
  let _ := (π).toAlgebra
  have h := overlapClass_section J p f U (marked_unit J p f U t).choose
    ⟨t.val, (marked_unit J p f U t).choose_spec⟩ t.isUnit x
  have e : t.isUnit.unit = t := Units.ext rfl
  erw [e, inverseFibre_completed] at h
  exact h

end Masullo.ADIV.PrimeComparison.TateAdamsLog
