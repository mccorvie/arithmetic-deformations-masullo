module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateAdamsClass
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateAdamsReduction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateAdamsInversion

/-!
# The logarithm as a class in integral prismatic cohomology

Complete II.3.8.1.2, p. 207. First realize the signed cocycle on the
specified chart. Then compute its image in the cohomology sheaf using
the actual derived reduction of the prismatic diagram.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.TateAdamsLog

open CategoryTheory AlgebraicGeometry Opposite DerivedCategory
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.HodgeTate
open Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.ADIV.CompletedSupplements
open Prismatic HodgeTateChart HodgeTateCup TateDiagonalUnits TateTwist TateBoundedLine
open LineCohomology.TwoCharts
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard instTermDelta

universe u

section Marking

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {R : CommAlgCat.{u} (A ⧸ G.I)}

/-- A presentation with all labels in a prescribed finite set. -/
theorem labelled (hs : Algebra.Smooth (A ⧸ G.I) R) (s : Finset R) :
    ∃ M : Presentation N p R, s ⊆ M.V.generators := by
  classical
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := A ⧸ G.I) (A := R)
  obtain ⟨V, hV⟩ := chart_exists N hs (s ∪ t) (by
    apply top_unique
    rw [← ht]
    exact Algebra.adjoin_mono (Finset.coe_subset.mpr Finset.subset_union_right))
  obtain ⟨_, D, _, hD⟩ := resolutions_exist N V p
  exact ⟨⟨V, D, hD⟩, show s ⊆ V.generators from hV.symm ▸ Finset.subset_union_left⟩


variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (U : X.AffineEtale) (M : Presentation N p (chartRing f U))

local notation "B" => CompletedBase G p
local notation "I" => Ideal.map (algebraMap A B) (G.J p)
local notation "C₀" => B ⧸ I
local notation "Λ₀" => ModuleCat.of C₀ (Ideal.Cotangent I)
local notation "Z" => Functor.obj (adamsCharts p N f) U
local notation "K" => Functor.obj (affineCochains C₀) (M.D.algebras ⋙ cartierFibre I)

private theorem sheaf_image (T : M.V.generators) (hT : IsUnit T.val)
    (L : ModuleCat.{u} B) [Module.Invertible B L] (x : linePower L (-1))
    (β : extendLine C₀ L ≃ₗ[C₀] Λ₀) (e : L)
    (he : β ((1 : C₀) ⊗ₜ[B] e) = (I).toCotangent (HodgeTateForms.generator N p))
    (ℓ : ∀ a : SimplexCategory, TatePrismaticLog.rankOneUnits (M.D.point a).prism →*
      Multiplicative (M.D.algebras.obj a ⊗[B] L))
    (hc : ConormalRule M L ℓ e)
    (y : (chartCohomology p N f 1).obj (op Z))
    (hy : (K).homologyι 1 ((chartClasses p N f (U := U) M 1).hom y).down =
      fibreProjection I M.D.algebras 1 (edge M.D T L x ℓ M.hD hT)) :
    (adamsToCohomologySheaf p N f 1).app (op Z) y =
    (adamsHodgeTateIso p N f 1).hom.hom.app (op Z)
      (adamsTwistedSections p N f 1 U
        (chartLogForm p N f U hT.unit (inverseFibre β x))) := by
  classical
  let family := Function.update (chartPresentation p N f) (op U) M
  have hm : family (op U) = M := Function.update_self _ _ _
  revert ℓ T
  rw [← hm]
  intro t ht l hc hy
  let m := family (op U)
  obtain ⟨c, h₁, h₂⟩ := edge_section p N f family U t ht L x β e he l hc
  let i := chartClasses p N f (U := U) m 1
  have h : i.hom y = ULift.up c := by
    apply ULift.ext
    apply (ModuleCat.mono_iff_injective
      (((affineCochains C₀).obj (m.D.algebras ⋙ cartierFibre I)).homologyι 1)).mp inferInstance
    exact hy.trans h₁.symm
  exact (congrArg ((adamsToCohomologySheaf p N f 1).app (op Z))
    ((ConcreteCategory.congr_hom i.hom_inv_id y).symm.trans (congrArg i.inv h))).trans h₂.symm

end Marking

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {N : AllOrders.Normalized G}
  (J : JointCompletion N) (p : Nat.Primes) [Fact p.val.Prime]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (AdicCompletion G.I A ⧸ J.prism.I)))
  [Smooth f] (U : X.AffineEtale) (M : Presentation J.normalization p (chartRing f U))
  (T : M.V.generators)

local notation "B" => CompletedBase J.prism p
local notation "Pₚ" => completedBP p J.normalization
local notation "I" => Ideal.map (toCompletedBase J.prism p) (J.prism.J p)
local notation "π" => Ideal.Quotient.mk I
local notation "L" => ModuleCat.of B (CompletedLine J p)
local notation "Y" => adamsOver p J.normalization f
local notation "Z" => Functor.obj (adamsCharts p J.normalization f) U
local notation "δ" => reductionToSheaf Y π
local notation "β" => completedFibre N p J

local instance instOverlapLine : Module.Invertible B L := completed_invertible J p

/-- The map from ordinary cohomology of a presentation to the derived
cohomology of the integral diagram on the corresponding chart. -/
@[expose] def realizeChart :
    ((affineCochains B).obj M.D.algebras).homology 1 ≃ₗ[B]
      (homologyFunctor (ModuleCat.{u + 1} B) 1).obj ((evalDerived (op Z)).obj (chartDiagram Y)) :=
  ULift.moduleEquiv.symm.trans (chartIntegralClasses p J.normalization f U M).symm.toLinearEquiv

/-- Paper: Complete II.3.8.1.2, p. 207. The integral logarithmic map on the
induced formal étale chart, with no input operation on units. -/
@[expose] def overlapClass (hT : IsUnit T.val) :
    linePower L (-1) →ₗ[B]
      (homologyFunctor (ModuleCat.{u + 1} B) 1).obj ((evalDerived (op Z)).obj (chartDiagram Y)) :=
  (realizeChart J p f U M).toLinearMap.comp (completedClass J p M T hT)

local notation "C₀" => B ⧸ I
local notation "Λ₀" => ModuleCat.of C₀ (Ideal.Cotangent I)
local notation "K" => Functor.obj (affineCochains C₀) (M.D.algebras ⋙ cartierFibre I)

private theorem chart_image (hT : IsUnit T.val) (x : linePower L (-1)) :
    (K).homologyι 1 ((chartClasses p J.normalization f (U := U) M 1).hom
      (reduceAt π δ Z 1 (overlapClass J p f U M T hT x))).down =
    fibreProjection I M.D.algebras 1 (edge M.D T L x (completedOperation J p M) M.hD hT) :=
  chart_reduction p J.normalization f U M _ _ (completedClass_apply J p M T hT x)

/-- Paper: Complete II.3.8.1.2, p. 207. The image of the integral
degree-one class in the Hodge–Tate sheaf is the positive logarithmic
section with the specified inverse conormal coefficient. -/
theorem overlapClass_section (hT : IsUnit T.val) (x : linePower L (-1)) :
    (adamsToCohomologySheaf p J.normalization f 1).app (op Z)
      (reduceAt π δ Z 1 (overlapClass J p f U M T hT x)) =
    (adamsHodgeTateIso p J.normalization f 1).hom.hom.app (op Z)
      (adamsTwistedSections p J.normalization f 1 U
        (chartLogForm p J.normalization f U hT.unit
          (inverseFibre (show extendLine C₀ L ≃ₗ[C₀] Λ₀ from β) x))) := by
  obtain ⟨e, hc, he⟩ := completedConormal J p M
  exact sheaf_image p J.normalization f U M T hT L x β e he (completedOperation J p M) hc
    _ (chart_image J p f U M T hT x)

end Masullo.ADIV.PrimeComparison.TateAdamsLog
