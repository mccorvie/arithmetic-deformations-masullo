module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateDiagonalUnits_Reduction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCover_Comparison

/-!
# The logarithmic edge on a labelled Adams chart

Complete II.3.8.1.2, p. 207 and II.3.8.3.1, pp. 209–210. Use the chart
formula of the sheaf isomorphism in degree one. All cochain calculations
are on the presentation chosen at the specified affine étale chart.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.TateDiagonalUnits

open CategoryTheory AlgebraicGeometry Opposite TauCeti TatePrismaticLog TateTwist
open Masullo.Foundations.PrismaticSite Prismatic HodgeTateCup HodgeTateChart
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
open scoped Simplicial TensorProduct
attribute [local instance] instTermDelta HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  (p : Nat.Primes) [Fact p.val.Prime] (N : Normalization G)
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (M : (V : X.AffineEtaleᵒᵖ) → Presentation N p ((chartRings f).obj V)) (U : X.AffineEtale)

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "Λ" => ModuleCat.of C (Ideal.Cotangent J)
local notation "R" => chartRing f U
local notation "H" => M (op U)
local notation "Z" => adamsCharts p N f
local notation "K" => Functor.obj (affineCochains C)
  (MarkedDiagram.algebras (Presentation.D H) ⋙ cartierFibre J)

section Formula

/-- The twisted logarithmic form of the labelled section. -/
@[expose] def chartLogForm (t : (CommAlgCat.carrier R)ˣ) (ν : linePower Λ (-1)) :
    (adamsTwistedForms p N f 1).obj (op U) :=
  let w := logForm p R t ⊗ₜ[C] ν
  w

private theorem chart_formula (z : (adamsTwistedForms p N f 1).obj (op U)) :
    (adamsHodgeTateIso p N f 1).hom.hom.app (op ((Z).obj U))
      (adamsTwistedSections p N f 1 U z) =
    (adamsToCohomologySheaf p N f 1).app (op ((Z).obj U))
      ((chartClasses p N f (U := U) (H) 1).inv (ULift.up (((H).iso 1).hom z))) :=
  (congrArg ((adamsHodgeTateIso p N f 1).hom.hom.app (op ((Z).obj U)))
    (adamsTwistedFormsIso_app p N f 1 U z).symm).trans
      (ConcreteCategory.congr_hom (adamsHodgeTateIso_formula p N f 1 M (op U)) (ULift.up z))

end Formula

/-- The degree-one chart formula on the positive logarithmic form, for
any representative of the corresponding quotient cohomology class. -/
theorem adams_logForm (T : (H).V.generators) (hT : IsUnit T.val)
    (ν : linePower Λ (-1)) (b : (H).D.algebras.obj ⦋1⦌)
    (hb : diagonalDifferential (H).D.algebras 0 (vertex (H).D T hT ⦋0⦌ 0) =
      algebraMap B ((H).D.algebras.obj ⦋1⦌) (algebraMap A B (N.d p)) * b)
    (c : (H).classes 1)
    (hc : (K).homologyι 1 c = HodgeTateForms.contract N p ν •
      fibreProjection J (H).D.algebras 1 (b * ↑(vertex (H).D T hT ⦋1⦌ 0)⁻¹)) :
    (adamsHodgeTateIso p N f 1).hom.hom.app (op ((Z).obj U))
      (adamsTwistedSections p N f 1 U (chartLogForm p N f U hT.unit ν)) =
    (adamsToCohomologySheaf p N f 1).app (op ((Z).obj U))
      ((chartClasses p N f (U := U) (H) 1).inv (ULift.up c)) := by
  let := (completedResidue G p).toAlgebra
  let z : (adamsTwistedForms p N f 1).obj (op U) := chartLogForm p N f U hT.unit ν
  have hz : ((H).iso 1).hom z = c :=
    (ModuleCat.mono_iff_injective ((K).homologyι 1)).mp inferInstance
      ((logForm_projection (H) T hT ν b hb).trans hc.symm)
  subst c
  exact chart_formula p N f M U z

/-- The class of the reduced, paired edge has sheaf image +dT/T with the
inverse conormal coefficient. The operation and its first projection are
local inputs on the chosen presentation. -/
theorem edge_section (T : (H).V.generators) (hT : IsUnit T.val)
    (L : ModuleCat.{u} B) [Module.Invertible B L] (μ : linePower L (-1))
    (β : extendLine C L ≃ₗ[C] Λ) (e : L)
    (he : β ((1 : C) ⊗ₜ[B] e) = (J).toCotangent (HodgeTateForms.generator N p))
    (ℓ : ∀ a : SimplexCategory, rankOneUnits ((H).D.point a).prism →*
      Multiplicative ((H).D.algebras.obj a ⊗[B] L))
    (hc : ConormalRule (H) L ℓ e) :
    ∃ c : (H).classes 1,
      (K).homologyι 1 c = fibreProjection J (H).D.algebras 1
        (edge (H).D T L μ ℓ (H).hD hT) ∧
      (adamsHodgeTateIso p N f 1).hom.hom.app (op ((Z).obj U))
        (adamsTwistedSections p N f 1 U (chartLogForm p N f U hT.unit (inverseFibre β μ))) =
      (adamsToCohomologySheaf p N f 1).app (op ((Z).obj U))
        ((chartClasses p N f (U := U) (H) 1).inv (ULift.up c)) := by
  let := (completedResidue G p).toAlgebra
  let z : (adamsTwistedForms p N f 1).obj (op U) :=
    chartLogForm p N f U hT.unit (inverseFibre β μ)
  refine ⟨((H).iso 1).hom z, edge_projection (H) T L μ ℓ hT β e he hc, ?_⟩
  exact chart_formula p N f M U z

end Masullo.ADIV.PrimeComparison.TateDiagonalUnits
