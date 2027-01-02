module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Resolution
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartClasses_Affine
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Adams

/-!
# The charts on spectra of the actual rings of sections

Paper: Complete Theorem II.3.8.2.1, p. 208. Track the restrictions on the unraised coordinates as well as the effect of the marked evaluations on complexes.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory AlgebraicGeometry CrystallineTower.Marked CrystallineTower
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
  {N : Normalization G} {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]

local notation "B" => CompletedBase G p

open HodgeTateChart Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.ContinuousForms HodgeTateCup Prismatic
open Masullo.Foundations.PrismaticSite.HodgeTate
open HomologicalComplex

variable {C D : DiagonalChart f} (M : MarkedFamily p N f)

/-- Pullback on the resolved diagram is compatible with the point of the test prism. -/
theorem changeCover_restricts [Fact p.val.Prime] (a : C ⟶ D) :
    IsRestriction (Finite.restriction a) (cover p N C) (cover p N D) ((resolution M).map a) := by
  obtain ⟨_, hz, h⟩ := changeCover_matches M a
  exact isRestriction_of_restricts hz h

/-- Each component is already a quasi-isomorphism over the completed base. -/
theorem evaluate_quasiIso (C : DiagonalChart f) :
    QuasiIso (HodgeTateChart.cechLin ((evaluation M).app C)) :=
  HodgeTateChart.cechLin_quasiIso _ (p_comparison (cover p N C) (M.diagram C)
    (cover_spec p N C) (M.adams C) (evaluate M C) (evaluate_spec M C))

omit [Smooth f] in
theorem base_map (C : DiagonalChart f) :
    Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) (Finite.sections C))) =
      C.affine.fromSpec ≫ f := by
  have e := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) C.affine le_top
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at e
  exact e

/-- Geometry of the ring map of a refinement. -/
@[expose] def specMap (a : C ⟶ D) :
    Spec (CommRingCat.of (Finite.sections D)) ⟶ Spec (CommRingCat.of (Finite.sections C)) :=
  Spec.map (CommRingCat.ofHom (Finite.restriction a).toRingHom)

theorem specMap_inclusion (a : C ⟶ D) : specMap a ≫ C.affine.fromSpec = D.affine.fromSpec :=
  C.affine.map_fromSpec D.affine (homOfLE (show C.Refines D from leOfHom a).subset).op

theorem specMap_over (a : C ⟶ D) :
    specMap a ≫ C.affine.fromSpec ≫ f = D.affine.fromSpec ≫ f :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (specMap_inclusion a))

variable (p : Nat.Primes) [Fact p.val.Prime] (N : Normalization G)

/-- Change of formal targets over a change of charts. -/
@[expose] def move (a : C ⟶ D) :
    adamsOver p N (D.affine.fromSpec ≫ f) ⟶ adamsOver p N (C.affine.fromSpec ≫ f) :=
  letI := adamsAlgebra p N
  completionHom (completedBP p N) (g := C.affine.fromSpec ≫ f) (q := D.affine.fromSpec ≫ f)
    (specMap a) (specMap_over a)

theorem move_covers (a : C ⟶ D) : Covers N p (specMap a) (move p N a) := by
  let := adamsAlgebra p N
  exact fun n => completionHom_proj (completedBP p N) (g := C.affine.fromSpec ≫ f)
    (q := D.affine.fromSpec ≫ f) (specMap a) (specMap_over a) n

end Masullo.ADIV.PrimeComparison.MarkedDescent
