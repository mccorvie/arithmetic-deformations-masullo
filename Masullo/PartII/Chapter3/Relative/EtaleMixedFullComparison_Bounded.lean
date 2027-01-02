module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Ordinary
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Diagrams

/-!
# Bounded flatness over the bundled coefficient ring
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory Limits DerivedCategory AlgebraicGeometry
open Masullo.PartII.Chapter2 (Chart)
open PerfectTower SpecialDiagonal SmoothLift AmbientDeRham ChartCech DiagramRoof
open FiniteRoof
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f] [IsProper f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}

open VerticalTotal AmbientForms Crystalline
attribute [local instance] CrisNerve.finiteType ambientSmooth

private theorem flat_level (M : MixedChart g f) (a : SimplexCategory) (s : ChartSection M.base a.len n)
    (k : ℕ) : Module.Flat (truncation (baseEnvelope M.base a.len) n) ((AmbientChange.ordinary M a n s).X k) :=
  forms_flat (truncation (baseEnvelope M.base a.len) n) (ambientObject M a n s).B k

private theorem bound_level (M : MixedChart g f) (a : SimplexCategory) (s : ChartSection M.base a.len n) :
    ∃ d, ∀ k : ℕ, d < k → IsZero ((AmbientChange.ordinary M a n s).X k) :=
  forms_bound (truncation (baseEnvelope M.base a.len) n) (ambientObject M a n s).B

theorem bounded_level {J : Type u} [PartialOrder J] [Finite J]
    (Z : J ⥤ Chart (fibreStructure f C)) (a : SimplexCategory) (s : ChartSection C a.len n) :
    BoundedFlat (R := levelRing C a n) (degreewise.obj (Z ⋙ ordinary f C a n s)) := by
  refine ⟨fun k j ↦ ?_, finite_bound _ (fun j ↦ ?_)⟩
  · exact flat_level f ((fibreInclusion f C).obj (Z.obj j)) a s k
  · exact bound_level f ((fibreInclusion f C).obj (Z.obj j)) a s

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
