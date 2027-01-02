module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_TestCone
public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_TestIso
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof_Acyclic

/-!
# Affine test for the given ordinary diagram

The cone with the extra test-ring action computes the ordinary cone
over the base. The comparison is compatible with all maps of the
index category and with the augmentation from the full test.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open DividedPowers Crystalline
open CategoryTheory Limits AlgebraicGeometry ChartIntersection SpecialDiagonal SmoothLift
open Masullo.PartII.Chapter2 (Chart)

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} {C : Chart g}
  [Smooth g] [Smooth f] {n : ℕ+}
  {W V P Q : Chart (fibreStructure f C)}

open DiagramRoof VerticalTotal
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable (a : SimplexCategory) (s : ChartSection C a.len n) (k : ℕ)
variable {J : Type u} [SmallCategory J]
  {H : Chart (fibreStructure f C) × J ⥤ Chart (fibreStructure f C)}
  (α : CategoryTheory.Prod.fst (Chart (fibreStructure f C)) J ⟶ H)
  (W : Chart (fibreStructure f C))

local notation "Charts" => Chart (fibreStructure f C)
local notation "Dn" => truncation (baseEnvelope C (SimplexCategory.len a)) n
local notation "B(" Z ")" => chartAmbient (MixedChart.mk C Z) (SimplexCategory.len a) n s
local notation "res(" t ")" => DPMorphism.toRingHom (chartAmbientLocal C (SimplexCategory.len a) n s t)
local notation "str(" Z ")" => DPMorphism.toRingHom (chartAmbientStructure (MixedChart.mk C Z) (SimplexCategory.len a) n s)
local notation "leg(" j ")" => NatTrans.app α (W, j)
local notation "ord" => AmbientChange.diagram f C a n s
local notation "E" => HomologicalComplex.X (Functor.obj VerticalTotal.degreewise ord) k

/-- Identify the whole diagram of degree k terms over the base of the lift. -/
@[expose] def testDiagramIso : testDiagram s k α W ⋙ ModuleCat.restrictScalars str(W) ≅
    CategoryTheory.Prod.sectR W J ⋙ H ⋙ (E) :=
  NatIso.ofComponents (fun j ↦ testIso a s k leg(j)) fun {_ _} t ↦
    testIso_natural a s k _ _ _ (leg_comm α W t)

/-- The comparison of augmented cones proves ordinary descent and acyclicity
for each degree of the actual diagram. -/
theorem descent_test [FinCategory J] (h : Computes (testCone s k α W)) :
    Descent α W (E) := by
  let d := DiagramRoof.cone (((Functor.whiskeringLeft _ _ (ModuleCat.{u} Dn)).map α).app (E)) W
  exact computes_of_iso str(W) (testCone s k α W) d (testIso a s k (𝟙 W))
    (testDiagramIso a s k α W)
    (fun j ↦ testIso_natural a s k (𝟙 W) leg(j) leg(j) (Category.id_comp _)) h

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
