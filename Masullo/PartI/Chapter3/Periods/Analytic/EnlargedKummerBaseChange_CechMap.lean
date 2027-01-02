module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementCech

/-!
# Čech complexes over varying sites

Paper: Complete I.3.5.3.1, p. 102. The coefficient change and refinement occur in
that order. Both diagrams and sites can vary.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite ProEtale AnalyticSite
open HomologicalComplex ComplexShape AlgebraicTopology FixedCech
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] FixedCech.frameSheafify FixedCech.frameGrothendieck

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
  (J : GrothendieckTopology C) (K : GrothendieckTopology B)
  (R : Type 1) [CommRing R] (u : C ⥤ B) [u.IsContinuous J K]
  {D : CosimplicialObject Cᵒᵖ} {D' : CosimplicialObject Bᵒᵖ} (τ : D ⋙ u.op ⟶ D')
  {M : Sheaf J (ModuleCat.{1} R)} {N : Sheaf K (ModuleCat.{1} R)}

/-- Pull back the coefficients along the site map, then restrict to the new Čech diagram. -/
@[expose] def changeCech (ρ : M ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} R) J K).obj N) :
    (cech J D R).obj M ⟶ (cech K D' R).obj N :=
  (cech J D R).map ρ ≫ (refineCech K R τ).app N

theorem changeCech_f (ρ : M ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} R) J K).obj N) (n : ℕ) :
    (changeCech J K R u τ ρ).f n =
      ρ.hom.app (D.obj ⦋n⦌) ≫ N.obj.map (τ.app ⦋n⦌) := rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
