module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_ResolutionComputation
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackFinal_Sections

/-!
# The sections comparison before completion

Paper: Complete I.3.5.3.1, p. 102. The actual sections map is computed by the
change on injective resolutions, without any acyclicity assumption on the cover.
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

open Stacks.DerivedFunctor PullbackFinal DerivedCategory

variable [RepresentablyFlat u]

local instance limits :
    HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} R) :=
  hasLimitsOfShape_of_essentiallySmall.{1} _ _

local instance additive :
    (lim : (Cᵒᵖ ⥤ ModuleCat.{1} R) ⥤ _).Additive :=
  Functor.additive_of_preserves_binary_products _

local notation "Γ" T:max => (sheafToPresheaf T (ModuleCat R) ⋙ lim)
local notation "W" => Functor.sheafPushforwardContinuous u (ModuleCat R : Type 2) J K
local notation "tR" H:max => totalRightDerived H
local notation "S₀" T:max => DerivedCategory.singleFunctor T 0
local notation "γ" L:max => eqToIso (RΓ_def L R)

/-- The underived map on global sections in the geometric orientation. -/
@[expose] def sectionsChange : W ⋙ Γ J ≅ Γ K := by
  letI : u.op.Initial := initial_of_representablyCoflat _
  exact Functor.isoWhiskerLeft (sheafToPresheaf K _) (Functor.Initial.limIso u.op)

/-- Re-express the existing comparison in the derived functor convention. -/
@[expose] def reindexed :
    tR (Γ K) ≅ tR W ⋙ tR (Γ J) :=
  (γ K).symm ≪≫ sectionsPush J K R u ≪≫ Functor.isoWhiskerLeft (derivedPush J K R u) (γ J)

theorem sections_computes (ρ : M ⟶ (W).obj N) :
    ComputesSections W (Γ J) (Γ K) (sectionsChange J K R u).hom ρ
      ((γ J).inv.app ((S₀ _).obj M) ≫ sectionsMap J K R u (singlePush W ρ) ≫
        (γ K).hom.app ((S₀ _).obj N)) := by
  have hc : ComputesSections W (Γ J) (Γ K) (sectionsChange J K R u).hom ρ
      ((tR (Γ J)).map (singlePush W ρ) ≫ (reindexed J K R u).inv.app _) :=
    computes_from_unit W (Γ J) (Γ K) ρ (sectionsChange J K R u)
      (reindexed J K R u) (fun X => sectionsPush_unit_app J K R u X)
  have hn := (γ J).inv.naturality (singlePush W ρ)
  unfold sectionsMap
  rw [← Category.assoc, ← Category.assoc]
  erw [← hn]
  erw [Category.assoc, Category.assoc,
    ← Category.assoc _ ((sectionsPush J K R u).inv.app ((S₀ _).obj N)) _]
  exact @hc

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
