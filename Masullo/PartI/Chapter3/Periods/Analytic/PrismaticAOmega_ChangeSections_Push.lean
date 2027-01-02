module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_ChangeSections_Restriction

/-!
# The specified global direct image

Paper: Complete I.3.5.3.1, p. 102. Identify the pullback comparison on sections using its defining unit. The terminal restriction is the original comparison.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open CategoryTheory CategoryTheory.Limits DerivedCategory Stacks.DerivedFunctor
open Stacks.Cohomology.SiteCohomologyPresheaf ProperPullback
attribute [local instance] HasDerivedCategory.standard

local notation "R" F:max => totalRightDerived F
local notation "M" F:max => Functor.mapHomotopyCategory F (ComplexShape.up ℤ)
local notation "δ" e:max => derivedComposite _ _ _ e
local notation "η" F:max => Functor.totalRightDerivedUnit (homotopyMap F) Qh
  (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
local notation "κ" e:max => Iso.inv (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ))
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactorsh F
local notation "μ" a:max => NatTrans.mapHomotopyCategory a (ComplexShape.up ℤ)
local notation "χ" e:max => Iso.hom (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ))

open PullbackClosure PullbackFinal GlobalComparison Masullo.ADI.Scholze Opposite
attribute [local instance 10000] directSheafify
variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B)
    (A : Type 1) [CommRing A] (u : C ⥤ B) [u.IsContinuous J K] [RepresentablyFlat u]
    {s : C} {t : B}

attribute [local instance] pushModuleGrothendieck

attribute [local instance] terminalLimits terminalAdd

local notation "S" N:max => sheafToPresheaf N (ModuleCat A : Type 2)
local notation "Γ" N:max => (S N ⋙ lim)
local notation "E" w:max => Functor.obj (evaluation _ (ModuleCat A : Type 2)) (op w)
local notation "U" => Functor.sheafPushforwardContinuous u (ModuleCat A : Type 2) J K
local notation "V" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) u.op

theorem sectionsPush_composite :
    (δ (initialSections J K A u)) =
      (eqToIso (RΓ_def K A)).inv ≫ (sectionsPush J K A u).hom ≫
        Functor.whiskerLeft (derivedPush J K A u) (eqToIso (RΓ_def J A)).hom := by
  apply Functor.rightDerived_ext (R (Γ K)) (η (Γ K)) (HomotopyCategory.quasiIso _ (.up ℤ))
  apply NatTrans.ext
  funext X
  simp only [NatTrans.comp_app]
  exact (composite_unit _ _ _ (initialSections J K A u) X).trans
    (sectionsPush_unit_app J K A u X).symm

theorem reindex_isIso :
    IsIso (derivedComposite U (S J) (S K ⋙ V) (Iso.refl _)) := by
  have := inverseImageLex J K A u
  let a := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  have := a.isLeftAdjoint
  have := a.left_adjoint_additive
  exact derivedComposite_isIso _ _ _ _ fun I hI =>
    CochainComplex.isKInjective_mapHomologicalComplex_of_exact _ _ a I

theorem reindex_at :
    letI := reindex_isIso J K A u
    sectionsReindex J K A u = exactReindex U (S J) (S K) V (Iso.refl _) :=
  sectionsReindexEq J K A u

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
