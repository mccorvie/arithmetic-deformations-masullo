module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeProjection

/-!
# Evaluation of the descent unit

Paper: Complete I.3.5.3.2, pp. 103–104. Evaluate the unit of the cover descent isomorphism
on a complex up to homotopy. The underlying identity is the projection formula for the
ordinary limit.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta

open CategoryTheory Limits DerivedCategory Stacks.DerivedFunctor
open Stacks.Cohomology.SiteCohomologyPresheaf
open PullbackClosure PullbackFinal ProperPullback FormalLeg FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck

local notation "D" F:max => Functor.mapDerivedCategory F
local notation "H" F:max => Functor.mapHomotopyCategory F (ComplexShape.up ℤ)
local notation "η" F:max => Functor.totalRightDerivedUnit (homotopyMap F) Qh
  (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
local notation "μ" a:max => NatTrans.mapHomotopyCategory a (ComplexShape.up ℤ)

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
  (J : GrothendieckTopology C) (K : GrothendieckTopology B)
  (A : Type 1) [CommRing A] (φ : C ⥤ B) [φ.IsContinuous J K] [RepresentablyFlat φ]
  {I L : Type} [SmallCategory I] [SmallCategory L]
  (t : I ⥤ Cᵒᵖ) (v : L ⥤ Bᵒᵖ) (w : L ⥤ I) (θ : w ⋙ t ⋙ φ.op ⟶ v)
  {R : Type} [CommRing R] (ψ : R ≃+* A)

local notation "S" J:max => sheafToPresheaf J (ModuleCat A : Type 2)
local notation "M" => (ModuleCat A : Type 2)
local notation "N" => (ModuleCat R : Type 2)
local notation "L₀" => (ModuleCat.restrictScalars ψ.toRingHom : M ⥤ N)
local notation "f" i:max => Functor.obj (CategoryTheory.evaluation _ N) i
local notation "G" => coverDerivedSections J A t ψ
open GlobalComparison DirectComparison Masullo.ADI.Scholze Opposite

local instance limitProjectionUnit (V : Type 1) [CommRing V] {B₀ : Type 1} [Category.{0} B₀] :
    HasLimitsOfShape B₀ᵒᵖ (ModuleCat.{1} V) := hasLimitsOfShape_of_essentiallySmall.{1} _ _
local instance limAddProjectionUnit (V : Type 1) [CommRing V] {B₀ : Type 1} [Category.{0} B₀] :
    (lim : (B₀ᵒᵖ ⥤ ModuleCat.{1} V) ⥤ _).Additive :=
  Functor.additive_of_preserves_binary_products _

local notation "Γ" => (S J ⋙ lim)
local notation "P₀" => coverSiteSections J A t ψ
local notation "κ" a:max => Functor.mapHomotopyCategoryCompIso a (ComplexShape.up ℤ)
local notation "Z" => (Sheaf J M)
local notation "π" i:max => limitProjection R i
local notation "G₀" => eqToIso (RΓ_def J A)

theorem projection_comp (hlim : ∀ P₁ : Sheaf J M, IsIso (limit.pre P₁.obj t))
    (i : I) (hs : IsTerminal (t.obj i).unop) (X : HomotopyCategory Z (.up ℤ)) :
    ((κ (Iso.refl (Γ ⋙ L₀))).hom.app X ≫
      (κ (coverLimitIso J A t ψ hlim)).inv.app X) ≫
      (μ (coneProjection R i)).app ((H P₀).obj X) =
    (H L₀).map ((μ (terminalMap J A hs).hom).app X) := by
  erw [comp_refl_id, Category.id_comp]
  obtain ⟨X₀⟩ := X
  refine (Functor.map_comp (HomotopyCategory.quotient _ (.up ℤ)) _ _).symm.trans ?_
  apply congrArg (HomotopyCategory.quotient N (.up ℤ)).map
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplexCompIso_inv_app_f,
    Functor.mapHomologicalComplex_map_f]
  exact coverLimitIso_inv_app_π J A t ψ hlim _ i

theorem projection_unit (hlan : PreservesFiniteLimits (t.lan : (I ⥤ M) ⥤ (Cᵒᵖ ⥤ M)))
    (hlim : ∀ P₁ : Sheaf J M, IsIso (limit.pre P₁.obj t))
    (i : I) (hs : IsTerminal (t.obj i).unop)
    (X : HomotopyCategory Z (.up ℤ)) :
    passUnit L₀ ((η Γ).app X) ≫ (D L₀).map ((G₀).inv.app (Qh.obj X)) ≫
        (coverDescent J A t ψ hlan hlim).hom.app (Qh.obj X) ≫
          (π i).app ((G).obj (Qh.obj X)) =
      Qh.map ((H L₀).map ((μ (terminalMap J A hs).hom).app X)) ≫
        passUnit (f i) ((η P₀).app X) := by
  have hn := (π i).naturality ((η P₀).app X)
  erw [passUnit, Category.assoc, ← Functor.map_comp_assoc,
    reassoc_of% (coverDescent_unit_app J A t ψ hlan hlim X),
    Category.assoc ((Functor.mapDerivedCategoryFactorsh L₀).hom.app _), Iso.inv_hom_id_app_assoc,
    ← projection_comp J A t ψ hlim i hs X, Qh.map_comp _ ((μ (coneProjection R i)).app _),
    Category.assoc (Qh.map _), Category.assoc (limitUnitAt R ((H P₀).obj X)), hn,
    ← Category.assoc (limitUnitAt R ((H P₀).obj X)), limitUnitAt_projection]
  erw [Category.assoc (Qh.map ((μ (coneProjection R i)).app _))]
  erw [Category.assoc _ (Qh.map ((μ (coneProjection R i)).app _))]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta
