module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeProjectionUnit

/-!
# Projection of descent at a terminal open

Paper: Complete I.3.5.3.2, pp. 103–104. Compare the projection of the cover descent
isomorphism with the specified terminal projection by the universal property of the right
derived functor.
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
local notation "T" F:max => totalRightDerived F
local notation "η" F:max => Functor.totalRightDerivedUnit (homotopyMap F) Qh
  (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
local notation "μ" a:max => NatTrans.mapHomotopyCategory a (ComplexShape.up ℤ)
local notation "cmp" F:max G:max => Functor.mapDerivedCategoryCompIso F G

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
  (J : GrothendieckTopology C) (K : GrothendieckTopology B)
  (A : Type 1) [CommRing A] (φ : C ⥤ B) [φ.IsContinuous J K] [RepresentablyFlat φ]
  {I L : Type} [SmallCategory I] [SmallCategory L]
  (t : I ⥤ Cᵒᵖ) (v : L ⥤ Bᵒᵖ) (w : L ⥤ I) (θ : w ⋙ t ⋙ φ.op ⟶ v)
  {R : Type} [CommRing R] (ψ : R ≃+* A)

local notation "S" J:max => sheafToPresheaf J (ModuleCat A : Type 2)
local notation "P" t:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) t
local notation "M" => (ModuleCat A : Type 2)
local notation "N" => (ModuleCat R : Type 2)
local notation "L₀" => (ModuleCat.restrictScalars ψ.toRingHom : M ⥤ N)
local notation "e" i:max => Functor.obj (CategoryTheory.evaluation _ M) i
local notation "G" => coverDerivedSections J A t ψ
open GlobalComparison DirectComparison Masullo.ADI.Scholze Opposite

local instance limitProjectionTop (V : Type 1) [CommRing V] {B₀ : Type 1} [Category.{0} B₀] :
    HasLimitsOfShape B₀ᵒᵖ (ModuleCat.{1} V) := hasLimitsOfShape_of_essentiallySmall.{1} _ _
local instance limAddProjectionTop (V : Type 1) [CommRing V] {B₀ : Type 1} [Category.{0} B₀] :
    (lim : (B₀ᵒᵖ ⥤ ModuleCat.{1} V) ⥤ _).Additive :=
  Functor.additive_of_preserves_binary_products _

local notation "Γ" => (S J ⋙ lim)
local notation "κ" a:max => Functor.mapHomotopyCategoryCompIso a (ComplexShape.up ℤ)
local notation "Z" => (Sheaf J M)
local notation "π" i:max => limitProjection R i
local notation "G₀" => eqToIso (RΓ_def J A)

theorem pass_terminal (i : I) (hs : IsTerminal (t.obj i).unop)
    (X : HomotopyCategory Z (.up ℤ)) :
    passUnit L₀ ((η Γ).app X) ≫ (D L₀).map ((G₀).inv.app (Qh.obj X)) ≫
        (D L₀).map ((terminalProjection J A hs).hom.app (Qh.obj X)) =
      Qh.map ((H L₀).map ((μ (terminalMap J A hs).hom).app X)) ≫
        passUnit L₀ (passUnit ((P t) ⋙ e i) ((η (S J)).app X)) := by
  erw [terminalProjection_eq J A hs, Iso.trans_hom, NatTrans.comp_app,
    ← Functor.map_comp, Iso.inv_hom_id_app_assoc, passUnit_map, terminalIso_unit,
    passUnit_Qh]
  have hi : (κ (Iso.refl ((S J) ⋙ (P t) ⋙ e i))).inv.app X = 𝟙 _ := by
    apply (cancel_mono ((κ (Iso.refl ((S J) ⋙ (P t) ⋙ e i))).hom.app X)).mp
    rw [Iso.inv_hom_id_app, Category.id_comp, comp_refl_id]
    rfl
  erw [hi, Category.comp_id]
  rfl

theorem projection_terminal_unit (hlan : PreservesFiniteLimits (t.lan : (I ⥤ M) ⥤ (Cᵒᵖ ⥤ M)))
    (hlim : ∀ P₁ : Sheaf J M, IsIso (limit.pre P₁.obj t))
    (i : I) (hs : IsTerminal (t.obj i).unop)
    (X : HomotopyCategory Z (.up ℤ)) :
    passUnit L₀ ((η Γ).app X) ≫ (D L₀).map ((G₀).inv.app (Qh.obj X)) ≫
        (coverDescent J A t ψ hlan hlim).hom.app (Qh.obj X) ≫
        (π i).app ((G).obj (Qh.obj X)) ≫ (evalCover J A t ψ i).hom.app (Qh.obj X) =
    passUnit L₀ ((η Γ).app X) ≫ (D L₀).map ((G₀).inv.app (Qh.obj X)) ≫
      (D L₀).map ((atTop J A t i hs).inv.app (Qh.obj X)) := by
  have h := congrArg (· ≫ (evalCover J A t ψ i).hom.app (Qh.obj X))
    (projection_unit J A t ψ hlan hlim i hs X)
  erw [Category.assoc, Category.assoc ((D L₀).map _),
    Category.assoc ((coverDescent J A t ψ hlan hlim).hom.app _),
    Category.assoc (Qh.map _), evalCover_unit] at h
  refine h.trans ?_
  apply (cancel_mono ((D L₀).map ((cmp (P t) (e i)).hom.app ((T (S J)).obj (Qh.obj X))))).mp
  erw [Category.assoc (Qh.map _), passUnit_map, passUnit_comp,
    Category.assoc (passUnit _ _), Category.assoc ((D L₀).map _),
    ← (D L₀).map_comp ((atTop J A t i hs).inv.app _)]
  have hb : (atTop J A t i hs).inv.app (Qh.obj X) ≫
      (cmp (P t) (e i)).hom.app ((T (S J)).obj (Qh.obj X)) =
      (terminalProjection J A hs).hom.app (Qh.obj X) := by
    apply (cancel_epi ((atTop J A t i hs).hom.app (Qh.obj X))).mp
    erw [Iso.hom_inv_id_app_assoc, atTop_hom, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  erw [hb, pass_terminal J A t ψ i hs X]

theorem projection_terminal (hlan : PreservesFiniteLimits (t.lan : (I ⥤ M) ⥤ (Cᵒᵖ ⥤ M)))
    (hlim : ∀ P₁ : Sheaf J M, IsIso (limit.pre P₁.obj t))
    (i : I) (hs : IsTerminal (t.obj i).unop)
    (X : DerivedCategory Z) :
    (coverDescent J A t ψ hlan hlim).hom.app X ≫ (π i).app ((G).obj X) ≫
        (evalCover J A t ψ i).hom.app X =
      (D L₀).map ((atTop J A t i hs).inv.app X) := by
  let a : T (Γ) ⋙ D L₀ ⟶ (sectionsOn A J t ⋙ D (e i)) ⋙ D L₀ :=
    Functor.whiskerRight (G₀).inv (D L₀) ≫ (coverDescent J A t ψ hlan hlim).hom ≫
      Functor.whiskerLeft (G) (π i) ≫ (evalCover J A t ψ i).hom
  let b : T (Γ) ⋙ D L₀ ⟶ (sectionsOn A J t ⋙ D (e i)) ⋙ D L₀ :=
    Functor.whiskerRight (G₀).inv (D L₀) ≫
      Functor.whiskerRight (atTop J A t i hs).inv (D L₀)
  have h : a = b := passUnit_ext L₀ (Γ) a b (projection_terminal_unit J A t ψ hlan hlim i hs)
  exact (cancel_epi ((D L₀).map ((G₀).inv.app X))).mp (NatTrans.congr_app h X)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta
