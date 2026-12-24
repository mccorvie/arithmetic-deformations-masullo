module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftEval
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftEval_Affine_Comparison_Imports

/-! Integral comparison on the whole affine chart. -/
public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit.AffineFrame
open CategoryTheory Limits Opposite AlgebraicGeometry
open Masullo.ADII Masullo.ADII.Scholze Hab Hab.TaylorNatural Hab.TaylorBaseChange
open Masullo.Complete.CrystallineSite TaylorGlobal Masullo.Foundations.PrismaticSite
open Masullo.ADII.Scholze.RelativeSheafBridge CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard

local notation "Q" => DerivedCategory.Q
local notation "Sm" => Affine.smoothRings.FullSubcategory
local notation "Sch" => Descent.smoothSchemes.FullSubcategory
local notation "Sp(" A ")" => Functor.obj smoothSpec (op A)
local notation "res" => Functor.mapDerivedCategory (ModuleCat.restrictScalars taylor)
local notation "Omega(" Y ")" => etaleOmega coverModel Y
local notation "site(" Y ")" => siteToOmega coverComparison coverModel Y
local notation "double" => habiroCohomologyComplex ⋙ taylorCompletionComplex ⋙ DerivedCategory.Q
local notation "u" => Functor.whiskerRight
  (Functor.whiskerLeft rawHabiroComplexFunctor completionsUnit) DerivedCategory.Q

private theorem double_comparison :
    ∃! e : (double) ≅ restrictedCochains, (u) ≫ e.hom = TaylorNatural.comparison := by
  refine TaylorNatural.comparison_iso (T := double) u (fun A => taylorCompletionComplex_complete _) ?_
  intro A Y hY
  exact bijective_precomp_of_taylor_reduction
    (completionsUnit_mod_h (rawHabiroComplexFunctor.obj A)) hY

/-- The strict double completion maps to Taylor cochains by the universal
property for the unit from the alternating nerve. -/
def toCochains : (double) ≅ taylorCochains ⋙ res :=
  double_comparison.exists.choose ≪≫ restrictionIso.symm

/-- The transpose of the comparison on the original nerve factors through
the strict completion at every affine. -/
theorem toCochains_fac (A : Sm) :
    (Q).map (completionsUnit.app (rawHabiroComplexFunctor.obj A)) ≫ toCochains.hom.app A =
      (totalDerivedExtensionScalars.{0,0,0} taylor).adjunction.homEquiv _ _
        (qOmegaPresentationComparison.app A) := by
  apply (cancel_mono (restrictionIso.hom.app A)).mp
  refine Eq.trans ?_ (qOmegaPresentationComparison_adjoint A).symm
  have h := NatTrans.congr_app double_comparison.exists.choose_spec A
  simp only [toCochains, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact h

section Charts

variable (Y : Sch)

/-- The completed chart rule as a diagram of restricted Taylor cochains. -/
def chartIso : Descent.chartRings Y ⋙ taylorCochains ⋙ res ≅ (Omega(Y)).val ⋙ Q :=
  Functor.isoWhiskerLeft (Descent.chartRings Y) toCochains.symm ≪≫
    NatIso.ofComponents (fun i =>
      @asIso _ _ _ _ ((Q).map ((Omega(Y)).unit.app i))
        ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
          (qOmegaEt_unit Y (coverModel.model Y) i)))
      (fun a => (Functor.whiskerRight (Omega(Y)).unit Q).naturality a)

private def base (A : Sm) : (Sp(A)).obj.AffineEtale := Descent.affineBaseChart A
local notation "whole(" A ")" => op (base A)

/-- The whole-chart value, written in Taylor cochains over the Habiro ring. -/
def project (A : Sm) : DerivedCategory.Plus.ι.obj (completedSiteCohomology Sp(A)) ⟶
    (res).obj (taylorCochains.obj A) :=
  site(Sp(A)) ≫ (Q).map (limit.π (Omega(Sp(A))).val whole(A)) ≫ (chartIso Sp(A)).inv.app whole(A)

private theorem compose_square {C : Type*} [Category* C] {X Y X₁ Y₁ X₂ Y₂ X₃ Y₃ : C}
    {x : X ⟶ Y} {a : X ⟶ X₁} {b : Y ⟶ Y₁} {y : X₁ ⟶ Y₁}
    {c : X₁ ⟶ X₂} {d : Y₁ ⟶ Y₂} {z : X₂ ⟶ Y₂} {w : X₃ ⟶ Y₃}
    (h : x ≫ b = a ≫ y) (g : y ≫ d = c ≫ z) (e : X₃ ≅ X₂) (l : Y₃ ≅ Y₂)
    (k : e.hom ≫ z = w ≫ l.hom) :
    x ≫ b ≫ d ≫ l.inv = (a ≫ c ≫ e.inv) ≫ w := by
  apply (cancel_mono l.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← k, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, h, Category.assoc, g]

private theorem project_square {A B : Sm} (f : A ⟶ B)
    (q : (Q).obj ((Omega(Sp(A))).val.obj whole(A)) ⟶ (Q).obj ((Omega(Sp(B))).val.obj whole(B)))
    (hπ : omegaPullback coverModel (smoothSpec.map f.op) ≫
      (Q).map (limit.π (Omega(Sp(B))).val whole(B)) =
        (Q).map (limit.π (Omega(Sp(A))).val whole(A)) ≫ q)
    (ht : (chartIso Sp(A)).hom.app whole(A) ≫ q =
      (res).map (taylorCochains.map f) ≫ (chartIso Sp(B)).hom.app whole(B)) :
    crisPullback f ≫ project B = project A ≫ (res).map (taylorCochains.map f) := by
  rw [← RawSitePullback.completedPullback_affine]
  exact compose_square (comparison_natural coverComparison coverModel (smoothSpec.map f.op)).1 hπ
    ((chartIso Sp(A)).app whole(A)) ((chartIso Sp(B)).app whole(B)) ht

private theorem project_natural {A B : Sm} (f : A ⟶ B) :
    crisPullback f ≫ project B = project A ≫ (res).map (taylorCochains.map f) := by
  let g := smoothSpec.map f.op
  let a : Discrete Unit ⥤ (Sp(A)).obj.AffineEtaleᵒᵖ := (Functor.const _).obj whole(A)
  let b : Discrete Unit ⥤ (Sp(B)).obj.AffineEtaleᵒᵖ := (Functor.const _).obj whole(B)
  let v : a ⋙ Descent.chartRings Sp(A) ⟶ b ⋙ Descent.chartRings Sp(B) :=
    { app := fun _ => f
      naturality := fun {_ _} i => by
        erw [Functor.comp_map, Functor.comp_map, Functor.const_obj_map, Functor.const_obj_map,
          (Descent.chartRings Sp(A)).map_id, (Descent.chartRings Sp(B)).map_id, Category.id_comp] }
  obtain ⟨w,hw,hw'⟩ := CoverDiagram.substitution coverModel g a b v
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  let i := Discrete.mk ()
  let q := (Q).map (w.app i)
  let π (C : Sm) := (Q).map (limit.π (Omega(Sp(C))).val whole(C))
  have hπ : omegaPullback coverModel g ≫ π B = π A ≫ q := by
    exact ((Q).map_comp _ _).symm.trans ((congrArg (Q).map (hw i)).trans ((Q).map_comp _ _))
  have ht : (chartIso Sp(A)).hom.app whole(A) ≫ q =
      (res).map (taylorCochains.map f) ≫ (chartIso Sp(B)).hom.app whole(B) := by
    change (toCochains.inv.app A ≫ (Q).map _) ≫ q =
      (taylorCochains ⋙ res).map f ≫ toCochains.inv.app B ≫ (Q).map _
    rw [Category.assoc, ← Category.assoc _ (toCochains.inv.app B), toCochains.inv.naturality,
      Category.assoc]
    exact congrArg (toCochains.inv.app A ≫ ·)
      (((Q).map_comp _ _).symm.trans ((congrArg (Q).map (hw' i)).trans ((Q).map_comp _ _)))
  exact project_square f q hπ ht

open FiniteAffines

/-- The projection onto any intersection is the restriction from the whole chart. -/
theorem project_restrict (A : Sm) (U : FiniteAffines (Sp(A)).obj) (i : U.intersections) :
    project A ≫ (res).map (taylorCochains.map (periodRestriction A U i)) ≫
      toCochains.inv.app ((rings Sp(A) U).obj i) ≫
        (Q).map ((CoverDiagram.unit coverModel Sp(A) U).app i) =
    site(Sp(A)) ≫ (Q).map (limit.π (Omega(Sp(A))).val ((charts Sp(A) U).obj i)) := by
  let V := ((charts Sp(A) U).obj i).unop
  let j : V ⟶ base A := MorphismProperty.CostructuredArrow.homMk (Spec.preimage V.hom).op
    trivial ((Category.comp_id _).trans (Spec.map_preimage _))
  let e := chartIso Sp(A)
  let k := j.op
  have h := e.hom.naturality k
  change (site(Sp(A)) ≫ (Q).map (limit.π (Omega(Sp(A))).val whole(A)) ≫ e.inv.app whole(A)) ≫
    (Descent.chartRings Sp(A) ⋙ taylorCochains ⋙ res).map k ≫ e.hom.app _ = _
  erw [h, Functor.comp_map, Category.assoc, Category.assoc ((Q).map _), Iso.inv_hom_id_app_assoc,
    ← (Q).map_comp, limit.w]

end Charts

section Change

local notation "pull(" f ")" => DerivedCategory.Plus.ι.map
  (PairedSite.completedPullback (smoothSpec.map (Quiver.Hom.op f)))

/-- The affine comparison, followed by the Taylor and common cochain comparisons. -/
@[expose] def affineIso
    (e₀ : ∀ A : Sm, DerivedCategory.Plus.ι.obj (completedSiteCohomology Sp(A)) ≅ qOmega.obj A)
    (A : Sm) : DerivedCategory.Plus.ι.obj (completedSiteCohomology Sp(A)) ≅
    (res).obj (taylorCochains.obj A) :=
  (e₀ A ≪≫ (qOmegaSh_restrict_iso.app A).symm) ≪≫ (res).mapIso (qOmegaShIsoCochains.app A)

private theorem affine_natural
    (e₀ : ∀ A : Sm, DerivedCategory.Plus.ι.obj (completedSiteCohomology Sp(A)) ≅ qOmega.obj A)
    {A B : Sm} (f : A ⟶ B)
    (he : pull(f) ≫ (e₀ B).hom = (e₀ A).hom ≫ qOmega.map f) :
    pull(f) ≫ (affineIso e₀ B).hom = (affineIso e₀ A).hom ≫ (res).map (taylorCochains.map f) := by
  let j := qOmegaSh_restrict_iso.symm ≪≫ Functor.isoWhiskerRight qOmegaShIsoCochains (res)
  have hj := j.hom.naturality f
  have h (C : Sm) : (affineIso e₀ C).hom = (e₀ C).hom ≫ j.hom.app C := Category.assoc _ _ _
  exact (congrArg (pull(f) ≫ ·) (h B)).trans (by
    erw [← Category.assoc, he, Category.assoc, hj, h A, Category.assoc (e₀ A).hom]
    rfl)

/-- Change of comparison, natural even for maps between different affine schemes. -/
@[expose] def transition
    (e₀ : ∀ A : Sm, DerivedCategory.Plus.ι.obj (completedSiteCohomology Sp(A)) ≅ qOmega.obj A)
    (he : ∀ {A B : Sm} (f : A ⟶ B), pull(f) ≫ (e₀ B).hom = (e₀ A).hom ≫ qOmega.map f) :
    taylorCochains ⋙ res ⟶ taylorCochains ⋙ res where
  app A := (affineIso e₀ A).inv ≫ project A
  naturality A B f := by
    apply (cancel_epi (affineIso e₀ A).hom).mp
    change _ ≫ (res).map (taylorCochains.map f) ≫ _ = _
    rw [← Category.assoc, ← affine_natural e₀ f (he f), Category.assoc, Iso.hom_inv_id_assoc,
      Category.assoc, Iso.hom_inv_id_assoc, RawSitePullback.completedPullback_affine]
    exact project_natural f

end Change

section Roos
open Masullo.Complete.Globalisation PairedSite CoherentChange FiniteAffines RoosLimit Masullo.Foundations.ChartSite
local notation "MH" => (ModuleCat Habiro : Type 1)

private theorem roos_unit (I : Type) [PartialOrder I] [Finite I]
    (K : CochainComplex.Plus (I ⥤ MH)) :
    DerivedCategory.Plus.ι.map ((lim : (I ⥤ MH) ⥤ _).rightDerivedFunctorPlusUnit.app K) ≫
      (homotopyLimitRoosIso I K).hom = (roosDerivedLimitUnitQ (A := Habiro) I).app K.obj := by
  rw [homotopyLimitRoosIso_hom]
  erw [← Category.assoc, roosDerivedLimit_plus_iso_unit, Category.assoc, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app, (roosDerivedLimit (A := Habiro) I).map_id, Category.comp_id]
  exact Category.id_comp _

private theorem roos_projection {I : Type} [PartialOrder I] [Finite I]
    (B : I ⥤ CochainComplex MH ℤ) (hb : ∃ m : ℤ, ∀ n < m, ∀ i, IsZero ((B.obj i).X n)) (i : I) :
    limitToDerivedLimit B hb ≫ (homotopyLimitRoosIso I (diagramPlus B hb)).hom ≫
      (roosDerivedLimitProj.{0} (A := Habiro) i).app ((Q).obj (diagramComplex B)) =
    (Q).map (limit.π B i) ≫ (collectQEval B i).inv := by
  have h : limitToLim B ≫ limProjComplex I i (diagramComplex B) = limit.π B i := by
    ext n : 1
    exact limit.post_π B (HomologicalComplex.eval _ _ n) i
  unfold limitToDerivedLimit
  erw [Category.assoc, ← Category.assoc (DerivedCategory.Plus.ι.map _), roos_unit,
    roosDerivedLimitProj_unit, ← Category.assoc, ← (Q).map_comp, h]
  rfl

private theorem descent_fac (Y : Sch) (U : FiniteAffines Y.obj) :
    (habiroDescent coverComparison coverModel Y U).hom =
      site(Y) ≫ (Q).map (limit.pre (Omega(Y)).val (charts Y U)) ≫
        limitToDerivedLimit (resolved coverModel Y U) (bounded (zariskiOmega coverModel Y) U) := by
  change (site(Y) ≫ (Q).map (limit.pre (Omega(Y)).val (openChart Y).op)) ≫
    (Q).map (limit.pre (zariskiOmega coverModel Y).val (basis Y U)) ≫ _ = _
  erw [Category.assoc, ← Category.assoc ((Q).map _), ← (Q).map_comp, limit.pre_pre]
  rfl

private theorem project_roos (A : Sm) (U : FiniteAffines (Sp(A)).obj) (i : U.intersections) :
    let B := resolved coverModel Sp(A) U
    (habiroDescent coverComparison coverModel Sp(A) U).hom ≫
      (homotopyLimitRoosIso U.intersections (resolution (zariskiOmega coverModel Sp(A)) U)).hom ≫
      (roosDerivedLimitProj.{0} (A := Habiro) i).app ((Q).obj (diagramComplex B)) =
      project A ≫ (res).map (taylorCochains.map (periodRestriction A U i)) ≫
        toCochains.inv.app ((rings Sp(A) U).obj i) ≫
        (Q).map ((CoverDiagram.unit coverModel Sp(A) U).app i) ≫ (collectQEval B i).inv := by
  intro B
  have h := congrArg (· ≫ (collectQEval B i).inv) (project_restrict A U i)
  simp only [Category.assoc] at h
  refine Eq.trans ?_ h.symm
  rw [descent_fac]
  erw [Category.assoc, Category.assoc ((Q).map _), roos_projection B _ i,
    ← Category.assoc ((Q).map _), ← (Q).map_comp, limit.pre_π]
  exact (Category.assoc _ _ _).symm

open AOmega AOmega.InvertMu
local notation "A₀" => Gaussian.algebra
local notation "U₀" => spectrumCover A₀
local notation "i₀" => spectrumTop A₀
local notation "A₁" => Functor.obj (rings Sp(A₀) U₀) i₀
local notation "ρ" => periodRestriction A₀ U₀ i₀
local notation "B₂" => Localization.Away (2 : ℤ)
local notation "GaussA" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial B₂)

/-- Projecting after descent restricts the whole-chart value and resolves the intersection. -/
theorem gaussian_projection (x : GaussA) :
    gaussianRoosProjection x =
      gaussianConstantMap x ≫ project A₀ ≫ (res).map (taylorCochains.map ρ) ≫
        toCochains.inv.app A₁ ≫ (Q).map ((CoverDiagram.unit coverModel Sp(A₀) U₀).app i₀) ≫
        (collectQEval (resolved coverModel Sp(A₀) U₀) i₀).inv := by
  have hi : DerivedCategory.Plus.ι.map (PairedSite.completedPullback gaussianSchemeIso.inv) =
      𝟙 (DerivedCategory.Plus.ι.obj (completedSiteCohomology Sp(A₀))) := by
    exact (congrArg DerivedCategory.Plus.ι.map (PairedSite.completedPullback_id (X := Sp(A₀)))).trans
      (DerivedCategory.Plus.ι.map_id _)
  unfold gaussianRoosProjection gaussianCoverMap
  erw [hi, Category.comp_id, Category.assoc, Category.assoc]
  exact congrArg (gaussianConstantMap x ≫ ·) (project_roos A₀ U₀ i₀)

end Roos

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit.AffineFrame
