module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorIdempotentDescent_ReindexBase

/-!
# Reindexing steps for `unconditionalTaylorPeriodIso`

Complete, Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104, with BS Remark 16.16.
The seven comparison steps of `PeriodLabels.System.unconditionalTaylorPeriodIso` each commute
with reindexing along a monotone functor `u : J ⥤ I`; this module proves the squares one at a
time (`PeriodLabels.uncondReindex_step123`, `_step4`, `_step5`, `_step6`, `_step7`) from
abstract-space helpers. They are pasted in `CoherentTaylorIdempotentDescent_Reindex`. The two
modules are kept apart so that each one stays well within the per-file build budget: the kernel
re-checks every concrete square, and associativity mismatches between the concrete functor
composites are slow to check.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits DerivedCategory
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open CochainComplex.DerivedExtensionScalars DerivedCompletion CoherentChange
open Masullo.Complete.BettiLattices FiniteAffines

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-! ### Square pasting helpers -/

section ReindexSquares

private theorem sq_paste2 {C : Type*} [Category* C]
    {A₁ A₂ A₃ B₁ B₂ B₃ : C}
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃}
    {a₁ : A₁ ⟶ A₂} {a₂ : A₂ ⟶ A₃} {b₁ : B₁ ⟶ B₂} {b₂ : B₂ ⟶ B₃}
    (h₁ : f₁ ≫ b₁ = a₁ ≫ f₂) (h₂ : f₂ ≫ b₂ = a₂ ≫ f₃) :
    f₁ ≫ (b₁ ≫ b₂) = (a₁ ≫ a₂) ≫ f₃ := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

private theorem sq_paste3 {C : Type*} [Category* C]
    {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : C}
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃} {f₄ : A₄ ⟶ B₄}
    {a₁ : A₁ ⟶ A₂} {a₂ : A₂ ⟶ A₃} {a₃ : A₃ ⟶ A₄}
    {b₁ : B₁ ⟶ B₂} {b₂ : B₂ ⟶ B₃} {b₃ : B₃ ⟶ B₄}
    (h₁ : f₁ ≫ b₁ = a₁ ≫ f₂) (h₂ : f₂ ≫ b₂ = a₂ ≫ f₃) (h₃ : f₃ ≫ b₃ = a₃ ≫ f₄) :
    f₁ ≫ (b₁ ≫ b₂ ≫ b₃) = (a₁ ≫ a₂ ≫ a₃) ≫ f₄ :=
  sq_paste2 h₁ (sq_paste2 h₂ h₃)

private theorem sq_paste4 {C : Type*} [Category* C]
    {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : C}
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃} {f₄ : A₄ ⟶ B₄} {f₅ : A₅ ⟶ B₅}
    {a₁ : A₁ ⟶ A₂} {a₂ : A₂ ⟶ A₃} {a₃ : A₃ ⟶ A₄} {a₄ : A₄ ⟶ A₅}
    {b₁ : B₁ ⟶ B₂} {b₂ : B₂ ⟶ B₃} {b₃ : B₃ ⟶ B₄} {b₄ : B₄ ⟶ B₅}
    (h₁ : f₁ ≫ b₁ = a₁ ≫ f₂) (h₂ : f₂ ≫ b₂ = a₂ ≫ f₃)
    (h₃ : f₃ ≫ b₃ = a₃ ≫ f₄) (h₄ : f₄ ≫ b₄ = a₄ ≫ f₅) :
    f₁ ≫ (b₁ ≫ b₂ ≫ b₃ ≫ b₄) = (a₁ ≫ a₂ ≫ a₃ ≫ a₄) ≫ f₅ :=
  sq_paste2 h₁ (sq_paste3 h₂ h₃ h₄)

private theorem sq_hcomp2 {C : Type*} [Category* C]
    {A₁ A₂ A₃ B₁ B₂ B₃ : C}
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃}
    {a₁ : A₁ ⟶ A₂} {a₂ : A₂ ⟶ A₃} {b₁ : B₁ ⟶ B₂} {b₂ : B₂ ⟶ B₃}
    (h₁ : a₁ ≫ f₂ = f₁ ≫ b₁) (h₂ : a₂ ≫ f₃ = f₂ ≫ b₂) :
    (a₁ ≫ a₂) ≫ f₃ = f₁ ≫ (b₁ ≫ b₂) := by
  rw [Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc]

private theorem sq_hcomp3 {C : Type*} [Category* C]
    {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : C}
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃} {f₄ : A₄ ⟶ B₄}
    {a₁ : A₁ ⟶ A₂} {a₂ : A₂ ⟶ A₃} {a₃ : A₃ ⟶ A₄}
    {b₁ : B₁ ⟶ B₂} {b₂ : B₂ ⟶ B₃} {b₃ : B₃ ⟶ B₄}
    (h₁ : a₁ ≫ f₂ = f₁ ≫ b₁) (h₂ : a₂ ≫ f₃ = f₂ ≫ b₂) (h₃ : a₃ ≫ f₄ = f₃ ≫ b₃) :
    (a₁ ≫ a₂ ≫ a₃) ≫ f₄ = f₁ ≫ (b₁ ≫ b₂ ≫ b₃) :=
  sq_hcomp2 h₁ (sq_hcomp2 h₂ h₃)

private theorem sq_hcomp4 {C : Type*} [Category* C]
    {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : C}
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃} {f₄ : A₄ ⟶ B₄} {f₅ : A₅ ⟶ B₅}
    {a₁ : A₁ ⟶ A₂} {a₂ : A₂ ⟶ A₃} {a₃ : A₃ ⟶ A₄} {a₄ : A₄ ⟶ A₅}
    {b₁ : B₁ ⟶ B₂} {b₂ : B₂ ⟶ B₃} {b₃ : B₃ ⟶ B₄} {b₄ : B₄ ⟶ B₅}
    (h₁ : a₁ ≫ f₂ = f₁ ≫ b₁) (h₂ : a₂ ≫ f₃ = f₂ ≫ b₂)
    (h₃ : a₃ ≫ f₄ = f₃ ≫ b₃) (h₄ : a₄ ≫ f₅ = f₄ ≫ b₄) :
    (a₁ ≫ a₂ ≫ a₃ ≫ a₄) ≫ f₅ = f₁ ≫ (b₁ ≫ b₂ ≫ b₃ ≫ b₄) :=
  sq_hcomp2 h₁ (sq_hcomp3 h₂ h₃ h₄)

private theorem sq_map {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A₁ A₂ B₁ B₂ : C} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂}
    {a : A₁ ⟶ A₂} {b : B₁ ⟶ B₂}
    (h : f₁ ≫ b = a ≫ f₂) :
    F.map f₁ ≫ F.map b = F.map a ≫ F.map f₂ := by
  rw [← F.map_comp, ← F.map_comp, h]

private theorem sq_of_inv_comm {C : Type*} [Category* C] {A B A' B' : C}
    {f : A ⟶ A'} {g : B ⟶ B'} {a : A ⟶ B} {b : A' ⟶ B'} [IsIso a] [IsIso b]
    (h : a ≫ g = f ≫ b) :
    g ≫ inv b = inv a ≫ f := by
  rw [IsIso.comp_inv_eq, Category.assoc, ← h, IsIso.inv_hom_id_assoc]

end ReindexSquares



/-! ### Abstract-space reindexing helpers for fast elaboration -/

section AbstractStepReindex

variable {J I : Type} [SmallCategory J] [SmallCategory I] (u : J ⥤ I)

private theorem abs_collectQ_natural {V : Type*} [Category* V] [Abelian V]
    [HasDerivedCategory V] [HasDerivedCategory (I ⥤ V)] [HasDerivedCategory (J ⥤ V)]
    {A B : I ⥤ CochainComplex V ℤ} (α : A ⟶ B) :
    ((Functor.whiskeringLeft J I V).obj u).mapDerivedCategory.map
        (DerivedCategory.Q.map (collectQ.map α)) ≫
      ((Functor.whiskeringLeft J I V).obj u).mapDerivedCategoryFactors.hom.app (collectQ.obj B) =
    ((Functor.whiskeringLeft J I V).obj u).mapDerivedCategoryFactors.hom.app (collectQ.obj A) ≫
      DerivedCategory.Q.map (collectQ.map (Functor.whiskerLeft u α)) :=
  ((Functor.whiskeringLeft J I V).obj u).mapDerivedCategoryFactors.hom.naturality (collectQ.map α)

private theorem abs_lift_inv_reindex {V : Type*} [Category* V] [Abelian V]
    [HasDerivedCategory V] [HasDerivedCategory (I ⥤ V)] [HasDerivedCategory (J ⥤ V)]
    {A B : I ⥤ CochainComplex V ℤ} {A' : J ⥤ CochainComplex V ℤ}
    (e : A' ≅ u ⋙ A) (α : A ⟶ B) (α' : A' ⟶ u ⋙ B)
    (hα : e.hom ≫ Functor.whiskerLeft u α = α')
    (hisoI : IsIso (DerivedCategory.Q.map (collectQ.map α)))
    (hisoJ : IsIso (DerivedCategory.Q.map (collectQ.map α'))) :
    let P := (Functor.whiskeringLeft J I V).obj u
    P.mapDerivedCategory.map (@inv _ _ _ _ (DerivedCategory.Q.map (collectQ.map α)) hisoI) ≫
      (P.mapDerivedCategoryFactors.hom.app (collectQ.obj A) ≫
        (DerivedCategory.Q.mapIso (collectQ.mapIso e)).inv) =
    P.mapDerivedCategoryFactors.hom.app (collectQ.obj B) ≫
      @inv _ _ _ _ (DerivedCategory.Q.map (collectQ.map α')) hisoJ := by
  intro P
  have : IsIso (P.mapDerivedCategory.map (DerivedCategory.Q.map (collectQ.map α))) :=
    P.mapDerivedCategory.map_isIso _
  have hfc : (DerivedCategory.Q.mapIso (collectQ.mapIso e)).hom ≫
      DerivedCategory.Q.map (collectQ.map (Functor.whiskerLeft u α)) =
      DerivedCategory.Q.map (collectQ.map α') := by
    simp only [Functor.mapIso_hom, ← DerivedCategory.Q.map_comp, ← collectQ.map_comp, hα]
  have hsq : (P.mapDerivedCategoryFactors.hom.app (collectQ.obj A) ≫
        (DerivedCategory.Q.mapIso (collectQ.mapIso e)).inv) ≫
      DerivedCategory.Q.map (collectQ.map α') =
    P.mapDerivedCategory.map (DerivedCategory.Q.map (collectQ.map α)) ≫
      P.mapDerivedCategoryFactors.hom.app (collectQ.obj B) := by
    have h1 : (P.mapDerivedCategoryFactors.hom.app (collectQ.obj A) ≫
          (DerivedCategory.Q.mapIso (collectQ.mapIso e)).inv) ≫
          DerivedCategory.Q.map (collectQ.map α') =
        P.mapDerivedCategoryFactors.hom.app (collectQ.obj A) ≫
          ((DerivedCategory.Q.mapIso (collectQ.mapIso e)).inv ≫
            (DerivedCategory.Q.mapIso (collectQ.mapIso e)).hom) ≫
          DerivedCategory.Q.map (collectQ.map (Functor.whiskerLeft u α)) := by
      rw [← hfc]
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
    rw [h1]
    erw [Iso.inv_hom_id, Category.id_comp]
    exact (abs_collectQ_natural u α).symm
  have hinv := sq_of_inv_comm
    (a := P.mapDerivedCategory.map (DerivedCategory.Q.map (collectQ.map α)))
    (b := DerivedCategory.Q.map (collectQ.map α')) hsq.symm
  have hmap_inv : inv (P.mapDerivedCategory.map (DerivedCategory.Q.map (collectQ.map α))) =
      P.mapDerivedCategory.map (@inv _ _ _ _ (DerivedCategory.Q.map (collectQ.map α)) hisoI) :=
    (P.mapDerivedCategory.map_inv _).symm
  rw [hmap_inv] at hinv
  exact hinv.symm

private theorem abs_flat_reindex {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (hg : g.Flat)
    (F : I ⥤ CochainComplex (ModuleCat.{0} R) ℕ) (F' : J ⥤ CochainComplex (ModuleCat.{0} R) ℕ)
    (e : F' ≅ u ⋙ F) :
    let emb := ComplexShape.embeddingUpNat
    let E := ModuleCat.extendScalars.{0,0,0} g
    let EN := E.mapHomologicalComplex (ComplexShape.up ℕ)
    let PR := (Functor.whiskeringLeft J I (ModuleCat.{0} R)).obj u
    let PS := (Functor.whiskeringLeft J I (ModuleCat.{0} S)).obj u
    let eR := DerivedCategory.Q.mapIso (collectQ.mapIso
      (Functor.isoWhiskerRight e (emb.extendFunctor (ModuleCat.{0} R))))
    let eS := DerivedCategory.Q.mapIso (collectQ.mapIso
      (Functor.isoWhiskerRight e (EN ⋙ emb.extendFunctor (ModuleCat.{0} S))))
    let flatI := (extendDiagramFlatIso I g hg).hom.app
        (collectQ.obj (F ⋙ emb.extendFunctor (ModuleCat.{0} R))) ≫
      DerivedCategory.Q.map
        (((collectWhiskerNatIso E).hom.app (F ⋙ emb.extendFunctor (ModuleCat.{0} R))) ≫
          collectQ.map (Functor.whiskerLeft F (extendCommIso E).hom))
    let flatJ := (extendDiagramFlatIso J g hg).hom.app
        (collectQ.obj (F' ⋙ emb.extendFunctor (ModuleCat.{0} R))) ≫
      DerivedCategory.Q.map
        (((collectWhiskerNatIso E).hom.app (F' ⋙ emb.extendFunctor (ModuleCat.{0} R))) ≫
          collectQ.map (Functor.whiskerLeft F' (extendCommIso E).hom))
    PS.mapDerivedCategory.map flatI ≫
      (PS.mapDerivedCategoryFactors.hom.app
        (collectQ.obj (F ⋙ EN ⋙ emb.extendFunctor (ModuleCat.{0} S))) ≫ eS.inv) =
    ((extendDiagramReindex g u).hom.app
        (DerivedCategory.Q.obj (collectQ.obj (F ⋙ emb.extendFunctor (ModuleCat.{0} R)))) ≫
      (extendDiagram J g).map
        (PR.mapDerivedCategoryFactors.hom.app
          (collectQ.obj (F ⋙ emb.extendFunctor (ModuleCat.{0} R))) ≫ eR.inv)) ≫ flatJ := by
  intro emb E EN PR PS eR eS flatI flatJ
  let X := collectQ.obj (F ⋙ emb.extendFunctor (ModuleCat.{0} R))
  let Y := collectQ.obj (F' ⋙ emb.extendFunctor (ModuleCat.{0} R))
  let αInv := Functor.whiskerRight e.inv (emb.extendFunctor (ModuleCat.{0} R))
  have h1 := extendDiagramReindex_hom_app_Q_of_flat g hg u X
  dsimp only [flatI, flatJ]
  have hPR_cancel : (extendDiagram J g).map (PR.mapDerivedCategoryFactors.inv.app X) ≫
      (extendDiagram J g).map (PR.mapDerivedCategoryFactors.hom.app X ≫ eR.inv) =
      (extendDiagram J g).map eR.inv := by
    erw [(extendDiagram J g).map_comp, ← Category.assoc, ← (extendDiagram J g).map_comp,
      Iso.inv_hom_id_app, (extendDiagram J g).map_id, Category.id_comp]
    rfl
  have hfcNat := (extendDiagramFlatIso J g hg).hom.naturality (collectQ.map αInv)
  have hcancel : (extendDiagramFlatIso J g hg).inv.app
        ((PR.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫
      (extendDiagram J g).map eR.inv ≫
      (extendDiagramFlatIso J g hg).hom.app Y =
      DerivedCategory.Q.map
        (((extendValues J g).mapHomologicalComplex (ComplexShape.up ℤ)).map (collectQ.map αInv)) := by
    change (extendDiagramFlatIso J g hg).inv.app _ ≫
      (extendDiagram J g).map (DerivedCategory.Q.map (collectQ.map αInv)) ≫
      (extendDiagramFlatIso J g hg).hom.app Y = _
    erw [hfcNat, Iso.inv_hom_id_app_assoc]
    rfl
  have hfac : PS.mapDerivedCategory.map (DerivedCategory.Q.map
        (((collectWhiskerNatIso E).hom.app (F ⋙ emb.extendFunctor (ModuleCat.{0} R))) ≫
          collectQ.map (Functor.whiskerLeft F (extendCommIso E).hom))) ≫
      PS.mapDerivedCategoryFactors.hom.app
        (collectQ.obj (F ⋙ EN ⋙ emb.extendFunctor (ModuleCat.{0} S))) =
      PS.mapDerivedCategoryFactors.hom.app
        (((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫
      DerivedCategory.Q.map ((PS.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((collectWhiskerNatIso E).hom.app (F ⋙ emb.extendFunctor (ModuleCat.{0} R))) ≫
          collectQ.map (Functor.whiskerLeft F (extendCommIso E).hom))) :=
    PS.mapDerivedCategoryFactors.hom.naturality
      (((collectWhiskerNatIso E).hom.app (F ⋙ emb.extendFunctor (ModuleCat.{0} R))) ≫
        collectQ.map (Functor.whiskerLeft F (extendCommIso E).hom))
  have hchain : (PS.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((collectWhiskerNatIso E).hom.app (F ⋙ emb.extendFunctor (ModuleCat.{0} R))) ≫
          collectQ.map (Functor.whiskerLeft F (extendCommIso E).hom)) ≫
        collectQ.map (Functor.whiskerRight e.inv (EN ⋙ emb.extendFunctor (ModuleCat.{0} S))) =
      ((extendValues J g).mapHomologicalComplex (ComplexShape.up ℤ)).map (collectQ.map αInv) ≫
        (((collectWhiskerNatIso E).hom.app (F' ⋙ emb.extendFunctor (ModuleCat.{0} R))) ≫
          collectQ.map (Functor.whiskerLeft F' (extendCommIso E).hom)) := by
    ext n j : 3
    exact (congrArg (fun f => f.f n) ((extendCommIso E).hom.naturality (e.inv.app j))).symm
  have hchainQ : DerivedCategory.Q.map ((PS.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((collectWhiskerNatIso E).hom.app (F ⋙ emb.extendFunctor (ModuleCat.{0} R))) ≫
          collectQ.map (Functor.whiskerLeft F (extendCommIso E).hom))) ≫ eS.inv =
      DerivedCategory.Q.map
        (((extendValues J g).mapHomologicalComplex (ComplexShape.up ℤ)).map (collectQ.map αInv)) ≫
      DerivedCategory.Q.map
        (((collectWhiskerNatIso E).hom.app (F' ⋙ emb.extendFunctor (ModuleCat.{0} R))) ≫
          collectQ.map (Functor.whiskerLeft F' (extendCommIso E).hom)) := by
    change DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _ = _
    erw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp, hchain]
    rfl
  have hs1 : PS.mapDerivedCategory.map
        ((extendDiagramFlatIso I g hg).hom.app X ≫
          DerivedCategory.Q.map
            (((collectWhiskerNatIso E).hom.app (F ⋙ emb.extendFunctor (ModuleCat.{0} R))) ≫
              collectQ.map (Functor.whiskerLeft F (extendCommIso E).hom))) ≫
        PS.mapDerivedCategoryFactors.hom.app
          (collectQ.obj (F ⋙ EN ⋙ emb.extendFunctor (ModuleCat.{0} S))) ≫ eS.inv =
      PS.mapDerivedCategory.map ((extendDiagramFlatIso I g hg).hom.app X) ≫
        PS.mapDerivedCategoryFactors.hom.app
          (((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫
        (DerivedCategory.Q.map ((PS.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (((collectWhiskerNatIso E).hom.app (F ⋙ emb.extendFunctor (ModuleCat.{0} R))) ≫
            collectQ.map (Functor.whiskerLeft F (extendCommIso E).hom))) ≫ eS.inv) := by
    rw [PS.mapDerivedCategory.map_comp, Category.assoc]
    congr 1
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ eS.inv) hfac).trans (Category.assoc _ _ _))
  have hs2 : PS.mapDerivedCategory.map ((extendDiagramFlatIso I g hg).hom.app X) ≫
        PS.mapDerivedCategoryFactors.hom.app
          (((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫
        (DerivedCategory.Q.map ((PS.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (((collectWhiskerNatIso E).hom.app (F ⋙ emb.extendFunctor (ModuleCat.{0} R))) ≫
            collectQ.map (Functor.whiskerLeft F (extendCommIso E).hom))) ≫ eS.inv) =
      ((extendDiagramReindex g u).hom.app (DerivedCategory.Q.obj X) ≫
        (extendDiagram J g).map (PR.mapDerivedCategoryFactors.hom.app X ≫ eR.inv)) ≫
        ((extendDiagramFlatIso J g hg).hom.app Y ≫
          DerivedCategory.Q.map
            (((collectWhiskerNatIso E).hom.app (F' ⋙ emb.extendFunctor (ModuleCat.{0} R))) ≫
              collectQ.map (Functor.whiskerLeft F' (extendCommIso E).hom))) := by
    erw [hchainQ, ← hcancel, h1]
    have h0 : ((extendDiagramFlatIso J g hg).inv.app
            ((PR.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫
          (extendDiagram J g).map eR.inv ≫ (extendDiagramFlatIso J g hg).hom.app Y) ≫
        DerivedCategory.Q.map
          (((collectWhiskerNatIso E).hom.app (F' ⋙ emb.extendFunctor (ModuleCat.{0} R))) ≫
            collectQ.map (Functor.whiskerLeft F' (extendCommIso E).hom)) =
        (((extendDiagramFlatIso J g hg).inv.app
            ((PR.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫
          (extendDiagram J g).map (PR.mapDerivedCategoryFactors.inv.app X)) ≫
          (extendDiagram J g).map (PR.mapDerivedCategoryFactors.hom.app X ≫ eR.inv)) ≫
        ((extendDiagramFlatIso J g hg).hom.app Y ≫
          DerivedCategory.Q.map
            (((collectWhiskerNatIso E).hom.app (F' ⋙ emb.extendFunctor (ModuleCat.{0} R))) ≫
              collectQ.map (Functor.whiskerLeft F' (extendCommIso E).hom))) := by
      have hPR' := congrArg ((extendDiagramFlatIso J g hg).inv.app
          ((PR.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫ · ≫
          (extendDiagramFlatIso J g hg).hom.app Y ≫
          DerivedCategory.Q.map
            (((collectWhiskerNatIso E).hom.app (F' ⋙ emb.extendFunctor (ModuleCat.{0} R))) ≫
              collectQ.map (Functor.whiskerLeft F' (extendCommIso E).hom))) hPR_cancel.symm
      repeat (erw [Category.assoc] at hPR')
      repeat erw [Category.assoc]
      exact hPR'
    have hwrap := congrArg (PS.mapDerivedCategory.map ((extendDiagramFlatIso I g hg).hom.app X) ≫
        PS.mapDerivedCategoryFactors.hom.app
          (((extendValues I g).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫ ·) h0
    repeat (erw [Category.assoc] at hwrap)
    repeat erw [Category.assoc]
    exact hwrap
  exact hs1.trans hs2

private theorem abs_whisker_iso_reindex {V C : Type*} [Category* V] [Category* C] [Abelian V]
    [HasDerivedCategory V] [HasDerivedCategory (I ⥤ V)] [HasDerivedCategory (J ⥤ V)]
    (F : I ⥤ C) (F' : J ⥤ C) (e : F' ≅ u ⋙ F)
    {G₁ G₂ : C ⥤ CochainComplex V ℤ} (τ : G₁ ⟶ G₂) :
    let P := (Functor.whiskeringLeft J I V).obj u
    let e₁ := DerivedCategory.Q.mapIso (collectQ.mapIso (Functor.isoWhiskerRight e G₁))
    let e₂ := DerivedCategory.Q.mapIso (collectQ.mapIso (Functor.isoWhiskerRight e G₂))
    P.mapDerivedCategory.map (DerivedCategory.Q.map (collectQ.map (Functor.whiskerLeft F τ))) ≫
      (P.mapDerivedCategoryFactors.hom.app (collectQ.obj (F ⋙ G₂)) ≫ e₂.inv) =
    (P.mapDerivedCategoryFactors.hom.app (collectQ.obj (F ⋙ G₁)) ≫ e₁.inv) ≫
      DerivedCategory.Q.map (collectQ.map (Functor.whiskerLeft F' τ)) := by
  intro P e₁ e₂
  have hnat := abs_collectQ_natural u (Functor.whiskerLeft F τ)
  have hmid : DerivedCategory.Q.map (collectQ.map (Functor.whiskerLeft u (Functor.whiskerLeft F τ))) ≫
      e₂.inv = e₁.inv ≫ DerivedCategory.Q.map (collectQ.map (Functor.whiskerLeft F' τ)) := by
    change DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _ =
      DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _
    rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp,
      Functor.mapIso_inv, Functor.mapIso_inv, ← collectQ.map_comp, ← collectQ.map_comp]
    refine congrArg DerivedCategory.Q.map (congrArg collectQ.map ?_)
    apply NatTrans.ext
    funext j
    exact (τ.naturality (e.inv.app j)).symm
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ e₂.inv) hnat).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (P.mapDerivedCategoryFactors.hom.app (collectQ.obj (F ⋙ G₁)) ≫ ·) hmid).trans
          (Category.assoc _ _ _).symm)))

private theorem abs_prime_reindex {V : Type*} [Category* V] [Abelian V]
    [HasDerivedCategory V] [HasDerivedCategory (I ⥤ V)] [HasDerivedCategory (J ⥤ V)]
    {A B : I ⥤ CochainComplex V ℤ} {A' : J ⥤ CochainComplex V ℤ}
    (e : A' ≅ u ⋙ A) (α : A ⟶ B) (α' : A' ⟶ u ⋙ B)
    (hα : e.hom ≫ Functor.whiskerLeft u α = α') :
    let P := (Functor.whiskeringLeft J I V).obj u
    let eA := DerivedCategory.Q.mapIso (collectQ.mapIso e)
    P.mapDerivedCategory.map (DerivedCategory.Q.map (collectQ.map α)) ≫
      P.mapDerivedCategoryFactors.hom.app (collectQ.obj B) =
    (P.mapDerivedCategoryFactors.hom.app (collectQ.obj A) ≫ eA.inv) ≫
      DerivedCategory.Q.map (collectQ.map α') := by
  intro P eA
  have hmid : DerivedCategory.Q.map (collectQ.map (Functor.whiskerLeft u α)) =
      eA.inv ≫ DerivedCategory.Q.map (collectQ.map α') := by
    rw [← hα]
    change DerivedCategory.Q.map (collectQ.map (Functor.whiskerLeft u α)) =
      DerivedCategory.Q.map (collectQ.map e.inv) ≫
        DerivedCategory.Q.map (collectQ.map (e.hom ≫ Functor.whiskerLeft u α))
    rw [← DerivedCategory.Q.map_comp, ← collectQ.map_comp, Iso.inv_hom_id_assoc]
  exact (abs_collectQ_natural u α).trans
    ((congrArg (P.mapDerivedCategoryFactors.hom.app (collectQ.obj A) ≫ ·) hmid).trans
      (Category.assoc _ _ _).symm)

private theorem abs_completion_step_reindex {A : Type} [CommRing A] {r : ℕ} (f : Fin r → A)
    {F G : I ⥤ CochainComplex (ModuleCat.{0} A) ℤ} (α : F ⟶ G)
    (hI : IsIso ((completeDiagramUnit I A f).app (DerivedCategory.Q.obj (collectQ.obj G))))
    (hJ : IsIso ((completeDiagramUnit J A f).app (DerivedCategory.Q.obj (collectQ.obj (u ⋙ G))))) :
    let P := (Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u
    P.mapDerivedCategory.map
        ((completeDiagram I A f).map (DerivedCategory.Q.map (collectQ.map α)) ≫
          inv ((completeDiagramUnit I A f).app (DerivedCategory.Q.obj (collectQ.obj G)))) ≫
      P.mapDerivedCategoryFactors.hom.app (collectQ.obj G) =
    ((completeDiagramReindex A f u).hom.app (DerivedCategory.Q.obj (collectQ.obj F)) ≫
      (completeDiagram J A f).map (P.mapDerivedCategoryFactors.hom.app (collectQ.obj F))) ≫
      ((completeDiagram J A f).map
          (DerivedCategory.Q.map (collectQ.map (Functor.whiskerLeft u α))) ≫
        inv ((completeDiagramUnit J A f).app (DerivedCategory.Q.obj (collectQ.obj (u ⋙ G))))) := by
  intro P
  have h1 : P.mapDerivedCategory.map
        ((completeDiagram I A f).map (DerivedCategory.Q.map (collectQ.map α))) ≫
      ((completeDiagramReindex A f u).hom.app (DerivedCategory.Q.obj (collectQ.obj G)) ≫
        (completeDiagram J A f).map (P.mapDerivedCategoryFactors.hom.app (collectQ.obj G))) =
      ((completeDiagramReindex A f u).hom.app (DerivedCategory.Q.obj (collectQ.obj F)) ≫
        (completeDiagram J A f).map (P.mapDerivedCategoryFactors.hom.app (collectQ.obj F))) ≫
      (completeDiagram J A f).map
        (DerivedCategory.Q.map (collectQ.map (Functor.whiskerLeft u α))) :=
    sq_paste2 ((completeDiagramReindex A f u).hom.naturality _)
      (sq_map (completeDiagram J A f) (abs_collectQ_natural u α))
  have hunit_comm : P.mapDerivedCategoryFactors.hom.app (collectQ.obj G) ≫
      (completeDiagramUnit J A f).app (DerivedCategory.Q.obj (collectQ.obj (u ⋙ G))) =
      P.mapDerivedCategory.map
          ((completeDiagramUnit I A f).app (DerivedCategory.Q.obj (collectQ.obj G))) ≫
        ((completeDiagramReindex A f u).hom.app (DerivedCategory.Q.obj (collectQ.obj G)) ≫
          (completeDiagram J A f).map (P.mapDerivedCategoryFactors.hom.app (collectQ.obj G))) := by
    have hu := completeDiagramReindex_unit u A f (DerivedCategory.Q.obj (collectQ.obj G))
    have hnat : P.mapDerivedCategoryFactors.hom.app (collectQ.obj G) ≫
        (completeDiagramUnit J A f).app (DerivedCategory.Q.obj (collectQ.obj (u ⋙ G))) =
        (completeDiagramUnit J A f).app
            (P.mapDerivedCategory.obj (DerivedCategory.Q.obj (collectQ.obj G))) ≫
          (completeDiagram J A f).map (P.mapDerivedCategoryFactors.hom.app (collectQ.obj G)) :=
      (completeDiagramUnit J A f).naturality (P.mapDerivedCategoryFactors.hom.app (collectQ.obj G))
    rw [← Category.assoc, hu]
    exact hnat
  have : IsIso (P.mapDerivedCategory.map
      ((completeDiagramUnit I A f).app (DerivedCategory.Q.obj (collectQ.obj G)))) :=
    P.mapDerivedCategory.map_isIso _
  have h2 := sq_of_inv_comm
    (a := P.mapDerivedCategory.map
      ((completeDiagramUnit I A f).app (DerivedCategory.Q.obj (collectQ.obj G))))
    (b := (completeDiagramUnit J A f).app (DerivedCategory.Q.obj (collectQ.obj (u ⋙ G))))
    hunit_comm.symm
  have hmap_inv : inv (P.mapDerivedCategory.map
        ((completeDiagramUnit I A f).app (DerivedCategory.Q.obj (collectQ.obj G)))) =
      P.mapDerivedCategory.map
        (inv ((completeDiagramUnit I A f).app (DerivedCategory.Q.obj (collectQ.obj G)))) :=
    (P.mapDerivedCategory.map_inv _).symm
  rw [hmap_inv] at h2
  rw [P.mapDerivedCategory.map_comp]
  exact (sq_paste2 h1.symm h2).symm

private theorem abs_realize_reindex {V V' : Type*} [Category* V] [Abelian V]
    [HasDerivedCategory V] [HasDerivedCategory (I ⥤ V)] [HasDerivedCategory (J ⥤ V)]
    [Category* V'] [Abelian V'] [HasDerivedCategory V']
    [HasDerivedCategory (I ⥤ V')] [HasDerivedCategory (J ⥤ V')]
    (U : V ⥤ V') [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (F : I ⥤ CochainComplex V ℤ) :
    let P0 := (Functor.whiskeringLeft J I V).obj u
    let P1 := (Functor.whiskeringLeft J I V').obj u
    let X := collectQ.obj F
    let Y := collectQ.obj (u ⋙ F)
    let realI := eqToHom (congrArg (fun K => K.obj (DerivedCategory.Q.obj X))
        (valuewise_eq (I := I) U)) ≫
      (((Functor.whiskeringRight I V V').obj U).mapDerivedCategoryFactors).hom.app X ≫
      DerivedCategory.Q.map ((collectWhiskerNatIso U).hom.app F)
    let realJ := eqToHom (congrArg (fun K => K.obj (DerivedCategory.Q.obj Y))
        (valuewise_eq (I := J) U)) ≫
      (((Functor.whiskeringRight J V V').obj U).mapDerivedCategoryFactors).hom.app Y ≫
      DerivedCategory.Q.map ((collectWhiskerNatIso U).hom.app (u ⋙ F))
    P1.mapDerivedCategory.map realI ≫
      P1.mapDerivedCategoryFactors.hom.app
        (collectQ.obj (F ⋙ U.mapHomologicalComplex (ComplexShape.up ℤ))) =
    ((valuewiseReindex U u).hom.app (DerivedCategory.Q.obj X) ≫
      (valuewise (I := J) U).map (P0.mapDerivedCategoryFactors.hom.app X)) ≫ realJ := by
  intro P0 P1 X Y realI realJ
  have hv := valuewiseReindex_hom_app_Q_refl u U X
  have hcancelJ : (valuewiseFactors (I := J) U).inv.app Y ≫
      eqToHom (congrArg (fun K => K.obj (DerivedCategory.Q.obj Y)) (valuewise_eq (I := J) U)) ≫
      (((Functor.whiskeringRight J V V').obj U).mapDerivedCategoryFactors).hom.app Y = 𝟙 _ := by
    have hfac := congrArg (fun e => e.hom.app Y) (valuewiseFactors_eq_of_eq (I := J) U)
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, eqToIso.hom, eqToHom_app] at hfac
    rw [hfac, Iso.inv_hom_id_app]
  have hfacI : eqToHom (congrArg (fun K => K.obj (DerivedCategory.Q.obj X)) (valuewise_eq (I := I) U)) ≫
      (((Functor.whiskeringRight I V V').obj U).mapDerivedCategoryFactors).hom.app X =
      (valuewiseFactors (I := I) U).hom.app X := by
    have hfac := congrArg (fun e => e.hom.app X) (valuewiseFactors_eq_of_eq (I := I) U)
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, eqToIso.hom, eqToHom_app] at hfac
    exact hfac
  have hP0_cancel : (valuewise (I := J) U).map (P0.mapDerivedCategoryFactors.inv.app X) ≫
      (valuewise (I := J) U).map (P0.mapDerivedCategoryFactors.hom.app X) = 𝟙 _ := by
    rw [← (valuewise (I := J) U).map_comp, Iso.inv_hom_id_app, (valuewise (I := J) U).map_id]
  have hnat : P1.mapDerivedCategory.map (DerivedCategory.Q.map ((collectWhiskerNatIso U).hom.app F)) ≫
      P1.mapDerivedCategoryFactors.hom.app
        (collectQ.obj (F ⋙ U.mapHomologicalComplex (ComplexShape.up ℤ))) =
      P1.mapDerivedCategoryFactors.hom.app
        ((((Functor.whiskeringRight I V V').obj U).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫
      DerivedCategory.Q.map ((collectWhiskerNatIso U).hom.app (u ⋙ F)) :=
    P1.mapDerivedCategoryFactors.hom.naturality ((collectWhiskerNatIso U).hom.app F)
  dsimp only [realI, realJ]
  rw [← Category.assoc (eqToHom _), hfacI, P1.mapDerivedCategory.map_comp, Category.assoc, hnat, hv]
  have hmid : (valuewiseFactors (I := J) U).inv.app Y ≫
      (valuewise (I := J) U).map (P0.mapDerivedCategoryFactors.inv.app X) ≫
      (valuewise (I := J) U).map (P0.mapDerivedCategoryFactors.hom.app X) ≫
      eqToHom (congrArg (fun K => K.obj (DerivedCategory.Q.obj Y)) (valuewise_eq (I := J) U)) ≫
      (((Functor.whiskeringRight J V V').obj U).mapDerivedCategoryFactors).hom.app Y = 𝟙 _ := by
    erw [← Category.assoc ((valuewise (I := J) U).map (P0.mapDerivedCategoryFactors.inv.app X)),
      hP0_cancel, Category.id_comp]
    exact hcancelJ
  have hstep : (valuewiseFactors (I := J) U).inv.app Y ≫
      (valuewise (I := J) U).map (P0.mapDerivedCategoryFactors.inv.app X) ≫
      (valuewise (I := J) U).map (P0.mapDerivedCategoryFactors.hom.app X) ≫
      eqToHom (congrArg (fun K => K.obj (DerivedCategory.Q.obj Y)) (valuewise_eq (I := J) U)) ≫
      (((Functor.whiskeringRight J V V').obj U).mapDerivedCategoryFactors).hom.app Y ≫
      DerivedCategory.Q.map ((collectWhiskerNatIso U).hom.app (u ⋙ F)) =
      DerivedCategory.Q.map ((collectWhiskerNatIso U).hom.app (u ⋙ F)) := by
    have h0 := congrArg (· ≫ DerivedCategory.Q.map ((collectWhiskerNatIso U).hom.app (u ⋙ F))) hmid
    erw [Category.id_comp] at h0
    repeat erw [Category.assoc] at h0
    exact h0
  have hwrap := congrArg (P1.mapDerivedCategory.map ((valuewiseFactors (I := I) U).hom.app X) ≫
      P1.mapDerivedCategoryFactors.hom.app
        ((((Functor.whiskeringRight I V V').obj U).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫ ·)
      hstep.symm
  repeat erw [Category.assoc]
  exact hwrap

private theorem comp_eqToHom_refl {C : Type*} [Category* C] {X Y : C}
    (f : X ⟶ Y) (h : Y = Y) : f ≫ eqToHom h = f :=
  (congrArg (f ≫ ·) (eqToHom_refl Y h)).trans (Category.comp_id f)

/-- Collecting a reindexed diagram agrees with reindexing the collected complex, as an
equality of objects of the derived category. -/
theorem collectQ_reindex_obj_eq {V : Type*} [Category* V] [Abelian V]
    [HasDerivedCategory V] [HasDerivedCategory (I ⥤ V)] [HasDerivedCategory (J ⥤ V)]
    {F : I ⥤ CochainComplex V ℤ} {G : J ⥤ CochainComplex V ℤ} (hF : G = u ⋙ F) :
    DerivedCategory.Q.obj
        ((((Functor.whiskeringLeft J I V).obj u).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (collectQ.obj F)) =
      DerivedCategory.Q.obj (collectQ.obj G) := by
  subst hF
  rfl

private theorem abs_prime_reindex_eq {V : Type*} [Category* V] [Abelian V]
    [HasDerivedCategory V] [HasDerivedCategory (I ⥤ V)] [HasDerivedCategory (J ⥤ V)]
    {A B : I ⥤ CochainComplex V ℤ} {A' B' : J ⥤ CochainComplex V ℤ}
    (eA : A' ≅ u ⋙ A) (hB : B' = u ⋙ B) (α : A ⟶ B) (α' : A' ⟶ B')
    (hα : ∀ j, eA.hom.app j ≫ α.app (u.obj j) =
      α'.app j ≫ eqToHom (congrArg (fun F : J ⥤ CochainComplex V ℤ => F.obj j) hB)) :
    let P := (Functor.whiskeringLeft J I V).obj u
    let qA := DerivedCategory.Q.mapIso (collectQ.mapIso eA)
    P.mapDerivedCategory.map (DerivedCategory.Q.map (collectQ.map α)) ≫
      (P.mapDerivedCategoryFactors.hom.app (collectQ.obj B) ≫ eqToHom (collectQ_reindex_obj_eq u hB)) =
    (P.mapDerivedCategoryFactors.hom.app (collectQ.obj A) ≫ qA.inv) ≫
      DerivedCategory.Q.map (collectQ.map α') := by
  subst hB
  intro P qA
  simp only [eqToHom_refl, Category.comp_id] at hα
  have e1 : P.mapDerivedCategoryFactors.hom.app (collectQ.obj B) ≫
      eqToHom (collectQ_reindex_obj_eq u (rfl : u ⋙ B = u ⋙ B)) =
      P.mapDerivedCategoryFactors.hom.app (collectQ.obj B) := comp_eqToHom_refl _ _
  rw [e1]
  exact abs_prime_reindex u eA α α' (NatTrans.ext (funext hα))

private theorem abs_completion_step_whisker_eq {A : Type} [CommRing A] {r : ℕ} (f : Fin r → A)
    {X Y : Type*} [Category* X] [Category* Y]
    (C : I ⥤ X) (C' : J ⥤ X) (hC : C' = u ⋙ C)
    (H : X ⥤ Y) (G : Y ⥤ Y) (η : 𝟭 Y ⟶ G)
    (E : Y ⥤ CochainComplex (ModuleCat.{0} A) ℤ)
    (hI : IsIso ((canonicalCompletionUnit I A f).unit.app
      (DerivedCategory.Q.obj (collectQ.obj (C ⋙ (H ⋙ G) ⋙ E)))))
    (hJ : IsIso ((canonicalCompletionUnit J A f).unit.app
      (DerivedCategory.Q.obj (collectQ.obj (C' ⋙ (H ⋙ G) ⋙ E))))) :
    let P := (Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u
    let hF : C' ⋙ H ⋙ E = u ⋙ (C ⋙ H ⋙ E) := by rw [hC]; rfl
    let hG : C' ⋙ (H ⋙ G) ⋙ E = u ⋙ (C ⋙ (H ⋙ G) ⋙ E) := by rw [hC]; rfl
    P.mapDerivedCategory.map
        ((completeDiagram I A f).map
            (DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight (Functor.whiskerLeft (C ⋙ H) η) E))) ≫
          inv ((canonicalCompletionUnit I A f).unit.app
            (DerivedCategory.Q.obj (collectQ.obj (C ⋙ (H ⋙ G) ⋙ E))))) ≫
      (P.mapDerivedCategoryFactors.hom.app (collectQ.obj (C ⋙ (H ⋙ G) ⋙ E)) ≫
        eqToHom (collectQ_reindex_obj_eq u hG)) =
    ((completeDiagramReindex A f u).hom.app (DerivedCategory.Q.obj (collectQ.obj (C ⋙ H ⋙ E))) ≫
      (completeDiagram J A f).map
        (P.mapDerivedCategoryFactors.hom.app (collectQ.obj (C ⋙ H ⋙ E)) ≫
          eqToHom (collectQ_reindex_obj_eq u hF))) ≫
      ((completeDiagram J A f).map
          (DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight (Functor.whiskerLeft (C' ⋙ H) η) E))) ≫
        inv ((canonicalCompletionUnit J A f).unit.app
          (DerivedCategory.Q.obj (collectQ.obj (C' ⋙ (H ⋙ G) ⋙ E))))) := by
  subst hC
  intro P hF hG
  have e1 : P.mapDerivedCategoryFactors.hom.app (collectQ.obj (C ⋙ H ⋙ E)) ≫
      eqToHom (collectQ_reindex_obj_eq u hF) =
      P.mapDerivedCategoryFactors.hom.app (collectQ.obj (C ⋙ H ⋙ E)) := comp_eqToHom_refl _ _
  have e2 : P.mapDerivedCategoryFactors.hom.app (collectQ.obj (C ⋙ (H ⋙ G) ⋙ E)) ≫
      eqToHom (collectQ_reindex_obj_eq u hG) =
      P.mapDerivedCategoryFactors.hom.app (collectQ.obj (C ⋙ (H ⋙ G) ⋙ E)) :=
    comp_eqToHom_refl _ _
  rw [e1, e2]
  exact abs_completion_step_reindex u f
    (F := C ⋙ H ⋙ E) (G := C ⋙ (H ⋙ G) ⋙ E)
    (Functor.whiskerRight (Functor.whiskerLeft (C ⋙ H) η) E) hI hJ

private theorem abs_collectQ_whisker_eq {V : Type*} [Category* V] [Abelian V]
    [HasDerivedCategory V] [HasDerivedCategory (I ⥤ V)] [HasDerivedCategory (J ⥤ V)]
    {X Y : Type*} [Category* X] [Category* Y]
    (C : I ⥤ X) (C' : J ⥤ X) (hC : C' = u ⋙ C)
    {K₁ K₂ : X ⥤ Y} (τ : K₁ ⟶ K₂) (E : Y ⥤ CochainComplex V ℤ) :
    let P := (Functor.whiskeringLeft J I V).obj u
    let h₁ : C' ⋙ K₁ ⋙ E = u ⋙ (C ⋙ K₁ ⋙ E) := by rw [hC]; rfl
    let h₂ : C' ⋙ K₂ ⋙ E = u ⋙ (C ⋙ K₂ ⋙ E) := by rw [hC]; rfl
    P.mapDerivedCategory.map
        (DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight (Functor.whiskerLeft C τ) E))) ≫
      (P.mapDerivedCategoryFactors.hom.app (collectQ.obj (C ⋙ K₂ ⋙ E)) ≫
        eqToHom (collectQ_reindex_obj_eq u h₂)) =
    (P.mapDerivedCategoryFactors.hom.app (collectQ.obj (C ⋙ K₁ ⋙ E)) ≫
        eqToHom (collectQ_reindex_obj_eq u h₁)) ≫
      DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight (Functor.whiskerLeft C' τ) E)) := by
  subst hC
  intro P h₁ h₂
  have e1 : P.mapDerivedCategoryFactors.hom.app (collectQ.obj (C ⋙ K₁ ⋙ E)) ≫
      eqToHom (collectQ_reindex_obj_eq u h₁) =
      P.mapDerivedCategoryFactors.hom.app (collectQ.obj (C ⋙ K₁ ⋙ E)) := comp_eqToHom_refl _ _
  have e2 : P.mapDerivedCategoryFactors.hom.app (collectQ.obj (C ⋙ K₂ ⋙ E)) ≫
      eqToHom (collectQ_reindex_obj_eq u h₂) =
      P.mapDerivedCategoryFactors.hom.app (collectQ.obj (C ⋙ K₂ ⋙ E)) := comp_eqToHom_refl _ _
  rw [e1, e2]
  exact abs_collectQ_natural u (A := C ⋙ K₁ ⋙ E) (B := C ⋙ K₂ ⋙ E)
    (Functor.whiskerRight (Functor.whiskerLeft C τ) E)

private theorem abs_realize_eq {V V' : Type*} [Category* V] [Abelian V]
    [HasDerivedCategory V] [HasDerivedCategory (I ⥤ V)] [HasDerivedCategory (J ⥤ V)]
    [Category* V'] [Abelian V'] [HasDerivedCategory V']
    [HasDerivedCategory (I ⥤ V')] [HasDerivedCategory (J ⥤ V')]
    (U : V ⥤ V') [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (F : I ⥤ CochainComplex V ℤ) (G : J ⥤ CochainComplex V ℤ) (hF : G = u ⋙ F) :
    let P0 := (Functor.whiskeringLeft J I V).obj u
    let P1 := (Functor.whiskeringLeft J I V').obj u
    let X := collectQ.obj F
    let Y := collectQ.obj G
    let hFU : G ⋙ U.mapHomologicalComplex (ComplexShape.up ℤ) =
        u ⋙ (F ⋙ U.mapHomologicalComplex (ComplexShape.up ℤ)) := by rw [hF]; rfl
    let realI := eqToHom (congrArg (fun K => K.obj (DerivedCategory.Q.obj X))
        (valuewise_eq (I := I) U)) ≫
      (((Functor.whiskeringRight I V V').obj U).mapDerivedCategoryFactors).hom.app X ≫
      DerivedCategory.Q.map ((collectWhiskerNatIso U).hom.app F)
    let realJ := eqToHom (congrArg (fun K => K.obj (DerivedCategory.Q.obj Y))
        (valuewise_eq (I := J) U)) ≫
      (((Functor.whiskeringRight J V V').obj U).mapDerivedCategoryFactors).hom.app Y ≫
      DerivedCategory.Q.map ((collectWhiskerNatIso U).hom.app G)
    P1.mapDerivedCategory.map realI ≫
      (P1.mapDerivedCategoryFactors.hom.app
          (collectQ.obj (F ⋙ U.mapHomologicalComplex (ComplexShape.up ℤ))) ≫
        eqToHom (collectQ_reindex_obj_eq u hFU)) =
    ((valuewiseReindex U u).hom.app (DerivedCategory.Q.obj X) ≫
      (valuewise (I := J) U).map
        (P0.mapDerivedCategoryFactors.hom.app X ≫ eqToHom (collectQ_reindex_obj_eq u hF))) ≫ realJ := by
  subst hF
  intro P0 P1 X Y hFU realI realJ
  have e1 : P0.mapDerivedCategoryFactors.hom.app X ≫
      eqToHom (collectQ_reindex_obj_eq u (rfl : u ⋙ F = u ⋙ F)) =
      P0.mapDerivedCategoryFactors.hom.app X := comp_eqToHom_refl _ _
  have e2 : P1.mapDerivedCategoryFactors.hom.app
      (collectQ.obj (F ⋙ U.mapHomologicalComplex (ComplexShape.up ℤ))) ≫
      eqToHom (collectQ_reindex_obj_eq u hFU) =
      P1.mapDerivedCategoryFactors.hom.app
        (collectQ.obj (F ⋙ U.mapHomologicalComplex (ComplexShape.up ℤ))) := comp_eqToHom_refl _ _
  rw [e1, e2]
  exact abs_realize_reindex u U F

private theorem abs_uncond_step123
    {C₀ D₀ : Type*} [Category* C₀] [Category* D₀]
    (K : C₀ ⥤ C₀) (K' : D₀ ⥤ D₀) (P₀ : C₀ ⥤ D₀) (β : K ⋙ P₀ ⟶ P₀ ⋙ K')
    {A₀ A₁ A₂ A₃ : C₀} {B₀ B₁ B₂ B₃ : D₀}
    {a₁ : A₀ ⟶ A₁} {a₂ : A₁ ⟶ A₂} {a₃ : A₂ ⟶ A₃}
    {b₁ : B₀ ⟶ B₁} {b₂ : B₁ ⟶ B₂} {b₃ : B₂ ⟶ B₃}
    {v₀ : P₀.obj A₀ ⟶ B₀} {v₁ : P₀.obj A₁ ⟶ B₁} {v₂ : P₀.obj A₂ ⟶ B₂} {v₃ : P₀.obj A₃ ⟶ B₃}
    (h₁ : P₀.map a₁ ≫ v₁ = v₀ ≫ b₁) (h₂ : P₀.map a₂ ≫ v₂ = v₁ ≫ b₂)
    (h₃ : P₀.map a₃ ≫ v₃ = v₂ ≫ b₃) :
    P₀.map (K.map (a₁ ≫ a₂ ≫ a₃)) ≫ (β.app A₃ ≫ K'.map v₃) =
      (β.app A₀ ≫ K'.map v₀) ≫ K'.map (b₁ ≫ b₂ ≫ b₃) := by
  have h13 : P₀.map (a₁ ≫ a₂ ≫ a₃) ≫ v₃ = v₀ ≫ (b₁ ≫ b₂ ≫ b₃) := by
    have h := sq_hcomp3 h₁ h₂ h₃
    rw [← P₀.map_comp, ← P₀.map_comp] at h
    exact h
  exact sq_paste2 (β.naturality (a₁ ≫ a₂ ≫ a₃)) (sq_map K' h13)

end AbstractStepReindex

/-! ### Unconditional reindexing naturality of `unconditionalTaylorPeriodIso` -/

namespace PeriodLabels

section UnconditionalReindex

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "emb" => ComplexShape.embeddingUpNat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance uncondReindexNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance uncondReindexComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "β" => periodPadicBase p.val c.C c.ε c.roots
local notation "PJ" => ![(p.val : W), xi p.val c.C c.ε c.roots]
local notation "Ic" => Ideal.span {(p.val : W), xi p.val c.C c.ε c.roots}
local notation "Eb" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (toPadicTaylor p.val)) (ComplexShape.up ℕ)
local notation "Eβ" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (periodPadicBase p.val c.C c.ε c.roots)) (ComplexShape.up ℕ)
local notation "EB" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (periodBase p.val c.C c.ε c.roots)) (ComplexShape.up ℕ)
local notation "Wc" => Functor.mapHomologicalComplex
  (ToricNerve.complete (Ideal.span {(p.val : W), xi p.val c.C c.ε c.roots})) (ComplexShape.up ℕ)
local notation "F'" => primeCochains p ⋙ Eβ
local notation "ηc" => NatTrans.mapHomologicalComplex (ToricNerve.unit Ic) (ComplexShape.up ℕ)

variable {J I : Type} [PartialOrder J] [PartialOrder I] (u : J ⥤ I) (P : System I)

/-- The canonical completion unit is invertible on the prime-completed chart cochains; stated
once so the kernel checks `complete_values` against it a single time. -/
theorem uncondReindex_unit_isIso {K : Type} [PartialOrder K] (R : System K) :
    IsIso ((canonicalCompletionUnit K W PJ).unit.app (DerivedCategory.Q.obj
      (collectQ.obj (R.charts ⋙ (F' ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W))))) :=
  (canonicalCompletionUnit K W PJ).isIso_unit _ (R.complete_values c)

/-- Reindexing square for the lift, flat base change and splitting steps (1–3) of
`System.unconditionalTaylorPeriodIso`. -/
theorem uncondReindex_step123 :
    let hlI : IsIso (DerivedCategory.Q.map (collectQ.map
        (Functor.whiskerRight P.liftNat ((emb).extendFunctor (ModuleCat.{0} Sh))))) :=
      (collectQ_isIso_iff _).2 fun i =>
        (HomologicalComplex.quasiIso_extendMap_iff _ _).2 (P.liftNat_quasiIso i)
    let hlJ : IsIso (DerivedCategory.Q.map (collectQ.map
        (Functor.whiskerRight (P.reindex u).liftNat ((emb).extendFunctor (ModuleCat.{0} Sh))))) :=
      (collectQ_isIso_iff _).2 fun j =>
        (HomologicalComplex.quasiIso_extendMap_iff _ _).2 ((P.reindex u).liftNat_quasiIso j)
    let PW0 := (Functor.whiskeringLeft J I (ModuleCat.{0} W)).obj u
    PW0.mapDerivedCategory.map
        ((completeDiagram I W PJ).map
          ((extendDiagram I PB).map (@inv _ _ _ _ _ hlI) ≫
            ((extendDiagramFlatIso I PB (System.periodBase_flat c)).hom.app
                (collectQ.obj (P.finiteCochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))) ≫
              DerivedCategory.Q.map
                (((collectWhiskerNatIso (ModuleCat.extendScalars.{0,0,0} PB)).hom.app
                    (P.finiteCochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))) ≫
                  collectQ.map (Functor.whiskerLeft P.finiteCochains
                    (extendCommIso (ModuleCat.extendScalars.{0,0,0} PB)).hom))) ≫
            DerivedCategory.Q.map (collectQ.map (Functor.whiskerLeft P.finiteCochains
              (Functor.whiskerRight (System.splitIso c).hom ((emb).extendFunctor (ModuleCat.{0} W))))))) ≫
      ((completeDiagramReindex W PJ u).hom.app _ ≫
        (completeDiagram J W PJ).map
          (PW0.mapDerivedCategoryFactors.hom.app
              (collectQ.obj (P.finiteCochains ⋙ (Eb ⋙ Eβ) ⋙ (emb).extendFunctor (ModuleCat.{0} W))) ≫
            (DerivedCategory.Q.mapIso (collectQ.mapIso
              (Functor.isoWhiskerRight (P.reindexFiniteCochainsIso u)
                ((Eb ⋙ Eβ) ⋙ (emb).extendFunctor (ModuleCat.{0} W))))).inv)) =
    ((completeDiagramReindex W PJ u).hom.app _ ≫
        (completeDiagram J W PJ).map
          ((extendDiagramReindex PB u).hom.app _ ≫
            (extendDiagram J PB).map
              (((Functor.whiskeringLeft J I (ModuleCat.{0} Sh)).obj u).mapDerivedCategoryFactors.hom.app _))) ≫
      (completeDiagram J W PJ).map
        ((extendDiagram J PB).map (@inv _ _ _ _ _ hlJ) ≫
          ((extendDiagramFlatIso J PB (System.periodBase_flat c)).hom.app
              (collectQ.obj ((P.reindex u).finiteCochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))) ≫
            DerivedCategory.Q.map
              (((collectWhiskerNatIso (ModuleCat.extendScalars.{0,0,0} PB)).hom.app
                  ((P.reindex u).finiteCochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))) ≫
                collectQ.map (Functor.whiskerLeft (P.reindex u).finiteCochains
                  (extendCommIso (ModuleCat.extendScalars.{0,0,0} PB)).hom))) ≫
          DerivedCategory.Q.map (collectQ.map (Functor.whiskerLeft (P.reindex u).finiteCochains
            (Functor.whiskerRight (System.splitIso c).hom ((emb).extendFunctor (ModuleCat.{0} W)))))) := by
  intro hlI hlJ PW0
  have hlift_nat :
      Functor.whiskerRight (P.reindexFiniteCochainsIso u).hom ((emb).extendFunctor (ModuleCat.{0} Sh)) ≫
        Functor.whiskerLeft u (Functor.whiskerRight P.liftNat ((emb).extendFunctor (ModuleCat.{0} Sh))) =
      Functor.whiskerRight (P.reindex u).liftNat ((emb).extendFunctor (ModuleCat.{0} Sh)) := by
    apply NatTrans.ext
    funext j
    have hj := congrArg (fun τ => τ.app j) (P.reindex_liftNat u)
    exact ((emb).extendFunctor (ModuleCat.{0} Sh)).map_comp _ _ |>.symm.trans
      (congrArg ((emb).extendFunctor (ModuleCat.{0} Sh)).map hj)
  have h1a := abs_lift_inv_reindex u
    (Functor.isoWhiskerRight (P.reindexFiniteCochainsIso u) ((emb).extendFunctor (ModuleCat.{0} Sh)))
    (Functor.whiskerRight P.liftNat ((emb).extendFunctor (ModuleCat.{0} Sh)))
    (Functor.whiskerRight (P.reindex u).liftNat ((emb).extendFunctor (ModuleCat.{0} Sh)))
    hlift_nat hlI hlJ
  have h1 := sq_paste2 ((extendDiagramReindex PB u).hom.naturality _)
    (sq_map (extendDiagram J PB) h1a)
  have h2 := abs_flat_reindex u PB (System.periodBase_flat c)
    P.finiteCochains (P.reindex u).finiteCochains (P.reindexFiniteCochainsIso u)
  have h3 := abs_whisker_iso_reindex u P.finiteCochains (P.reindex u).finiteCochains
    (P.reindexFiniteCochainsIso u)
    (G₁ := EB ⋙ (emb).extendFunctor (ModuleCat.{0} W))
    (G₂ := (Eb ⋙ Eβ) ⋙ (emb).extendFunctor (ModuleCat.{0} W))
    (Functor.whiskerRight (System.splitIso c).hom ((emb).extendFunctor (ModuleCat.{0} W)))
  exact abs_uncond_step123 (completeDiagram I W PJ) (completeDiagram J W PJ)
    PW0.mapDerivedCategory (completeDiagramReindex W PJ u).hom h1 h2 h3

/-- Reindexing square for the prime-cochain step (4) of `System.unconditionalTaylorPeriodIso`. -/
theorem uncondReindex_step4 :
    let PW0 := (Functor.whiskeringLeft J I (ModuleCat.{0} W)).obj u
    let αI : P.finiteCochains ⋙ (Eb ⋙ Eβ) ⋙ (emb).extendFunctor (ModuleCat.{0} W) ⟶
        P.charts ⋙ F' ⋙ (emb).extendFunctor (ModuleCat.{0} W) :=
      Functor.whiskerRight (Functor.whiskerRight (P.toPrimeNat p) Eβ)
        ((emb).extendFunctor (ModuleCat.{0} W))
    let αJ : (P.reindex u).finiteCochains ⋙ (Eb ⋙ Eβ) ⋙ (emb).extendFunctor (ModuleCat.{0} W) ⟶
        (P.reindex u).charts ⋙ F' ⋙ (emb).extendFunctor (ModuleCat.{0} W) :=
      Functor.whiskerRight (Functor.whiskerRight ((P.reindex u).toPrimeNat p) Eβ)
        ((emb).extendFunctor (ModuleCat.{0} W))
    let qFin := DerivedCategory.Q.mapIso (collectQ.mapIso
      (Functor.isoWhiskerRight (P.reindexFiniteCochainsIso u)
        ((Eb ⋙ Eβ) ⋙ (emb).extendFunctor (ModuleCat.{0} W))))
    let hCh5 : (P.reindex u).charts ⋙ F' ⋙ (emb).extendFunctor (ModuleCat.{0} W) =
        u ⋙ (P.charts ⋙ F' ⋙ (emb).extendFunctor (ModuleCat.{0} W)) := by
      rw [P.reindex_charts u]; rfl
    PW0.mapDerivedCategory.map
        ((completeDiagram I W PJ).map (DerivedCategory.Q.map (collectQ.map αI))) ≫
      ((completeDiagramReindex W PJ u).hom.app _ ≫
        (completeDiagram J W PJ).map
          (PW0.mapDerivedCategoryFactors.hom.app
              (collectQ.obj (P.charts ⋙ F' ⋙ (emb).extendFunctor (ModuleCat.{0} W))) ≫
            eqToHom (collectQ_reindex_obj_eq u hCh5))) =
    ((completeDiagramReindex W PJ u).hom.app _ ≫
        (completeDiagram J W PJ).map
          (PW0.mapDerivedCategoryFactors.hom.app
              (collectQ.obj (P.finiteCochains ⋙ (Eb ⋙ Eβ) ⋙ (emb).extendFunctor (ModuleCat.{0} W))) ≫
            qFin.inv)) ≫
      (completeDiagram J W PJ).map (DerivedCategory.Q.map (collectQ.map αJ)) := by
  intro PW0 αI αJ qFin hCh5
  have h4a := abs_prime_reindex_eq u
    (Functor.isoWhiskerRight (P.reindexFiniteCochainsIso u)
      ((Eb ⋙ Eβ) ⋙ (emb).extendFunctor (ModuleCat.{0} W)))
    hCh5 αI αJ (fun j => by
      have hj := congrArg (fun τ => τ.app j) (P.reindex_toPrimeNat u p)
      have heq : eqToHom (congrArg (fun F : J ⥤ CochainComplex (ModuleCat.{0} W) ℤ => F.obj j) hCh5) =
          𝟙 _ := rfl
      rw [heq]
      refine (((Eβ ⋙ (emb).extendFunctor (ModuleCat.{0} W)).map_comp _ _).symm.trans
        (congrArg (Eβ ⋙ (emb).extendFunctor (ModuleCat.{0} W)).map hj)).trans
        (Category.comp_id (αJ.app j)).symm)
  exact sq_paste2 ((completeDiagramReindex W PJ u).hom.naturality (DerivedCategory.Q.map (collectQ.map αI)))
    (sq_map (completeDiagram J W PJ) h4a)

/-- Reindexing square for the derived-completion step (5) of
`System.unconditionalTaylorPeriodIso`. -/
theorem uncondReindex_step5 :
    let PW0 := (Functor.whiskeringLeft J I (ModuleCat.{0} W)).obj u
    let hF : (P.reindex u).charts ⋙ F' ⋙ (emb).extendFunctor (ModuleCat.{0} W) =
        u ⋙ (P.charts ⋙ F' ⋙ (emb).extendFunctor (ModuleCat.{0} W)) := by
      rw [P.reindex_charts u]; rfl
    let hG : (P.reindex u).charts ⋙ (F' ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W) =
        u ⋙ (P.charts ⋙ (F' ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W)) := by
      rw [P.reindex_charts u]; rfl
    let hI : IsIso ((canonicalCompletionUnit I W PJ).unit.app (DerivedCategory.Q.obj
        (collectQ.obj (P.charts ⋙ (F' ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W))))) :=
      uncondReindex_unit_isIso c P
    let hJ : IsIso ((canonicalCompletionUnit J W PJ).unit.app (DerivedCategory.Q.obj
        (collectQ.obj ((P.reindex u).charts ⋙ (F' ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W))))) :=
      uncondReindex_unit_isIso c (P.reindex u)
    PW0.mapDerivedCategory.map
        ((completeDiagram I W PJ).map
            (DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight
              (Functor.whiskerLeft (P.charts ⋙ F') ηc) ((emb).extendFunctor (ModuleCat.{0} W))))) ≫
          @inv _ _ _ _ _ hI) ≫
      (PW0.mapDerivedCategoryFactors.hom.app
          (collectQ.obj (P.charts ⋙ (F' ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W))) ≫
        eqToHom (collectQ_reindex_obj_eq u hG)) =
    ((completeDiagramReindex W PJ u).hom.app
        (DerivedCategory.Q.obj (collectQ.obj (P.charts ⋙ F' ⋙ (emb).extendFunctor (ModuleCat.{0} W)))) ≫
      (completeDiagram J W PJ).map
        (PW0.mapDerivedCategoryFactors.hom.app
            (collectQ.obj (P.charts ⋙ F' ⋙ (emb).extendFunctor (ModuleCat.{0} W))) ≫
          eqToHom (collectQ_reindex_obj_eq u hF))) ≫
      ((completeDiagram J W PJ).map
          (DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight
            (Functor.whiskerLeft ((P.reindex u).charts ⋙ F') ηc)
              ((emb).extendFunctor (ModuleCat.{0} W))))) ≫
        @inv _ _ _ _ _ hJ) := by
  intro PW0 hF hG hI hJ
  exact abs_completion_step_whisker_eq u PJ P.charts (P.reindex u).charts
    (P.reindex_charts u) F' Wc ηc ((emb).extendFunctor (ModuleCat.{0} W)) hI hJ

/-- Reindexing square for the normalized-comparison step (6) of
`System.unconditionalTaylorPeriodIso`. -/
theorem uncondReindex_step6 :
    let PW0 := (Functor.whiskeringLeft J I (ModuleCat.{0} W)).obj u
    let τ : F' ⋙ Wc ⟶ periodCochains p c.C c.ε c.roots :=
      Functor.whiskerLeft (primeCochains p)
          (Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℕ)).hom ≫
        (normalizedComparison p c.C c.ε c.roots).hom
    let h₁ : (P.reindex u).charts ⋙ (F' ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W) =
        u ⋙ (P.charts ⋙ (F' ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W)) := by
      rw [P.reindex_charts u]; rfl
    let h₂ : (P.reindex u).charts ⋙ periodCochains p c.C c.ε c.roots ⋙
          (emb).extendFunctor (ModuleCat.{0} W) =
        u ⋙ (P.charts ⋙ periodCochains p c.C c.ε c.roots ⋙
          (emb).extendFunctor (ModuleCat.{0} W)) := by
      rw [P.reindex_charts u]; rfl
    PW0.mapDerivedCategory.map
        (DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight (Functor.whiskerLeft P.charts τ)
          ((emb).extendFunctor (ModuleCat.{0} W))))) ≫
      (PW0.mapDerivedCategoryFactors.hom.app (collectQ.obj (P.charts ⋙
          periodCochains p c.C c.ε c.roots ⋙ (emb).extendFunctor (ModuleCat.{0} W))) ≫
        eqToHom (collectQ_reindex_obj_eq u h₂)) =
    (PW0.mapDerivedCategoryFactors.hom.app
          (collectQ.obj (P.charts ⋙ (F' ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W))) ≫
        eqToHom (collectQ_reindex_obj_eq u h₁)) ≫
      DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight
        (Functor.whiskerLeft (P.reindex u).charts τ) ((emb).extendFunctor (ModuleCat.{0} W)))) := by
  intro PW0 τ h₁ h₂
  exact abs_collectQ_whisker_eq u P.charts (P.reindex u).charts (P.reindex_charts u)
    (K₁ := F' ⋙ Wc) (K₂ := periodCochains p c.C c.ε c.roots) τ
    ((emb).extendFunctor (ModuleCat.{0} W))

/-- Reindexing square for the realization (universe-lift) step (7) of
`System.unconditionalTaylorPeriodIso`. -/
theorem uncondReindex_step7 :
    let U := ModuleCat.uliftFunctor.{1,0} W
    let PW0 := (Functor.whiskeringLeft J I (ModuleCat.{0} W)).obj u
    let PW1 := (Functor.whiskeringLeft J I (ModuleCat.{1} W)).obj u
    let F := P.normalized c ⋙ (emb).extendFunctor (ModuleCat.{0} W)
    let G := (P.reindex u).normalized c ⋙ (emb).extendFunctor (ModuleCat.{0} W)
    let hF : G = u ⋙ F := rfl
    let X := collectQ.obj F
    let Y := collectQ.obj G
    let realI := eqToHom (congrArg (fun K => K.obj (DerivedCategory.Q.obj X))
        (valuewise_eq (I := I) U)) ≫
      (((Functor.whiskeringRight I _ _).obj U).mapDerivedCategoryFactors).hom.app X ≫
      DerivedCategory.Q.map ((collectWhiskerNatIso U).hom.app F)
    let realJ := eqToHom (congrArg (fun K => K.obj (DerivedCategory.Q.obj Y))
        (valuewise_eq (I := J) U)) ≫
      (((Functor.whiskeringRight J _ _).obj U).mapDerivedCategoryFactors).hom.app Y ≫
      DerivedCategory.Q.map ((collectWhiskerNatIso U).hom.app G)
    PW1.mapDerivedCategory.map realI ≫
      PW1.mapDerivedCategoryFactors.hom.app
        (collectQ.obj (F ⋙ U.mapHomologicalComplex (ComplexShape.up ℤ))) =
    ((valuewiseReindex U u).hom.app (DerivedCategory.Q.obj X) ≫
      (valuewise (I := J) U).map
        (PW0.mapDerivedCategoryFactors.hom.app X ≫ eqToHom (collectQ_reindex_obj_eq u hF))) ≫ realJ := by
  intro U PW0 PW1 F G hF X Y realI realJ
  have h := abs_realize_eq u U F G hF
  have hU : G ⋙ U.mapHomologicalComplex (ComplexShape.up ℤ) =
      u ⋙ (F ⋙ U.mapHomologicalComplex (ComplexShape.up ℤ)) := rfl
  have hend : PW1.mapDerivedCategoryFactors.hom.app
        (collectQ.obj (F ⋙ U.mapHomologicalComplex (ComplexShape.up ℤ))) ≫
        eqToHom (collectQ_reindex_obj_eq u hU) =
      PW1.mapDerivedCategoryFactors.hom.app
        (collectQ.obj (F ⋙ U.mapHomologicalComplex (ComplexShape.up ℤ))) :=
    comp_eqToHom_refl _ _
  exact (congrArg (PW1.mapDerivedCategory.map realI ≫ ·) hend).symm.trans h

end UnconditionalReindex

end PeriodLabels

end Masullo.Foundations.PrismaticSite
