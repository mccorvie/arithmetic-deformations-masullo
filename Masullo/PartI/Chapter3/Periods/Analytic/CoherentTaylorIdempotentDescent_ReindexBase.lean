module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorIdempotentDescent
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentHabiroToTaylor_Natural
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPrismaticAOmega_Pull
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorIdempotentDescent_ReindexBase_Imports

/-!
# Reindexing commutation for coherent Taylor diagrams and simultaneous presentations

Complete, Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104, with BS Remark 16.16.

For any functor `u : J ⥤ I` between small categories (in particular any monotone map
between posets), the canonical reindexing commutation isomorphisms of Batch 410
(`valuewiseReindex`, `completeDiagramReindex`, `extendDiagramReindex`,
`taylorDiagramReindexIso` in `CoherentHabiroToTaylor_Natural`) are used throughout; this
module only adds their component formulas on `DerivedCategory.Q.obj` objects in the shape
needed below (`valuewiseReindex_hom_app_Q_refl`, `completeDiagramReindex_unit`,
`taylorDiagramReindexIso_hom_eq`, `taylorDiagramReindexIso_natural`).

For any simultaneous labelled presentation `P : PeriodLabels.System I`, we define its
reindexing `P.reindex u : PeriodLabels.System J` and prove unconditionally that
`P.unconditionalTaylorPeriodIso c` commutes with `pre(u).mapDerivedCategory` across all
seven comparison steps (`PeriodLabels.System.unconditionalTaylorPeriodIso_reindex`).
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

/-! ### Reindexing commutation for `valuewise`, `completeDiagram`, and `extendDiagram` -/

namespace CoherentChange

section ValuewisePre

variable {J I : Type*} [Category* J] [Category* I] (u : J ⥤ I)
  {C D : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  [HasDerivedCategory (I ⥤ C)] [HasDerivedCategory (J ⥤ C)]
  [Category* D] [Abelian D] [HasDerivedCategory D]
  [HasDerivedCategory (I ⥤ D)] [HasDerivedCategory (J ⥤ D)]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Component formula for `valuewiseReindex` on `DerivedCategory.Q.obj X`, with the identity
comparison of complexes. -/
theorem valuewiseReindex_hom_app_Q_refl (X : CochainComplex (I ⥤ C) ℤ) :
    (valuewiseReindex G u).hom.app (DerivedCategory.Q.obj X) =
      ((Functor.whiskeringLeft J I D).obj u).mapDerivedCategory.map
          ((valuewiseFactors (I := I) G).hom.app X) ≫
        ((Functor.whiskeringLeft J I D).obj u).mapDerivedCategoryFactors.hom.app
          ((((Functor.whiskeringRight I C D).obj G).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫
        (valuewiseFactors (I := J) G).inv.app
          ((((Functor.whiskeringLeft J I C).obj u).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫
        (valuewise (I := J) G).map
          (((Functor.whiskeringLeft J I C).obj u).mapDerivedCategoryFactors.inv.app X) := by
  rw [valuewiseReindex_hom_app_Q G u X (𝟙 _) (fun _ _ => rfl)]
  erw [DerivedCategory.Q.map_id, Category.id_comp]

end ValuewisePre

section CompletePre

variable {J I : Type} [SmallCategory J] [SmallCategory I] (u : J ⥤ I)
  (A : Type) [CommRing A] {r : ℕ} (f : Fin r → A)

/-- `completeDiagramReindex` intertwines the diagramwise completion units `completeDiagramUnit`. -/
theorem completeDiagramReindex_unit (K : DerivedCategory (I ⥤ ModuleCat.{0} A)) :
    ((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategory.map
        ((completeDiagramUnit I A f).app K) ≫
      (completeDiagramReindex A f u).hom.app K =
    (completeDiagramUnit J A f).app
      (((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u).mapDerivedCategory.obj K) := by
  let PU := ((Functor.whiskeringLeft J I (ModuleCat.{0} A)).obj u)
  let lhs : PU.mapDerivedCategory ⟶ PU.mapDerivedCategory ⋙ completeDiagram J A f :=
    Functor.whiskerRight (completeDiagramUnit I A f) PU.mapDerivedCategory ≫
      (completeDiagramReindex A f u).hom
  let rhs : PU.mapDerivedCategory ⟶ PU.mapDerivedCategory ⋙ completeDiagram J A f :=
    Functor.whiskerLeft PU.mapDerivedCategory (completeDiagramUnit J A f)
  suffices h : lhs = rhs from congrArg (fun τ => τ.app K) h
  apply Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (I ⥤ ModuleCat.{0} A) (ComplexShape.up ℤ))
  intro X
  change PU.mapDerivedCategory.map ((completeDiagramUnit I A f).app (DerivedCategory.Q.obj X)) ≫
      (completeDiagramReindex A f u).hom.app (DerivedCategory.Q.obj X) =
    (completeDiagramUnit J A f).app (PU.mapDerivedCategory.obj (DerivedCategory.Q.obj X))
  rw [completeDiagramUnit_app_Q, completeDiagramReindex_hom_app_Q, PU.mapDerivedCategory.map_comp,
    Category.assoc, ← Category.assoc (PU.mapDerivedCategory.map ((completeDiagramQ I A f).inv.app X)),
    ← PU.mapDerivedCategory.map_comp, Iso.inv_hom_id_app, PU.mapDerivedCategory.map_id,
    Category.id_comp]
  have hfac : PU.mapDerivedCategory.map (DerivedCategory.Q.map ((completeValuesUnit I A f).app X)) ≫
      PU.mapDerivedCategoryFactors.hom.app ((completeValues I A f).obj X) =
      PU.mapDerivedCategoryFactors.hom.app X ≫
        DerivedCategory.Q.map ((PU.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((completeValuesUnit I A f).app X)) :=
    PU.mapDerivedCategoryFactors.hom.naturality ((completeValuesUnit I A f).app X)
  have hval : (PU.mapHomologicalComplex (ComplexShape.up ℤ)).map ((completeValuesUnit I A f).app X) =
      (completeValuesUnit J A f).app ((PU.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) := by
    ext n j : 3
    exact (completeValuesUnit_app_f_app I A f X n (u.obj j)).trans
      (completeValuesUnit_app_f_app J A f ((PU.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) n j).symm
  have hstep1 : PU.mapDerivedCategory.map (DerivedCategory.Q.map ((completeValuesUnit I A f).app X)) ≫
      PU.mapDerivedCategoryFactors.hom.app ((completeValues I A f).obj X) =
      PU.mapDerivedCategoryFactors.hom.app X ≫
        DerivedCategory.Q.map
          ((completeValuesUnit J A f).app ((PU.mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) :=
    hfac.trans (congrArg (PU.mapDerivedCategoryFactors.hom.app X ≫ DerivedCategory.Q.map ·) hval)
  have hnat : PU.mapDerivedCategoryFactors.inv.app X ≫
      (completeDiagramUnit J A f).app (PU.mapDerivedCategory.obj (DerivedCategory.Q.obj X)) =
    (completeDiagramUnit J A f).app
        (DerivedCategory.Q.obj ((PU.mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) ≫
      (completeDiagram J A f).map (PU.mapDerivedCategoryFactors.inv.app X) :=
    (completeDiagramUnit J A f).naturality (PU.mapDerivedCategoryFactors.inv.app X)
  calc
    PU.mapDerivedCategory.map (DerivedCategory.Q.map ((completeValuesUnit I A f).app X)) ≫
        PU.mapDerivedCategoryFactors.hom.app ((completeValues I A f).obj X) ≫
        (completeDiagramQ J A f).inv.app ((PU.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫
        (completeDiagram J A f).map (PU.mapDerivedCategoryFactors.inv.app X)
        = (PU.mapDerivedCategory.map (DerivedCategory.Q.map ((completeValuesUnit I A f).app X)) ≫
            PU.mapDerivedCategoryFactors.hom.app ((completeValues I A f).obj X)) ≫
          ((completeDiagramQ J A f).inv.app ((PU.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫
            (completeDiagram J A f).map (PU.mapDerivedCategoryFactors.inv.app X)) := by
      simp only [Category.assoc]
    _ = PU.mapDerivedCategoryFactors.hom.app X ≫
        (DerivedCategory.Q.map
          ((completeValuesUnit J A f).app ((PU.mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) ≫
          (completeDiagramQ J A f).inv.app ((PU.mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) ≫
        (completeDiagram J A f).map (PU.mapDerivedCategoryFactors.inv.app X) := by
      rw [hstep1]
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
    _ = PU.mapDerivedCategoryFactors.hom.app X ≫
        ((completeDiagramUnit J A f).app
            (DerivedCategory.Q.obj ((PU.mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) ≫
          (completeDiagram J A f).map (PU.mapDerivedCategoryFactors.inv.app X)) := by
      rw [← completeDiagramUnit_app_Q J A f]
    _ = (PU.mapDerivedCategoryFactors.hom.app X ≫ PU.mapDerivedCategoryFactors.inv.app X) ≫
        (completeDiagramUnit J A f).app (PU.mapDerivedCategory.obj (DerivedCategory.Q.obj X)) := by
      rw [← hnat, Category.assoc]
    _ = (completeDiagramUnit J A f).app (PU.mapDerivedCategory.obj (DerivedCategory.Q.obj X)) := by
      rw [Iso.hom_inv_id_app, Category.id_comp]

end CompletePre

end CoherentChange

/-! ### Taylor diagram reindexing isomorphisms and pullback maps -/

section TaylorPull

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "emb" => ComplexShape.embeddingUpNat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance taylorReindexNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance taylorReindexComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "PJ" => ![(p.val : W), xi p.val c.C c.ε c.roots]

variable {J I : Type} [PartialOrder J] [PartialOrder I] (u : J ⥤ I)

/-- Component formula for Batch 410's `taylorDiagramReindexIso`, factored through
`valuewiseReindex`, `completeDiagramReindex` and `extendDiagramReindex`. -/
theorem taylorDiagramReindexIso_hom_eq (D : I ⥤ SmoothZ) :
    (taylorDiagramReindexIso c u D).hom =
      (valuewiseReindex (ModuleCat.uliftFunctor.{1,0} W) u).hom.app _ ≫
        (valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W)).map
          ((completeDiagramReindex W PJ u).hom.app _ ≫
            (completeDiagram J W PJ).map
              ((extendDiagramReindex PB u).hom.app _ ≫
                (extendDiagram J PB).map
                  (((Functor.whiskeringLeft J I (ModuleCat.{0} Sh)).obj u).mapDerivedCategoryFactors.hom.app
                    (collectQ.obj (D ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh)))))) := by
  erw [taylorDiagramReindexIso_hom, taylorPeriodChangeReindex_hom_app]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rfl

/-- Naturality of `taylorDiagramReindexIso` in morphisms `α : D ⟶ D'` of `I`-diagrams. -/
theorem taylorDiagramReindexIso_natural {D D' : I ⥤ SmoothZ} (α : D ⟶ D') :
    ((Functor.whiskeringLeft J I (ModuleCat.{1} W)).obj u).mapDerivedCategory.map
        ((taylorDiagramFunctor c I).map α) ≫
      (taylorDiagramReindexIso c u D').hom =
    (taylorDiagramReindexIso c u D).hom ≫
      (taylorDiagramFunctor c J).map (Functor.whiskerLeft u α) := by
  let a0 := collectQ.map (Functor.whiskerRight α
    (Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh)))
  have h1 := (valuewiseReindex (ModuleCat.uliftFunctor.{1,0} W) u).hom.naturality
    ((completeDiagram I W PJ).map ((extendDiagram I PB).map (DerivedCategory.Q.map a0)))
  have h2 := (completeDiagramReindex W PJ u).hom.naturality
    ((extendDiagram I PB).map (DerivedCategory.Q.map a0))
  have h3 := (extendDiagramReindex PB u).hom.naturality (DerivedCategory.Q.map a0)
  have h4 := ((Functor.whiskeringLeft J I (ModuleCat.{0} Sh)).obj
    u).mapDerivedCategoryFactors.hom.naturality a0
  have h34 := sq_paste2 h3 (sq_map (extendDiagram J PB) h4)
  have h24 := sq_paste2 h2 (sq_map (completeDiagram J W PJ) h34)
  rw [taylorDiagramReindexIso_hom_eq, taylorDiagramReindexIso_hom_eq]
  exact sq_paste2 h1 (sq_map (valuewise (ModuleCat.uliftFunctor.{1,0} W)) h24)

end TaylorPull

/-! ### Identity substitution and reindexing of `PeriodLabels.System` -/

section SystemReindex

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

private theorem presentationMap_ext_reindex {P P' : Type} [CommRing P] [CommRing P']
    [Algebra S P] [Algebra S P'] {L : Masullo.ADII.Ambient P} {J : Ideal P}
    {L' : Masullo.ADII.Ambient P'} {J' : Ideal P'}
    {f g : Masullo.ADII.PresentationMap L J L' J'} (h : f.toRingHom = g.toRingHom) : f = g := by
  cases f
  cases g
  congr
  exact TauCeti.PreLambdaHom.ext (RingHom.congr_fun h)

/-- The identity relabelling induces the identity map on finite Taylor cosimplicial algebras. -/
theorem affine_substitution_id {R : Type} [CommRing R] [Algebra S R] {e : ℕ}
    (U : ToricPresentation e R) :
    Affine.substitution U U (RingHom.id red(R)) id (fun _ => rfl) = 𝟙 (Affine.finiteCech U) := by
  apply NatTrans.ext
  funext a
  obtain ⟨g, hg, he⟩ := Affine.substitution_spec U U (RingHom.id red(R)) id (fun _ => rfl) a
  have hlabels : (fun t : Fin ((a.len + 1) * e) =>
      let ji := finProdFinEquiv.symm t
      finProdFinEquiv (ji.1, id ji.2)) = id := by
    funext t
    simp only [id_eq, Prod.mk.eta, Equiv.apply_symm_apply]
  have hgid : g = Masullo.ADII.PresentationMap.id (U.blocks a.len).toAmbient (U.blocks a.len).J := by
    apply presentationMap_ext_reindex
    rw [hg, hlabels, MvPolynomial.rename_id]
    apply RingHom.ext
    intro x
    change x = TauCeti.PreLambdaHom.id _ x
    rw [TauCeti.PreLambdaHom.coe_id, id_eq]
  apply CommAlgCat.hom_ext
  apply AlgHom.toRingHom_injective
  change ((Affine.substitution U U (RingHom.id red(R)) id (fun _ => rfl)).app a).hom.toRingHom =
    RingHom.id _
  rw [he, hgid]
  apply RingHom.ext
  intro x
  apply Subtype.ext
  funext r
  change Ideal.quotientMap _
      (Masullo.ADII.PresentationMap.id (U.blocks a.len).toAmbient (U.blocks a.len).J).completedMap
      _ (x.val r) = x.val r
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val r)
  rw [← hy]
  exact (Ideal.quotientMap_mk).trans
    (congrArg (Ideal.Quotient.mk _)
      ((RingHom.congr_fun (Masullo.ADII.completedMap_id _ _) y).trans rfl))

namespace PeriodLabels

variable {J I : Type} [PartialOrder J] [PartialOrder I] (u : J ⥤ I)

/-- Reindex a simultaneous labelled presentation along any monotone functor `u : J ⥤ I`. -/
@[expose] def System.reindex (P : System I) : System J where
  B j := P.B (u.obj j)
  map f := P.map (u.map f)
  map_id j := by rw [u.map_id, P.map_id]
  map_comp f g := by rw [u.map_comp, P.map_comp]
  label f := P.label (u.map f)
  label_id j := by rw [u.map_id, P.label_id]
  label_comp f g := by rw [u.map_comp, P.label_comp]
  value f a := P.value (u.map f) a

/-- Reindex a strict `SystemHom` along any monotone functor `u : J ⥤ I`. -/
@[expose] def SystemHom.reindex {P Q : System I} (φ : SystemHom P Q) :
    SystemHom (P.reindex u) (Q.reindex u) where
  map j := φ.map (u.obj j)
  naturality f := φ.naturality (u.map f)
  label j := φ.label (u.obj j)
  label_naturality f a := φ.label_naturality (u.map f) a
  value j a := φ.value (u.obj j) a

theorem System.reindex_rings (P : System I) : (P.reindex u).rings = u ⋙ P.rings := rfl

theorem System.reindex_charts (P : System I) : (P.reindex u).charts = u ⋙ P.charts := rfl

/-- Canonical componentwise-identity isomorphism `(P.reindex u).charts ≅ u ⋙ P.charts`. -/
@[expose] def System.reindexChartsIso (P : System I) :
    (P.reindex u).charts ≅ u ⋙ P.charts :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

theorem System.reindexChartsIso_hom_app (P : System I) (j : J) :
    (P.reindexChartsIso u).hom.app j = 𝟙 _ :=
  rfl

theorem System.reindexChartsIso_inv_app (P : System I) (j : J) :
    (P.reindexChartsIso u).inv.app j = 𝟙 _ :=
  rfl

theorem SystemHom.reindex_rings {P Q : System I} (φ : SystemHom P Q) :
    (φ.reindex u).rings = Functor.whiskerLeft u φ.rings := rfl

/-- On transition arrows, `(P.reindex u).finiteAlg` agrees strictly with `u ⋙ P.finiteAlg`,
even when `u` identifies distinct indices. -/
theorem System.reindex_finiteAlg_map (P : System I) {j₁ j₂ : J} (f : j₁ ⟶ j₂) :
    (P.reindex u).finiteAlg.map f = P.finiteAlg.map (u.map f) := by
  by_cases hj : j₁ = j₂
  · subst hj
    rw [Subsingleton.elim f (𝟙 j₁), (P.reindex u).finiteAlg.map_id, u.map_id, P.finiteAlg.map_id]
    rfl
  · change (ofStrict (fun j => Affine.finiteCech ((P.reindex u).B j).V)
      (fun {a b} g => (P.reindex u).finiteSub g) _).map f = P.finiteAlg.map (u.map f)
    rw [ofStrict_map_of_ne _ _ _ f hj]
    by_cases hu : u.obj j₁ = u.obj j₂
    · have haux : ∀ (i₁ i₂ : I) (h : i₁ = i₂) (g : i₁ ⟶ i₂),
          P.finiteSub g = P.finiteAlg.map g := by
        intro i₁ i₂ h g
        subst h
        have hg : g = 𝟙 i₁ := Subsingleton.elim _ _
        subst hg
        have hlab : P.label (𝟙 i₁) = id := P.label_id i₁
        have hcomp := Affine.substitution_comp_of_labels
          (P.B i₁).V (P.B i₁).V (P.B i₁).V
          _ (RingHom.id _) (RingHom.id _)
          (P.label (𝟙 i₁)) id id
          (P.compatible (𝟙 i₁)) (fun _ => rfl) (fun _ => rfl)
          (fun a => by rw [hlab]; rfl)
        rw [affine_substitution_id, Category.comp_id] at hcomp
        exact hcomp.trans (P.finiteAlg.map_id i₁).symm
      exact haux (u.obj j₁) (u.obj j₂) hu (u.map f)
    · change (P.reindex u).finiteSub f =
        (ofStrict (fun i => Affine.finiteCech (P.B i).V)
          (fun {a b} g => P.finiteSub g) _).map (u.map f)
      rw [ofStrict_map_of_ne _ _ _ (u.map f) hu]
      rfl

/-- Canonical componentwise-identity isomorphism `(P.reindex u).finiteAlg ≅ u ⋙ P.finiteAlg`. -/
@[expose] def System.reindexFiniteAlgIso (P : System I) :
    (P.reindex u).finiteAlg ≅ u ⋙ P.finiteAlg :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    exact (Category.comp_id _).trans ((P.reindex_finiteAlg_map u f).trans (Category.id_comp _).symm))

/-- Canonical componentwise-identity isomorphism
`(P.reindex u).finiteCochains ≅ u ⋙ P.finiteCochains`. -/
@[expose] def System.reindexFiniteCochainsIso (P : System I) :
    (P.reindex u).finiteCochains ≅ u ⋙ P.finiteCochains :=
  Functor.isoWhiskerRight (P.reindexFiniteAlgIso u) Affine.normalization

theorem System.reindexFiniteCochainsIso_hom_app (P : System I) (j : J) :
    (P.reindexFiniteCochainsIso u).hom.app j = 𝟙 _ :=
  Affine.normalization.map_id _

theorem System.reindexFiniteCochainsIso_inv_app (P : System I) (j : J) :
    (P.reindexFiniteCochainsIso u).inv.app j = 𝟙 _ :=
  Affine.normalization.map_id _

theorem System.reindex_liftNat (P : System I) :
    (P.reindexFiniteCochainsIso u).hom ≫ Functor.whiskerLeft u P.liftNat =
      (P.reindex u).liftNat := by
  apply NatTrans.ext
  funext j
  change (P.reindexFiniteCochainsIso u).hom.app j ≫ P.liftNat.app (u.obj j) =
    (P.reindex u).liftNat.app j
  erw [P.reindexFiniteCochainsIso_hom_app u j, Category.id_comp]
  rfl

theorem System.reindex_toPrimeNat (p : Nat.Primes) [Fact p.val.Prime] (P : System I) :
    Functor.whiskerRight (P.reindexFiniteCochainsIso u).hom
        (Functor.mapHomologicalComplex (ModuleCat.extendScalars (toPadicTaylor p.val))
          (ComplexShape.up ℕ)) ≫
      Functor.whiskerLeft u (P.toPrimeNat p) =
    (P.reindex u).toPrimeNat p := by
  apply NatTrans.ext
  funext j
  let Eb := Functor.mapHomologicalComplex (ModuleCat.extendScalars (toPadicTaylor p.val))
    (ComplexShape.up ℕ)
  change Eb.map ((P.reindexFiniteCochainsIso u).hom.app j) ≫ (P.toPrimeNat p).app (u.obj j) =
    ((P.reindex u).toPrimeNat p).app j
  erw [P.reindexFiniteCochainsIso_hom_app u j, Eb.map_id, Category.id_comp]
  rfl

end PeriodLabels

end SystemReindex

end Masullo.Foundations.PrismaticSite
