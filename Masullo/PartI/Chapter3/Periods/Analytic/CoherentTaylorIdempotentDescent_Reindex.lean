module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorIdempotentDescent_ReindexSteps

/-!
# Unconditional reindexing naturality of `unconditionalTaylorPeriodIso`

Complete, Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104, with BS Remark 16.16.
Pastes the seven reindexing squares of `CoherentTaylorIdempotentDescent_ReindexSteps` into
`PeriodLabels.System.unconditionalTaylorPeriodIso_reindex`.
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

section ReindexPasting

private theorem sq_paste2 {C : Type*} [Category* C]
    {A₁ A₂ A₃ B₁ B₂ B₃ : C}
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃}
    {a₁ : A₁ ⟶ A₂} {a₂ : A₂ ⟶ A₃} {b₁ : B₁ ⟶ B₂} {b₂ : B₂ ⟶ B₃}
    (h₁ : f₁ ≫ b₁ = a₁ ≫ f₂) (h₂ : f₂ ≫ b₂ = a₂ ≫ f₃) :
    f₁ ≫ (b₁ ≫ b₂) = (a₁ ≫ a₂) ≫ f₃ := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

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

private theorem abs_paste4 {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A₀ A₁ A₂ A₃ A₄ : C} {B₀ B₁ B₂ B₃ B₄ : D}
    {a₁ : A₀ ⟶ A₁} {a₂ : A₁ ⟶ A₂} {a₃ : A₂ ⟶ A₃} {a₄ : A₃ ⟶ A₄}
    {b₁ : B₀ ⟶ B₁} {b₂ : B₁ ⟶ B₂} {b₃ : B₂ ⟶ B₃} {b₄ : B₃ ⟶ B₄}
    {v₀ : F.obj A₀ ⟶ B₀} {v₁ : F.obj A₁ ⟶ B₁} {v₂ : F.obj A₂ ⟶ B₂}
    {v₃ : F.obj A₃ ⟶ B₃} {v₄ : F.obj A₄ ⟶ B₄}
    (h₁ : F.map a₁ ≫ v₁ = v₀ ≫ b₁) (h₂ : F.map a₂ ≫ v₂ = v₁ ≫ b₂)
    (h₃ : F.map a₃ ≫ v₃ = v₂ ≫ b₃) (h₄ : F.map a₄ ≫ v₄ = v₃ ≫ b₄) :
    F.map (a₁ ≫ a₂ ≫ a₃ ≫ a₄) ≫ v₄ = v₀ ≫ (b₁ ≫ b₂ ≫ b₃ ≫ b₄) := by
  have h := sq_hcomp4 h₁ h₂ h₃ h₄
  rw [← F.map_comp, ← F.map_comp, ← F.map_comp] at h
  exact h

private theorem abs_uncond_assemble
    {C₀ C₁ D₀ D₁ : Type*} [Category* C₀] [Category* C₁] [Category* D₀] [Category* D₁]
    (V : C₀ ⥤ C₁) (V' : D₀ ⥤ D₁) (P₀ : C₀ ⥤ D₀) (P₁ : C₁ ⥤ D₁) (α : V ⋙ P₁ ⟶ P₀ ⋙ V')
    {A₀ A₄ : C₀} {B₀ B₄ : D₀} {X₁ : C₁} {Y₁ : D₁}
    {a : A₀ ⟶ A₄} {b : B₀ ⟶ B₄} {v₀ : P₀.obj A₀ ⟶ B₀} {v₄ : P₀.obj A₄ ⟶ B₄}
    {r₁ : V.obj A₄ ⟶ X₁} {r₂ : V'.obj B₄ ⟶ Y₁} {f_end : P₁.obj X₁ ⟶ Y₁}
    {homI : V.obj A₀ ⟶ X₁} {homJ : V'.obj B₀ ⟶ Y₁} {T : P₁.obj (V.obj A₀) ⟶ V'.obj B₀}
    (hI : homI = V.map a ≫ r₁) (hJ : homJ = V'.map b ≫ r₂) (hT : T = α.app A₀ ≫ V'.map v₀)
    (h₁₆ : P₀.map a ≫ v₄ = v₀ ≫ b)
    (h₇ : P₁.map r₁ ≫ f_end = (α.app A₄ ≫ V'.map v₄) ≫ r₂) :
    P₁.map homI ≫ f_end = T ≫ homJ := by
  subst hI hJ hT
  have hv : P₁.map (V.map a) ≫ (α.app A₄ ≫ V'.map v₄) = (α.app A₀ ≫ V'.map v₀) ≫ V'.map b :=
    sq_paste2 (α.naturality a) (sq_map V' h₁₆)
  have hall := sq_hcomp2 hv h₇
  rw [← P₁.map_comp] at hall
  exact hall

end ReindexPasting

/-! ### Unconditional reindexing naturality of `unconditionalTaylorPeriodIso` -/

namespace PeriodLabels

section UnconditionalReindex

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "emb" => ComplexShape.embeddingUpNat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

-- Reuse the very instance constants of the step lemmas, so that the kernel never has to
-- unfold two different instance names to compare instantiated statements.
attribute [local instance] uncondReindexNonunit uncondReindexComplete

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

private theorem uncond_step123456 :
    let PW0 := (Functor.whiskeringLeft J I (ModuleCat.{0} W)).obj u
    let hlI : IsIso (DerivedCategory.Q.map (collectQ.map
        (Functor.whiskerRight P.liftNat ((emb).extendFunctor (ModuleCat.{0} Sh))))) :=
      (collectQ_isIso_iff _).2 fun i =>
        (HomologicalComplex.quasiIso_extendMap_iff _ _).2 (P.liftNat_quasiIso i)
    let hlJ : IsIso (DerivedCategory.Q.map (collectQ.map
        (Functor.whiskerRight (P.reindex u).liftNat ((emb).extendFunctor (ModuleCat.{0} Sh))))) :=
      (collectQ_isIso_iff _).2 fun j =>
        (HomologicalComplex.quasiIso_extendMap_iff _ _).2 ((P.reindex u).liftNat_quasiIso j)
    let hI : IsIso ((canonicalCompletionUnit I W PJ).unit.app (DerivedCategory.Q.obj
        (collectQ.obj (P.charts ⋙ (F' ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W))))) :=
      uncondReindex_unit_isIso c P
    let hJ : IsIso ((canonicalCompletionUnit J W PJ).unit.app (DerivedCategory.Q.obj
        (collectQ.obj ((P.reindex u).charts ⋙ (F' ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W))))) :=
      uncondReindex_unit_isIso c (P.reindex u)
    let τ : F' ⋙ Wc ⟶ periodCochains p c.C c.ε c.roots :=
      Functor.whiskerLeft (primeCochains p)
          (Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℕ)).hom ≫
        (normalizedComparison p c.C c.ε c.roots).hom
    let h₂ : (P.reindex u).charts ⋙ periodCochains p c.C c.ε c.roots ⋙
          (emb).extendFunctor (ModuleCat.{0} W) =
        u ⋙ (P.charts ⋙ periodCochains p c.C c.ε c.roots ⋙
          (emb).extendFunctor (ModuleCat.{0} W)) := by
      rw [P.reindex_charts u]; rfl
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
              (Functor.whiskerRight (System.splitIso c).hom
                ((emb).extendFunctor (ModuleCat.{0} W)))))) ≫
        (completeDiagram I W PJ).map (DerivedCategory.Q.map (collectQ.map
          (Functor.whiskerRight (Functor.whiskerRight (P.toPrimeNat p) Eβ)
            ((emb).extendFunctor (ModuleCat.{0} W))))) ≫
        ((completeDiagram I W PJ).map
            (DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight
              (Functor.whiskerLeft (P.charts ⋙ F') ηc) ((emb).extendFunctor (ModuleCat.{0} W))))) ≫
          @inv _ _ _ _ _ hI) ≫
        DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight (Functor.whiskerLeft P.charts τ)
          ((emb).extendFunctor (ModuleCat.{0} W))))) ≫
      (PW0.mapDerivedCategoryFactors.hom.app (collectQ.obj (P.charts ⋙
          periodCochains p c.C c.ε c.roots ⋙ (emb).extendFunctor (ModuleCat.{0} W))) ≫
        eqToHom (collectQ_reindex_obj_eq u h₂)) =
    ((completeDiagramReindex W PJ u).hom.app _ ≫
        (completeDiagram J W PJ).map
          ((extendDiagramReindex PB u).hom.app _ ≫
            (extendDiagram J PB).map
              (((Functor.whiskeringLeft J I (ModuleCat.{0} Sh)).obj u).mapDerivedCategoryFactors.hom.app
                _))) ≫
      ((completeDiagram J W PJ).map
          ((extendDiagram J PB).map (@inv _ _ _ _ _ hlJ) ≫
            ((extendDiagramFlatIso J PB (System.periodBase_flat c)).hom.app
                (collectQ.obj ((P.reindex u).finiteCochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))) ≫
              DerivedCategory.Q.map
                (((collectWhiskerNatIso (ModuleCat.extendScalars.{0,0,0} PB)).hom.app
                    ((P.reindex u).finiteCochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))) ≫
                  collectQ.map (Functor.whiskerLeft (P.reindex u).finiteCochains
                    (extendCommIso (ModuleCat.extendScalars.{0,0,0} PB)).hom))) ≫
            DerivedCategory.Q.map (collectQ.map (Functor.whiskerLeft (P.reindex u).finiteCochains
              (Functor.whiskerRight (System.splitIso c).hom
                ((emb).extendFunctor (ModuleCat.{0} W)))))) ≫
        (completeDiagram J W PJ).map (DerivedCategory.Q.map (collectQ.map
          (Functor.whiskerRight (Functor.whiskerRight ((P.reindex u).toPrimeNat p) Eβ)
            ((emb).extendFunctor (ModuleCat.{0} W))))) ≫
        ((completeDiagram J W PJ).map
            (DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight
              (Functor.whiskerLeft ((P.reindex u).charts ⋙ F') ηc)
                ((emb).extendFunctor (ModuleCat.{0} W))))) ≫
          @inv _ _ _ _ _ hJ) ≫
        DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight
          (Functor.whiskerLeft (P.reindex u).charts τ) ((emb).extendFunctor (ModuleCat.{0} W))))) := by
  intro PW0 hlI hlJ hI hJ τ h₂
  exact abs_paste4 PW0.mapDerivedCategory (uncondReindex_step123 c u P) (uncondReindex_step4 c u P)
    (uncondReindex_step5 c u P) (uncondReindex_step6 c u P)

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–103.
Unconditional reindexing naturality of `System.unconditionalTaylorPeriodIso` along any
monotone functor `u : J ⥤ I` between posets. -/
theorem System.unconditionalTaylorPeriodIso_reindex :
    ((Functor.whiskeringLeft J I (ModuleCat.{1} W)).obj u).mapDerivedCategory.map
        (P.unconditionalTaylorPeriodIso c).hom ≫
      ((Functor.whiskeringLeft J I (ModuleCat.{1} W)).obj u).mapDerivedCategoryFactors.hom.app
        (collectQ.obj (P.normalized c ⋙ qLiftChains W)) =
    (taylorDiagramReindexIso c u P.rings).hom ≫
      ((P.reindex u).unconditionalTaylorPeriodIso c).hom :=
  abs_uncond_assemble (valuewise (ModuleCat.uliftFunctor.{1,0} W))
    (valuewise (I := J) (ModuleCat.uliftFunctor.{1,0} W))
    ((Functor.whiskeringLeft J I (ModuleCat.{0} W)).obj u).mapDerivedCategory
    ((Functor.whiskeringLeft J I (ModuleCat.{1} W)).obj u).mapDerivedCategory
    (valuewiseReindex (ModuleCat.uliftFunctor.{1,0} W) u).hom
    ((congrArg Iso.hom (P.unconditionalTaylorPeriodIso_def c)).trans
      (P.taylorPeriodIsoExposed_hom c (canonicalCompletionUnit I W PJ)))
    ((congrArg Iso.hom ((P.reindex u).unconditionalTaylorPeriodIso_def c)).trans
      ((P.reindex u).taylorPeriodIsoExposed_hom c (canonicalCompletionUnit J W PJ)))
    (taylorDiagramReindexIso_hom_eq c u P.rings)
    (uncond_step123456 c u P) (uncondReindex_step7 c u P)

end UnconditionalReindex

end PeriodLabels

end Masullo.Foundations.PrismaticSite
