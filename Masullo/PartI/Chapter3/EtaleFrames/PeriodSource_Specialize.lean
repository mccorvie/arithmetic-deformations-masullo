module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Apply

/-!
# A completion unit requiring only ordinary extension of scalars

Paper: Complete I.3.5.3.1, pp. 102–103. Once ordinary scalar extension
supplies the action on the strict algebra arrow, the composite with the
geometric unit itself presents completion. No completion functor on
algebras is needed as input.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Scholze
open Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open ToricNerve RelativeTotal CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped Simplicial TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "J" => ![(p.val : W), xi p.val c.C c.ε c.roots]

open BlockEvaluation Principal Principal.Tuple Masullo.Foundations.ChartSite
open Masullo.Complete.EInfinity Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
attribute [local instance] blockEvalNonunit blockEvalComplete SplitEnvelope.frameEnvelopes

local notation "RW" => CommRingCat.of (Ainf c)
local notation "Forget" => AlgebraRoof.forget RW

local notation "L" => Functor.mapDerivedCategory (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))

open SSet SSet.HomotopyCategory OperatorSingleton OperatorDescent.Strings AlgebraRoof.Family
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "readM" => Marked.readModules c

local notation "H" => (ULiftHom.down ⋙ habiroOverPeriod c)
local notation "U₀" => habiroRaw c

open CechLimit

section

variable {R : CommRingCat.{0}} {I : Type 1} [SmallCategory I]
variable {A U V : nerve I ⟶ (TotalLoc.derivedAlgebras R).obj}

theorem read_composite (f : Edge pt(A) pt(U)) (g : Edge pt(U) pt(V))
    (k : Edge pt(A) pt(V)) (h : Nonempty (f.CompStruct g k)) :
    Rows.readOver f ≫ Rows.readOver g = Rows.readOver k := by
  have := (TotalLoc.derivedAlgebras R).property
  exact (Functor.whiskerRight_comp _ _ (AlgebraRoof.forget R)).symm.trans
    (congrArg (Functor.whiskerRight · (AlgebraRoof.forget R))
      (Rows.read_triangle f g k (homMk_comp_homMk h.some)))

end

theorem complete_composite
    {A X : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (m : U₀ ≅ read A ⋙ Forget) (x : H ≅ read X ⋙ readM)
    (d : Edge pt(A) pt(ordinarySmooth c)) (b : Edge pt(ordinarySmooth c) pt(X))
    (e : Edge pt(A) pt(X))
    (hd : m.hom ≫ Rows.readOver d = expanded c ≫ (flatSmall c).hom)
    (hb : OnHabiro c x b) (he : Nonempty (d.CompStruct b e)) :
    Completes J e ∧ OverHabiroUnit c m x e := by
  have h : m.hom ≫ Rows.readOver e = habiroMate c b := by
    erw [← read_composite d b e he, ← Category.assoc, hd, Category.assoc]
    rfl
  refine ⟨?_, ?_⟩
  · intro i
    apply (OnHabiro.presents c hb i).change (m.symm.app i) (Iso.refl _)
    erw [← h, NatTrans.comp_app, Iso.app_hom, Iso.symm_hom, Iso.inv_hom_id_app_assoc,
      Iso.refl_hom, Category.comp_id]
    rfl
  · unfold OverHabiroUnit
    exact (Functor.whiskerRight_comp m.hom (Rows.readOver e) (L)).symm.trans
      ((congrArg (Functor.whiskerRight · (L)) h).trans hb)

/-- The simultaneous extension criterion on the given pair of vertices. -/
@[expose] def Specializes
    {U V : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (x : H ≅ read U ⋙ readM) (i : Edge pt(U) pt(V))
    (b : Edge pt(ordinarySmooth c) pt(U)) (a : Edge pt(ordinarySmooth c) pt(V)) : Prop :=
  ∀ {A : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (m : U₀ ≅ read A ⋙ Forget), ScalarMaps c habiroMark m →
    ∃ (d : Edge pt(A) pt(ordinarySmooth c)) (e : Edge pt(A) pt(U)) (f : Edge pt(A) pt(V)),
      m.hom ≫ Rows.readOver d = expanded c ≫ (flatSmall c).hom ∧
      Nonempty (d.CompStruct b e) ∧ Nonempty (d.CompStruct a f) ∧ Nonempty (e.CompStruct i f) ∧
      Completes J e ∧ OverHabiroUnit c m x e

theorem specializes_triangle
    {U V : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj}
    (x : H ≅ read U ⋙ readM) (i : Edge pt(U) pt(V))
    (b : Edge pt(ordinarySmooth c) pt(U)) (a : Edge pt(ordinarySmooth c) pt(V))
    (hb : OnHabiro c x b) (hw : Nonempty (b.CompStruct i a)) :
    Specializes c x i b a := by
  have := (D₀).property
  intro A m hm
  obtain ⟨d, hd⟩ := ScalarMaps.expansion c hm
  refine ⟨d, d.comp b, d.comp a, hd, ⟨d.compStruct b⟩, ⟨d.compStruct a⟩, filler _ _ _ ?_,
    complete_composite c m x d b _ hd hb ⟨d.compStruct b⟩⟩
  rw [← homMk_comp_homMk (d.compStruct b), Category.assoc,
    homMk_comp_homMk hw.some, homMk_comp_homMk (d.compStruct a)]

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
