module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Flat
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Diagram
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorIdempotentDescent

/-!
# The flat coefficient model on an entire diagram

Paper: Complete I.3.5.3.1, p. 102. Compare the strict resolution of
the actual singleton diagram with coherent Taylor change. On a finite
poset, use the q-site comparison on the whole diagram, including
the original base if it occurs as a vertex.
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

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "B" => periodBase p.val c.C c.ε c.roots
local notation "J" => ![(p.val : W), xi p.val c.C c.ε c.roots]

open BlockEvaluation Principal Principal.Tuple Masullo.Foundations.ChartSite
open Masullo.Complete.EInfinity Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
attribute [local instance] blockEvalNonunit blockEvalComplete SplitEnvelope.frameEnvelopes

local notation "Sm" => smoothZ.FullSubcategory
local notation "RW" => CommRingCat.of (Ainf c)
local notation "Ev" => ChainAlgebra.evaluation RW
local notation "A₀" => affineCochains W
local notation "K" => tensorNerve B

open CoherentChange DerivedCategory
local notation "Mh" => (ModuleCat Sh : Type 1)
local notation "M" => (ModuleCat W : Type 1)
local notation "N" => (ModuleCat W : Type 2)
local notation "Z" => ComplexShape.up ℤ
local notation "E" => ComplexShape.embeddingUpNat
local notation "inW" => ComplexShape.Embedding.extendFunctor E M
local notation "inh₀" => ComplexShape.Embedding.extendFunctor E Mh
local notation "Ex" => ModuleCat.extendScalars B
local notation "EXT" => Functor.mapHomologicalComplex (Ex) Z
local notation "AM" => Affine.commonFunctor
local notation "F" => (Stacks.Injectives.kInjectiveResolutionFunctor M ⋙ cechHom W J)
local notation "liftW" => (ModuleCat.uliftFunctor W : M ⥤ N)
local notation "VL" => Functor.mapHomologicalComplex (liftW) Z
local notation "A" => ordinary c ⋙ Ev

section

variable {I : Type} [SmallCategory I] (D : I ⥤ smoothZ.FullSubcategory)

theorem lifted_quasi {X Y : I ⥤ CochainComplex (ModuleCat.{0} (Ainf c)) ℤ} (f : X ⟶ Y)
    (h : ∀ i, IsIso (Q.map (f.app i))) : IsIso (Q.map (collectQ.map f)) := by
  rw [isIso_Q_map_iff_quasiIso, HomologicalComplex.quasiIso_iff_evaluation]
  exact fun i => (isIso_Q_map_iff_quasiIso _ _).mp (h i)

@[expose] def extendedFlat :
    (AM ⋙ Affine.normalization ⋙ inh₀ ⋙ EXT) ⟶ (AM ⋙ K ⋙ A₀ ⋙ inW) :=
  Functor.whiskerLeft AM
    (Functor.whiskerLeft Affine.normalization (extendCommIso (Ex)).hom ≫
      Functor.whiskerRight (tensorInclusion B) (inW))

theorem extendedFlat_iso (X : Sm) :
    IsIso (Q.map ((extendedFlat c).app X)) := by
  let m := (extendCommIso (ModuleCat.extendScalars.{0,0,0} B)).hom.app
    (Affine.normalization.obj ((AM).obj X))
  erw [extendedFlat, Functor.whiskerLeft_app, NatTrans.comp_app, Q.map_comp]
  exact IsIso.comp_isIso' (Q.map_isIso m) (tensorInclusion_iso c _)

@[expose] def collectedFlat :
    (extendDiagram I B).obj (Q.obj (collectQ.obj (D ⋙ Affine.cochains ⋙ inh₀))) ≅
      Q.obj (collectQ.obj (D ⋙ A)) := by
  let f := Functor.whiskerLeft D (extendedFlat c)
  let g := Functor.whiskerLeft (D ⋙ AM ⋙ K) (RelativeAlgebra.toAlternating (Ainf c))
  have hf := lifted_quasi c f (fun i => extendedFlat_iso c (D.obj i))
  have hg := lifted_quasi c g (fun i => (isIso_Q_map_iff_quasiIso _ _).mpr
    (RelativeAlgebra.quasiIso_toAlternating_app (Ainf c) _))
  exact (extendDiagramFlatIso I B (periodBase_flat p.val c.C c.ε c.roots)).app _ ≪≫
    Q.mapIso (collectWhiskerIso (ModuleCat.extendScalars.{0,0,0} B)
      (D ⋙ Affine.cochains ⋙ inh₀)) ≪≫ @asIso _ _ _ _ (Q.map (collectQ.map f)) hf ≪≫
      (@asIso _ _ _ _ (Q.map (collectQ.map g)) hg).symm

end

/-- A strict complex functor for the completed ordinary algebra. -/
@[expose] def resolvedOrdinary : Sm ⥤ CochainComplex N ℤ :=
  (A) ⋙ F ⋙ VL

section

variable {I : Type} [PartialOrder I] (D : I ⥤ smoothZ.FullSubcategory)

@[expose] def collectedTaylor :
    taylorDiagram c D ≅ Q.obj (collectQ.obj (D ⋙ resolvedOrdinary c)) :=
  (valuewise (liftW)).mapIso ((completeDiagram I W J).mapIso (collectedFlat c D) ≪≫
    (completeDiagramQ I W J).app _) ≪≫
  (valuewiseFactors (I := I) (liftW)).app _ ≪≫
    Q.mapIso (collectWhiskerIso (liftW) (D ⋙ (A) ⋙ F))

@[expose] def collectedSite [Finite I] :
    Q.obj (collectQ.obj (D ⋙ resolvedOrdinary c)) ≅
      Q.obj (collectQ.obj (D ⋙ qLowerComplex (.period c))) :=
  (collectedTaylor c D).symm ≪≫ coherentTaylorToQSiteIso c D

end

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
