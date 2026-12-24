module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftEval_Affine_Comparison
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftEval_Affine_Diagram_Imports

/-! Evaluation of the change of scalars on the singleton intersection. -/
public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit.AffineFrame

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.ADII Masullo.ADII.Hab Masullo.Complete.CrystallineSite
open Masullo.Foundations.PrismaticSite AOmega AOmega.InvertMu CoherentChange PeriodLabels
open CochainComplex.DerivedExtensionScalars
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
open Hab.TaylorNatural FiniteAffines Masullo.Foundations.ChartSite

local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)
local notation "A₀" => Gaussian.algebra
local notation "S₀" => smoothSpec.obj (op A₀)
local notation "U₀" => spectrumCover A₀
local notation "i₀" => spectrumTop A₀
local notation "A₁" => Functor.obj (FiniteAffines.rings S₀ U₀) i₀
local notation "ρ" => periodRestriction A₀ U₀ i₀

open RoosLimit DerivedCompletion Masullo.ADII.Scholze
open Masullo.ADII.Scholze.RelativeSheafBridge Hab.TaylorBaseChange
open Masullo.Complete.CrystallineSite.TaylorGlobal
open scoped NormedField Valued
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Q" => DerivedCategory.Q
local notation "Res" => Functor.mapDerivedCategory (ModuleCat.restrictScalars taylor)
section Abstract
private theorem evaluation_equivalence (I : Type) [PartialOrder I] [Unique I] :
    ((evaluation I (ModuleCat.{0} Habiro)).obj default).mapDerivedCategory.IsEquivalence := by
  let E := (evaluation I (ModuleCat.{0} Habiro)).obj default
  let C : ModuleCat.{0} Habiro ⥤ (I ⥤ ModuleCat.{0} Habiro) := Functor.const I
  let η : 𝟭 (I ⥤ ModuleCat.{0} Habiro) ≅ E ⋙ C :=
    NatIso.ofComponents (fun K =>
      NatIso.ofComponents (fun i => K.mapIso (eqToIso (Subsingleton.elim i default))) (by
        intro i j f
        change K.map f ≫ K.map _ = K.map _ ≫ 𝟙 _
        rw [Category.comp_id, ← K.map_comp]
        exact congrArg K.map (Subsingleton.elim _ _))) (by
          intro K L f
          ext i : 2
          exact (f.naturality (eqToHom (Subsingleton.elim i default))).symm)
  let e := CategoryTheory.Equivalence.mk E C η (Iso.refl _)
  have : E.IsEquivalence := e.isEquivalence_functor
  have : C.IsEquivalence := e.isEquivalence_inverse
  have : C.Additive := ⟨rfl⟩
  exact StacksDraft.DerivedRingIso.isEquivalence_mapDerivedCategory E C
    e.unitIso e.counitIso

private theorem descend {C D V : Type*} [Category* C] [Category* D] [Category* V]
    (E : C ⥤ D) [E.IsEquivalence] (X Y : D ⥤ V) (e : E ⋙ X ≅ E ⋙ Y) :
    ∃ a : X ⟶ Y, ∀ K, a.app (E.obj K) = e.hom.app K := by
  let W := (Functor.whiskeringLeft C D V).obj E
  obtain ⟨a,ha⟩ := W.map_surjective (X := X) (Y := Y) e.hom
  exact ⟨a, NatTrans.congr_app ha⟩

private theorem cast_map {C D : Type*} [Category* C] [Category* D] {X Y : C}
    {F G : C ⥤ D} (h : F = G) (f : X ⟶ Y) {P : D} (e : P = F.obj Y) (t : P = G.obj Y) :
    G.map f ≫ eqToHom t.symm =
      eqToHom (congrArg (fun J => J.obj X) h).symm ≫ F.map f ≫ eqToHom e.symm := by
  subst G
  rw [eqToHom_refl, Category.id_comp]

end Abstract

local instance affineDiagramThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩
variable (d : PeriodData 2 three)
local instance affineDiagramPair : PeriodPair (cyclo d) := instPeriodPairCyclo (cyclo d)
local instance affineDiagramW : CommRing d.W := PeriodData.instCommRingW d

local notation "T₃" => Localization.Away d.μ
local notation "F" => periodChange (cyclo d)
local notation "T" => taylorOverPeriod (cyclo d)
local notation "Kg" => completedDW d (siteD gaussian.hom gs)
local notation "G" => ProperBetaMaster.localized d 0
local notation "Y₀" => Functor.obj (liftW d) (unitSingle d.W)
local notation "Idx" => FiniteAffines.intersections U₀
local notation "MH" => (ModuleCat Habiro : Type 1)
local notation "MW" => (ModuleCat d.W : Type 2)
local notation "evH" => Functor.mapDerivedCategory (Functor.obj (evaluation Idx MH) i₀)
local notation "evW" => Functor.mapDerivedCategory (Functor.obj (evaluation Idx MW) i₀)
local notation "PB" => periodBase (Subtype.val three) ℂ_[Subtype.val three] d.ε d.hε
local notation "PJ" => ![(Nat.cast (Subtype.val three) : d.W), d.ξ]
local notation "DE" => extendDiagram Idx (RingHom.comp PB taylor)
local notation "DC" => completeDiagram Idx d.W PJ
local notation "DU" => valuewise (I := Idx) (ModuleCat.uliftFunctor d.W : (ModuleCat d.W : Type 1) ⥤ MW)
local notation "J" => (DE ⋙ DC ⋙ DU)
local notation "KM" => resolution (zariskiOmega coverModel S₀) U₀
local notation "K₀" => DerivedCategory.Q.obj (ObjectProperty.FullSubcategory.obj KM)

@[instance_reducible] private def singletonUnique : Unique Idx where
  default := i₀
  uniq i := by
    apply Subtype.ext
    ext x
    constructor
    · intro _
      trivial
    · intro _
      obtain ⟨y, hy⟩ := i.property
      have : x = y := Subsingleton.elim (α := Unit) x y
      exact this ▸ hy

local notation "L" => TotalDerivedExtensionScalars.functor (totalDerivedExtensionScalars taylor)
local notation "adj" => TotalDerivedExtensionScalars.adjunction (totalDerivedExtensionScalars taylor)
local notation "R" => rings S₀ U₀
local notation "raw" => rawHabiroDiagram (R)
local notation "B₀" => resolved coverModel S₀ U₀
local notation "u₀" => CoverDiagram.unit coverModel S₀ U₀
local notation "r₀" => rawToCompletedHabiroMap (R) ≫ DerivedCategory.Q.map (collectQ.map (u₀))
local notation "cH" => collectQEval (R ⋙ rawHabiroComplexFunctor) i₀
local notation "cS" => collectQEval (R ⋙ Affine.cochains ⋙
  ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh)) i₀
local notation "cB" => collectQEval (B₀) i₀
local notation "ν" => DerivedCategory.Q.map (completionsUnit.app (rawHabiroComplexFunctor.obj A₁))
local notation "r" => DerivedCategory.Q.map (NatTrans.app (u₀) i₀) ≫ Iso.inv (cB)

local notation "evS" => Functor.mapDerivedCategory
  (Functor.obj (evaluation Idx (ModuleCat Sh : Type 1)) i₀)
local notation "EX" => extendDiagram Idx taylor
local notation "BX" => (extendDiagram Idx PB ⋙ DC ⋙ DU)
local notation "M" => TotalDerivedExtensionScalars.functor (totalDerivedExtensionScalars PB)
local notation "H" => derivedCompletionFunctor d.W PJ
local notation "B" => (M ⋙ H ⋙ liftW d)
local notation "δ" => evalAt (extendDiagramEval Idx taylor) i₀
local notation "β" => Functor.isoWhiskerRight (Iso.symm (extendDiagramComp Idx taylor PB)) (DC ⋙ DU)
local notation "τ" => rawToTaylorTranspose (R)
local notation "t" => taylorDiagramAt (cyclo d) (R) i₀
local notation "k₀" => eqToHom (Eq.symm (periodDiagramCoherent_eq_resolution (cyclo d) S₀ U₀))
local notation "κ" => coherentHabiroToTaylorIso_taylorDiagram (cyclo d) S₀ U₀
local notation "γ" => gaussianPeriodEvaluation d

private def compareEval : BX ⋙ evW ≅ evS ⋙ B :=
  Functor.isoWhiskerLeft (extendDiagram Idx PB ⋙ DC)
    (evalCommute (valuewiseEval (ModuleCat.uliftFunctor.{1,0} d.W)) i₀) ≪≫
  Functor.isoWhiskerLeft (extendDiagram Idx PB)
    (Functor.isoWhiskerRight (evalCommute (completeDiagramEval Idx d.W PJ) i₀) (liftW d)) ≪≫
  Functor.isoWhiskerRight (evalCommute (extendDiagramEval Idx PB) i₀) (H ⋙ liftW d)

private theorem t_eval : (t).hom = (compareEval d).hom.app (rawTaylorDiagram (R)) ≫
    (B).map (cS).hom := by
  erw [taylorDiagramAt_hom (cyclo d) (R) i₀]
  let u := evalCommute (valuewiseEval (I := Idx) (ModuleCat.uliftFunctor.{1,0} d.W)) i₀
  let v := evalCommute (completeDiagramEval Idx d.W PJ) i₀
  let w := evalCommute (extendDiagramEval Idx PB) i₀
  let Z := rawTaylorDiagram (R)
  let l := liftW d
  change u.hom.app _ ≫ l.map (v.hom.app _ ≫ (H).map (w.hom.app Z ≫ (M).map (cS).hom)) =
    (u.hom.app _ ≫ l.map (v.hom.app _) ≫ l.map ((H).map (w.hom.app Z))) ≫
      l.map ((H).map ((M).map (cS).hom))
  erw [l.map_comp, (H).map_comp, l.map_comp, Category.assoc, Category.assoc]
  rfl

private theorem raw_eval :
    (cH).inv ≫ (evH).map (r₀) = (ν) ≫ (r) := by
  let e := ((evaluation Idx MH).obj i₀).mapDerivedCategoryFactors
  let a := collectQ.map (Functor.whiskerLeft ((R) ⋙ rawHabiroComplexFunctor) completionsUnit)
  let b := collectQ.map (u₀)
  have ha := e.inv.naturality a
  have hb := e.inv.naturality b
  erw [(evH).map_comp, ← Category.assoc, ← ha, Category.assoc, ← hb]
  rfl

private theorem raw_resolved :
    (J).map (r₀) ≫ k₀ ≫ (κ).hom =
      (β).hom.app (raw) ≫ (BX).map (τ) := by
  let c := cyclo d
  let e := coherentRawToResolvedIso c S₀ U₀
  have he : (J).map (r₀) ≫ k₀ =
      eqToHom (congrArg (fun Z => Z.obj (raw)) (periodChangeDiagram_eq c Idx)).symm ≫ e.hom := by
    refine (cast_map (periodChangeDiagram_eq c Idx) (r₀) (periodDiagramCoherent_eq c S₀ U₀)
      (periodDiagramCoherent_eq_resolution c S₀ U₀)).trans ?_
    unfold e
    erw [(periodChangeDiagram c Idx).map_comp, Category.assoc _ _ (eqToHom _), coherentRawToResolvedIso_hom_def c S₀ U₀]
  erw [← Category.assoc, he, Category.assoc, coherentHabiroToTaylorIso_taylorDiagram_def c S₀ U₀,
    coherentHabiroToTaylorIso_def c S₀ U₀, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    Category.assoc e.inv, Iso.hom_inv_id_assoc, coherentRawToTaylorIso_def c S₀ U₀,
    diagramRawToTaylorIso_hom_def c (R)]
  erw [eqToIso.hom, eqToHom_refl, Category.comp_id, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  rfl

private def scalarComparison : evH ⋙ F ≅ evH ⋙ L ⋙ B :=
  (γ).symm ≪≫
    Functor.isoWhiskerRight (β) (evW) ≪≫
    Functor.isoWhiskerLeft (EX) (compareEval d) ≪≫
    Functor.isoWhiskerRight (δ) (B)

private theorem raw_composite :
    (F).map (ν ≫ r) ≫ gaussianAffineEval d =
      (F).map (cH).inv ≫ (γ).inv.app (raw) ≫
        (evW).map ((β).hom.app (raw)) ≫ (compareEval d).hom.app ((EX).obj (raw)) ≫
          (B).map ((evS).map (τ) ≫ (cS).hom) := by
  have hn := (γ).inv.naturality (r₀)
  have hb := (compareEval d).hom.naturality (τ)
  unfold gaussianAffineEval
  erw [← raw_eval, (F).map_comp, Category.assoc,
    ← Category.assoc ((F).map ((evH).map (r₀))), hn, Category.assoc,
    ← (evW).map_comp_assoc, ← (evW).map_comp_assoc, Category.assoc ((J).map _),
    raw_resolved d, (evW).map_comp, Category.assoc ((evW).map _), t_eval d,
    ← Category.assoc ((evW).map ((BX).map (τ))), hb, Category.assoc ((compareEval d).hom.app _),
    (B).map_comp]
  rfl

private theorem raw_fac (a : F ⟶ L ⋙ B)
    (ha : ∀ K, a.app ((evH).obj K) = (scalarComparison d).hom.app K) :
    (F).map (ν ≫ r) ≫ gaussianAffineEval d =
      a.app ((Q).obj (rawHabiroComplexFunctor.obj A₁)) ≫
        (B).map (qOmegaPresentationComparison.app A₁) := by
  have he : (L).map (cH).inv ≫ (δ).inv.app (raw) ≫
      (evS).map (τ) ≫ (cS).hom = qOmegaPresentationComparison.app A₁ :=
    (rawToTaylorTranspose_eval (R) i₀).trans (qOmegaPresentationComparison_app A₁).symm
  have hn := a.naturality (cH).inv
  rw [ha] at hn
  rw [raw_composite]
  erw [← he, (B).map_comp ((L).map (cH).inv), ← Category.assoc (a.app _), ← hn, Category.assoc ((F).map (cH).inv)]
  change _ = (F).map (cH).inv ≫
    ((γ).inv.app (raw) ≫ (evW).map ((β).hom.app (raw)) ≫
      (compareEval d).hom.app ((EX).obj (raw)) ≫ (B).map ((δ).hom.app (raw))) ≫ _
  erw [(B).map_comp ((δ).inv.app (raw)), Category.assoc ((γ).inv.app _),
    Category.assoc ((evW).map _), Category.assoc ((compareEval d).hom.app _),
    ← (B).map_comp_assoc, Iso.hom_inv_id_app, (B).map_id, Category.id_comp]
  rfl

private theorem iso_completion : IsIso ((F).map (ν)) := by
  have ht := isIso_taylorCompletionFunctor_map
    (completionsUnit_mod_h (rawHabiroComplexFunctor.obj A₁))
  have := isIso_period_of_taylorCompletion_isIso (cyclo d) _ ht
  exact @Functor.map_isIso _ _ _ _ _ _ (liftW d) _ this

private theorem transpose_fac :
    (L).map (ν ≫ toCochains.hom.app A₁) ≫ (adj).counit.app (taylorCochains.obj A₁) =
      qOmegaPresentationComparison.app A₁ := by
  erw [toCochains_fac A₁]
  exact ((adj).homEquiv _ _).symm_apply_apply _

private theorem affine_fac (a : F ⟶ L ⋙ B)
    (ha : ∀ K, a.app ((evH).obj K) = (scalarComparison d).hom.app K) :
    (F).map (toCochains.inv.app A₁ ≫ r) ≫ gaussianAffineEval d =
      a.app ((Res).obj (taylorCochains.obj A₁)) ≫
        (B).map ((adj).counit.app (taylorCochains.obj A₁)) := by
  have := iso_completion d
  let f := ν ≫ toCochains.hom.app A₁
  have : IsIso ((F).map f) := by
    unfold f
    erw [(F).map_comp]
    exact IsIso.comp_isIso' (iso_completion d) ((F).map_isIso (toCochains.hom.app A₁))
  apply (cancel_epi ((F).map f)).mp
  have hf : f ≫ toCochains.inv.app A₁ ≫ r = ν ≫ r := by
    unfold f
    erw [Category.assoc, Iso.hom_inv_id_app_assoc]
    rfl
  erw [← Category.assoc, ← (F).map_comp, hf, raw_fac d a ha, ← Category.assoc ((F).map f),
    a.naturality f, Category.assoc (a.app _)]
  change _ = _ ≫ (B).map ((L).map f) ≫ _
  erw [← (B).map_comp, transpose_fac]
  rfl

private theorem span_iso {Y Z : Type} [CommRing Y] [CommRing Z] (g : Y →+* Z) :
    IsIso (ModuleCat.ofHom (LinearMap.toSpanSingleton Z ((ModuleCat.extendScalars.{0,0,0} g).obj
      (ModuleCat.of Y Y)) (((ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).unit.app
      (ModuleCat.of Y Y)).hom (1 : Y)))) := by
  let e := Functor.Monoidal.εIso (ModuleCat.extendScalars.{0,0,0} g)
  refine (congrArg IsIso (show _ = e.hom from ?_)).mpr e.isIso_hom
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  exact LinearMap.toSpanSingleton_apply_one Z ((ModuleCat.extendScalars.{0,0,0} g).obj
    (ModuleCat.of Y Y)) (((ModuleCat.extendRestrictScalarsAdj.{0,0,0} g).unit.app
      (ModuleCat.of Y Y)).hom (1 : Y))

private theorem extension_iso {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) :
    IsIso (taylorUnitExtension c) := by
  have h₁ : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
  have h₂ : IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic
  have hspan := span_iso (periodBase p.val c.C c.ε c.roots)
  have hcomp := isIso_comparison_unitSingle c
  unfold taylorUnitExtension
  let W := WittVector p.val (PreTilt (valuationRing c.C) p.val)
  refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_
    (IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ ?_)))
  · exact ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} W) 0).app
      (ModuleCat.of W W)).isIso_hom
  · apply Functor.map_isIso
  · apply Functor.map_isIso
  · exact (asIso ((totalDerivedExtensionScalars.{0,0,0} (periodBase p.val c.C c.ε c.roots)).comparison.app
      ((HomologicalComplex.single (ModuleCat.{0} Sh) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of Sh Sh)))).isIso_inv
  · exact ((totalDerivedExtensionScalars.{0,0,0} (periodBase p.val c.C c.ε c.roots)).functor.mapIso
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} Sh) 0).app (ModuleCat.of Sh Sh))).isIso_inv

private def taylorUnit : Y₀ ≅ (B).obj (unitSingle Sh) :=
  let e := @asIso _ _ _ _ _ (extension_iso (cyclo d))
  (liftW d).mapIso (e ≪≫ @asIso _ _ _ _ ((derivedCompletionUnit d.W PJ).app _)
    (isIso_derivedCompletionUnit_of_iso PJ e (unitSingle_periodW_isDerivedComplete d)))

private theorem taylorUnit_fac (z : taylorZeroCocycles A₀) :
    (taylorUnit d).hom ≫ (B).map (taylorCocycleClass A₁ (taylorZeroCocyclesMap ρ z)) =
      gaussianTaylorTop d z := by
  let f := (M).map (taylorCocycleClass A₁ (taylorZeroCocyclesMap ρ z))
  let j := derivedCompletionUnit d.W PJ
  let p := taylorUnitExtension (cyclo d)
  let l := liftW d
  change l.map (p ≫ j.app _) ≫ l.map ((H).map f) = l.map (p ≫ f ≫ j.app _)
  erw [← l.map_comp, Category.assoc, ← j.naturality f]
  rfl

private theorem affine_map (m : unitSingle Habiro ⟶ (Res).obj (unitSingle Sh)) :
    ∃ v : Y₀ ⟶ (B).obj (unitSingle Sh), ∀ z : taylorZeroCocycles A₁,
      periodUnitP d ≫ (F).map (m ≫ (Res).map (taylorCocycleClass A₁ z) ≫
        toCochains.inv.app A₁ ≫ r) ≫ gaussianAffineEval d =
      v ≫ (B).map (taylorCocycleClass A₁ z) := by
  let : Unique Idx := singletonUnique
  have : (evH).IsEquivalence := evaluation_equivalence Idx
  obtain ⟨a,ha⟩ := descend (evH) (F) (L ⋙ B) (scalarComparison d)
  refine ⟨periodUnitP d ≫ (F).map m ≫ a.app _ ≫ (B).map ((adj).counit.app (unitSingle Sh)), ?_⟩
  intro z
  let f := taylorCocycleClass A₁ z
  erw [(F).map_comp, (F).map_comp ((Res).map f), Category.assoc ((F).map m),
    Category.assoc ((F).map ((Res).map f)), affine_fac d a ha,
    ← Category.assoc ((F).map ((Res).map f)), a.naturality ((Res).map f), Category.assoc (a.app _),
    Category.assoc (periodUnitP d), Category.assoc ((F).map m), Category.assoc (a.app _)]
  exact congrArg (periodUnitP d ≫ (F).map m ≫ a.app _ ≫ ·)
    (((B).map_comp _ _).symm.trans ((congrArg (B).map ((adj).counit.naturality f)).trans
      ((B).map_comp _ _)))

local notation "B₂" => Localization.Away (2 : ℤ)
local notation "GaussA" => AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial B₂)

/-- The period comparison sends every class represented by the same Taylor
unit map to the same integral multiple of its degree-zero Taylor class. -/
theorem common_scalar (m : unitSingle Habiro ⟶ (Res).obj (unitSingle Sh)) :
    ∃ k : d.W, ∀ (x : GaussA) (z : taylorZeroCocycles A₀),
      gaussianConstantMap x ≫ project A₀ = m ≫ (Res).map (taylorCocycleClass A₀ z) →
      gaussianAffineClass d x =
        algebraMap d.W T₃ k • degZeroUnitClass d (gaussianTaylorTop d z) := by
  obtain ⟨v,hv⟩ := affine_map d m
  obtain ⟨k,hk⟩ := liftW_endo_eq_smul d (v ≫ (taylorUnit d).inv)
  refine ⟨k, fun x z hx => ?_⟩
  have he : gaussianRoosProjection x =
      m ≫ (Res).map (taylorCocycleClass A₁ (taylorZeroCocyclesMap ρ z)) ≫
        toCochains.inv.app A₁ ≫ r := by
    erw [gaussian_projection, ← Category.assoc, hx, Category.assoc, ← Category.assoc ((Res).map _),
      ← (Res).map_comp, taylorCocycleClass_comp ρ z]
  unfold gaussianAffineClass
  erw [he, hv, ← degZeroUnitClass_smul, ← hk, ← taylorUnit_fac, Category.assoc,
    Iso.inv_hom_id_assoc]
  rfl

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit.AffineFrame
