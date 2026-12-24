module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorToPeriodLabels_Strict
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentNormalizationLimit
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorToPeriodLabels_Imports

/-!
# The coherent common Taylor diagram and the labelled period envelopes

Complete, Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104, with BS Remark 16.16.

The coherent common Taylor diagram of a diagram of smooth rings is the
valuewise derived completed extension of scalars, along the Taylor period
map, of the collected strict Taylor complexes. On a simultaneous labelled
system it is compared with the coherent realization of the normalized
period envelopes by collecting the actual chain-level maps of
`ToricNerve.finitePeriodComparison`:

1. the normalized maps of the finite Taylor algebras into the common ones,
   which are quasi-isomorphisms (Complete Lemma I.1.6.4.2);
2. flat extension of scalars, computed on the complexes, and the splitting
   of the Taylor period map through `D_p`;
3. the transposes `toPrime` to the completed prime factors, which become
   invertible after derived completion;
4. termwise completion, and the comparison `normalizedComparison` with the
   normalized period envelopes.

Every arrow is a morphism of the derived category of diagrams. Invertibility
is tested after derived evaluation at each index, using the local results.

The last identification of step 4, from the valuewise derived completion of
a diagram whose values are derived complete back to the diagram itself,
needs a natural map from a diagram to its valuewise derived completion.
Batch 399 defines `completeDiagram` by localization of a chain-level model
and provides none. Such a map is the argument `CompletionUnit`; the
comparison is proved for every such unit.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits DerivedCategory
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open CochainComplex.DerivedExtensionScalars DerivedCompletion CoherentChange
open Masullo.Complete.BettiLattices FiniteAffines

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "emb" => ComplexShape.embeddingUpNat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance taylorLabelsNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance taylorLabelsComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "bT" => toPadicTaylor p.val
local notation "β" => periodPadicBase p.val c.C c.ε c.roots
local notation "PJ" => ![(p.val : W), xi p.val c.C c.ε c.roots]
local notation "Ic" => Ideal.span {(p.val : W), xi p.val c.C c.ε c.roots}
local notation "H" => derivedCompletionFunctor W PJ

/-! ### The coherent common Taylor diagram -/

section Source

variable (I : Type) [PartialOrder I]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The coherent common Taylor
diagram: collect the strict Taylor complexes, then apply valuewise derived
extension of scalars along the Taylor period map, valuewise derived
`(p, ξ)`-completion and the change of module universe. -/
@[expose] def taylorDiagramFunctor : (I ⥤ SmoothZ) ⥤ DerivedCategory (I ⥤ ModuleCat.{1} W) :=
  (Functor.whiskeringRight I _ _).obj (Affine.cochains ⋙ (emb).extendFunctor _) ⋙ collectQ ⋙ Q ⋙
    extendDiagram I PB ⋙ completeDiagram I W PJ ⋙ valuewise (ModuleCat.uliftFunctor.{1,0} W)

variable {I}

/-- The coherent common Taylor diagram of a diagram of smooth rings. -/
@[expose] def taylorDiagram (D : I ⥤ SmoothZ) : DerivedCategory (I ⥤ ModuleCat.{1} W) :=
  (taylorDiagramFunctor c I).obj D

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Derived evaluation of the
coherent common Taylor diagram at an index is the completed Taylor
sections of the smooth ring there. -/
def taylorDiagramAt (D : I ⥤ SmoothZ) (i : I) :
    ((evaluation I (ModuleCat.{1} W)).obj i).mapDerivedCategory.obj (taylorDiagram c D) ≅
      (taylorOverPeriod c).obj (D.obj i) :=
  (evalCommute (valuewiseEval (ModuleCat.uliftFunctor.{1,0} W)) i).app _ ≪≫
    (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.mapIso
      ((evalCommute (completeDiagramEval I W PJ) i).app _ ≪≫
        (H).mapIso ((evalCommute (extendDiagramEval I PB) i).app _ ≪≫
          (totalDerivedExtensionScalars.{0,0,0} PB).functor.mapIso
            (collectQEval (D ⋙ Affine.cochains ⋙ (emb).extendFunctor _) i)))

end Source

/-! ### The steps on a simultaneous labelled system -/

namespace PeriodLabels.System

variable {I : Type} [PartialOrder I] (P : System I)

local notation "Eb" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (toPadicTaylor p.val)) (ComplexShape.up ℕ)
local notation "Eβ" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (periodPadicBase p.val c.C c.ε c.roots)) (ComplexShape.up ℕ)
local notation "EB" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (periodBase p.val c.C c.ε c.roots)) (ComplexShape.up ℕ)
local notation "Wc" => Functor.mapHomologicalComplex
  (ToricNerve.complete (Ideal.span {(p.val : WittVector p.val (PreTilt (valuationRing c.C) p.val)),
    xi p.val c.C c.ε c.roots})) (ComplexShape.up ℕ)

/-- Step 1. The finite Taylor complexes of the lifts compute the collected
Taylor complexes of the smooth rings. -/
def liftStep :
    Q.obj (collectQ.obj (P.finiteCochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))) ≅
      Q.obj (collectQ.obj (P.rings ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))) :=
  @asIso _ _ _ _ (Q.map (collectQ.map (Functor.whiskerRight P.liftNat ((emb).extendFunctor _))))
    ((collectQ_isIso_iff _).2 fun i =>
      (HomologicalComplex.quasiIso_extendMap_iff _ _).2 (P.liftNat_quasiIso i))

/-- The Taylor period map is flat: it is the composite of the two flat
maps through `D_p`. -/
theorem periodBase_flat : (PB).Flat := by
  rw [← periodPadicBase_comp_toPadicTaylor p.val c.C c.ε c.roots]
  exact RingHom.Flat.comp (padic_flat p) (PeriodEnvelope.padicBase_flat p c.C c.ε c.roots)

/-- Step 2. Along the flat Taylor period map the valuewise derived extension
of the finite Taylor complexes is computed termwise. -/
def flatStep :
    (extendDiagram I PB).obj
        (Q.obj (collectQ.obj (P.finiteCochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh)))) ≅
      Q.obj (collectQ.obj (P.finiteCochains ⋙ EB ⋙ (emb).extendFunctor (ModuleCat.{0} W))) :=
  (extendDiagramFlatIso I PB (periodBase_flat c)).app _ ≪≫
    Q.mapIso (collectWhiskerIso (ModuleCat.extendScalars.{0,0,0} PB) _ ≪≫
      collectQ.mapIso (Functor.isoWhiskerLeft P.finiteCochains
        (extendCommIso (ModuleCat.extendScalars.{0,0,0} PB))))

/-- Step 3. The Taylor period map factors through `D_p`, termwise. -/
def splitIso : EB ≅ Eb ⋙ Eβ :=
  NatIso.mapHomologicalComplex
      (eqToIso (congrArg (fun g => ModuleCat.extendScalars.{0,0,0} g)
        (periodPadicBase_comp_toPadicTaylor p.val c.C c.ε c.roots).symm) ≪≫
        ModuleCat.extendScalarsComp (toPadicTaylor p.val) β) (ComplexShape.up ℕ) ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℕ)).symm

/-- Step 3, on the collected finite Taylor complexes. -/
def splitStep :
    Q.obj (collectQ.obj (P.finiteCochains ⋙ EB ⋙ (emb).extendFunctor (ModuleCat.{0} W))) ≅
      Q.obj (collectQ.obj (P.finiteCochains ⋙ (Eb ⋙ Eβ) ⋙ (emb).extendFunctor (ModuleCat.{0} W))) :=
  Q.mapIso (collectQ.mapIso (Functor.isoWhiskerLeft P.finiteCochains
    (Functor.isoWhiskerRight (splitIso c) ((emb).extendFunctor (ModuleCat.{0} W)))))

/-- Step 4. The transposes to the completed prime factors. -/
def primeMap :
    Q.obj (collectQ.obj (P.finiteCochains ⋙ (Eb ⋙ Eβ) ⋙ (emb).extendFunctor (ModuleCat.{0} W))) ⟶
      Q.obj (collectQ.obj (P.charts ⋙ primeCochains p ⋙ Eβ ⋙
        (emb).extendFunctor (ModuleCat.{0} W))) :=
  Q.map (collectQ.map (Functor.whiskerRight (Functor.whiskerRight (P.toPrimeNat p) (Eβ))
    ((emb).extendFunctor (ModuleCat.{0} W))))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. After valuewise derived
completion the transposes to the prime factors are invertible. -/
theorem primeMap_isIso : IsIso ((completeDiagram I W PJ).map (P.primeMap c)) := by
  apply isIso_map_of_evaluation (completeDiagramEval I W PJ)
  intro i
  refine (NatIso.isIso_map_iff (Functor.isoWhiskerRight (collectQEvalNat i) (H)) _).2 ?_
  exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight
    (Hab.PeriodNormalization.nonnegativeExtensionIso β
      (PeriodEnvelope.padicBase_flat p c.C c.ε c.roots)) (H)) (toPrime p (P.B i).q)).1
    (toPrime_isIso p c.C c.ε (P.B i).q c.roots)

/-! ### Termwise completion -/

section Completion

open Hab.PeriodNormalization
open scoped Simplicial

local notation "F'" => primeCochains p ⋙ Eβ
local notation "ηc" => NatTrans.mapHomologicalComplex (ToricNerve.unit Ic) (ComplexShape.up ℕ)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102, lines 7946–7950. On the
extended prime factors of any cosimplicial chart, derived completion is
computed by termwise completion, through the derived completion unit. -/
theorem exists_termwise :
    ∃ e : (F' ⋙ ((emb).extendFunctor (ModuleCat.{0} W) ⋙ DerivedCategory.Q)) ⋙ H ≅
        (F' ⋙ Wc) ⋙ ((emb).extendFunctor (ModuleCat.{0} W) ⋙ DerivedCategory.Q),
      ∀ X, (derivedCompletionUnit W PJ).app
          (((emb).extendFunctor (ModuleCat.{0} W) ⋙ DerivedCategory.Q).obj ((F').obj X)) ≫
            e.hom.app X =
          ((emb).extendFunctor (ModuleCat.{0} W) ⋙ DerivedCategory.Q).map ((ηc).app ((F').obj X)) :=
  derivedTermwise (p.val : W) (xi p.val c.C c.ε c.roots) (F')
    (fun X n => regular_normalize _ _ (ModuleCat.extendScalars.{0,0,0} β)
      (X ⋙ prime p ⋙ modules Dp) (fun i => (term_regular p c.C c.ε c.roots (X.obj ⦋i⦌)).1) n)
    (fun X n => regular_normalize _ _
      (ModuleCat.extendScalars.{0,0,0} β ⋙ ToricNerve.complete Ic)
      (X ⋙ prime p ⋙ modules Dp) (fun i => (term_regular p c.C c.ε c.roots (X.obj ⦋i⦌)).2) n)

/-- Termwise completion of the extended prime factors of the whole diagram. -/
def completionMap :
    Q.obj (collectQ.obj (P.charts ⋙ (F') ⋙ (emb).extendFunctor (ModuleCat.{0} W))) ⟶
      Q.obj (collectQ.obj (P.charts ⋙ ((F') ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W))) :=
  Q.map (collectQ.map (Functor.whiskerRight (Functor.whiskerLeft (P.charts ⋙ F') (ηc))
    ((emb).extendFunctor (ModuleCat.{0} W))))

/-- After valuewise derived completion, termwise completion is invertible. -/
theorem completionMap_isIso : IsIso ((completeDiagram I W PJ).map (P.completionMap c)) := by
  obtain ⟨e, he⟩ := exists_termwise c
  apply isIso_map_of_evaluation (completeDiagramEval I W PJ)
  intro i
  refine (NatIso.isIso_map_iff (Functor.isoWhiskerRight (collectQEvalNat i) (H)) _).2 ?_
  exact isIso_completion_map W PJ _ (e.app ((P.charts).obj i)) (he _)

/-- The values of the termwise completed diagram are derived complete. -/
theorem complete_values (i : I) :
    IsDerivedComplete (Ideal.span (Set.range PJ))
      (((evaluation I (ModuleCat.{0} W)).obj i).mapDerivedCategory.obj
        (Q.obj (collectQ.obj
          (P.charts ⋙ ((F') ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W))))) := by
  obtain ⟨e, -⟩ := exists_termwise c
  exact DerivedCompleteRecurrence.isDerivedComplete_of_iso
    (e.app ((P.charts).obj i) ≪≫
      (collectQEval (P.charts ⋙ ((F') ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W)) i).symm)
    ((derivedCompletion_isReflection W PJ).1 _)

/-- Step 5. Valuewise derived completion of the extended prime factors is
their termwise completion, given a unit for valuewise completion. -/
def completionStep (u : CompletionUnit I W PJ) :
    (completeDiagram I W PJ).obj
        (Q.obj (collectQ.obj (P.charts ⋙ (F') ⋙ (emb).extendFunctor (ModuleCat.{0} W)))) ≅
      Q.obj (collectQ.obj (P.charts ⋙ ((F') ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W))) :=
  haveI := P.completionMap_isIso c
  haveI := u.isIso_unit _ (P.complete_values c)
  asIso ((completeDiagram I W PJ).map (P.completionMap c)) ≪≫ (asIso (u.unit.app _)).symm

/-- Step 6. The termwise completed extended prime factors are the normalized
period envelopes. -/
def periodStep :
    Q.obj (collectQ.obj (P.charts ⋙ ((F') ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W))) ≅
      Q.obj (collectQ.obj (P.normalized c ⋙ (emb).extendFunctor (ModuleCat.{0} W))) :=
  Q.mapIso (collectQ.mapIso (Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft P.charts (Functor.isoWhiskerLeft (primeCochains p)
      (Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℕ))) ≪≫
      P.normalizedPrimeIso c) ((emb).extendFunctor (ModuleCat.{0} W))))

/-- Step 7. Changing the module universe valuewise gives the coherent
realization of the normalized period envelopes. -/
def realizeStep :
    (valuewise (ModuleCat.uliftFunctor.{1,0} W)).obj
        (Q.obj (collectQ.obj (P.normalized c ⋙ (emb).extendFunctor (ModuleCat.{0} W)))) ≅
      P.periodRealization c :=
  eqToIso (by rw [valuewise_eq]; rfl) ≪≫
    (((Functor.whiskeringRight I _ _).obj
      (ModuleCat.uliftFunctor.{1,0} W)).mapDerivedCategoryFactors).app _ ≪≫
    Q.mapIso (collectWhiskerIso (ModuleCat.uliftFunctor.{1,0} W)
      (P.normalized c ⋙ (emb).extendFunctor (ModuleCat.{0} W)))

end Completion

/-! ### The coherent comparison -/

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–103. The coherent
common Taylor diagram of a simultaneous labelled system is the coherent
realization of its normalized period envelopes, in the derived category of
diagrams. The isomorphism is assembled from the chain-level maps of
`finitePeriodComparison`, given a unit for valuewise completion. -/
def taylorPeriodIso (u : CompletionUnit I W PJ) :
    taylorDiagram c P.rings ≅ P.periodRealization c :=
  haveI := P.primeMap_isIso c
  (valuewise (ModuleCat.uliftFunctor.{1,0} W)).mapIso
      ((completeDiagram I W PJ).mapIso
        ((extendDiagram I PB).mapIso P.liftStep.symm ≪≫ P.flatStep c ≪≫ P.splitStep c) ≪≫
        asIso ((completeDiagram I W PJ).map (P.primeMap c)) ≪≫
        P.completionStep c u ≪≫ P.periodStep c) ≪≫
    P.realizeStep c

/-- Paper: Complete Theorem I.3.5.3.2, p. 103, with BS Remark 16.16. The
coherent common Taylor diagram of a simultaneous labelled system computes
the coherent q-crystalline complex of its diagram of rings. -/
def taylorSiteIso (u : CompletionUnit I W PJ) :
    taylorDiagram c P.rings ≅ Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex (.period c))) :=
  P.taylorPeriodIso c u ≪≫ P.periodSiteIso c

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The coherent Taylor comparison
commutes with the substitution maps of the diagram after evaluation. -/
theorem taylorSiteIso_natural (u : CompletionUnit I W PJ) {i j : I} (f : i ⟶ j) :
    (NatTrans.mapDerivedCategory ((evaluation I (ModuleCat.{1} W)).map f)).app
          (taylorDiagram c P.rings) ≫
        ((evaluation I (ModuleCat.{1} W)).obj j).mapDerivedCategory.map (P.taylorSiteIso c u).hom =
      ((evaluation I (ModuleCat.{1} W)).obj i).mapDerivedCategory.map (P.taylorSiteIso c u).hom ≫
        (NatTrans.mapDerivedCategory ((evaluation I (ModuleCat.{1} W)).map f)).app
          (Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex (.period c)))) :=
  ((NatTrans.mapDerivedCategory ((evaluation I (ModuleCat.{1} W)).map f)).naturality _).symm

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The evaluation of the coherent
comparison at an index: completed Taylor sections of the ring there agree
with its q-crystalline complex. -/
def taylorSiteIsoAt (u : CompletionUnit I W PJ) (i : I) :
    (taylorOverPeriod c).obj (P.rings.obj i) ≅
      Q.obj ((qLowerComplex (.period c)).obj (P.rings.obj i)) :=
  (taylorDiagramAt c P.rings i).symm ≪≫
    ((evaluation I (ModuleCat.{1} W)).obj i).mapDerivedCategory.mapIso (P.taylorSiteIso c u) ≪≫
    collectQEval (P.rings ⋙ qLowerComplex (.period c)) i

/-- Defining formula of `splitIso` (additive, task 2486). -/
theorem splitIso_hom :
    (splitIso c).hom =
      (NatIso.mapHomologicalComplex
          (eqToIso (congrArg (fun g => ModuleCat.extendScalars.{0,0,0} g)
            (periodPadicBase_comp_toPadicTaylor p.val c.C c.ε c.roots).symm) ≪≫
            ModuleCat.extendScalarsComp (toPadicTaylor p.val) β) (ComplexShape.up ℕ)).hom ≫
        (Functor.mapHomologicalComplexCompIso
          (Iso.refl (ModuleCat.extendScalars.{0,0,0} (toPadicTaylor p.val) ⋙
            ModuleCat.extendScalars.{0,0,0} β)) (ComplexShape.up ℕ)).inv := by
  rfl

end PeriodLabels.System

/-! ### Finite affine covers -/

/-- Paper: Complete Theorem I.3.5.3.2, p. 103, with BS Remark 16.16. For a
finite affine cover of a smooth scheme, the coherent common Taylor diagram
of the intersections is a retract of the coherent q-crystalline complex of
the rings of a simultaneous labelled system, given a unit for valuewise
completion over the intersections. -/
theorem taylorCoverRetract (Y : Descent.smoothSchemes.FullSubcategory) (U : FiniteAffines Y.obj)
    (u : CompletionUnit U.intersections W PJ) :
    ∃ P : PeriodLabels.System U.intersections,
      Nonempty (Retract (taylorDiagram c (rings Y U))
        (Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex (.period c))))) := by
  obtain ⟨P, ⟨r⟩⟩ := PeriodLabels.cover Y U
  exact ⟨P, ⟨(r.map (taylorDiagramFunctor c U.intersections)).trans (P.taylorSiteIso c u).retract⟩⟩

section TaylorDiagramAtHom

variable {I : Type} [PartialOrder I]

/-- Defining formula of `taylorDiagramAt` (additive, task 2486). -/
theorem taylorDiagramAt_hom (D : I ⥤ SmoothZ) (i : I) :
    (taylorDiagramAt c D i).hom =
      (evalCommute (valuewiseEval (ModuleCat.uliftFunctor.{1,0} W)) i).hom.app _ ≫
        (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map
          ((evalCommute (completeDiagramEval I W PJ) i).hom.app _ ≫
            (H).map ((evalCommute (extendDiagramEval I PB) i).hom.app _ ≫
              (totalDerivedExtensionScalars.{0,0,0} PB).functor.map
                (collectQEval (D ⋙ Affine.cochains ⋙ (emb).extendFunctor _) i).hom)) := by
  rfl

end TaylorDiagramAtHom

end Masullo.Foundations.PrismaticSite
