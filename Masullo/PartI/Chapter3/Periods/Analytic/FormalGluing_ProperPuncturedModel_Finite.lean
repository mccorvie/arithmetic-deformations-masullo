module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperPuncturedModel_Atlas
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_EtalePullback
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticPrimePowers_Devissage

/-!
# Finite coefficients on the specified generic fibre

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Pull the cochain augmentation
back along the identification of the two generic fibres. Compute its maps
to the completed charts on the same finite levels as the analytic comparison.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ProperPuncturedModel
open CategoryTheory Limits HomologicalComplex Opposite AlgebraicGeometry
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Generic ArcSupport LiftConstants ProperPunctured
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite
open AOmega.InvertMu AOmega.PrincipalOpens ProperBetaBMS57 ProperBeta IntegralEtale AnalyticModel
open scoped NormedField Valued TensorProduct
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard
attribute [local instance] AffineCris.cochainSigns

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
  {Z : Scheme.{0}} (g : Z ⟶ Spec (CommRingCat.of (Localization.Away (N : ℤ))))

local notation "Oₚ" => 𝒪[ℂ_[p.val]]
local notation "η" => sp (Subring.subtype Oₚ)
local notation "G" => Limits.pullback (structureMap d g) η
local notation "Sm" => smoothZ.FullSubcategory
local notation "c" => cyclo d

section Classes
variable (p) (k n : ℕ) {V Y : Scheme.{0}}

/-- The map on ordinary étale groups induced by a map of the fixed torsion complexes. -/
@[expose] def induced (u : (sections (p.val ^ k)).obj (op V) ⟶ (sections (p.val ^ k)).obj (op Y)) :
    (etaleFunctor V n).obj (coefficients p k) ⟶ (etaleFunctor Y n).obj (coefficients p k) :=
  AddCommGrpCat.ofHom ((bigSmallEquiv.{2} (p.val ^ k) integers Y n).toAddMonoidHom.comp
    ((homologyMap u (n + 1)).hom.comp
      (bigSmallEquiv.{2} (p.val ^ k) integers V n).symm.toAddMonoidHom))

/-- Pullback on cochains induces the actual finite étale pullback. -/
theorem induced_map (f : Y ⟶ V) :
    induced p k n ((sections (p.val ^ k)).map f.op) =
      (finiteEtaleMap f n).app (coefficients p k) := by
  refine AddCommGrpCat.ext fun x ↦ ?_
  let e := bigSmallEquiv.{2} (p.val ^ k) integers V n
  refine (bigSmallEquiv_natural.{2} (p.val ^ k) integers f n (e.symm x)).symm.trans ?_
  exact (congrArg (constantPullback.{2} f (coefficients p k) n) (e.apply_symm_apply x)).trans
    (KummerCircle.finiteEtaleMap_eq_constantPullback f n _ x).symm

private def pullIso (e : Y ≅ V) : etaleFunctor V n ≅ etaleFunctor Y n where
  hom := finiteEtaleMap e.hom n
  inv := finiteEtaleMap e.inv n
  hom_inv_id := by rw [← finiteEtaleMap_comp, Iso.inv_hom_id, finiteEtaleMap_id]
  inv_hom_id := by rw [← finiteEtaleMap_comp, Iso.hom_inv_id, finiteEtaleMap_id]

end Classes

variable [IsProper g] (U : Scheme.OpenCover.{0} (Limits.pullback g (ProperBetaBMS57.base d)))
  [Finite U.I₀] [∀ i, IsAffine (U.X i)]

/-- The map of cochain diagrams with source the specified algebraic generic fibre. -/
@[expose] def padicAugmentation (k : ℕ) :
    (Functor.const SimplexCategory).obj ((sections (p.val ^ k)).obj (op (padicFiber p g))) ⟶
      (chartRings U ⋙ LiftConstants.completion p.val) ⋙ away p.val ⋙ etale (p.val ^ k) :=
  (Functor.const SimplexCategory).map ((sections (p.val ^ k)).map (fibreIso d g).hom.op) ≫
    augmentation p.val (p.val ^ k) (chartAug U (structureMap d g)) (genericSquare d g)

/-- Precomposing the diagram precomposes the total by precisely the same map. -/
theorem padicAugmentation_total (k : ℕ) :
    totalAugmentation (padicAugmentation d g U k) =
      (sections (p.val ^ k)).map (fibreIso d g).hom.op ≫
        restrictGeneric p.val (p.val ^ k) (chartAug U (structureMap d g)) (genericSquare d g) := by
  let u := (sections (p.val ^ k)).map (fibreIso d g).hom.op
  let a := augmentation p.val (p.val ^ k) (chartAug U (structureMap d g)) (genericSquare d g)
  have e := totalAugmentation_naturality (padicAugmentation d g U k) a u (𝟙 _)
    (Category.comp_id _)
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at e
  exact e.trans (congrArg (u ≫ ·) (augmentation_total p.val (p.val ^ k) (chartAug U (structureMap d g)) (genericSquare d g)))

/-- Comparison starting at the exact source of the finite analytic map. -/
def padicComparison (k n : ℕ) :
    (etaleFunctor (padicFiber p g) n).obj (coefficients p k) ≅ AddCommGrpCat.uliftFunctor.{2,1}.obj
      ((completedTotal p.val (p.val ^ k) (chartRings U)).homology (n + 1)) :=
  (pullIso n (fibreIso d g)).app (coefficients p k) ≪≫ comparison d g k U n

/-- The map on classes comes from totalizing the specified augmentation. -/
theorem padicComparison_hom (k n : ℕ)
    (x : ((sections (p.val ^ k)).obj (op (padicFiber p g))).homology (n + 1)) :
    (padicComparison d g U k n).hom
        (bigSmallEquiv.{2} (p.val ^ k) integers (padicFiber p g) n x) =
      ULift.up (homologyMap (totalAugmentation (padicAugmentation d g U k)) (n + 1) x) := by
  let i := (fibreIso d g).hom
  let u := (sections (p.val ^ k)).map i.op
  let e := bigSmallEquiv.{2} (p.val ^ k) integers (padicFiber p g) n
  have h : (finiteEtaleMap i n).app (coefficients p k) (e x) =
      bigSmallEquiv.{2} (p.val ^ k) integers G n (homologyMap u (n + 1) x) :=
    (KummerCircle.finiteEtaleMap_eq_constantPullback i n _ _).trans
      (bigSmallEquiv_natural.{2} (p.val ^ k) integers i n x)
  refine (congrArg (comparison d g k U n).hom h).trans ?_
  refine (comparison_hom d g k U n (homologyMap u (n + 1) x)).trans ?_
  rw [padicAugmentation_total]
  let r := restrictGeneric p.val (p.val ^ k) (chartAug U (structureMap d g)) (genericSquare d g)
  exact congrArg ULift.up (ConcreteCategory.congr_hom (homologyMap_comp u r (n + 1)).symm x)

section Charts

variable {A : Sm} (j : Spec A.obj ⟶ Z)
  {a : SimplexCategory} (t : Fin (a.len + 1) → U.I₀)

local notation "pointMap" => sp (fibrePoint c A)
local notation "chartMap" => genericChart g d j

/-- The induced map from the diagram is the algebraic edge of the completed square. -/
theorem chart_induced (hv : Set.range (modelChart g d j) ⊆ (intersection U t : Set _))
    (k n : ℕ) :
    induced p k n (chartRestriction d g j U t hv k) =
      (finiteEtaleMap chartMap n).app (coefficients p k) ≫
        (finiteEtaleMap pointMap n).app (coefficients p k) := by
  rw [chartRestriction_eq, induced_map, finiteEtaleMap_comp]
  rfl

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. The projected cochain
augmentation induces the comparison square at every completed chart. -/
theorem chart_square (hv : Set.range (modelChart g d j) ⊆ (intersection U t : Set _))
    (s : Smooth g) (k n : ℕ) :
    induced p k n (chartRestriction d g j U t hv k) ≫
        (fibreComparison c A n).app (coefficients p k) =
      (algToAn (model d g s).genericCover n).app (coefficients p k) ≫
        (analyticRestriction (locallyNoetherian (model d g s).genericCover) (fibre_noetherian c A)
          (completedChart g d j s ≫ (realization (model d g s)).hom) n).app (coefficients p k) := by
  rw [chart_induced, Category.assoc]
  exact NatTrans.congr_app (completed_square g d j s n) (coefficients p k)

/-- The same projection with augmentation at the specified generic fibre. -/
@[expose] def padicChart (hv : Set.range (modelChart g d j) ⊆ (intersection U t : Set _))
    (k : ℕ) :
    (sections (p.val ^ k)).obj (op (padicFiber p g)) ⟶
      (sections (p.val ^ k)).obj (op (Spec (CommRingCat.of (fibreTest c A).R))) :=
  (padicAugmentation d g U k).app a ≫
    (etale (p.val ^ k)).map ((punctured p.val).map (projection U t (modelChart g d j) hv))

theorem padicChart_eq (hv : Set.range (modelChart g d j) ⊆ (intersection U t : Set _))
    (k : ℕ) :
    padicChart d g U j t hv k =
      (sections (p.val ^ k)).map ((pointMap ≫ chartMap) ≫ (fibreIso d g).hom).op := by
  let u := (sections (p.val ^ k)).map (fibreIso d g).hom.op
  refine (Category.assoc u
    ((augmentation p.val (p.val ^ k) (chartAug U (structureMap d g)) (genericSquare d g)).app a)
    ((etale (p.val ^ k)).map ((punctured p.val).map (projection U t (modelChart g d j) hv)))).trans ?_
  exact (congrArg (u ≫ ·) (chartRestriction_eq d g j U t hv k)).trans
    ((sections (p.val ^ k)).map_comp (fibreIso d g).hom.op (pointMap ≫ chartMap).op).symm

/-- Compatibility with the specified finite map, given the component equation
for the upstream finite-level definition of analytification. -/
theorem finite_square (hv : Set.range (modelChart g d j) ⊆ (intersection U t : Set _))
    (s : Smooth g) (k n : ℕ)
    (he : algToAnEtale (model d g s).genericCover k n =
      (algToAn (model d g s).genericCover n).app (coefficients p k)) :
    induced p k n (padicChart d g U j t hv k) ≫
        (fibreComparison c A n).app (coefficients p k) =
      finiteMap d g s k n ≫
        (analyticRestriction (locallyNoetherian (model d g s).genericCover) (fibre_noetherian c A)
          (completedChart g d j s ≫ (realization (model d g s)).hom) n).app (coefficients p k) := by
  rw [padicChart_eq, induced_map, finiteEtaleMap_comp, finiteEtaleMap_comp,
    NatTrans.comp_app, NatTrans.comp_app, Category.assoc, Category.assoc]
  exact finiteMap_square g d j s k n he

end Charts

/-- At level zero every cohomology group of the total vanishes, including the
unshifted degree zero. -/
theorem level_zero (q : ℕ) :
    IsZero ((completedTotal p.val (p.val ^ 0) (chartRings U)).homology q) := by
  cases q with
  | zero => exact completed_zero d g 0 U
  | succ n =>
    exact IsZero.of_full_of_faithful_of_isZero AddCommGrpCat.uliftFunctor.{2,1} _
      (((etaleFunctor G n).map_isZero (AnalyticPrimePowers.coefficients_zero_isZero p)).of_iso
        (comparison d g 0 U n).symm)

section Ordered

variable (W : FiniteAffines Z) (k n : ℕ)

local notation "I" => (Σ a : SimplexCategory, Fin (a.len + 1) → W.ι)
local notation "H(" i ")" => W.affine_meet (labels W (a := Sigma.fst i) (Sigma.snd i))
local notation "A(" s "," i ")" => integralRing g s H(i)
local notation "j(" i ")" => IsAffineOpen.fromSpec H(i)
local notation "C₀" => coefficients p k

/-- All restrictions from the algebraic generic fibre to ordered intersections,
computed by projection of the actual cochain augmentation. -/
@[expose] def algebraicRestrictions (s : Smooth g) : WidePushoutShape I ⥤ AddCommGrpCat.{2} :=
  WidePushoutShape.wideSpan ((etaleFunctor (padicFiber p g) n).obj C₀)
    (fun i : I ↦ (etaleFunctor (Spec (CommRingCat.of (fibreTest c A(s,i)).R)) n).obj C₀)
    (fun i ↦ induced p k n (padicChart d g (baseCover d g s W) (A := A(s,i)) j(i)
      (a := i.1) i.2 (ordered_range d g s W (a := i.1) i.2).le k))

/-- The corresponding analytic restriction diagram, with the same labels. -/
@[expose] def analyticRestrictions (s : Smooth g) : WidePushoutShape I ⥤ AddCommGrpCat.{2} :=
  WidePushoutShape.wideSpan
    ((siteH (AnalyticEtale.topology (model d g s).genericCover.space) n).obj C₀)
    (fun i : I ↦ (siteH (AnalyticEtale.topology (affineGeneric c A(s,i))) n).obj C₀)
    (fun i ↦ (analyticRestriction (locallyNoetherian (model d g s).genericCover)
      (fibre_noetherian c A(s,i)) (completedChart g d (A := A(s,i)) j(i) s ≫
        (realization (model d g s)).hom) n).app C₀)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. An arrow of restriction diagrams
on cohomology. Its component at the augmentation is the specified finite map.
The nonidentity arrows go from the augmentation to every ordered intersection. -/
def orderedComparison (s : Smooth g)
    (he : algToAnEtale (model d g s).genericCover k n =
      (algToAn (model d g s).genericCover n).app C₀) :
    algebraicRestrictions d g W k n s ⟶ analyticRestrictions d g W k n s where
  app
    | none => finiteMap d g s k n
    | some i => (fibreComparison c A(s,i) n).app C₀
  naturality := by
    intro i l f
    change WidePushoutShape.Hom i l at f
    cases f with
    | id i => exact (Category.id_comp _).trans (Category.comp_id _).symm
    | init i =>
      exact finite_square d g (baseCover d g s W) (A := A(s,i)) j(i) (a := i.1) i.2
        (ordered_range d g s W (a := i.1) i.2).le s k n he

theorem orderedComparison_base (s : Smooth g)
    (he : algToAnEtale (model d g s).genericCover k n =
      (algToAn (model d g s).genericCover n).app C₀) :
    (orderedComparison d g W k n s he).app none = finiteMap d g s k n := by rfl

theorem orderedComparison_chart (s : Smooth g)
    (he : algToAnEtale (model d g s).genericCover k n =
      (algToAn (model d g s).genericCover n).app C₀) (i : I) :
    (orderedComparison d g W k n s he).app (some i) =
      (fibreComparison c A(s,i) n).app C₀ := by rfl

end Ordered
end Masullo.Complete.BettiLattices.FormalGluing.ProperPuncturedModel
