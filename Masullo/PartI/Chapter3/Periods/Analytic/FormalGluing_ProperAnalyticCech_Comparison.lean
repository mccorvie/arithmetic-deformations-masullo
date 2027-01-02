module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperAnalyticCech
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperPuncturedCochains
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_EtalePullback
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Square
import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Comparison

/-!
# Comparison with the augmented analytic diagram
Paper: Complete I.3.5.3.2, pp. 103–104. A lift from algebraic global cochains
to analytic cochains, with its restrictions to all ordered tuples.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ProperAnalytic
open CategoryTheory Limits Opposite HomologicalComplex AlgebraicGeometry TauCeti
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite AnalyticEtale
open AOmega.InvertMu ProperBetaBMS57 ProperBeta IntegralEtale AnalyticModel
open Stacks.EtaleCohomology
open scoped NormedField Valued TensorProduct Simplicial
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard
local notation "Ab" => (AddCommGrpCat : Type 2)
local notation "J(" X ")" => AnalyticEtale.topology X
local notation "P(" I ")" => Support.sect (InjectiveResolution.cocomplex I)
local notation "L(" X "," A ")" => InjectiveResolution
  (Functor.obj (constantSheaf (Scheme.smallEtaleTopology X) Ab) A)
local notation "T(" X ")" => etaleSiteTerminal X

namespace Cover
attribute [local instance] complexProducts opened

/-- The comparison with the ordinary product is given by the original projections. -/
theorem product_bijective {ι : Type} (F : CochainComplex Ab ℕ ⥤ Type 1)
    (D : ι → CochainComplex Ab ℕ) [PreservesLimit (Discrete.functor D) F] :
    Function.Bijective (fun x : F.obj (∏ᶜ D) => fun i => F.map (Pi.π D i) x) := by
  let e := PreservesProduct.iso F D ≪≫ Types.productIso.{0,1} (fun i => F.obj (D i))
  have h : (fun x : F.obj (∏ᶜ D) => fun i => F.map (Pi.π D i) x) = e.toEquiv := by
    funext x i
    exact (ConcreteCategory.congr_hom (piComparison_comp_π F D i) x).symm
  rw [h]
  exact e.toEquiv.bijective

variable {X : AdicSpace.{0}} (C : Cover X) {A : Ab}
  (I : InjectiveResolution ((constantSheaf J(X) Ab).obj A))
local notation "U(" x ")" => (fun u : Over (AnalyticEtale.base C.analytic) => u.left)
  (@overlap _ _ (finiteLimits C.analytic) _ C.E _ x)

/-- Homology of a whole Čech level, via the actual cochain projections. -/
@[expose] def levelEquiv (m : SimplexCategory) (n : ℕ) :
    ((C.nerve I).obj m).homology n ≃+
      ∀ x : Fin (m.len+1) → C.E.I₀,
        Sheaf.H.{2} ((constantSheaf J(C.space x) Ab).obj A) n := by
  let f : ((C.nerve I).obj m).homology n →+
      ∀ x : Fin (m.len+1) → C.E.I₀, ((P(I)).obj (op U(x))).homology n :=
    { toFun := fun z x => homologyMap (C.project I m x) n z
      map_zero' := funext fun x => map_zero (homologyMap (C.project I m x) n).hom
      map_add' := fun y z => funext fun x => map_add (homologyMap (C.project I m x) n).hom y z }
  have : Finite C.E.I₀ := C.finite
  have hf : Function.Bijective f :=
    product_bijective (homologyFunctor Ab (.up ℕ) n ⋙ forget Ab)
      (fun x : Fin (m.len+1) → C.E.I₀ => (P(I)).obj (op U(x)))
  exact (AddEquiv.ofBijective f hf).trans (AddEquiv.piCongrRight fun x => C.termEquiv I x n)

theorem levelEquiv_apply (m : SimplexCategory) (n : ℕ)
    (z : ((C.nerve I).obj m).homology n) (x : Fin (m.len+1) → C.E.I₀) :
    C.levelEquiv I m n z x = C.termEquiv I x n (homologyMap (C.project I m x) n z) :=
  rfl

theorem levelEquiv_map {l m : SimplexCategory} (a : l ⟶ m)
    (n : ℕ) (z : ((C.nerve I).obj l).homology n) (x : Fin (m.len+1) → C.E.I₀) :
    C.levelEquiv I m n (homologyMap ((C.nerve I).map a) n z) x =
      (analyticRestriction (C.analytic.of_isOpenImmersion (C.incl (x ∘ a.toOrderHom)))
        (C.analytic.of_isOpenImmersion (C.incl x)) (C.inclusion a x) n).app A
          (C.levelEquiv I l n z (x ∘ a.toOrderHom)) := by
  rw [levelEquiv_apply, levelEquiv_apply, ← AddCommGrpCat.comp_apply, ← homologyMap_comp,
    project_map, homologyMap_comp, AddCommGrpCat.comp_apply]
  exact C.termEquiv_map I a x n _

end Cover

section Shift
open Masullo.ADIV.Interpolation.NearbyCycles.Descent Generic ArcSupport LiftConstants
variable (p : Nat.Primes) [Fact p.val.Prime] (k : ℕ)
local notation "Q" => ProperPunctured.sections (p.val ^ k)

/-- The punctured model uses degree n+1 for the same finite coefficient group. -/
def shiftedEquiv (X : Scheme.{0}) (n : ℕ) :
    ((Q).obj (op X)).homology (n+1) ≃+
      Sheaf.H.{2} ((constantSheaf X.smallEtaleTopology Ab).obj (coefficients p k)) n := by
  have : NeZero (p.val ^ k) := ⟨pow_ne_zero _ p.property.ne_zero⟩
  exact bigSmallEquiv.{2} (p.val ^ k) integers X n

theorem shiftedEquiv_map {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℕ)
    (z : ((Q).obj (op Y)).homology (n+1)) :
    shiftedEquiv p k X n (homologyMap ((Q).map f.op) (n+1) z) =
      (finiteEtaleMap f n).app (coefficients p k) (shiftedEquiv p k Y n z) := by
  have : NeZero (p.val ^ k) := ⟨pow_ne_zero _ p.property.ne_zero⟩
  refine Eq.trans ?_ (KummerCircle.finiteEtaleMap_eq_constantPullback f n _ _).symm
  exact (bigSmallEquiv_natural.{2} (p.val ^ k) integers f n z).symm
/-- The specified prime-power equivalence uses the fixed integral resolution. -/
theorem shiftedEquiv_def (X : Scheme.{0}) (n : ℕ) :
    shiftedEquiv p k X n = bigSmallEquiv.{2} (p.val ^ k) integers X n := by rfl

end Shift

section
variable {X : AdicSpace.{0}} (C : Cover X) {Y : Scheme.{0}} (A : Ab)
local notation "B" => AnalyticEtale.base C.analytic
local notation "I(" X "," A ")" => InjectiveResolution (Functor.obj (constantSheaf J(X) Ab) A)

/-- One morphism of complexes for all degrees and the prescribed cohomology maps.
Both resolutions may be chosen in advance. -/
@[expose] def Computes
    (F : ∀ n, (etaleFunctor Y n).obj A ⟶ (siteH J(X) n).obj A) : Prop :=
  ∀ (L : L(Y,A)) (I : I(X,A)),
    ∃ φ : (P(L)).obj (op T(Y)) ⟶ (P(I)).obj (op B),
      ∀ n (x : ((P(L)).obj (op T(Y))).homology n),
        C.globalEquiv I n (homologyMap φ n x) =
          F n (terminalEquiv L (etaleSiteTerminalIsTerminal Y) n x)

variable (L : L(Y,A)) (I : I(X,A))
attribute [local instance] Cover.opened

/-- The algebraic augmentation as a constant diagram mapping to the analytic nerve. -/
@[expose] def compareDiagram (φ : (P(L)).obj (op T(Y)) ⟶ (P(I)).obj (op B)) :
    (Functor.const SimplexCategory).obj ((P(L)).obj (op T(Y))) ⟶ C.nerve I :=
  (Functor.const SimplexCategory).map φ ≫ C.restrict I

open Masullo.ADIV.Interpolation.NearbyCycles.Descent Generic in
/-- The induced map into the total complex factors through the analytic augmentation. -/
theorem compareDiagram_total (φ : (P(L)).obj (op T(Y)) ⟶ (P(I)).obj (op B)) :
    totalAugmentation (compareDiagram C A L I φ) = φ ≫ totalAugmentation (C.restrict I) := by
  have h := totalAugmentation_naturality (compareDiagram C A L I φ) (C.restrict I) φ
    (𝟙 (C.nerve I)) (Category.comp_id _)
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

theorem compareDiagram_project (φ : (P(L)).obj (op T(Y)) ⟶ (P(I)).obj (op B))
    (m : SimplexCategory) (x : Fin (m.len+1) → C.E.I₀) (n : ℕ)
    (z : ((P(L)).obj (op T(Y))).homology n) :
    C.termEquiv I x n
      (homologyMap ((compareDiagram C A L I φ).app m ≫ C.project I m x) n z) =
    (analyticRestriction C.analytic (C.analytic.of_isOpenImmersion (C.incl x))
      (C.incl x) n).app A (C.globalEquiv I n (homologyMap φ n z)) := by
  change C.termEquiv I x n (homologyMap ((φ ≫ (C.restrict I).app m) ≫ _) n z) = _
  rw [Category.assoc, homologyMap_comp, AddCommGrpCat.comp_apply]
  exact C.project_restrict I m x n _

/-- A single cochain arrow realizing both the augmentation and the prescribed maps
to every ordered intersection, in every degree. -/
@[expose] def Realizes
    (F : ∀ n, (etaleFunctor Y n).obj A ⟶ (siteH J(X) n).obj A)
    (R : ∀ (m : SimplexCategory) (x : Fin (m.len+1) → C.E.I₀) (n : ℕ),
      (etaleFunctor Y n).obj A ⟶ (siteH J(C.space x) n).obj A) : Prop :=
  ∀ (L : L(Y,A)) (I : I(X,A)),
    ∃ φ : (P(L)).obj (op T(Y)) ⟶ (P(I)).obj (op B),
      ∀ n (z : ((P(L)).obj (op T(Y))).homology n),
        C.globalEquiv I n (homologyMap φ n z) =
          F n (terminalEquiv L (etaleSiteTerminalIsTerminal Y) n z) ∧
        ∀ (m : SimplexCategory) (x : Fin (m.len+1) → C.E.I₀),
          C.termEquiv I x n
            (homologyMap ((compareDiagram C A L I φ).app m ≫ C.project I m x) n z) =
          R m x n (terminalEquiv L (etaleSiteTerminalIsTerminal Y) n z)

theorem realizes_of_square
    (F : ∀ n, (etaleFunctor Y n).obj A ⟶ (siteH J(X) n).obj A)
    (R : ∀ (m : SimplexCategory) (x : Fin (m.len+1) → C.E.I₀) (n : ℕ),
      (etaleFunctor Y n).obj A ⟶ (siteH J(C.space x) n).obj A)
    (h : Computes C (Y := Y) A F)
    (e : ∀ m x n, R m x n = F n ≫
      (analyticRestriction C.analytic (C.analytic.of_isOpenImmersion (C.incl x))
        (C.incl x) n).app A) : Realizes C (Y := Y) A F R := by
  intro L I
  obtain ⟨φ,hφ⟩ := h L I
  refine ⟨φ, fun n z => ⟨hφ n z, fun m x => ?_⟩⟩
  rw [compareDiagram_project, hφ, e]
  rfl

end

section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X Y : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of K)}
  (D : SchemeCover s) [Geometry D] (C : Cover D.space) (f : X ⟶ Y) (A : Ab)

/-- Pull back along the algebraic map and then along analytification. -/
theorem computesComparison :
    Computes C (Y := Y) A (fun n => (finiteEtaleMap f n).app A ≫ (algToAn D n).app A) := by
  intro L I
  have := KummerCircle.sheaves_enoughInjectives X.smallEtaleTopology
  let R : L(X,A) := InjectiveResolution.of _
  let t := etaleSiteTerminalIsTerminal X
  obtain ⟨a,ha⟩ := exists_site_pull L R (etaleSiteTerminalIsTerminal Y) t (smallEtaleBaseChange f)
  obtain ⟨b,hb⟩ := exists_site_pull R I t (baseIsTerminal C.analytic) (anEtale D)
  refine ⟨a ≫ b, fun n x => ?_⟩
  dsimp only
  rw [homologyMap_comp, AddCommGrpCat.comp_apply, C.globalEquiv_eq, hb, ha,
    finiteEtaleMap_eq_siteMap, algToAn_def D n t]
  rfl

end

namespace Atlas
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
local notation "Base(" N ")" => Spec (CommRingCat.of (Localization.Away ((N : ℕ+) : ℤ)))
variable {N : ℕ+} {Z : Scheme.{0}} {g : Z ⟶ Base(N)} [IsProper g]
  {p : Nat.Primes} [Fact p.val.Prime] {d : PeriodData N p} (M : Atlas g d) (k : ℕ)
local notation "D" => ModelCover.genericCover (model d g (Atlas.smooth M))
local notation "Coef" => coefficients p k
local notation "H(" x ")" => M.W.affine_meet (Atlas.labels M x)
local notation "R(" x ")" => integralRing g (Atlas.smooth M) H(x)

/-- The algebraic chart pullbacks followed by the finite affinoid comparison. -/
@[expose] def chartMap (m : SimplexCategory) (x : Fin (m.len+1) → M.W.ι) (n : ℕ) :
    (etaleFunctor (padicFiber p g) n).obj Coef ⟶ (siteH J(M.completed.space x) n).obj Coef :=
  (finiteEtaleMap (fibreIso d g).hom n).app Coef ≫
    (finiteEtaleMap (genericChart g d (A := R(x)) (H(x)).fromSpec) n).app Coef ≫
    (finiteEtaleMap (sp (fibrePoint (cyclo d) R(x))) n).app Coef ≫
    (fibreComparison (cyclo d) R(x) n).app Coef

/-- Paper: Complete I.3.5.3.2, p. 103. The lifted comparison induces the completed
square on every ordered intersection, using the same resolution throughout. -/
theorem realizesComparison :
    Realizes M.completed (Y := padicFiber p g) Coef
      (fun n => (finiteEtaleMap (fibreIso d g).hom n).app Coef ≫ (algToAn D n).app Coef)
      (M.chartMap k) := by
  refine realizes_of_square _ _ _ _ (computesComparison D M.completed (fibreIso d g).hom Coef) ?_
  intro m x n
  rw [Category.assoc]
  exact congrArg (fun u => (finiteEtaleMap (fibreIso d g).hom n).app Coef ≫ u)
    (congrArg (fun v => v.app Coef)
      (completed_square g d (A := R(x)) (H(x)).fromSpec M.smooth n))

/-- With the finite component equation used in `finiteMap_square`, the map on
the augmentation is precisely `finiteMap`. -/
theorem realizesFiniteMap
    (he : ∀ n, algToAnEtale D k n = (algToAn D n).app Coef) :
    Realizes M.completed (Y := padicFiber p g) Coef (finiteMap d g M.smooth k)
      (M.chartMap k) := by
  have e : finiteMap d g M.smooth k =
      fun n => (finiteEtaleMap (fibreIso d g).hom n).app Coef ≫ (algToAn D n).app Coef := by
    funext n
    exact congrArg (fun u => (finiteEtaleMap (fibreIso d g).hom n).app Coef ≫ u) (he n)
  rw [e]
  exact M.realizesComparison k

end Atlas
end Masullo.Complete.BettiLattices.FormalGluing.ProperAnalytic
