module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_LineFibre
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineConormal_Completion
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineConormal_Scalars
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison

/-!
# The projective line over the completed primewise base

Complete, Theorem II.3.8.1.2, p. 207. We follow the unit through completion and the
comparison of Theorem II.3.7.1.2. The line over B computed here is second cohomology
of the Adams pullback. Identifying it with an independently constructed inverse
Breuil–Kisin twist requires the prismatic projective bundle theorem with its Chern class.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimeComparison
open Masullo.ADIV.UncompletedSiteCompletion Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.ProjectiveLineTate Masullo.ADIV.PrimeComparison.Prismatic
open Masullo.ADIV.StringCobar Masullo.ADIV.SmallModel
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard projectiveLine_smooth
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  preservesBinaryBiproducts_of_preservesBiproducts LineConormal.extendRaiseShift

universe u

section Scalars

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

private def liftSingle (q : ℤ) :
    (DerivedCategory.singleFunctor _ q).obj (freeOne R) ≅
      (raise R).obj ((DerivedCategory.singleFunctor _ q).obj (ModuleCat.of R R)) :=
  ((ModuleCat.uliftFunctor.{u + 1, u} R).mapDerivedCategorySingleFunctor q).symm.app _

private theorem raise_eq (K : DerivedCategory (ModuleCat.{u} R)) (q : ℤ)
    (x : (DerivedCategory.singleFunctor _ q).obj (ModuleCat.of R R) ⟶ K) :
    raiseClass K q x = (liftSingle q).hom ≫ (raise R).map x := by
  rw [raiseClass_apply]
  unfold singleAlong
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

private theorem raise_bijective (K : DerivedCategory (ModuleCat.{u} R)) (q : ℤ) :
    Function.Bijective (raiseClass K q) := by
  have h := ((liftSingle (R := R) q).homFromEquiv (Z := (raise R).obj K)).symm.bijective.comp
    ((raiseFullyFaithful R).homEquiv (X := (DerivedCategory.singleFunctor _ q).obj
      (ModuleCat.of R R)) (Y := K)).bijective
  exact cast (congrArg Function.Bijective (funext fun x => (raise_eq K q x).symm)) h

private theorem scalar_exists (q : ℤ) : ∃ e : (LineConormal.extendRaise φ).obj
      ((DerivedCategory.singleFunctor _ q).obj (ModuleCat.of R R)) ≅
        (DerivedCategory.singleFunctor _ q).obj (freeOne S),
    (totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction.unit.app ((raise R).obj _) ≫
      (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.map e.hom =
        (liftSingle q).inv ≫ classAlong φ q :=
  (UniversalMap.unit (totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction ((raise R).obj _)).iso
    ((classAlong_universal φ q).iso_comp (liftSingle q).symm)

end Scalars

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "φ" => toCompletedBase (JointCompletion.prism J) p
local notation "ℙ" => projectiveLineMap (A ⧸ AllOrders.Prism.I G)
local notation "D" => RGammaDelta (completedBP p (JointCompletion.normalization J))
  (adamsOver p (JointCompletion.normalization J) (JointCompletion.structureMap J ℙ))
local notation "K" => KpB ℙ N k p J
local notation "T" => LineConormal.extendRaise φ
local notation "α" => adamsAlphaB ℙ N k p J

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The unit on the Adams projective line,
represented by the scalar cochain on all prism tests. -/
def adamsProjectiveUnit : (DerivedCategory.singleFunctor (ModuleCat.{u + 1} B) 0).obj (freeOne B) ⟶ D :=
  totalUnit (replacement (PrismTest.rings (J.structureMap ℙ) J.normalization p)) ≫
    (formerSectionsToTotal (J.structureMap ℙ) J.normalization p).inv

theorem adamsProjectiveUnit_comparison :
    adamsProjectiveUnit N p J ≫ (α).hom = totalUnit (KpAlgebra ℙ N k p J) :=
  (Category.assoc _ _ _).trans (adamsAlphaB_unit ℙ N k p J)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. Extend a class to the marked complex by
the completion map and the scalar adjunction. -/
@[expose] def primeLineClass (q : ℤ) :
    ((DerivedCategory.singleFunctor _ q).obj (ModuleCat.of Â Â) ⟶ lineCohomology N k) →ₛₗ[φ]
      classModule K q :=
  (classExtend φ K q).comp ((classMap (toKpB ℙ N k p J) q).comp (raiseClass _ q))

section Unit

private theorem scalar_base :
    (liftSingle 0).hom ≫ degreeZeroBaseMap J.prism p (baseUnitMap J.prism p) = classAlong φ 0 := by
  have h : (ModuleCat.uliftFunctor.{u + 1, u} Â).map (baseUnitMap J.prism p) =
      freeAlong φ := by
    refine freeOne_ext ?_
    exact (congrArg ULift.up (map_one φ)).trans (freeAlong_gen φ).symm
  unfold degreeZeroBaseMap
  refine (liftSingle (R := Â) 0).hom_inv_id_assoc _ |>.trans ?_
  rw [h]
  rfl

private theorem completed_unit_map :
    (raise Â).map (completedUnit ℙ N k) ≫ toKpB ℙ N k p J =
      degreeZeroBaseMap J.prism p (baseUnitMap J.prism p) ≫
        (restrictBase J.prism p).map (totalUnit (KpAlgebra ℙ N k p J)) := by
  erw [← KpUnderlying_unit, toKpB, ← Category.assoc, ← Functor.map_comp]
  exact congrArg (fun g => (raise Â).map g ≫ (KpUnderlying ℙ N k p J).hom)
    (Category.assoc _ _ _)

end Unit

/-- The completed global unit gives the actual marked unit. -/
theorem primeLineClass_unit :
    primeLineClass N k p J 0 (completedUnit ℙ N k) = totalUnit (KpAlgebra ℙ N k p J) := by
  apply (classAlong_universal φ 0 K).injective
  refine (classExtend_spec φ K 0 _).trans ?_
  change raiseClass _ 0 (completedUnit ℙ N k) ≫ toKpB ℙ N k p J =
    classAlong φ 0 ≫ (restrictBase J.prism p).map _
  erw [raise_eq, Category.assoc, completed_unit_map, ← Category.assoc, scalar_base]
  rfl

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. Derived scalar extension of the global
projective line comparison over B, before reduction modulo the prism ideal. -/
def primeLineIso (hc : G.IsICrystalline) : (T).obj (lineCohomology N k) ≅ D :=
  have hi : IsIso (LineConormal.baseMap ℙ N k p J) := LineConormal.line_baseMap_isIso N k p J hc
  @asIso _ _ _ _ (LineConormal.baseMap ℙ N k p J) hi ≪≫ (α).symm

/-- The degree-q scalar comparison normalized on the single free generator. -/
def primeScalarIso (q : ℤ) : (T).obj ((DerivedCategory.singleFunctor _ q).obj (ModuleCat.of Â Â)) ≅
    (DerivedCategory.singleFunctor _ q).obj (freeOne B) :=
  (scalar_exists φ q).choose

/-- Completion of a class is derived base change followed by the marked comparison. -/
theorem primeLineClass_spec (q : ℤ)
    (x : (DerivedCategory.singleFunctor _ q).obj (ModuleCat.of Â Â) ⟶ lineCohomology N k) :
    (primeScalarIso N p J q).hom ≫ primeLineClass N k p J q x =
      (T).map x ≫ LineConormal.baseMap ℙ N k p J := by
  let F := totalDerivedExtensionScalars.{u, u, u + 1} φ
  let V := (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory
  have hs := (scalar_exists φ q).choose_spec
  have hx : classAlong φ q ≫ V.map (primeLineClass N k p J q x) =
      raiseClass _ q x ≫ toKpB ℙ N k p J := classExtend_spec φ K q _
  have hn := F.adjunction.unit.naturality ((raise Â).map x)
  apply (UniversalMap.unit F.adjunction ((raise Â).obj _)).ext
  change F.adjunction.unit.app _ ≫ V.map _ = F.adjunction.unit.app _ ≫ V.map _
  erw [raise_eq, Category.assoc (liftSingle (R := Â) q).hom] at hx
  erw [V.map_comp, V.map_comp, ← Category.assoc, hs, Category.assoc, hx,
    (liftSingle (R := Â) q).inv_hom_id_assoc, ← reassoc_of% hn, LineConormal.baseMap_unit]
  rfl

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The base change square for the two units. -/
theorem primeLineIso_unit (hc : G.IsICrystalline) :
    (primeScalarIso N p J 0).hom ≫ adamsProjectiveUnit N p J =
      (T).map (completedUnit ℙ N k) ≫ (primeLineIso N k p J hc).hom := by
  refine Eq.trans ?_ (Category.assoc ((T).map (completedUnit ℙ N k)) (LineConormal.baseMap ℙ N k p J) (α).inv)
  have h := primeLineClass_spec N k p J 0 (completedUnit ℙ N k)
  rw [primeLineClass_unit] at h
  have hu := adamsProjectiveUnit_comparison N k p J
  exact (congrArg (_ ≫ ·) ((Iso.comp_inv_eq (α)).mpr hu.symm).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (α).inv) h))

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The reduced prismatic cohomology of
the Adams line is the base change of the cofibre of the global unit. -/
theorem primeUnit_distinguished (hc : G.IsICrystalline) :
    Triangle.mk (adamsProjectiveUnit N p J)
      ((primeLineIso N k p J hc).inv ≫ (T).map (toUnitCofiber N k))
      ((T).map (unitCofiberBoundary N k) ≫ ((T).commShiftIso (1 : ℤ)).hom.app _ ≫
        (primeScalarIso N p J 0).hom⟦(1 : ℤ)⟧') ∈ distTriang (DerivedCategory (ModuleCat.{u + 1} B)) := by
  have := LineConormal.extendRaise_triangulated φ
  refine isomorphic_distinguished _ ((T).map_distinguished _ (unitCofiber_distinguished N k)) _
    (Triangle.isoMk _ _ (primeScalarIso N p J 0).symm (primeLineIso N k p J hc).symm
      (Iso.refl _) ?_ ?_ ?_)
  · change adamsProjectiveUnit N p J ≫ (primeLineIso N k p J hc).inv =
      (primeScalarIso N p J 0).inv ≫ (T).map (completedUnit ℙ N k)
    erw [Iso.comp_inv_eq, Category.assoc, ← primeLineIso_unit, Iso.inv_hom_id_assoc]
  · exact Category.comp_id _
  · change ((T).map (unitCofiberBoundary N k) ≫ ((T).commShiftIso (1 : ℤ)).hom.app _ ≫
        (primeScalarIso N p J 0).hom⟦(1 : ℤ)⟧') ≫ (primeScalarIso N p J 0).inv⟦(1 : ℤ)⟧' =
      𝟙 _ ≫ (T).map (unitCofiberBoundary N k) ≫ ((T).commShiftIso (1 : ℤ)).hom.app _
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.id_comp _).symm

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. After the shift by two the cofibre
is concentrated in degree zero. -/
theorem primeInverse_concentrated (hc : G.IsICrystalline) :
    ((T).obj (inverseTate N k)).IsGE 0 ∧ ((T).obj (inverseTate N k)).IsLE 0 := by
  obtain ⟨-, e, -⟩ := exists_inverseTate_generator N k hc
  let i := (primeScalarIso N p J 0).symm ≪≫ (T).mapIso e
  exact ⟨DerivedCategory.TStructure.t.isGE_of_iso i 0, DerivedCategory.TStructure.t.isLE_of_iso i 0⟩

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The arrow to the cofibre followed by
the shift identifies second cohomology with the module of the shifted cofibre. -/
def primeSecondCofiber (hc : G.IsICrystalline) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} B) 2).obj D ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} B) 0).obj
      ((T).obj (inverseTate N k)) :=
  have := (LineConormal.isIso_toCofiber φ (unitCofiber_distinguished N k)).2.2
  (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} B) 2).mapIso (primeLineIso N k p J hc).symm ≪≫
    @asIso _ _ _ _ ((LineConormal.reducedHomology φ 2).map (toUnitCofiber N k)) this ≪≫
    (((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} B) 0).shiftIso 2 0 2
      (by norm_num)).app ((T).obj (unitCofiber N k))).symm ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} B) 0).mapIso
      (((T).commShiftIso (2 : ℤ)).app (unitCofiber N k)).symm

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The derived base change of the
shifted unit cofibre is the second prismatic cohomology module in degree zero. -/
def primeInverseIso (hc : G.IsICrystalline) :
    (T).obj (inverseTate N k) ≅ (DerivedCategory.singleFunctor _ 0).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} B) 2).obj D) :=
  LineConormal.singleAt _ 0 (primeInverse_concentrated N k p J hc).1
    (primeInverse_concentrated N k p J hc).2 ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso (primeSecondCofiber N k p J hc).symm

theorem primeInverseIso_homology (hc : G.IsICrystalline) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} B) 0).map (primeInverseIso N k p J hc).hom ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app _ =
        (primeSecondCofiber N k p J hc).inv := by
  have h := LineConormal.singleAt_homology ((T).obj (inverseTate N k)) 0
    (primeInverse_concentrated N k p J hc).1 (primeInverse_concentrated N k p J hc).2
  have n := (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u + 1} B) 0).hom.naturality
    (primeSecondCofiber N k p J hc).inv
  refine (congrArg (· ≫ _) ((DerivedCategory.homologyFunctor
    (ModuleCat.{u + 1} B) 0).map_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) n).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) h).trans (Category.id_comp _)

/-- A splitting by a class of degree two and the completed unit gives a splitting
by its image and the marked unit. -/
theorem primeLine_split (hc : G.IsICrystalline) {x : inverseTateLine N k}
    (h : JointlyUniversal (fun _ => True) (completedUnit ℙ N k) (inverseTateClass N k x)) :
    JointlyUniversal (fun _ => True) (totalUnit (KpAlgebra ℙ N k p J))
      (X' := (DerivedCategory.singleFunctor _ 2).obj (freeOne B))
      (primeLineClass N k p J 2 (inverseTateClass N k x)) := by
  let F := totalDerivedExtensionScalars.{u, u, u + 1} φ
  have hi : IsIso (LineConormal.baseMap ℙ N k p J) := LineConormal.line_baseMap_isIso N k p J hc
  have hu : UniversalMap (restrictBase J.prism p) (toKpB ℙ N k p J) := by
    have ht := (UniversalMap.unit F.adjunction ((raise Â).obj (lineCohomology N k))).comp_iso
      (@asIso _ _ _ _ (LineConormal.baseMap ℙ N k p J) hi)
    rw [show toKpB ℙ N k p J = _ from (LineConormal.baseMap_unit ℙ N k p J).symm]
    exact ht
  rw [← primeLineClass_unit]
  exact (raiseClass_split h).transfer (restrictBase J.prism p) _
    (τ := toKpB ℙ N k p J) (s := classAlong φ 0) (s' := classAlong φ 2)
    (fun E _ => hu E) (fun E _ => classAlong_universal φ 0 E)
    (fun E _ => classAlong_universal φ 2 E)
    (classExtend_spec φ K 0 _) (classExtend_spec φ K 2 _)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The second cohomology of the Adams
projective line in the universe of the original scheme. -/
@[expose] def adamsSecond : ModuleCat.{u} B :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} B) 2).obj (RGammaDeltaSmall ℙ N p J)

/-- Comparison with the cohomology of the flat site in the larger universe. -/
def adamsSecondSite : adamsSecond N p J ≃ₗ[B] (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} B) 2).obj D :=
  (ringClassEquiv (RGammaDeltaSmall ℙ N p J) 2).symm.trans
    ((LinearEquiv.ofBijective _ (raise_bijective (RGammaDeltaSmall ℙ N p J) 2)).trans
      ((classEquiv _ 2).trans ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} B) 2).mapIso (raiseRGammaDelta ℙ N p J)).toLinearEquiv))

/-- The degree-two class on the marked charts corresponding to an Adams class. -/
def adamsSecondMarked : adamsSecond N p J ≃ₗ[B] classModule K 2 :=
  (adamsSecondSite N p J).trans (((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} B) 2).mapIso (α)).toLinearEquiv.trans (classEquiv K 2).symm)

theorem adamsSecondMarked_spec (y : adamsSecond N p J) :
    classEquiv K 2 (adamsSecondMarked N k p J y) =
      ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} B) 2).map (α).hom).hom
        (adamsSecondSite N p J y) :=
  (classEquiv K 2).apply_symm_apply _

/-- The semilinear map on global degree-two classes induced by primewise completion. -/
def toAdamsSecond : inverseTateLine N k →ₛₗ[φ] adamsSecond N p J :=
  (adamsSecondMarked N k p J).symm.toLinearMap.comp
    ((primeLineClass N k p J 2).comp (inverseTateClass N k).toLinearMap)

theorem toAdamsSecond_marked (x : inverseTateLine N k) :
    adamsSecondMarked N k p J (toAdamsSecond N k p J x) =
      primeLineClass N k p J 2 (inverseTateClass N k x) :=
  (adamsSecondMarked N k p J).apply_symm_apply _

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The projective cohomology comparison
in weight minus one. The generating class is used only to prove bijectivity. -/
def inverseTateAdams (hc : G.IsICrystalline) :
    extendLine B (inverseTateLine N k) ≃ₗ[B] adamsSecond N p J :=
  LinearEquiv.ofBijective (semilinearLift (R := Â) (S := B) (M := inverseTateLine N k)
    (show φ = algebraMap Â B from rfl) (toAdamsSecond N k p J)) (by
      obtain ⟨x, hx, h⟩ := exists_split_generator N k hc
      refine semilinearLift_bijective _ _ hx ?_
      refine (Function.Bijective.of_comp_iff' (adamsSecondMarked N k p J).bijective _).mp ?_
      refine cast (congrArg Function.Bijective (funext fun b => ?_)) (class_basis (primeLine_split N k p J hc h))
      exact ((map_smul (adamsSecondMarked N k p J) b _).trans
        (congrArg (b • ·) (toAdamsSecond_marked N k p J x))).symm)

theorem inverseTateAdams_tmul (hc : G.IsICrystalline) (b : B) (x : inverseTateLine N k) :
    inverseTateAdams N k p J hc (b ⊗ₜ[Â] x) = b • toAdamsSecond N k p J x :=
  semilinearLift_tmul (show φ = algebraMap Â B from rfl) (toAdamsSecond N k p J) b x

theorem adamsSecond_invertible (hc : G.IsICrystalline) :
    Module.Invertible B (adamsSecond N p J) :=
  let k := AllOrders.Choice.primePower
  have := inverseTateLine_invertible N k hc
  have : Module.Invertible B (extendLine B (inverseTateLine N k)) :=
    inferInstanceAs (Module.Invertible B (B ⊗[Â] inverseTateLine N k))
  .congr (inverseTateAdams N k p J hc)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. The signed powers of the dual of
second projective cohomology. -/
def tateAdams (hc : G.IsICrystalline) (n : ℤ) :
    B ⊗[Â] tatePower N k n ≃ₗ[B] linePower (dualLine (adamsSecond N p J)) n :=
  have := inverseTateLine_invertible N k hc
  have := adamsSecond_invertible N p J hc
  reducePower ((inverseTateAdams N k p J hc).trans (dualPowerNegOne (adamsSecond N p J)).symm) n

local notation "Λ" => dualLine (adamsSecond N p J)

theorem tateAdams_zero (hc : G.IsICrystalline) (b : B) (a : Â) :
    tateAdams N k p J hc 0 (b ⊗ₜ[Â] tatePowerZero.symm a) = (linePowerZero Λ).symm (φ a * b) :=
  have := inverseTateLine_invertible N k hc
  have := adamsSecond_invertible N p J hc
  (reducePower_zero ((inverseTateAdams N k p J hc).trans (dualPowerNegOne (adamsSecond N p J)).symm)
    b a).trans (congrArg (linePowerZero Λ).symm (Algebra.smul_def a b))

theorem tateAdams_negOne (hc : G.IsICrystalline) (b : B) (x : tatePower N k (-1)) :
    haveI := adamsSecond_invertible N p J hc
    dualPowerNegOne (adamsSecond N p J) (tateAdams N k p J hc (-1) (b ⊗ₜ[Â] x)) =
      b • toAdamsSecond N k p J (tatePowerNegOne hc x) := by
  have := inverseTateLine_invertible N k hc
  have := adamsSecond_invertible N p J hc
  let e := dualPowerNegOne (adamsSecond N p J)
  exact (congrArg e (reducePower_negOne ((inverseTateAdams N k p J hc).trans e.symm) b x)).trans
    ((e.apply_symm_apply _).trans (inverseTateAdams_tmul N k p J hc b _))

theorem tateAdams_mul (hc : G.IsICrystalline) (m n : ℤ) (b : B) (x : tatePower N k m)
    (y : tatePower N k n) :
    haveI := adamsSecond_invertible N p J hc
    tateAdams N k p J hc (m + n) (b ⊗ₜ[Â] tateMul hc m n (x ⊗ₜ y)) =
      lineMul Λ m n (tateAdams N k p J hc m (b ⊗ₜ[Â] x) ⊗ₜ tateAdams N k p J hc n (1 ⊗ₜ[Â] y)) :=
  have := inverseTateLine_invertible N k hc
  have := adamsSecond_invertible N p J hc
  reducePower_mul ((inverseTateAdams N k p J hc).trans (dualPowerNegOne (adamsSecond N p J)).symm)
    n b x y

theorem tateAdams_cast (hc : G.IsICrystalline) {m n : ℤ} (h : m = n) (b : B)
    (x : tatePower N k m) :
    tateAdams N k p J hc n (b ⊗ₜ[Â] tatePowerCast h x) =
      linePowerCast Λ h (tateAdams N k p J hc m (b ⊗ₜ[Â] x)) :=
  have := inverseTateLine_invertible N k hc
  have := adamsSecond_invertible N p J hc
  reducePower_cast ((inverseTateAdams N k p J hc).trans (dualPowerNegOne (adamsSecond N p J)).symm)
    h b x

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207. Duality of opposite powers over B. -/
theorem tateAdams_pairing (hc : G.IsICrystalline) (n : ℤ) (b : B) (x : tatePower N k (-n))
    (y : tatePower N k n) :
    haveI := adamsSecond_invertible N p J hc
    linePairing Λ n (tateAdams N k p J hc (-n) (b ⊗ₜ[Â] x) ⊗ₜ
        tateAdams N k p J hc n (1 ⊗ₜ[Â] y)) = φ (tatePairing hc n (x ⊗ₜ y)) * b := by
  have := adamsSecond_invertible N p J hc
  rw [linePairing_apply, ← tateAdams_mul, ← tateAdams_cast, tatePairing_apply]
  refine (congrArg (linePowerZero Λ) ((congrArg (fun z => tateAdams N k p J hc 0 (b ⊗ₜ[Â] z))
    (tatePowerZero.symm_apply_apply _).symm).trans (tateAdams_zero N k p J hc b _))).trans ?_
  exact (linePowerZero Λ).apply_symm_apply _

end Masullo.ADIV.TateTwist
