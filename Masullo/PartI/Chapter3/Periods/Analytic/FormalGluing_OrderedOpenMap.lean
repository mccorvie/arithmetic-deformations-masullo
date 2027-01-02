module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OrderedCochains_Maps
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AffinoidCarry_Open
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CycleNormalization
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CycleNormalization_Source
import StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.BigSiteSheafCohomology
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The ordered comparison on a completed open

Paper: Complete I.3.5.3.2–3, pp. 103–104. Use the free sheaf on the open
to evaluate the ambient resolution. Restriction to the chart factors through
the slice. We read the resolution by Yoneda splicing before restricting Ext,
so the sign convention of unshifted resolution cocycles is unnecessary.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.OrderedOpenMap
open CategoryTheory Limits Abelian Opposite HomologicalComplex Stacks.ConstantSheaf
open TauCeti AdicSpace Huber
open AlgebraicGeometry (Scheme Spec)
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite
open ShiftedResolution KummerCircle AffinoidCarry OrderedCochains
open Masullo.ADIV.Interpolation.NearbyCycles.Descent Generic
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard sheaves_enoughInjectives
  specFunctionsChart_continuous specFunctionsChart_cocontinuous
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : Ab₁)
local notation "Zm(" m ")" => (AddCommGrpCat.of (ULift (ZMod m)) : Ab₁)
local notation "An(" Y ")" => AnalyticEtale.topology Y
local notation "BigAb" => Sheaf (Scheme.etaleTopology : GrothendieckTopology (Scheme : Type 1)) Ab₁
local notation "P(" J ")" => Support.sect (Support.shifted (InjectiveResolution.cocomplex J))

section Slice
open AnalyticEtale
variable {Y W : AdicSpace.{0}}
local notation "U(" hY "," j ")" => ProperAnalytic.obj hY j
local notation "G(" hY "," j ")" => specFunctionsChart hY j

private def slice (hY : Y.IsLocallyNoetherianAnalytic)
    (j : W ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom] : AnalyticEtale W ⥤ Over U(hY,j) where
  obj V := Over.mk (homMk («U» := (G(hY,j)).obj V) V.π rfl)
  map f := Over.homMk ((G(hY,j)).map f) ((toAdic Y).map_injective (by
    rw [Functor.map_comp]
    exact AnalyticEtale.w f))
  map_id V := Over.OverMorphism.ext ((G(hY,j)).map_id V)
  map_comp f g := Over.OverMorphism.ext ((G(hY,j)).map_comp f g)

private theorem sliceEquivalence (hY : Y.IsLocallyNoetherianAnalytic)
    (j : W ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom] : (slice hY j).IsEquivalence := by
  let a : (slice hY j).FullyFaithful := {
    preimage := fun f => homMk ((toAdic Y).map f.left)
      (((toAdic Y).map_comp _ _).symm.trans (congrArg (toAdic Y).map (Over.w f)))
    map_preimage := fun _ => Over.OverMorphism.ext ((toAdic Y).map_injective rfl)
    preimage_map := fun _ => (toAdic W).map_injective rfl }
  refine ⟨a.faithful, a.full, ⟨fun V => ?_⟩⟩
  let T := AnalyticEtale.mk ((toAdic Y).map V.hom) (etale_map hY V.hom)
  refine ⟨T, ⟨Over.isoMk ?_ ((toAdic Y).map_injective ?_)⟩⟩
  · exact {
      hom := homMk (𝟙 _) ((Category.id_comp _).trans (AnalyticEtale.w V.hom).symm)
      inv := homMk (𝟙 _) ((Category.id_comp _).trans (AnalyticEtale.w V.hom))
      hom_inv_id := (toAdic Y).map_injective (Category.id_comp _)
      inv_hom_id := (toAdic Y).map_injective (Category.id_comp _) }
  · exact Category.id_comp _

private theorem chartInjectives (hY : Y.IsLocallyNoetherianAnalytic)
    (j : W ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom] :
    (siteRestrict An(W) An(Y) G(hY,j)).PreservesInjectiveObjects := by
  have := finiteLimits (hY.of_isOpenImmersion j)
  have := sliceEquivalence hY j
  have : PreservesLimitsOfShape WalkingCospan G(hY,j) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan (slice hY j ⋙ Over.forget U(hY,j)))
  have : PreservesLimitsOfShape WalkingParallelPair G(hY,j) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingParallelPair (slice hY j ⋙ Over.forget U(hY,j)))
  exact @Stacks.Cohomology.BiggerSite.preservesInjectiveObjects_sheafPushforwardContinuous.{1}
    _ _ _ _ An(W) An(Y) G(hY,j) inferInstance (inferInstanceAs (HasSheafify An(W) Ab₁))
    (inferInstanceAs (HasSheafify An(Y) Ab₁)) inferInstance inferInstance inferInstance
    inferInstance (fun P => inferInstanceAs ((G(hY,j)).op.HasPointwiseLeftKanExtension P))

end Slice

section Free
variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
  (L : GrothendieckTopology B) (K : GrothendieckTopology C)
  (i : B ⥤ C) [i.IsContinuous L K] [i.IsCocontinuous L K] {V : B}
local notation "R" => siteRestrict L K i
local notation "T" => i.obj V

/-- The free section regarded as a map on the chart. -/
@[expose] def generator (v : IsTerminal V) :
    (constantSheaf L Ab₁).obj ℤ₁ ⟶ (R).obj (freeOn K T) :=
  ((constantSheafAdj L Ab₁ v).homEquiv _ _).symm (freeSection K T)

private theorem generator_app (v : IsTerminal V) {M : Sheaf K Ab₁} (f : freeOn K T ⟶ M) :
    (constantSheafAdj L Ab₁ v).homEquiv _ _ (generator L K i v ≫ (R).map f) =
      freeSection K T ≫ f.hom.app (op T) := by
  rw [Adjunction.homEquiv_naturality_right, generator]
  exact congrArg (· ≫ f.hom.app (op T)) (((constantSheafAdj L Ab₁ v).homEquiv ℤ₁
    ((R).obj (freeOn K T))).apply_symm_apply (freeSection K T))

private theorem generator_bijective (v : IsTerminal V) (M : Sheaf K Ab₁) :
    Function.Bijective fun f : freeOn K T ⟶ M => generator L K i v ≫ (R).map f := by
  apply (((constantSheafAdj L Ab₁ v).homEquiv ℤ₁ ((R).obj M)).bijective.of_comp_iff' _).mp
  exact (congrArg Function.Bijective (funext (generator_app L K i v (M := M)))).mpr
    (freeSection_bijective K T M)

/-- Represent evaluation by the free sheaf on the given object. -/
@[expose] def freeEvaluation (U : C) :
    Evaluation (sheafToPresheaf K Ab₁ ⋙ (evaluation _ _).obj (op U)) (freeOn K U) where
  ev M := (AddEquiv.ofBijective
    (show (freeOn K U ⟶ M) →+ (ℤ₁ ⟶ M.obj.obj (op U)) from
      { toFun := fun f => freeSection K U ≫ f.hom.app (op U)
        map_zero' := comp_zero
        map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _ })
    (freeSection_bijective K U M)).trans (AddCommGrpCat.uliftZMultiplesAddEquiv _)
  natural _ _ := rfl

end Free

section Open
variable {Y W : AdicSpace.{0}}
local notation "G(" hY "," j ")" => specFunctionsChart hY j
local notation "V₀(" hY "," j ")" => AnalyticEtale.base (IsLocallyNoetherianAnalytic.of_isOpenImmersion j hY)
local notation "v₀(" hY "," j ")" => AnalyticEtale.baseIsTerminal (IsLocallyNoetherianAnalytic.of_isOpenImmersion j hY)
local notation "U₀(" hY "," j ")" => Functor.obj G(hY,j) V₀(hY,j)
local notation "R(" hY "," j ")" => siteRestrict An(W) An(Y) G(hY,j)
local notation "δ(" hY "," j ")" => constantRestrict An(W) An(Y) G(hY,j)
local notation "s₀(" hY "," j ")" => generator An(W) An(Y) G(hY,j) v₀(hY,j)

/-- Present the open by postcomposing the identity chart. -/
@[expose] def atBase (hY : Y.IsLocallyNoetherianAnalytic)
    (j : W ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom] : ProperAnalytic.obj hY j ≅ U₀(hY,j) where
  hom := AnalyticEtale.homMk (𝟙 _) ((Category.id_comp _).trans (Category.id_comp _))
  inv := AnalyticEtale.homMk (𝟙 _) rfl
  hom_inv_id := (AnalyticEtale.toAdic Y).map_injective (Category.id_comp _)
  inv_hom_id := (AnalyticEtale.toAdic Y).map_injective (Category.id_comp _)

variable {m : ℕ}

local instance atLimits {X : AdicSpace.{0}} (U : AnalyticEtale X) :
    PreservesFiniteLimits (atAnalytic U) := by
  unfold atAnalytic
  infer_instance

private def atBaseEquiv (hY : Y.IsLocallyNoetherianAnalytic)
    (j : W ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom]
    (J : InjectiveResolution (analyticConstant Y m)) (n : ℕ) :
    ((P(J)).obj (op U₀(hY,j))).homology (n+1) ≃+ Sheaf.H.{2} (analyticConstant W m) n :=
  (resolutionEquiv (atAnalytic U₀(hY,j)) (freeEvaluation An(Y) U₀(hY,j)) J n).trans
    (AddEquiv.ofBijective _ (along_bijective.{2} R(hY,j) (chartInjectives hY j) s₀(hY,j)
      ((δ(hY,j)).inv.app Zm(m)) (generator_bijective An(W) An(Y) G(hY,j) v₀(hY,j)) n))

/-- Paper: Complete I.3.5.3.2, p. 103. The shifted open equivalence in the
Yoneda normalization of the ambient resolution, for any presentation of the open. -/
def openEquiv (hY : Y.IsLocallyNoetherianAnalytic)
    (j : W ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom]
    (J : InjectiveResolution (analyticConstant Y m)) {V : AnalyticEtale Y} (e : V ≅ ProperAnalytic.obj hY j) (n : ℕ) :
    ((P(J)).obj (op V)).homology (n+1) ≃+ Sheaf.H.{2} (analyticConstant W m) n :=
  (homologyMapIso ((P(J)).mapIso (e ≪≫ atBase hY j).symm.op) (n+1)).addCommGroupIsoToAddEquiv.trans
    (atBaseEquiv hY j J n)

/-- Read the open class by evaluating on the free sheaf and applying exact
restriction, including the constant coefficient identification. -/
theorem openEquiv_apply (hY : Y.IsLocallyNoetherianAnalytic)
    (j : W ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom]
    (J : InjectiveResolution (analyticConstant Y m)) {V : AnalyticEtale Y} (e : V ≅ ProperAnalytic.obj hY j) (n : ℕ)
    (x : ((P(J)).obj (op V)).homology (n+1)) :
    openEquiv hY j J e n x = along.{2} R(hY,j) s₀(hY,j) ((δ(hY,j)).inv.app Zm(m)) n
      (resolutionEquiv (atAnalytic U₀(hY,j)) (freeEvaluation An(Y) U₀(hY,j)) J n
        (homologyMap ((P(J)).map (e ≪≫ atBase hY j).inv.op) (n+1) x)) := by rfl

/-- Change from the unshifted cocycle coordinates of the slice to Yoneda
coordinates by recovering the shifted class and reading its spliced extension. -/
@[expose] def yonedaChange (hY : Y.IsLocallyNoetherianAnalytic)
    (j : W ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom]
    (J : InjectiveResolution (analyticConstant Y m)) {V : AnalyticEtale Y} (e : V ≅ ProperAnalytic.obj hY j) (n : ℕ) :
    Sheaf.H.{2} (analyticConstant W m) n ≃+ Sheaf.H.{2} (analyticConstant W m) n :=
  (shiftedOpenEquiv J hY j e n).symm.trans (openEquiv hY j J e n)

theorem yonedaChange_apply (hY : Y.IsLocallyNoetherianAnalytic)
    (j : W ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom]
    (J : InjectiveResolution (analyticConstant Y m)) {V : AnalyticEtale Y} (e : V ≅ ProperAnalytic.obj hY j) (n : ℕ)
    (x : ((P(J)).obj (op V)).homology (n+1)) :
    yonedaChange hY j J e n (shiftedOpenEquiv J hY j e n x) = openEquiv hY j J e n x :=
  congrArg (openEquiv hY j J e n) ((shiftedOpenEquiv J hY j e n).symm_apply_apply x)

end Open

section Source
variable (m : ℕ) [NeZero m] (X : Scheme.{0}) (n : ℕ)
local notation "src" => cyclesRepresentative m X n

private theorem sourceKernel : (src).hom.ker =
    (sectionClass.{2} (smallUnit m) n X (big_onlyFirst m)).ker := by
  refine Eq.trans ?_ (smallUnit_kernel m X n)
  let e := (TorsionTotal.part m _).mapIso (valueIso integers.cocomplex (op X))
  let a := (homologyMapIso e (n+1)).addCommGroupIsoToAddEquiv.symm
  ext z
  exact map_eq_zero_iff a a.injective

private def descend {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (p : A →+ B) (q : A →+ C) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (h : p.ker = q.ker) : B ≃+ C :=
  (QuotientAddGroup.quotientKerEquivOfSurjective p hp).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq h).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective q hq))

private theorem descend_apply {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (p : A →+ B) (q : A →+ C) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (h : p.ker = q.ker) (z : A) : descend p q hp hq h (p z) = q z := by
  have e : (QuotientAddGroup.quotientKerEquivOfSurjective p hp).symm (p z) =
      QuotientAddGroup.mk z := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  exact (congrArg (fun y => (QuotientAddGroup.quotientKerEquivOfSurjective q hq)
    (QuotientAddGroup.quotientAddEquivOfEq h y)) e).trans rfl

/-- Paper: Complete I.3.5.3.2, p. 103. Algebraic classes in the normalization
given by reduction of the big integral resolution. -/
def sourceEquiv : ((ProperPunctured.sections m).obj (op X)).homology (n+1) ≃+
    Sheaf.H.{2} ((constantSheaf X.smallEtaleTopology Ab₁).obj Zm(m)) n :=
  descend (src).hom (sectionClass.{2} (smallUnit m) n X (big_onlyFirst m)) (cyclesRepresentative_surjective m X n)
    (smallUnit_surjective m X n) (sourceKernel m X n)

theorem sourceEquiv_apply (z : (atScheme (op X)).obj ((big m).cycles (n+1))) :
    sourceEquiv m X n (src z) = (sectionClass.{2} (smallUnit m) n X (big_onlyFirst m)) z :=
  descend_apply (src).hom (sectionClass.{2} (smallUnit m) n X (big_onlyFirst m)) (cyclesRepresentative_surjective m X n)
    (smallUnit_surjective m X n) (sourceKernel m X n) z

private theorem sourceCoeff :
    inv (fromConstant X _ Zm(m) (smallUnit m X)) =
      (restrictSmall X).map (bigFirst m).hom ≫ (smallConstant X Zm(m)).inv := by
  have h : fromConstant X _ Zm(m) (smallUnit m X) =
      ((smallConstant X Zm(m)) ≪≫ (restrictSmall X).mapIso (bigFirst m).symm).hom :=
    (fromConstant_comp _ _ (bigFirst m).inv).symm
  apply IsIso.inv_eq_of_hom_inv_id
  rw [h]
  exact ((smallConstant X Zm(m)) ≪≫ (restrictSmall X).mapIso (bigFirst m).symm).hom_inv_id

end Source

section Transport
variable {Y W : AdicSpace.{0}}
  [(specFunctions Y).IsCocontinuous (AnalyticEtale.topology Y) Scheme.etaleTopology]
  [(specFunctions W).IsCocontinuous (AnalyticEtale.topology W) Scheme.etaleTopology]
local notation "G(" hY "," j ")" => specFunctionsChart hY j
local notation "R(" hY "," j ")" => siteRestrict An(W) An(Y) G(hY,j)
local notation "δ(" hY "," j ")" => constantRestrict An(W) An(Y) G(hY,j)
local notation "r(" hY "," j ")" => specFunctionsRestrict j hY
local notation "F" => specFunctionsPullback Y
local notation "L" => specFunctionsPullback W

private theorem coefficient_square (hY : Y.IsLocallyNoetherianAnalytic)
    (j : W ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom] (A : Ab₁) :
    (δ(hY,j)).hom.app A ≫ (R(hY,j)).map ((specFunctionsConstant Y).hom.app A) =
      (specFunctionsConstant W).hom.app A ≫ (r(hY,j)).hom.app _ := by
  refine constantSheaf_hom_ext An(W) _ _ fun V => ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (constantRestrict_section An(W) An(Y) G(hY,j) A V)).trans ?_
  refine (specFunctionsConstant_section Y A ((G(hY,j)).obj V)).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) (specFunctionsConstant_section W A V).symm)
  exact (congrArg (_ ≫ ·) (NatTrans.congr_app
    (specFunctionsRestrict_unit j hY ((constantSheaf _ Ab₁).obj A)) (op V)).symm).trans
      (Category.assoc _ _ _).symm

private theorem coefficient_natural (hY : Y.IsLocallyNoetherianAnalytic)
    (j : W ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom] (m : ℕ) [NeZero m] :
    (R(hY,j)).map (coefficientMap m F (coefficient Y m)) ≫ (δ(hY,j)).inv.app Zm(m) =
      (r(hY,j)).inv.app _ ≫ coefficientMap m L (coefficient W m) := by
  have h : (δ(hY,j)).app Zm(m) ≪≫ (R(hY,j)).mapIso ((specFunctionsConstant Y).app Zm(m)) =
      (specFunctionsConstant W).app Zm(m) ≪≫ (r(hY,j)).app _ := Iso.ext (coefficient_square hY j _)
  have a : (R(hY,j)).map (coefficient Y m).hom ≫ (δ(hY,j)).inv.app Zm(m) =
      (r(hY,j)).inv.app _ ≫ (coefficient W m).hom := congrArg Iso.inv h
  erw [coefficientMap, coefficientMap, Functor.map_comp, Category.assoc, a, ← Category.assoc]
  exact (congrArg (· ≫ _) ((r(hY,j)).inv.naturality (bigFirst m).hom)).trans (Category.assoc _ _ _)

end Transport

section Chart
attribute [local instance] atLimits
variable {Y : AdicSpace.{0}} (D : Test)
  [(specFunctions Y).IsCocontinuous (AnalyticEtale.topology Y) Scheme.etaleTopology]
local notation "X" => Spec (CommRingCat.of D.R)
local notation "G(" hY "," j ")" => specFunctionsChart hY j
local notation "V₀(" hY "," j ")" => AnalyticEtale.base (IsLocallyNoetherianAnalytic.of_isOpenImmersion j hY)
local notation "v₀(" hY "," j ")" => AnalyticEtale.baseIsTerminal (IsLocallyNoetherianAnalytic.of_isOpenImmersion j hY)
local notation "U₀(" hY "," j ")" => Functor.obj G(hY,j) V₀(hY,j)
local notation "R(" hY "," j ")" => siteRestrict An(D.space) An(Y) G(hY,j)
local notation "s₀(" hY "," j ")" => generator An(D.space) An(Y) G(hY,j) v₀(hY,j)
local notation "r(" hY "," j ")" => specFunctionsRestrict j hY
local notation "F" => specFunctionsPullback Y
local notation "L" => specFunctionsPullback D.space
local notation "pt(" hY "," j ")" => Over.hom (Functor.obj (functionSpace D) V₀(hY,j))
local notation "ev(" hY "," j ")" => freeEvaluation An(Y) U₀(hY,j)
local notation "unit(" hY "," j ")" => unitAt U₀(hY,j) pt(hY,j)

private def ambientSection (hY : Y.IsLocallyNoetherianAnalytic)
    (j : D.space ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom] (Z : BigAb) (z : Z.obj.obj (op X)) :
    freeOn An(Y) U₀(hY,j) ⟶ (F).obj Z :=
  ((ev(hY,j)).ev _).symm ((unit(hY,j)).app Z z)

private theorem section_square (hY : Y.IsLocallyNoetherianAnalytic)
    (j : D.space ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom] (Z : BigAb) (z : Z.obj.obj (op X)) :
    s₀(hY,j) ≫ (R(hY,j)).map (ambientSection D hY j Z z) =
      AffinoidCarry.sectionMap An(D.space) (functionSpace D) Z
        ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm z) ≫ (r(hY,j)).hom.app Z := by
  apply ((constantSheafAdj An(D.space) Ab₁ v₀(hY,j)).homEquiv ℤ₁ ((R(hY,j)).obj ((F).obj Z))).injective
  refine (generator_app _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (constantSheafAdj_homEquiv_apply_eq An(D.space) Ab₁ v₀(hY,j) ℤ₁ ((R(hY,j)).obj ((F).obj Z)) _).symm
  refine Eq.trans ?_ (sectionMap_chart hY j V₀(hY,j) Z _).symm
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
  refine (AddEquiv.apply_symm_apply ((ev(hY,j)).ev _) _).trans ?_
  exact congrArg ((unit(hY,j)).app Z) ((AddCommGrpCat.uliftZMultiplesAddEquiv _).apply_symm_apply z).symm

variable {m : ℕ} [NeZero m]
local notation "B" => (big m : CochainComplex BigAb ℕ)
local notation "t(" J ")" => toResolution F m (coefficient Y m) J
local notation "S(" J ")" => Support.shifted (InjectiveResolution.cocomplex J)

private theorem pasteSection {A B₀ C D₀ E : Ab₁} (a : A ⟶ B₀) (b : B₀ ⟶ C)
    (c : C ⟶ D₀) (d : A ⟶ D₀) (e : D₀ ⟶ E) (h : a ≫ b ≫ c = d) :
    a ≫ b ≫ c ≫ e = d ≫ e := by
  rw [← h, Category.assoc, Category.assoc]

/-- The comparison on the entire chart in the coordinates of big sheaf
sections. This also applies to étale objects other than the terminal one. -/
theorem chart_factorization (hY : Y.IsLocallyNoetherianAnalytic)
    (j : D.space ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom]
    (J : InjectiveResolution (analyticConstant Y m)) (U : AnalyticEtale D.space) :
    (sectionsIso m (op X)).hom ≫ evaluateComparison ((G(hY,j)).obj U)
      ((functionSpace D).obj U).hom m J =
    (NatTrans.mapHomologicalComplex
      (unitAt ((G(hY,j)).obj U) ((functionSpace D).obj U).hom) _).app B ≫
        ((atAnalytic ((G(hY,j)).obj U)).mapHomologicalComplex _).map t(J) := by
  apply HomologicalComplex.hom_ext
  intro i
  cases i with
  | zero =>
    have h : IsZero (((P(J)).obj (op ((G(hY,j)).obj U))).X 0) :=
      (atAnalytic ((G(hY,j)).obj U)).map_isZero (isZero_zero (Sheaf An(Y) Ab₁))
    exact h.eq_of_tgt _ _
  | succ n =>
    let Z := (B).X (n+1)
    let z := 𝟙 (Z.obj.obj (op X))
    have a := evaluateComparison_chart hY j U m J n z
    have b := sectionMap_chart hY j U Z z
    let p := ((t(J)).f (n+1)).hom.app (op ((G(hY,j)).obj U))
    refine (Category.id_comp _).symm.trans (a.trans ?_)
    exact (pasteSection _ _ _ _ p b).trans (congrArg (· ≫ p) (Category.id_comp _))

private theorem chart_representative (hY : Y.IsLocallyNoetherianAnalytic)
    (j : D.space ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom]
    (J : InjectiveResolution (analyticConstant Y m)) (n : ℕ) :
    representative m X n ≫ homologyMap (evaluateComparison U₀(hY,j) pt(hY,j) m J) (n+1) =
      (unit(hY,j)).app ((B).cycles (n+1)) ≫ (atAnalytic U₀(hY,j)).map (mapCycle F t(J) (n+1)) ≫
        evalClass (atAnalytic U₀(hY,j)) S(J) (n+1) := by
  erw [representative, Category.assoc, ← homologyMap_comp, chart_factorization D hY j J V₀(hY,j)]
  exact evalClass_natural (atAnalytic U₀(hY,j)) _ (atScheme (op X)) F t(J) unit(hY,j) _

private theorem ambient_carry (hY : Y.IsLocallyNoetherianAnalytic)
    (j : D.space ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom]
    (J : InjectiveResolution (analyticConstant Y m)) (hb : Spliced (shiftClass.{2} (big_onlyFirst.{0} m)))
    (hj : Spliced (shiftClass.{2} (shifted_onlyFirst J))) (n : ℕ)
    (z : (atScheme (op X)).obj ((B).cycles (n+1))) :
    resolutionEquiv (atAnalytic U₀(hY,j)) ev(hY,j) J n (homologyMap
      (evaluateComparison U₀(hY,j) pt(hY,j) m J) (n+1) (representative m X n z)) =
      carry.{2,2} F (shiftClass.{2} (big_onlyFirst m) n)
        (ambientSection D hY j _ z) (coefficientMap m F (coefficient Y m)) := by
  erw [← AddCommGrpCat.comp_apply, chart_representative D hY j J n, AddCommGrpCat.comp_apply,
    AddCommGrpCat.comp_apply, resolutionEquiv_apply, ← normalized_carry m F (coefficient Y m) J _
      (toResolution_homology F m (coefficient Y m) J) hb hj n]
  have h := (ev(hY,j)).natural (ambientSection D hY j _ z) (mapCycle F t(J) (n+1))
  unfold ambientSection at h ⊢
  erw [AddEquiv.apply_symm_apply] at h
  erw [← h, AddEquiv.symm_apply_apply]

variable [(specFunctions D.space).IsCocontinuous (AnalyticEtale.topology D.space)
  Scheme.etaleTopology]

private theorem base_carry (hY : Y.IsLocallyNoetherianAnalytic)
    (j : D.space ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom]
    (J : InjectiveResolution (analyticConstant Y m)) (hb : Spliced (shiftClass.{2} (big_onlyFirst.{0} m)))
    (hj : Spliced (shiftClass.{2} (shifted_onlyFirst J))) (n : ℕ)
    (z : (atScheme (op X)).obj ((B).cycles (n+1))) :
    atBaseEquiv hY j J n (homologyMap
      (evaluateComparison U₀(hY,j) pt(hY,j) m J) (n+1) (representative m X n z)) =
      carry.{2,2} L (shiftClass.{2} (big_onlyFirst m) n)
        (AffinoidCarry.sectionMap An(D.space) (functionSpace D) _
          ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm z))
        (coefficientMap m L (coefficient D.space m)) := by
  let a := (constantRestrict An(D.space) An(Y) G(hY,j)).inv.app Zm(m)
  refine (congrArg (along.{2} R(hY,j) s₀(hY,j) a n) (ambient_carry D hY j J hb hj n z)).trans ?_
  refine carry_natural F R(hY,j) L (r(hY,j)).inv _ _ _ _ _ _ _ ?_ (coefficient_natural hY j m)
  erw [← Category.assoc, section_square D hY j _ z, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

end Chart

section Identities
variable (m : ℕ) [NeZero m] (X : Scheme.{0})
local notation "B" => (big m : CochainComplex BigAb ℕ)

/-- The two computation rules needed from the non-exposed cycle and
section class definitions, specialized to the spectrum in question. -/
structure SourceIdentities : Prop where
  cycles : ∀ n, cyclesRepresentative m X n = representative m X n
  classes : ∀ (n : ℕ) (z : (atScheme (op X)).obj ((B).cycles (n+1))),
    sectionClass.{2} (smallUnit m) n X (big_onlyFirst m) z =
      carry.{2,2} (restrictSmall X) (shiftClass.{2} (big_onlyFirst m) n)
        (fromConstant X _ ℤ₁ ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm z))
        (inv (fromConstant X _ Zm(m) (smallUnit m X)))

end Identities

section Comparison
variable {Y : AdicSpace.{0}} (D : Test)
  [(specFunctions Y).IsCocontinuous (AnalyticEtale.topology Y) Scheme.etaleTopology]
local notation "X" => Spec (CommRingCat.of D.R)
local notation "V(" hY "," j ")" => ProperAnalytic.obj hY j
local notation "V₀(" hY "," j ")" => AnalyticEtale.base (IsLocallyNoetherianAnalytic.of_isOpenImmersion j hY)
local notation "U₀(" hY "," j ")" => Functor.obj (specFunctionsChart hY j) V₀(hY,j)
local notation "pt(" hY "," j ")" => Over.hom (Functor.obj (functionSpace D) V₀(hY,j))
local notation "point" => Spec.map (Iso.inv (testFunctions D))

variable {m : ℕ} [NeZero m]

private theorem toBase (hY : Y.IsLocallyNoetherianAnalytic)
    (j : D.space ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom]
    (J : InjectiveResolution (analyticConstant Y m)) :
    localMap J V(hY,j) point ≫ (P(J)).map (atBase hY j).inv.op =
      evaluateComparison U₀(hY,j) pt(hY,j) m J := by
  refine (localMap_map J (atBase hY j).inv point).trans ?_
  have e : (specFunctions Y).map (atBase hY j).inv ≫ point = pt(hY,j) :=
    (AlgebraicGeometry.Spec.map_comp (testFunctions D).inv (ProEtale.globalFunctions.map (𝟙 (op D.space)))).symm
  rw [e]
  rfl

variable [(specFunctions D.space).IsCocontinuous (AnalyticEtale.topology D.space)
  Scheme.etaleTopology] [IsTateRing D.R] [IsStronglyNoetherian D.R]
  {p : ℕ} [Fact p.Prime]
local notation "H(" k ")" => InjectiveResolution (analyticConstant Y (p ^ k))

/-- Paper: Complete I.3.5.3.2, p. 103. The comparison on every big cycle,
with the same finite coefficient group on both sides. -/
theorem localMap_cyclesRepresentative (hY : Y.IsLocallyNoetherianAnalytic)
    (j : D.space ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom] (hp : IsPseudoUniformizer (p : D.R)) (k : ℕ)
    (I : H(k)) (hs : SourceIdentities (p ^ k) X)
    (hb : Spliced (shiftClass.{2} (big_onlyFirst.{0} (p ^ k))))
    (hj : Spliced (shiftClass.{2} (shifted_onlyFirst I))) (n : ℕ)
    (z : (atScheme (op X)).obj ((big (p ^ k)).cycles (n+1))) :
    openEquiv hY j I (Iso.refl V(hY,j)) n (homologyMap (localMap I V(hY,j) point) (n+1)
      (cyclesRepresentative (p ^ k) X n z)) =
    affinoidMap D hp n Zm(p ^ k) (sourceEquiv (p ^ k) X n
      (cyclesRepresentative (p ^ k) X n z)) := by
  have e : localMap I V(hY,j) point ≫ (P(I)).map (atBase hY j).inv.op =
      evaluateComparison U₀(hY,j) pt(hY,j) (p ^ k) I := toBase D hY j I
  have a := congrArg (fun f => homologyMap f (n+1)) e
  rw [homologyMap_comp] at a
  erw [sourceEquiv_apply, hs.classes, sourceCoeff, hs.cycles]
  refine Eq.trans ?_ (affinoidMap_shiftClass D hp k n z).symm
  refine Eq.trans ?_ (base_carry D hY j I hb hj n z)
  unfold openEquiv
  change atBaseEquiv hY j I n (homologyMap ((P(I)).map ((atBase hY j).inv ≫ 𝟙 V(hY,j)).op)
    (n+1) (homologyMap (localMap I V(hY,j) point) (n+1) (representative (p ^ k) X n z))) = _
  rw [Category.comp_id, ← AddCommGrpCat.comp_apply, a]

/-- Paper: Complete I.3.5.3.2–3, pp. 103–104. Equality of the specified
maps on all cohomology classes of a completed open. -/
theorem localMap_affinoidMap (hY : Y.IsLocallyNoetherianAnalytic)
    (j : D.space ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom] (hp : IsPseudoUniformizer (p : D.R)) (k : ℕ)
    (I : H(k)) (hs : SourceIdentities (p ^ k) X)
    (hb : Spliced (shiftClass.{2} (big_onlyFirst.{0} (p ^ k))))
    (hj : Spliced (shiftClass.{2} (shifted_onlyFirst I))) (n : ℕ) :
    openEquiv hY j I (Iso.refl V(hY,j)) n ∘ homologyMap (localMap I V(hY,j) point) (n+1) =
    affinoidMap D hp n Zm(p ^ k) ∘ sourceEquiv (p ^ k) X n := by
  funext x
  obtain ⟨z, rfl⟩ := cyclesRepresentative_surjective (p ^ k) X n x
  exact localMap_cyclesRepresentative D hY j hp k I hs hb hj n z

private theorem shiftedZero
    (J : InjectiveResolution (analyticConstant Y m)) (U : AnalyticEtale Y) :
    IsZero (((P(J)).obj (op U)).homology 0) := by
  let K := (P(J)).obj (op U)
  have a : IsZero (K.X 0) :=
    (atAnalytic U).map_isZero (isZero_zero (Sheaf An(Y) Ab₁))
  have b : IsIso (K.iCycles 0) := K.isIso_iCycles 0 1 (CochainComplex.next ℕ 0) (initial_zero J U)
  exact IsZero.of_epi (K.homologyπ 0) (a.of_iso (asIso (K.iCycles 0)))

/-- Paper: Complete I.3.5.3.2, p. 103. Invertibility on the affinoid implies
a quasi-isomorphism on the actual shifted sections, including degree zero. -/
theorem localMap_quasi (hY : Y.IsLocallyNoetherianAnalytic)
    (j : D.space ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom] (hp : IsPseudoUniformizer (p : D.R)) (k : ℕ)
    (I : H(k)) (hs : SourceIdentities (p ^ k) X)
    (hb : Spliced (shiftClass.{2} (big_onlyFirst.{0} (p ^ k))))
    (hj : Spliced (shiftClass.{2} (shifted_onlyFirst I)))
    (h : ∀ i, Function.Bijective (affinoidMap D hp i Zm(p ^ k))) :
    QuasiIso (localMap I V(hY,j) point) := by
  refine (quasiIso_iff _).mpr fun q => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_
  cases q with
  | zero => exact (bigTorsion_zero (p ^ k) integers X).isIso (shiftedZero I V(hY,j)) _
  | succ n =>
    rw [ConcreteCategory.isIso_iff_bijective]
    apply ((openEquiv hY j I (Iso.refl V(hY,j)) n).bijective.of_comp_iff' _).mp
    rw [localMap_affinoidMap D hY j hp k I hs hb hj n]
    exact (h n).comp (sourceEquiv (p ^ k) X n).bijective

end Comparison

section Atlas
open AlgebraicGeometry ProperAnalytic ProperBeta IntegralEtale AnalyticModel
open AOmega.InvertMu AOmega.PrincipalOpens ProperBetaBMS57
open scoped NormedField Valued TensorProduct
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic Atlas.chart_open atlasCocontinuous
variable {N : ℕ+} {Z : Scheme.{0}}
  {g : Z ⟶ Spec (CommRingCat.of (Localization.Away (N : ℤ)))} [IsProper g]
  {p : Nat.Primes} [Fact p.val.Prime] {d : PeriodData N p} (M : Atlas g d)
local notation "c" => cyclo d
local notation "D" => ModelCover.genericCover (model d g M.smooth)
local notation "Y" => SchemeCover.space D
local notation "H(" x ")" => M.W.affine_meet (M.labels x)
local notation "A(" x ")" => integralRing g M.smooth H(x)
local notation "L(" x ")" => fibreTest c A(x)

/-- Paper: Complete I.3.5.3.2–3, pp. 103–104. The ordered map on one chart
is a quasi-isomorphism if the specified comparison is invertible there in
each degree at the given prime power. -/
theorem chartMap_quasi (k : ℕ) (J : InjectiveResolution
    (analyticConstant (SchemeCover.space (ModelCover.genericCover (model d g (Atlas.smooth M))))
      (p.val ^ k))) (n : SimplexCategory) (x : Fin (n.len+1) → M.W.ι)
    (hs : SourceIdentities (p.val ^ k) (Spec (CommRingCat.of (Test.R L(x)))))
    (hb : Spliced (shiftClass.{2} (big_onlyFirst.{0} (p.val ^ k))))
    (hj : Spliced (shiftClass.{2} (shifted_onlyFirst J)))
    (h : ∀ i, IsIso ((affinoidComparison L(x) (fibreTest_uniformizer c A(x)) i).app
      Zm(p.val ^ k))) :
    QuasiIso (chartMap M k J n x) := by
  let j : Test.space L(x) ⟶ Y := M.chart H(x)
  have hj₀ : PreAdicSpace.IsOpenImmersion j.hom := M.chart_open H(x)
  have : (specFunctions (Test.space L(x))).IsCocontinuous
      (AnalyticEtale.topology (Test.space L(x))) Scheme.etaleTopology :=
    isCocontinuous_comp (specFunctionsChart (locallyNoetherian D) j)
      (specFunctions Y) _ An(Y)
  refine localMap_quasi L(x) (locallyNoetherian D) j
    (fibreTest_uniformizer c A(x)) k J hs hb hj ?_
  intro i
  have e : ⇑((affinoidComparison L(x) (fibreTest_uniformizer c A(x)) i).app Zm(p.val ^ k)) =
      ⇑(affinoidMap L(x) (fibreTest_uniformizer c A(x)) i Zm(p.val ^ k)) :=
    funext (affinoidComparison_apply _ _ _ _)
  exact (congrArg Function.Bijective e).mp ((ConcreteCategory.isIso_iff_bijective _).mp (h i))

end Atlas

end Masullo.Complete.BettiLattices.FormalGluing.OrderedOpenMap
