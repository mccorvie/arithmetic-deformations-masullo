module

public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Masullo.PartI.Chapter3.EtaleFrames.GlobalBEComparisonClosure
public import Masullo.PartI.Chapter3.EtaleFrames.MultiplicativeBEDecalage
public import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation
public import Masullo.PartI.Chapter3.EtaleFrames.MultiplicativeBEDecalagePeriods_Envelopes
import Masullo.PartI.Chapter3.EtaleFrames.MultiplicativeBEDecalagePeriods_Imports

/-!
# Affine comparison and multiplicative décalage of the period nerves

Complete I.2.1.2.1, pp. 55–56 and I.3.5.3.1, p. 102.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEPeriods

open CategoryTheory Limits Opposite HomologicalComplex
open Masullo.ADII Masullo.ADII.Higher Masullo.ADII.Scholze
open Masullo.Foundations
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard

section Affine

open MonoidalCategory Masullo.ADII.Affine Masullo.ADII.Hab
open Masullo.Complete.CrystallineSite CrystallineSite.Comparison
open Masullo.Complete.Globalisation Masullo.Complete.Crystals PairedSite RawSitePullback
open PrimePower PrimePower.SiteProduct PrimePower.CosimplicialCup TaylorNatural SiteMultiplication
open Masullo.ADI.Scholze.Construction External
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "X(" B ")" => smoothSpec.obj (op B)
local notation "RH" => CommRingCat.of Habiro
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "H[" p "]" => DerivedCategory.homologyFunctor ModH p
local notation "F[" p "]" => DerivedCategory.homologyFunctorFactors ModH p
local notation "I₀" => 𝟙_ (CochainComplex ModH ℤ)
local notation "u₀" => Iso.inv (singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of Habiro Habiro)) (1 : Habiro)

private theorem scalar_one : ∃ a, Represents (R := RH) (X := I₀) (i := 0) a u₀ := by
  apply (rep_iff _).mpr
  have h := isZero_single_obj_X (ComplexShape.up ℤ) (0 : ℤ) (ModuleCat.of Habiro Habiro)
    (0+1) (by decide)
  exact ConcreteCategory.congr_hom (h.eq_of_tgt ((I₀).d 0 (0+1)) 0) _

/-- Class of the scalar 1 in degree zero of the tensor unit. -/
def oneClass : H[0].obj (Q.obj I₀) := F[0].inv.app I₀ scalar_one.choose

private theorem singleton_unit (B : SimplexCategory ⥤ CommAlgCat.{0} Habiro) :
    let D := (RelativeAlgebra.functor Habiro).obj B
    let f := (RelativeAlgebra.toAlternating Habiro).app B
    homologyMap f 0 (singletonUnit D) = homologyMap (awUnit B) 0 scalar_one.choose := by
  intro D f
  let v := D.rename (I := FintypeCat.of (Fin 0)) (J := FintypeCat.of (Fin 1))
    Function.Embedding.ofIsEmpty
  have h : f.f 0 (v.f 0 D.unit) = (awUnit B).f 0 u₀ := by
    rw [awUnit_apply, one_smul]
    apply (CosimplicialCup.cochain B 0).symm_apply_eq.mp
    exact (AW.toAlternating_isCup B).1
  have he := ((emptyClass_rep D).map v).map f
  erw [h] at he
  exact he.unique (scalar_one.choose_spec.map (awUnit B))

/-- Paper: Complete I.2.1.2.1, pp. 55–56. The nullary operation is the
class obtained from the geometric unit of the site resolution. -/
theorem siteBE_unit (Y : Descent.smoothSchemes.FullSubcategory) :
    siteRealizedClass Y 0 (siteBEAlgebra Y).unit = H[0].map (ηsite Y) oneClass := by
  let B := siteNerve Y
  have h := F[0].inv.naturality (awUnit B)
  dsimp only [Functor.comp_map] at h
  erw [← singletonToRealization_unit (siteAlg Y), siteRealizedClass_singleton,
    ηsite, unitD, Functor.map_comp, ModuleCat.comp_apply]
  apply congrArg (H[0].map (siteCochains Y).hom)
  change F[0].inv.app (A B) (homologyMap ((RelativeAlgebra.toAlternating Habiro).app B) 0
    (singletonUnit ((RelativeAlgebra.functor Habiro).obj B))) = _
  erw [singleton_unit B]
  exact ConcreteCategory.congr_hom h scalar_one.choose

variable (B : SmoothZ)

private theorem chart_split (Y : Descent.smoothSchemes.FullSubcategory) :
    ChartResolutionWith Y (model Y) True := by
  obtain ⟨F,a,i,h,b,d,t,ha,hs,ht,he⟩ := chartRealize_resolution_split Y (model Y)
  exact ⟨F,a,i,h,b,d,t,ha,fun k _ => hs k,ht,he⟩

/-- Paper: Complete I.2.1.2.1, pp. 55–56. Constant strings split the
resolution on the whole affine chart, giving a single strict arrow. -/
theorem chartAffineBE :
    ∃ j : chartBEAlgebra X(B) ⟶ affineBEFunctor.obj B, BEQuasiIso RH j ∧
      (siteBarIso X(B)).inv ≫ Q.map (geometricBEMap X(B)).map ≫
        Q.map j.map ≫ (affineBarIso B).hom = (rawChartAffineIso B).hom :=
  chartAffineBE_of_split B (chart_split X(B))

/-- The direct strict comparison, with the site-to-chart arrow fixed. -/
@[expose] def affineComparison : siteBEAlgebra X(B) ⟶ affineBEFunctor.obj B :=
  geometricBEMap X(B) ≫ (chartAffineBE B).choose

theorem affineComparison_quasiIso : BEQuasiIso RH (affineComparison B) :=
  quasiIso_comp (geometricBEMap X(B)).map (chartAffineBE B).choose.map
    (hφ := geometricBEMap_weak X(B)) (hφ' := (chartAffineBE B).choose_spec.1)

theorem affineComparison_raw :
    (siteBarIso X(B)).inv ≫ Q.map (affineComparison B).map ≫ (affineBarIso B).hom =
      (rawChartAffineIso B).hom := by
  change _ ≫ Q.map ((geometricBEMap X(B)).map ≫ (chartAffineBE B).choose.map) ≫ _ = _
  rw [Q.map_comp, Category.assoc]
  exact (chartAffineBE B).choose_spec.2

/-- The direct comparison on crystalline cohomology in site coordinates. -/
def affineClass (n : ℤ) :
    H[n].obj (DerivedCategory.Plus.ι.obj (cohomology X(B))) ≅ (affineBEFunctor.obj B).X.homology n :=
  have := siteRealizedClass_isIso X(B) n
  have := (quasiIsoAt_iff_isIso_homologyMap _ _).mp
    ((quasiIso_iff (affineComparison B).map).mp (affineComparison_quasiIso B) n)
  (asIso (siteRealizedClass X(B) n)).symm ≪≫ asIso (homologyMap (affineComparison B).map n)

theorem affineClass_apply (n : ℤ) (x : (siteBEAlgebra X(B)).X.homology n) :
    (affineClass B n).hom (siteRealizedClass X(B) n x) =
      homologyMap (affineComparison B).map n x := by
  have := siteRealizedClass_isIso X(B) n
  change (inv (siteRealizedClass X(B) n) ≫ _) _ = _
  rw [← ModuleCat.comp_apply, IsIso.hom_inv_id_assoc]
  rfl

/-- Paper: Complete I.2.1.2.1, pp. 55–56. The quasi-isomorphism carries
the specified site cup to the strict binary operation. -/
theorem affineClass_product (p q : ℤ)
    (x : H[p].obj (DerivedCategory.Plus.ι.obj (cohomology X(B))))
    (y : H[q].obj (DerivedCategory.Plus.ι.obj (cohomology X(B)))) :
    (affineClass B (p+q)).hom (cupH (μsite X(B)) p q x y) =
      (affineBEFunctor.obj B).product p q ((affineClass B p).hom x) ((affineClass B q).hom y) := by
  have surj (n : ℤ) : Function.Surjective (siteRealizedClass X(B) n) := by
    have := siteRealizedClass_isIso X(B) n
    exact (ConcreteCategory.bijective_of_isIso _).surjective
  obtain ⟨x,rfl⟩ := surj p x
  obtain ⟨y,rfl⟩ := surj q y
  rw [← siteBE_product, affineClass_apply, affineClass_apply, affineClass_apply]
  exact BEAlgebra.map_product p q _ x y

theorem affineClass_unit :
    (affineClass B 0).hom (H[0].map (ηsite X(B)) oneClass) = (affineBEFunctor.obj B).unit := by
  rw [← siteBE_unit, affineClass_apply]
  exact BEAlgebra.map_unit _

end Affine

section Regularity
open AlgebraicTopology InjectionBar BEDecalage
open scoped Simplicial

variable {R : Type} [CommRing R] {r : R}
local notation "Cx" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "upZ" => ComplexShape.up ℤ
local notation "dn" => ComplexShape.embeddingDownNat

private theorem regular_sum {I : Type} (K : I → Cx)
    (hk : ∀ i n, IsSMulRegular ((K i).X n) r) (n : ℤ) :
    IsSMulRegular ((∐ K).X n) r :=
  ((PreservesCoproduct.iso (eval (ModuleCat.{0} R) upZ n) K).toLinearEquiv.isSMulRegular_congr r).mpr
    (Descent.module_coproduct_regular (fun i => (K i).X n) (fun i => hk i n))

private theorem regular_moore (X : SimplicialObject Cx)
    (hx : ∀ p n, IsSMulRegular ((X _⦋p⦌).X n) r) (p : ℕ) (n : ℤ) :
    IsSMulRegular ((((normalizedMooreComplex Cx).obj X).X p).X n) r := by
  let f := ((inclusionOfMooreComplexMap X).f p).f n
  have inj := (ModuleCat.mono_iff_injective f).mp inferInstance
  intro a b h
  apply inj
  apply hx p n
  exact (map_smul f.hom r a).symm.trans ((congrArg f h).trans (map_smul f.hom r b))

private theorem regular_rows (X : SimplicialObject Cx)
    (hx : ∀ p n, IsSMulRegular ((X _⦋p⦌).X n) r) (j n : ℤ) :
    IsSMulRegular ((((mooreRows R).obj X).X j).X n) r := by
  let ev := eval (ModuleCat.{0} R) upZ n
  by_cases hj : j ≤ 0
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, j = -↑p := ⟨(-j).toNat, by omega⟩
    exact ((ev.mapIso (rowIso X p)).toLinearEquiv.isSMulRegular_congr r).mpr
      (regular_moore X hx p n)
  · have hz := ev.map_isZero (((normalizedMooreComplex Cx).obj X).isZero_extend_X dn j
      (by intro p; rw [ComplexShape.embeddingDownNat_f]; omega))
    exact fun a b _ => ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) a |>.trans
      (ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) b).symm

private theorem regular_total (X : SimplicialObject Cx)
    (hx : ∀ p n, IsSMulRegular ((X _⦋p⦌).X n) r) (n : ℤ) :
    IsSMulRegular (((simplicialTotal R).obj X).X n) r :=
  Descent.module_coproduct_regular ((HomologicalComplex₂.toGradedObject ((mooreRows R).obj X)).mapObjFun
    (ComplexShape.π upZ upZ upZ) n) (fun i => regular_rows X hx i.val.1 i.val.2)

/-- The entire injection bar is regular, including its negative degrees.
Normalization embeds into the row sums and the total is another direct sum. -/
theorem realization_regular {S : CommRingCat.{0}} {t : S} (D : ChainAlgebra S)
    (h : ∀ I n, IsSMulRegular ((D.level I).X n) t) :
    Regular t (realizationBEAlgebra D) :=
  regular_total (replacement D) (fun p =>
    regular_sum (fun F : Flag ⦋p⦌ => D.level F.start) (fun F => h F.start))

/-- Realize a cosimplicial algebra by the finite-set levels and the injection bar. -/
@[expose] def cochainsBE (R : Type) [CommRing R] :
    (SimplexCategory ⥤ CommAlgCat.{0} R) ⥤ BEAlgebra (CommRingCat.of R) :=
  RelativeAlgebra.functor R ⋙ realizationBEFunctor _

theorem cochainsBE_regular (N : SimplexCategory ⥤ CommAlgCat.{0} R)
    (h : ∀ m, IsSMulRegular (N.obj m) r) :
    Regular (R := CommRingCat.of R) r ((cochainsBE R).obj N) :=
  realization_regular _ (RelativeAlgebra.level_regular N r h)

end Regularity

section Derived
open AlgebraicTopology ChartSite ChartSite.NormalizedLimit Masullo.ADI.Scholze

variable (R : Type) [CommRing R]
local notation "C" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "U" => BEAlgebra.forget (CommRingCat.of R)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat R : Type 1)
local notation "Ext" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1)

/-- The same joint kernels used for the comparison with the right derived limit. -/
@[expose] def normalizedNerve :
    (SimplexCategory ⥤ CommAlgCat.{0} R) ⥤ CochainComplex (ModuleCat.{0} R) ℕ where
  obj X := NormalizedLimit.normComplex (levelModules X)
  map f := NormalizedLimit.normMap (nerveModulesMap f)
  map_id X := by ext n : 1; rfl
  map_comp f g := by ext n : 1; rfl

private def includeNorm :
    normalizedNerve R ⋙ Ext ⟶ RelativeAlgebra.modules R ⋙ Alt ⋙ Ext :=
  Functor.whiskerRight
    (show normalizedNerve R ⟶ RelativeAlgebra.modules R ⋙ Alt from
      { app := fun X => inclusion (levelModules X)
        naturality := fun _ _ f => inclusion_natural (nerveModulesMap f) }) Ext

private theorem includeNorm_quasiIso (N : SimplexCategory ⥤ CommAlgCat.{0} R) :
    QuasiIso ((includeNorm R).app N) :=
  (quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr (inclusion_quasiIso (levelModules N))

section
variable {J : Type 1} [Category.{0} J]
    (T : CochainComplex (ModuleCat.{0} R) ℤ ⥤ DerivedCategory (ModuleCat.{0} R))

private def invert {F G : J ⥤ C} (φ : F ⟶ G) (hφ : ∀ X, QuasiIso (φ.app X))
    (ht : ∀ {X Y : C} (f : X ⟶ Y), QuasiIso f → IsIso (T.map f)) :
    F ⋙ T ≅ G ⋙ T := by
  let u := Functor.whiskerRight φ T
  have : ∀ X, IsIso (u.app X) := fun X => ht _ (hφ X)
  have := NatIso.isIso_of_isIso_app u
  exact asIso u

/-- Pass through the singleton and alternating cochains on the way to
the joint kernels. All three legs are natural for the actual cochain maps. -/
private def normalizedIso
    (ht : ∀ {X Y : C} (f : X ⟶ Y), QuasiIso f → IsIso (T.map f)) :
    (cochainsBE R ⋙ U) ⋙ T ≅ (normalizedNerve R ⋙ Ext) ⋙ T :=
  (invert R T (toRealizedBar R)
    (fun X => RealizationBE.singleton_quasiIso ((RelativeAlgebra.functor R).obj X)) ht).symm ≪≫
    invert R T (RelativeAlgebra.toAlternating R) (RelativeAlgebra.quasiIso_toAlternating_app R) ht ≪≫
    (invert R T (includeNorm R) (includeNorm_quasiIso R) ht).symm

end

/-- The derived map of normalized cochains computed by the realization. -/
def cochainsIso :
    (cochainsBE R ⋙ U) ⋙ Q ≅ (normalizedNerve R ⋙ Ext) ⋙ Q :=
  normalizedIso R Q (fun f => (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).mpr)

/-- The same identification after applying the derived décalage. -/
def letaIso (r : R) :
    (cochainsBE R ⋙ U) ⋙ leta r ⋙ Q ≅ (normalizedNerve R ⋙ Ext) ⋙ leta r ⋙ Q :=
  normalizedIso R (leta r ⋙ Q) (fun f hf =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (gbcC_leta_quasiIso r f hf))

/-- Paper: Complete I.3.5.3.1, p. 102. After lifting modules to the universe
of the site the underlying realization represents the right derived limit. -/
def nerveTotalIso :
    ((cochainsBE R ⋙ U) ⋙ Q) ⋙ (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory ≅
      nerveTotalFunctor R :=
  Functor.isoWhiskerRight (cochainsIso R) (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory ≪≫
    normalizationLimitIso R

end Derived

section Period
open PrismaticSite PrismaticSite.AOmega PrismaticSite.EnlargedKummer
open BEDecalage TauCeti TauCeti.Perfectoid
open scoped NormedField Valued nonZeroDivisors
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {R : smoothZ.FullSubcategory} (F : VerySmallFrame R.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "B" => QBase.period c
local notation "W" => Ainf c
local notation "RW" => CommRingCat.of (Ainf c)
local notation "P" => framePolynomial (QBase.period c) F
local notation "N" => smallNerve (QBase.period c) R (framePolynomial (QBase.period c) F)

/-- Paper: Complete (I.3.5.3.1), p. 102. The small coefficient [ε] − 1. -/
@[expose] def parameter : Ainf c := (QBase.period c).q - (1 : (QBase.period c).P.obj.carrier)

local instance beNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance beComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

theorem parameter_regular : IsSMulRegular (Ainf c) (parameter c) :=
  (periodMu_regular c).left

local notation "μ" => parameter c

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

private theorem homogeneous_regular {K A H : Type} [CommRing K] [CommRing A] [Algebra K A]
    [Group H] (ρ : H → A →ₐ[K] A) {t : K} (h : IsSMulRegular A t) (m : SimplexCategory) :
    IsSMulRegular ((homogeneousNerve ρ).obj m) t := by
  intro x y he
  apply Subtype.ext
  funext g
  exact h (congrFun (congrArg Subtype.val he) g)

/-- The normalized tower uses the scalar map through the completed model.
Regularity on its Witt vectors is inherited by equivariant functions. -/
theorem wittCech_regular (m : SimplexCategory) :
    IsSMulRegular ((wittCech c F s).obj m) (show (B).ring from μ) := by
  apply homogeneous_regular
  have hr := regularMu c (modelScalars c F s)
    (completedRegular c (coeff c F) (periodUnits c F s))
  exact (isRegular_iff_mem_nonZeroDivisors.mpr hr).left

/-- Paper: Complete I.3.5.3.1, p. 102. The realization of the homogeneous
Witt Čech cochains with their full operad action. -/
@[expose] def wittBE : BEAlgebra RW := (cochainsBE W).obj (wittCech c F s)

theorem wittBE_regular : BEDecalage.Regular (R := RW) μ (wittBE c F s) :=
  cochainsBE_regular (wittCech c F s) (wittCech_regular c F s)

/-- Strict décalage on the actual Witt cochains. -/
@[expose] def etaWitt : BEAlgebra RW := etaBE μ (wittBE c F s) (wittBE_regular c F s)

theorem etaWitt_isLEta :
    Hab.IsLEta μ (Q.obj (wittBE c F s).X) (Q.obj (etaWitt c F s).X) :=
  etaBE_isLEta (parameter_regular c) (wittBE_regular c F s)

variable [d : SmallEnvelopes (.period c) R (framePolynomial (.period c) F)]

/-- The q-PD envelope nerve on all integral generators of the frame. -/
@[expose] def envelopeBE : BEAlgebra RW := (cochainsBE W).obj N

/-- The strict map uses all pointed evaluations of the small envelope. -/
@[expose] def comparisonBE : envelopeBE c F ⟶ wittBE c F s :=
  (cochainsBE W).map (cechComparison c F s)

open ChartSite Masullo.ADI.Scholze

/-- Paper: Complete I.3.5.3.1, p. 102. The chain-level comparison computes
the specified comparison after restriction to the small envelopes. -/
theorem comparisonBE_total :
    (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map (Q.map (comparisonBE c F s).map) ≫
        (nerveTotalIso W).hom.app (wittCech c F s) =
      (nerveTotalIso W).hom.app N ≫ nerveTotalMap (cechComparison c F s) :=
  (nerveTotalIso W).hom.naturality (cechComparison c F s)

theorem comparisonBE_fromQ :
    smallRes B R P ≫ (nerveTotalIso W).inv.app N ≫
      (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map (Q.map (comparisonBE c F s).map) ≫
        (nerveTotalIso W).hom.app (wittCech c F s) = qToWittCech c F s := by
  erw [comparisonBE_total c F s, Iso.inv_hom_id_app_assoc]
  rfl

section Taylor
open ToricNerve

/-- Paper: Complete I.3.5.3.1, p. 102. Any cosimplicial diagram of
regular toric charts gives the completed Taylor model over the period ring. -/
@[expose] def taylorNerve (Z : SimplexCategory ⥤ Chart) :
    SimplexCategory ⥤ CommAlgCat.{0} W :=
  Z ⋙ ToricNerve.period p c.C c.ε c.roots

@[expose] def taylorBE (Z : SimplexCategory ⥤ Chart) : BEAlgebra RW :=
  (cochainsBE W).obj (taylorNerve c Z)

theorem taylorBE_regular (Z : SimplexCategory ⥤ Chart) :
    BEDecalage.Regular (R := RW) μ (taylorBE c Z) :=
  cochainsBE_regular (taylorNerve c Z) (fun m => periodBlock_mu_regular c (Z.obj m))

@[expose] def etaTaylor (Z : SimplexCategory ⥤ Chart) : BEAlgebra RW :=
  etaBE μ (taylorBE c Z) (taylorBE_regular c Z)

theorem etaTaylor_isLEta (Z : SimplexCategory ⥤ Chart) :
    Hab.IsLEta μ (Q.obj (taylorBE c Z).X) (Q.obj (etaTaylor c Z).X) :=
  etaBE_isLEta (parameter_regular c) (taylorBE_regular c Z)

/-- A regular toric lift of the integral list of the frame. Only the
ordinary labels are compared, before extending to the valuation ring. -/
structure FrameLiftData where
  lift : CommAlgCat.{0} (Polynomial ℤ)
  presentation : ToricPresentation F.units.card lift
  equations : Equations presentation
  fibre : lift ⧸ Ideal.span {algebraMap (Polynomial ℤ) lift h} ≃+* R.obj
  labels : ∀ i, periodLabel equations R fibre i = (F.units.equivFin.symm i).val.val

variable (L : FrameLiftData F)

theorem FrameLiftData.present_eq : present c L.equations R L.fibre = framePolynomial B F := by
  have ha : periodLabel L.equations R L.fibre = fun i => (F.units.equivFin.symm i).val.val :=
    funext L.labels
  unfold present framePolynomial
  simp only [ha]

private theorem frame_regular {V : QPresentation B R} (hv : present c L.equations R L.fibre = V)
    (m : SimplexCategory) (D : SmallEnvelope B R V m) :
    IsSMulRegular (PeriodChart.algebra D.test) (show (B).ring from μ) := by
  subst V
  exact smallEnvelope_regular c L.equations R L.fibre m D

include L in
/-- Regularity of the actual small envelope terms, independent of the
representatives supplied by the family of small envelopes. -/
theorem envelope_regular (m : SimplexCategory) :
    IsSMulRegular ((smallNerve B R P).obj m) (show (B).ring from μ) :=
  frame_regular c F L (FrameLiftData.present_eq c F L) m (d.env m)

include L in
/-- Regularity on the full realization, including negative degrees. -/
theorem envelopeBE_regular : BEDecalage.Regular (R := RW) μ (envelopeBE c F) :=
  cochainsBE_regular N (envelope_regular c F L)

@[expose] def etaEnvelope : BEAlgebra RW :=
  etaBE μ (envelopeBE c F) (envelopeBE_regular c F L)

theorem etaEnvelope_isLEta :
    Hab.IsLEta μ (Q.obj (envelopeBE c F).X) (Q.obj (etaEnvelope c F L).X) :=
  etaBE_isLEta (parameter_regular c) (envelopeBE_regular c F L)

local notation "Reg" => regularObjects (R := RW) μ

/-- The source and target as objects of the domain of strict décalage. -/
@[expose] def regularEnvelope : (Reg).FullSubcategory :=
  ⟨envelopeBE c F, envelopeBE_regular c F L⟩

@[expose] def regularWitt : (Reg).FullSubcategory :=
  ⟨wittBE c F s, wittBE_regular c F s⟩

@[expose] def regularComparison : regularEnvelope c F L ⟶ regularWitt c F s :=
  ObjectProperty.homMk (comparisonBE c F s)

/-- Paper: Complete I.3.5.3.1, p. 102. Strict multiplicative décalage
of the cosimplicial map evaluating the q-PD lifts at Kummer vertices. -/
@[expose] def etaComparison : etaEnvelope c F L ⟶ etaWitt c F s :=
  (etaFunctor (R := RW) μ).map (regularComparison c F s L)

/-- The underlying map on divided pairs is the original chain map on each coordinate. -/
theorem etaComparison_map : (etaComparison c F s L).map =
    (etaComplex μ).map (comparisonBE c F s).map := rfl

theorem etaComparison_localized :
    etaComparison c F s L ≫ toLocalized (wittBE_regular c F s) =
      toLocalized (envelopeBE_regular c F L) ≫
        localizedHom (envelopeBE_regular c F L) (wittBE_regular c F s) (comparisonBE c F s) :=
  toLocalized_natural _ _ _

theorem etaComparison_cohomology (i : ℤ) (x : (envelopeBE c F).X.homology i) :
    homologyMap (etaComparison c F s L).map i (onCohomology μ (envelopeBE c F).X i x) =
      onCohomology μ (wittBE c F s).X i (homologyMap (comparisonBE c F s).map i x) :=
  onCohomology_natural μ (comparisonBE c F s).map i x

/-- Enlargement of the Kummer list commutes with the strict maps. -/
theorem etaComparison_enlarge (t : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F t))] (h : s ≤ t) :
    etaComparison c F s L ≫ etaHom (wittBE_regular c F s) (wittBE_regular c F t)
        ((cochainsBE W).map (cechEnlargement c F s t h)) = etaComparison c F t L := by
  have e : comparisonBE c F s ≫ (cochainsBE W).map (cechEnlargement c F s t h) =
      comparisonBE c F t :=
    ((cochainsBE W).map_comp _ _).symm.trans
      (congrArg (cochainsBE W).map (cechComparison_enlarge c F s t h))
  exact (etaHom_comp (envelopeBE_regular c F L) (wittBE_regular c F s) (wittBE_regular c F t)
    _ _).symm.trans (congrArg (etaHom (envelopeBE_regular c F L) (wittBE_regular c F t)) e)

local notation "e" => BEDecalage.presentation (R := RW) μ

/-- Derived décalage of the normalized q-PD envelope. -/
def envelopeIso : Q.obj (etaEnvelope c F L).X ≅
    Q.obj ((PeriodChart.decalage B).obj ((normalizedNerve W).obj N)) :=
  ((e).app (regularEnvelope c F L)).symm ≪≫ (letaIso W μ).app N

/-- Derived décalage of the normalized homogeneous Witt cochains. -/
def wittIso : Q.obj (etaWitt c F s).X ≅
    Q.obj ((PeriodChart.decalage B).obj ((normalizedNerve W).obj (wittCech c F s))) :=
  ((e).app (regularWitt c F s)).symm ≪≫ (letaIso W μ).app (wittCech c F s)

/-- Paper: Complete I.3.5.3.1, p. 102 and BMS Proposition 6.7. The
underlying derived arrow is the décalage of the normalized comparison
on the given nerves, in the coordinates of the two presentations. -/
theorem etaComparison_derived :
    Q.map (etaComparison c F s L).map ≫ (wittIso c F s).hom =
      (envelopeIso c F L).hom ≫ Q.map ((PeriodChart.decalage B).map
        ((normalizedNerve W).map (cechComparison c F s))) := by
  have h := (e).inv.naturality (regularComparison c F s L)
  have k := (letaIso W μ).hom.naturality (cechComparison c F s)
  exact (CommSq.vert_comp (CommSq.mk h) (CommSq.mk k)).w

section TaylorComparison

local notation "Z₀" => ToricNerve.cech L.equations

private def identifiedNerve {V : QPresentation B R} (hv : present c L.equations R L.fibre = V)
    [SmallEnvelopes B R V] :
    taylorNerve c Z₀ ≅ smallNerve B R V := by
  subst V
  exact periodNerveIso c L.equations R L.fibre

/-- Paper: Complete I.3.5.3.1, p. 102. Compare the two presentations
using the frame labels in every simplicial degree. -/
def taylorEnvelopeNerveIso : taylorNerve c Z₀ ≅ N :=
  identifiedNerve c F L (FrameLiftData.present_eq c F L)

/-- The change of presentation is strict in every arity. -/
def taylorEnvelopeIso : taylorBE c Z₀ ≅ envelopeBE c F :=
  (cochainsBE W).mapIso (taylorEnvelopeNerveIso c F L)

@[expose] def regularTaylor : (Reg).FullSubcategory :=
  ⟨taylorBE c Z₀, taylorBE_regular c Z₀⟩

/-- The same change of presentation on the strict décalages. -/
def etaTaylorEnvelopeIso : etaTaylor c Z₀ ≅ etaEnvelope c F L :=
  (etaFunctor (R := RW) μ).mapIso (show regularTaylor c F L ≅ regularEnvelope c F L from
    (Reg).isoMk (taylorEnvelopeIso c F L))

/-- Paper: Complete I.3.5.3.1, p. 102. The Taylor-to-Witt comparison
through the small-envelope evaluations. -/
@[expose] def taylorComparison : taylorBE c Z₀ ⟶ wittBE c F s :=
  (cochainsBE W).map ((taylorEnvelopeNerveIso c F L).hom ≫ cechComparison c F s)

@[expose] def etaTaylorComparison : etaTaylor c Z₀ ⟶ etaWitt c F s :=
  etaHom (taylorBE_regular c Z₀) (wittBE_regular c F s) (taylorComparison c F s L)

theorem etaTaylorComparison_eq :
    etaTaylorComparison c F s L = (etaTaylorEnvelopeIso c F L).hom ≫ etaComparison c F s L := by
  have h : taylorComparison c F s L = (taylorEnvelopeIso c F L).hom ≫ comparisonBE c F s :=
    (cochainsBE W).map_comp (taylorEnvelopeNerveIso c F L).hom (cechComparison c F s)
  exact (congrArg (etaHom (taylorBE_regular c Z₀) (wittBE_regular c F s)) h).trans
    (etaHom_comp (taylorBE_regular c Z₀) (envelopeBE_regular c F L) (wittBE_regular c F s) _ _)

def taylorIso : Q.obj (etaTaylor c Z₀).X ≅
    Q.obj ((PeriodChart.decalage B).obj ((normalizedNerve W).obj (taylorNerve c Z₀))) :=
  ((e).app (regularTaylor c F L)).symm ≪≫ (letaIso W μ).app (taylorNerve c Z₀)

/-- The Taylor presentation computes the décalage of the normalized
comparison with the same Kummer target. -/
theorem etaTaylorComparison_derived :
    Q.map (etaTaylorComparison c F s L).map ≫ (wittIso c F s).hom =
      (taylorIso c F L).hom ≫ Q.map ((PeriodChart.decalage B).map
        ((normalizedNerve W).map ((taylorEnvelopeNerveIso c F L).hom ≫ cechComparison c F s))) := by
  have h := (e).inv.naturality (show regularTaylor c F L ⟶ regularWitt c F s from
    ObjectProperty.homMk (taylorComparison c F s L))
  have k := (letaIso W μ).hom.naturality ((taylorEnvelopeNerveIso c F L).hom ≫ cechComparison c F s)
  exact (CommSq.vert_comp (CommSq.mk h) (CommSq.mk k)).w

end TaylorComparison

section Diagram

/-- The comparison as a two-object diagram so that assembly remembers
the arrow together with the endpoints. -/
@[expose] def comparisonDiagram : AsSmall.{1} (Fin 2) ⥤ (Reg).FullSubcategory :=
  AsSmall.down ⋙ ComposableArrows.mk₁ (regularComparison c F s L)

/-- Applying the strict functor on the diagram gives the specified
map on its generating arrow. -/
theorem comparisonDiagram_map :
    (comparisonDiagram c F s L ⋙ etaFunctor (R := RW) μ).map
      (AsSmall.up.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) = etaComparison c F s L := rfl

/-- Paper: Complete I.3.5.3.1, p. 102. In the derived category of diagrams
the assembled strict map represents the décalage of the entire arrow. -/
def comparisonDiagramIso :
    (derivedEtaDiagram (AsSmall.{1} (Fin 2)) (largeUp W μ)).obj
      (Q.obj ((assembleComplex _).obj (comparisonDiagram c F s L ⋙
        (Reg).ι ⋙ BEAlgebra.forget RW ⋙ enlarge W))) ≅
    Q.obj ((assembleComplex _).obj (comparisonDiagram c F s L ⋙
      etaFunctor (R := RW) μ ⋙ BEAlgebra.forget RW ⋙ enlarge W)) :=
  (diagramPresentation (R := RW) (AsSmall.{1} (Fin 2)) μ).app (comparisonDiagram c F s L)

end Diagram
end Taylor
end Period

end Masullo.Complete.EInfinity.BEPeriods
