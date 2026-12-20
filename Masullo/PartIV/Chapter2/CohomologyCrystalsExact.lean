module

public import Masullo.PartIV.Chapter2.CohomologyCrystals
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsCompGeneral
import StacksFrontier.Algebra.Homology.ShortComplex.MapHomologyPi

/-! Complete, Proposition IV.2.5.4.1. Cohomology of chart extensions and
of relative direct images, with their changes of chart on the point. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open AlgebraicGeometry CategoryTheory Masullo.ADIII NumberField Opposite
open Masullo.ADII.Higher Masullo.ADII.Scholze
open StacksDraft.DerivedExtensionScalarsComp

attribute [local instance] HasDerivedCategory.standard

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothBSchemes H)
local notation "bc" => derivedBaseChangeFunctor
local notation "coeff" => deformationObjAlgMap G

/-- The small model used in the chart extensions computes the derived
`h`-completion of the structure-sheaf cohomology of the deformation site. -/
theorem pointCrystal_structureComplex_computes (C : DeformedDeRhamAlgebraModel G) (X : Sm) :
    Nonempty ((moduleCatLift S).mapDerivedCategory.obj (structureComplex G C X) ≅
      DerivedCategory.Q.obj (derivedElemCompletion (ULift.up (PowerSeries.X : S))
        (deformationSiteSheafComplex G X (deformationStructureSheaf G X)))) := by
  rw [← deformedDeRhamComplex_def, ← deformedDeRham_def]
  let P := (C.G ⋙ ChainAlgebra.evaluation (CommRingCat.of S)).obj (op X)
  exact ⟨(moduleCatLift S).mapDerivedCategoryFactors.app P ≪≫ C.underlying X⟩

/-- The coefficient maps of the deformation site commute with chart restriction. -/
theorem pointChart_coeff_comp {s : Sm} {T U : DeformationSiteObj G s} (f : T ⟶ U) :
    f.schemeHom.appTop.hom.comp (coeff U) = coeff T := by
  let A (ch : DeformationChart s) := CommRingCat.of (deformationChartRing G ch)
  let a (ch : DeformationChart s) : CommRingCat.of S ⟶ A ch :=
    CommRingCat.ofHom (algebraMap S (deformationChartRing G ch))
  let j : A U.chart ⟶ A T.chart :=
    CommRingCat.ofHom (deformationChartRingHom G f.chartHom).toRingHom
  let i (ch : DeformationChart s) := (Scheme.ΓSpecIso (A ch)).inv
  have ha : a U.chart ≫ j = a T.chart :=
    CommRingCat.hom_ext (RingHom.ext (deformationChartRingHom G f.chartHom).commutes)
  have hi : i U.chart ≫ (deformationChartSchemeMap G f.chartHom).appTop = j ≫ i T.chart :=
    (Scheme.ΓSpecIso_inv_naturality j).symm
  have hf : U.etale.hom.appTop ≫ f.schemeHom.appTop =
      (deformationChartSchemeMap G f.chartHom).appTop ≫ T.etale.hom.appTop := by
    simpa only [Scheme.Hom.comp_appTop] using congrArg (fun k ↦ k.appTop) f.comm
  have he : (a U.chart ≫ i U.chart ≫ U.etale.hom.appTop) ≫ f.schemeHom.appTop =
      a T.chart ≫ i T.chart ≫ T.etale.hom.appTop := by
    let t := (deformationChartSchemeMap G f.chartHom).appTop
    calc
      _ = a U.chart ≫ i U.chart ≫ (U.etale.hom.appTop ≫ f.schemeHom.appTop) :=
        (Category.assoc _ _ _).trans (congrArg (a U.chart ≫ ·) (Category.assoc _ _ _))
      _ = a U.chart ≫ i U.chart ≫ t ≫ T.etale.hom.appTop :=
        congrArg (fun k ↦ a U.chart ≫ i U.chart ≫ k) hf
      _ = a U.chart ≫ (i U.chart ≫ t) ≫ T.etale.hom.appTop :=
        congrArg (a U.chart ≫ ·) (Category.assoc _ _ _).symm
      _ = a U.chart ≫ (j ≫ i T.chart) ≫ T.etale.hom.appTop :=
        congrArg (fun k ↦ a U.chart ≫ k ≫ T.etale.hom.appTop) hi
      _ = (a U.chart ≫ j) ≫ i T.chart ≫ T.etale.hom.appTop :=
        (congrArg (a U.chart ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
      _ = a T.chart ≫ i T.chart ≫ T.etale.hom.appTop :=
        congrArg (· ≫ i T.chart ≫ T.etale.hom.appTop) ha
  exact congrArg CommRingCat.Hom.hom he

/-- Paper: Complete Proposition IV.2.5.4.1, p. 429. Change of chart on the
literal extension (IV.2.5.4.3) is transitivity of derived extension of scalars. -/
def pointChartDerivedChange {s : Sm} {T U : DeformationSiteObj G s} (f : T ⟶ U)
    (K : DerivedCategory (ModuleCat.{0} S)) :
    (bc f.schemeHom.appTop.hom).obj ((bc (coeff U)).obj K) ≅ (bc (coeff T)).obj K :=
  (derivedExtensionScalarsCompIsoGeneral (coeff U) f.schemeHom.appTop.hom).app K ≪≫
    eqToIso (congrArg (fun u ↦ (bc u).obj K) (pointChart_coeff_comp G f))

/-- The chart change is the canonical derived composition isomorphism, with the
target read along the coefficient map of the smaller chart. -/
theorem pointChartDerivedChange_def {s : Sm} {T U : DeformationSiteObj G s} (f : T ⟶ U)
    (K : DerivedCategory (ModuleCat.{0} S)) :
    pointChartDerivedChange G f K =
      (derivedExtensionScalarsCompIsoGeneral (coeff U) f.schemeHom.appTop.hom).app K ≪≫
        eqToIso (congrArg (fun u ↦ (bc u).obj K) (pointChart_coeff_comp G f)) := by rfl

/-- Paper: Complete Proposition IV.2.5.4.1, p. 429. The base-change hypothesis
for a direct image specified by relative structure-sheaf complexes on the charts.
The chart comparisons in (IV.2.5.4.3) commute with the relative restriction maps. -/
structure ChartImageWithChanges (s : Sm) (K : DerivedCategory (ModuleCat.{0} S))
    extends ChartImage G s K where
  change {T U : DeformationSiteObj G s} (f : T ⟶ U)
      (hT : IsAffine T.etale.left) (hU : IsAffine U.etale.left) :
    (bc f.schemeHom.appTop.hom).obj (relative U) ⟶ relative T
  baseChange_naturality {T U : DeformationSiteObj G s} (f : T ⟶ U)
      (hT : IsAffine T.etale.left) (hU : IsAffine U.etale.left) :
    (bc f.schemeHom.appTop.hom).map (baseChange U hU).hom ≫ change f hT hU =
      (pointChartDerivedChange G f K).hom ≫ (baseChange T hT).hom

section CohomologyUnits

open CochainComplex.DerivedExtensionScalars

local notation "HC" => DerivedCategory.homologyFunctor
variable {A B : Type} [CommRing A] [CommRing B]

private theorem sw339_16_unit_map (p : A →+* B)
    {K K' : DerivedCategory (ModuleCat.{0} A)} {L L' : DerivedCategory (ModuleCat.{0} B)}
    (a : K' ⟶ K) (m : (bc p).obj K ⟶ L) (b : L ⟶ L') (i : ℤ) (x : coh K' i) :
    cohomologyUnit p ((bc p).map a ≫ m ≫ b) i x =
      (HC (ModuleCat.{0} B) i).map b (cohomologyUnit p m i ((HC (ModuleCat.{0} A) i).map a x)) := by
  let E := ModuleCat.restrictScalars.{0} p
  let adj : bc p ⊣ E.mapDerivedCategory := (derivedExtensionScalarsGeneral.{0,0,0} p).adjunction
  let F := HC (ModuleCat.{0} A) i
  let H := HC (ModuleCat.{0} B) i
  let W := E.mapDerivedCategoryHomologyIso i
  have h : F.map (adj.homEquiv K' L' ((bc p).map a ≫ m ≫ b)) ≫ W.hom.app L' =
      F.map a ≫ (F.map (adj.homEquiv K L m) ≫ W.hom.app L) ≫ E.map (H.map b) := by
    rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right,
      F.map_comp, F.map_comp, Category.assoc, Category.assoc, Category.assoc]
    exact congrArg (fun t => F.map a ≫ F.map (adj.homEquiv K L m) ≫ t) (W.hom.naturality b)
  simp only [cohomologyUnit_eq]
  exact ConcreteCategory.congr_hom h x


private theorem sw339_16_unit_post (p : A →+* B)
    {K : DerivedCategory (ModuleCat.{0} A)} {L L' : DerivedCategory (ModuleCat.{0} B)}
    (m : (bc p).obj K ⟶ L) (b : L ⟶ L') (i : ℤ) (x : coh K i) :
    cohomologyUnit p (m ≫ b) i x =
      (HC (ModuleCat.{0} B) i).map b (cohomologyUnit p m i x) := by
  have h := sw339_16_unit_map p (𝟙 K) m b i x
  rw [(bc p).map_id, Category.id_comp, (HC (ModuleCat.{0} A) i).map_id] at h
  exact h

private theorem sw339_16_unit_pre (p : A →+* B)
    {K K' : DerivedCategory (ModuleCat.{0} A)} {L : DerivedCategory (ModuleCat.{0} B)}
    (a : K' ⟶ K) (m : (bc p).obj K ⟶ L) (i : ℤ) (x : coh K' i) :
    cohomologyUnit p ((bc p).map a ≫ m) i x =
      cohomologyUnit p m i ((HC (ModuleCat.{0} A) i).map a x) := by
  have h := sw339_16_unit_map p a m (𝟙 L) i x
  rw [Category.comp_id, (HC (ModuleCat.{0} B) i).map_id] at h
  exact h

end CohomologyUnits

section CrystalRestriction

private theorem sw339_16_restriction_isIso {G : IntegralModel c} {s : Sm} (B : LTCrystal G s)
    {T U : DeformationSiteObj G s} (f : T ⟶ U) (hT : IsAffine T.etale.left)
    (hU : IsAffine U.etale.left) {M N : Type} [AddCommGroup M] [Module Γ(U.etale.left, ⊤) M]
    [AddCommGroup N] [Module Γ(T.etale.left, ⊤) N]
    (r : M →ₛₗ[f.schemeHom.appTop.hom] N)
    (eU : letI := B.action U; M ≃ₗ[Γ(U.etale.left, ⊤)] B.sheaf.obj.obj (op U))
    (eT : letI := B.action T; N ≃ₗ[Γ(T.etale.left, ⊤)] B.sheaf.obj.obj (op T))
    (hr : ∀ x, B.sheaf.obj.map f.op (eU x) = eT (r x)) :
    IsIso (ModuleCat.ofHom (linearizeCoh r)) := by
  let := B.action U
  let := B.action T
  obtain ⟨v, hv⟩ := B.change f hT hU
  let e := ((PullbackModule.mapEquiv f.schemeHom.appTop.hom eU).trans v).trans eT.symm
  have he : linearizeCoh r = e.toLinearMap := by
    apply PullbackModule.semilinear_ext
    intro x
    simp only [linearizeCoh_one, LinearEquiv.coe_toLinearMap, e, LinearEquiv.trans_apply,
      PullbackModule.mapEquiv_tmul, hv, hr, LinearEquiv.symm_apply_apply]
  exact (ConcreteCategory.isIso_iff_bijective _).mpr (he.symm ▸ e.bijective)

end CrystalRestriction

section UnitComposition

open CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars CochainComplex.KFlat
open scoped TensorProduct ChangeOfRings

local notation "HC" => DerivedCategory.homologyFunctor

private theorem cce342_restrict_homology_at_complex
    {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (R : C ⥤ D) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (P : CochainComplex C ℤ) (i : ℤ) :
    (HC D i).map (R.mapDerivedCategoryFactors.inv.app P) ≫
        (R.mapDerivedCategoryHomologyIso i).hom.app (DerivedCategory.Q.obj P) =
      (DerivedCategory.homologyFunctorFactors D i).hom.app
          ((R.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
        ((P.sc i).mapHomologyIso R).hom ≫
          R.map ((DerivedCategory.homologyFunctorFactors C i).inv.app P) := by
  have h : (R.mapDerivedCategoryHomologyIso i).hom.app (DerivedCategory.Q.obj P) =
      (HC D i).map (R.mapDerivedCategoryFactors.hom.app P) ≫
        (DerivedCategory.homologyFunctorFactors D i).hom.app
          ((R.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
        ((P.sc i).mapHomologyIso R).hom ≫
          R.map ((DerivedCategory.homologyFunctorFactors C i).inv.app P) := by
    simp only [Functor.mapDerivedCategoryHomologyIso, Functor.mapDerivedCategoryHomologyIsoAux,
      Localization.liftNatIso_hom, Localization.liftNatTrans_app,
      Localization.Lifting.compLeft_iso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_hom_app,
      Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.comp_id,
      Localization.Lifting.compRight_iso]
    rfl
  rw [h, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
    (HC D i).map_id, Category.id_comp]

local notation "extC[" f "]" =>
  Functor.mapHomologicalComplex (ModuleCat.extendScalars f) (ComplexShape.up ℤ)
local notation "cmp[" f "]" =>
  TotalDerivedExtensionScalars.comparison (derivedExtensionScalarsGeneral f)
local notation "hQ" => DerivedCategory.homologyFunctorFactors

/-- On a representative, the comparison sends the class of a cycle to the class
of its image under the degreewise unit. -/
private theorem cce342_unit_at_cycle {A B : Type} [CommRing A] [CommRing B] (p : A →+* B)
    (P : CochainComplex (ModuleCat.{0} A) ℤ) (i : ℤ)
    (x : P.cycles i) (y : (extC[p].obj P).cycles i)
    (hxy : (extC[p].obj P).iCycles i y =
      (ModuleCat.extendRestrictScalarsAdj p).unit.app (P.X i) (P.iCycles i x)) :
    cohomologyUnit p (cmp[p].app P) i ((hQ (ModuleCat.{0} A) i).inv.app P (P.homologyπ i x)) =
      (hQ (ModuleCat.{0} B) i).inv.app (extC[p].obj P) ((extC[p].obj P).homologyπ i y) := by
  let D := derivedExtensionScalarsGeneral.{0,0,0} p
  let R := ModuleCat.restrictScalars.{0} p
  let E := extC[p].obj P
  let c : (bc p).obj (DerivedCategory.Q.obj P) ⟶ DerivedCategory.Q.obj E := D.comparison.app P
  let adj : bc p ⊣ R.mapDerivedCategory := D.adjunction
  let u := ((ModuleCat.extendRestrictScalarsAdj p).mapHomologicalComplex (ComplexShape.up ℤ)).unit.app P
  let FA := HC (ModuleCat.{0} A) i
  let V := R.mapDerivedCategoryHomologyIso i
  have ha : adj.homEquiv (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj E) c =
      DerivedCategory.Q.map u ≫ R.mapDerivedCategoryFactors.inv.app E :=
    (adj.homEquiv_unit _ _ c).trans (@derivedExtensionScalarsAdjunction_unit_app
      A B _ _ p _ _ D.functor D.comparison D.isLeftDerived P)
  have hnat : FA.map (DerivedCategory.Q.map u) ≫ (hQ (ModuleCat.{0} A) i).hom.app
      ((R.mapHomologicalComplex (ComplexShape.up ℤ)).obj E) =
      (hQ (ModuleCat.{0} A) i).hom.app P ≫ HomologicalComplex.homologyMap u i :=
    (hQ (ModuleCat.{0} A) i).hom.naturality u
  have he : FA.map (adj.homEquiv _ _ c) ≫ V.hom.app (DerivedCategory.Q.obj E) =
      (hQ (ModuleCat.{0} A) i).hom.app P ≫
        HomologicalComplex.homologyMap u i ≫ ((E.sc i).mapHomologyIso R).hom ≫
        R.map ((hQ (ModuleCat.{0} B) i).inv.app E) := by
    rw [ha, FA.map_comp, Category.assoc]
    exact (congrArg (FA.map (DerivedCategory.Q.map u) ≫ ·)
      (cce342_restrict_homology_at_complex R E i)).trans ((reassoc_of% hnat) _)
  have hc : ((E.sc i).mapCyclesIso R).hom (HomologicalComplex.cyclesMap u i x) = y := by
    apply ((ModuleCat.mono_iff_injective (E.iCycles i)).mp inferInstance)
    have h₁ := ConcreteCategory.congr_hom
      (ShortComplex.mapCyclesIso_hom_iCycles (E.sc i) R) (HomologicalComplex.cyclesMap u i x)
    have h₂ := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i u i) x
    exact h₁.trans (h₂.trans hxy.symm)
  have hh : ((E.sc i).mapHomologyIso R).hom
      (HomologicalComplex.homologyMap u i (P.homologyπ i x)) = E.homologyπ i y := by
    have h₁ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality u i) x
    have h₂ := ConcreteCategory.congr_hom (ShortComplex.homologyπ_comp_mapHomologyIso_hom
      (E.sc i) R) (HomologicalComplex.cyclesMap u i x)
    exact (congrArg ((E.sc i).mapHomologyIso R).hom h₁).trans
      (h₂.trans (congrArg (E.homologyπ i) hc))
  have hz := ConcreteCategory.congr_hom he ((hQ (ModuleCat.{0} A) i).inv.app P (P.homologyπ i x))
  have hπ := ConcreteCategory.congr_hom (Iso.inv_hom_id_app (hQ (ModuleCat.{0} A) i) P)
    (P.homologyπ i x)
  simp only [ModuleCat.comp_apply, ModuleCat.id_apply] at hz hπ
  let m : coh (DerivedCategory.Q.obj P) i := (hQ (ModuleCat.{0} A) i).inv.app P (P.homologyπ i x)
  exact (congrArg (fun f => f m) (cohomologyUnit_eq p c i)).trans <|
    hz.trans ((congrArg (fun z => (hQ (ModuleCat.{0} B) i).inv.app E
      (((E.sc i).mapHomologyIso R).hom (HomologicalComplex.homologyMap u i z))) hπ).trans
        (congrArg ((hQ (ModuleCat.{0} B) i).inv.app E) hh))

private theorem cce342_exists_extended_cycle {A B : Type} [CommRing A] [CommRing B] (p : A →+* B)
    (P : CochainComplex (ModuleCat.{0} A) ℤ) (i : ℤ) (x : P.cycles i) :
    ∃ y : (extC[p].obj P).cycles i,
      (extC[p].obj P).iCycles i y =
        (ModuleCat.extendRestrictScalarsAdj p).unit.app (P.X i) (P.iCycles i x) := by
  let R := ModuleCat.restrictScalars.{0} p
  let E := extC[p].obj P
  let u := ((ModuleCat.extendRestrictScalarsAdj p).mapHomologicalComplex (ComplexShape.up ℤ)).unit.app P
  let z := HomologicalComplex.cyclesMap u i x
  refine ⟨((E.sc i).mapCyclesIso R).hom z, ?_⟩
  exact (ConcreteCategory.congr_hom (ShortComplex.mapCyclesIso_hom_iCycles (E.sc i) R) z).trans
    (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i u i) x)

private theorem cce342_unit_comp_at_complex {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (p : A →+* B) (q : B →+* D) (P : CochainComplex (ModuleCat.{0} A) ℤ)
    (hP : P.KFlat) (i : ℤ) (m : coh (DerivedCategory.Q.obj P) i) :
    cohomologyUnit q ((derivedExtensionScalarsCompIsoGeneral p q).hom.app (DerivedCategory.Q.obj P))
        i (cohomologyUnit p (𝟙 ((bc p).obj (DerivedCategory.Q.obj P))) i m) =
      cohomologyUnit (q.comp p) (𝟙 ((bc (q.comp p)).obj (DerivedCategory.Q.obj P))) i m := by
  let J := DerivedCategory.Q.obj P
  let E := extC[p].obj P
  let L := extC[q].obj E
  let M := extC[q.comp p].obj P
  let v := (Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp p q).symm
    (ComplexShape.up ℤ)).hom.app P
  let d : (bc q).obj ((bc p).obj J) ⟶ (bc (q.comp p)).obj J :=
    (derivedExtensionScalarsCompIsoGeneral p q).hom.app J
  let HD := HC (ModuleCat.{0} D) i
  let HB := HC (ModuleCat.{0} B) i
  let cp : (bc p).obj J ⟶ DerivedCategory.Q.obj E := cmp[p].app P
  let cq : (bc q).obj (DerivedCategory.Q.obj E) ⟶ DerivedCategory.Q.obj L := cmp[q].app E
  let cr : (bc (q.comp p)).obj J ⟶ DerivedCategory.Q.obj M := cmp[q.comp p].app P
  let dv : DerivedCategory.Q.obj L ⟶ DerivedCategory.Q.obj M := DerivedCategory.Q.map v
  have hcmp : d ≫ cr = (bc q).map cp ≫ cq ≫ dv :=
    derivedExtensionScalarsCompIsoGeneral_hom_app_comp_comparison p q P
  have : IsIso cr :=
    (derivedExtensionScalarsGeneral.{0,0,0} (q.comp p)).comparison_isIso_of_kFlat P hP
  obtain ⟨x, rfl⟩ := (show Function.Surjective (fun x : P.cycles i =>
      (hQ (ModuleCat.{0} A) i).inv.app P (P.homologyπ i x)) from
    (ConcreteCategory.bijective_of_isIso ((hQ (ModuleCat.{0} A) i).inv.app P)).surjective.comp
      ((ModuleCat.epi_iff_surjective (P.homologyπ i)).mp inferInstance)) m
  let m := (hQ (ModuleCat.{0} A) i).inv.app P (P.homologyπ i x)
  let j := cohomologyUnit p (𝟙 ((bc p).obj J)) i
  let k := cohomologyUnit (q.comp p) (𝟙 ((bc (q.comp p)).obj J)) i
  have hright : HD.map cr (k m) = cohomologyUnit (q.comp p) cr i m :=
    (sw339_16_unit_post (q.comp p) (𝟙 _) cr i m).symm.trans
      (congrArg (fun d => cohomologyUnit (q.comp p) d i m) (Category.id_comp cr))
  have hp : HB.map cp (j m) = cohomologyUnit p cp i m :=
    (sw339_16_unit_post p (𝟙 _) cp i m).symm.trans
      (congrArg (fun d => cohomologyUnit p d i m) (Category.id_comp cp))
  have hleft : HD.map cr (cohomologyUnit q d i (j m)) =
      HD.map dv (cohomologyUnit q cq i (cohomologyUnit p cp i m)) :=
    (sw339_16_unit_post q d cr i (j m)).symm.trans <|
      (congrArg (fun d => cohomologyUnit q d i (j m)) hcmp).trans <|
        (sw339_16_unit_pre q cp (cq ≫ dv) i (j m)).trans <|
          (congrArg (cohomologyUnit q (cq ≫ dv) i) hp).trans (sw339_16_unit_post q cq dv i _)
  refine (ConcreteCategory.bijective_of_isIso (HD.map cr)).injective
    (hleft.trans (Eq.trans ?_ hright.symm))
  obtain ⟨y, hy⟩ := cce342_exists_extended_cycle p P i x
  obtain ⟨z, hz⟩ := cce342_exists_extended_cycle q E i y
  let w := HomologicalComplex.cyclesMap v i z
  have hw : M.iCycles i w =
      (ModuleCat.extendRestrictScalarsAdj (q.comp p)).unit.app (P.X i) (P.iCycles i x) := by
    refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i v i) z).trans ?_
    have hv : v.f i = (ModuleCat.extendScalarsComp p q).inv.app (P.X i) := by rfl
    let a := (ModuleCat.extendScalarsComp p q).app (P.X i)
    have hzy : L.iCycles i z = (ModuleCat.extendRestrictScalarsAdj q).unit.app (E.X i)
        ((ModuleCat.extendRestrictScalarsAdj p).unit.app (P.X i) (P.iCycles i x)) :=
      hz.trans (congrArg ((ModuleCat.extendRestrictScalarsAdj q).unit.app (E.X i)) hy)
    exact (congrArg₂ (fun k t => k t) hv hzy).trans <|
      (congrArg a.inv (ModuleCat.extendScalarsComp_hom_app_one_tmul p q (P.X i)
        (P.iCycles i x))).symm.trans (ConcreteCategory.congr_hom a.hom_inv_id _)
  let my := (hQ (ModuleCat.{0} B) i).inv.app E (E.homologyπ i y)
  let mz := (hQ (ModuleCat.{0} D) i).inv.app L (L.homologyπ i z)
  let mw := (hQ (ModuleCat.{0} D) i).inv.app M (M.homologyπ i w)
  have hz' : HD.map dv mz = mw := by
    have hn := (hQ (ModuleCat.{0} D) i).inv.naturality v
    exact (ConcreteCategory.congr_hom hn (L.homologyπ i z)).symm.trans
      (congrArg ((hQ (ModuleCat.{0} D) i).inv.app M)
        (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality v i) z))
  have hu : cohomologyUnit p cp i m = my := cce342_unit_at_cycle p P i x y hy
  have hv : cohomologyUnit q cq i my = mz := cce342_unit_at_cycle q E i y z hz
  exact (congrArg (HD.map dv) ((congrArg (cohomologyUnit q cq i) hu).trans hv)).trans
    (hz'.trans (cce342_unit_at_cycle (q.comp p) P i x w hw).symm)

private theorem cce342_unit_comp {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (p : A →+* B) (q : B →+* D) (r : A →+* D) (hr : q.comp p = r)
    (K : DerivedCategory (ModuleCat.{0} A)) (i : ℤ) (m : coh K i) :
    let d : (bc q).obj ((bc p).obj K) ⟶ (bc (q.comp p)).obj K :=
      (derivedExtensionScalarsCompIsoGeneral p q).hom.app K
    cohomologyUnit q (d ≫ eqToHom (congrArg (fun f => (bc f).obj K) hr)) i
        (cohomologyUnit p (𝟙 ((bc p).obj K)) i m) =
      cohomologyUnit r (𝟙 ((bc r).obj K)) i m := by
  intro d
  subst r
  rw [eqToHom_refl, Category.comp_id]
  obtain ⟨P, b, hP, _, hb, _⟩ := exists_kFlat_resolution.{0,0} (DerivedCategory.Q.objPreimage K)
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hb
  let a := asIso (DerivedCategory.Q.map b) ≪≫ DerivedCategory.Q.objObjPreimageIso K
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    ((HC (ModuleCat.{0} A) i).map a.hom)).surjective m
  have hp := sw339_16_unit_map p a.hom (𝟙 ((bc p).obj K)) (𝟙 ((bc p).obj K)) i x
  have h'p := sw339_16_unit_post p (𝟙 ((bc p).obj (DerivedCategory.Q.obj P))) ((bc p).map a.hom) i x
  have hr := sw339_16_unit_map (q.comp p) a.hom
    (𝟙 ((bc (q.comp p)).obj K)) (𝟙 ((bc (q.comp p)).obj K)) i x
  have h'r := sw339_16_unit_post (q.comp p) (𝟙 ((bc (q.comp p)).obj (DerivedCategory.Q.obj P)))
    ((bc (q.comp p)).map a.hom) i x
  simp only [Category.comp_id, Category.id_comp, (HC (ModuleCat.{0} B) i).map_id,
    (HC (ModuleCat.{0} D) i).map_id] at hp h'p hr h'r
  have hp₀ : cohomologyUnit p ((bc p).map a.hom) i x =
      cohomologyUnit p (𝟙 ((bc p).obj K)) i ((HC (ModuleCat.{0} A) i).map a.hom x) := hp
  have hr₀ : cohomologyUnit (q.comp p) ((bc (q.comp p)).map a.hom) i x =
      cohomologyUnit (q.comp p) (𝟙 ((bc (q.comp p)).obj K)) i
        ((HC (ModuleCat.{0} A) i).map a.hom x) := hr
  rw [← hp₀, h'p, ← sw339_16_unit_pre, ← hr₀, h'r]
  let dP : (bc q).obj ((bc p).obj (DerivedCategory.Q.obj P)) ⟶
      (bc (q.comp p)).obj (DerivedCategory.Q.obj P) :=
    (derivedExtensionScalarsCompIsoGeneral p q).hom.app (DerivedCategory.Q.obj P)
  have hn : (bc q).map ((bc p).map a.hom) ≫ d = dP ≫ (bc (q.comp p)).map a.hom :=
    (derivedExtensionScalarsCompIsoGeneral p q).hom.naturality a.hom
  rw [hn, sw339_16_unit_post]
  exact congrArg ((HC (ModuleCat.{0} D) i).map ((bc (q.comp p)).map a.hom))
    (cce342_unit_comp_at_complex p q P hP i x)

end UnitComposition

/-- Paper: Complete Proposition IV.2.5.4.1, p. 429. Clause c1, the cohomology
of the literal extensions is the crystal of `Hⁱ(K)`, with the natural tensor
comparison on each chart and the restrictions induced by derived tensor. -/
theorem pointCrystal_chartExtensions {s : Sm} (hs : IsIso s.obj.hom)
    (C : DeformedDeRhamAlgebraModel G) (X : {X : Sm // IsProper X.obj.hom}) (i : ℕ)
    (hb : boundedProjectiveCohomology (structureComplex G C X.val)) :
    let K := structureComplex G C X.val
    let J (T : DeformationSiteObj G s) := (bc (coeff T)).obj K
    ∃ (B : LTCrystal G s) (u : IsPointCrystal G B (coh K i))
      (e : ∀ (T : DeformationSiteObj G s) (_ : IsAffine T.etale.left),
        letI := B.action T
        coh (J T) i ≃ₗ[Γ(T.etale.left, ⊤)] B.sheaf.obj.obj (op T)),
      (∀ (T : DeformationSiteObj G s) (hT : IsAffine T.etale.left),
        let j := cohomologyUnit (coeff T) (𝟙 (J T)) i
        IsIso (ModuleCat.ofHom (linearizeCoh j)) ∧
          ∀ m, e T hT (j m) = u.value T hT (PullbackModule.tmul (coeff T) 1 m)) ∧
      ∀ (T U : DeformationSiteObj G s) (f : T ⟶ U) hT hU,
        let r := cohomologyUnit f.schemeHom.appTop.hom (pointChartDerivedChange G f K).hom i
        IsIso (ModuleCat.ofHom (linearizeCoh r)) ∧
          ∀ x, B.sheaf.obj.map f.op (e U hU x) = e T hT (r x) := by
  intro K J
  let : Module.Finite S (coh K i) := (hb.1 i).1
  let : Module.Projective S (coh K i) := (hb.1 i).2
  obtain ⟨B, ⟨u⟩⟩ := tilde_exists G s hs (coh K i)
  let j (T : DeformationSiteObj G s) := cohomologyUnit (coeff T) (𝟙 (J T)) i
  have hj (T : DeformationSiteObj G s) : Function.Bijective (linearizeCoh (j T)) :=
    pointImage_baseChange (coeff T) K hb i
  let v (T : DeformationSiteObj G s) :=
    LinearEquiv.ofBijective (linearizeCoh (j T)) (hj T)
  have hv (T : DeformationSiteObj G s) (m : coh K i) :
      v T (PullbackModule.tmul (coeff T) 1 m) = j T m := linearizeCoh_one (j T) m
  let e (T : DeformationSiteObj G s) (hT : IsAffine T.etale.left) :=
    (v T).symm.trans (u.value T hT)
  have he (T : DeformationSiteObj G s) (hT : IsAffine T.etale.left) (m : coh K i) :
      e T hT (j T m) = u.value T hT (PullbackModule.tmul (coeff T) 1 m) :=
    congrArg (u.value T hT) ((congrArg (v T).symm (hv T m)).symm.trans
      ((v T).symm_apply_apply _))
  refine ⟨B, u, e, fun T hT => ⟨(ConcreteCategory.isIso_iff_bijective _).mpr (hj T), he T hT⟩, ?_⟩
  intro T U f hT hU r
  have hgen (m : coh K i) : B.sheaf.obj.map f.op (e U hU (j U m)) =
      e T hT (r (j U m)) := by
    have hc : r (j U m) = j T m := by
      exact (congrArg (fun d => cohomologyUnit f.schemeHom.appTop.hom d i (j U m))
        (congrArg Iso.hom (pointChartDerivedChange_def G f K))).trans
        (cce342_unit_comp (coeff U) f.schemeHom.appTop.hom (coeff T)
          (pointChart_coeff_comp G f) K i m)
    rw [hc, he, he]
    exact u.change f hT hU m
  let := B.action U
  let := B.action T
  have hres (x : coh (J U) i) : B.sheaf.obj.map f.op (e U hU x) = e T hT (r x) := by
    obtain ⟨y, rfl⟩ := (v U).surjective x
    induction y using PullbackModule.inductionOn with
    | tmul a m =>
        have ha : PullbackModule.tmul (coeff U) a m =
            a • PullbackModule.tmul (coeff U) 1 m := by
          rw [PullbackModule.smul_tmul, mul_one]
        rw [ha, (v U).map_smul, (e U hU).map_smul, B.map_smul,
          r.map_smulₛₗ, (e T hT).map_smul, hv, hgen]
    | add x y hx hy => simp only [map_add, hx, hy]
  exact ⟨sw339_16_restriction_isIso B f hT hU r (e U hU) (e T hT) hres, hres⟩

/-- Paper: Complete Proposition IV.2.5.4.1, p. 429. Clause c3, the higher
direct image computed on the charts is the crystal of `Hⁱ(K)` under (IV.2.5.4.3).
The crystal restrictions are the maps induced by the relative complexes. -/
theorem pointCrystal_chartDirectImage {s : Sm} (hs : IsIso s.obj.hom)
    (C : DeformedDeRhamAlgebraModel G) (X : {X : Sm // IsProper X.obj.hom}) (i : ℕ)
    (hb : boundedProjectiveCohomology (structureComplex G C X.val))
    (D : ChartImageWithChanges G s (structureComplex G C X.val)) :
    let K := structureComplex G C X.val
    ∃ (B : LTCrystal G s) (u : IsPointCrystal G B (coh K i))
      (e : ∀ (T : DeformationSiteObj G s) (_ : IsAffine T.etale.left),
        letI := B.action T
        coh (D.relative T) i ≃ₗ[Γ(T.etale.left, ⊤)] B.sheaf.obj.obj (op T)),
      (∀ (T : DeformationSiteObj G s) (hT : IsAffine T.etale.left),
        let j := cohomologyUnit (coeff T) (D.baseChange T hT).hom i
        IsIso (ModuleCat.ofHom (linearizeCoh j)) ∧
          ∀ m, e T hT (j m) = u.value T hT (PullbackModule.tmul (coeff T) 1 m)) ∧
      ∀ (T U : DeformationSiteObj G s) (f : T ⟶ U) hT hU,
        let r := cohomologyUnit f.schemeHom.appTop.hom (D.change f hT hU) i
        IsIso (ModuleCat.ofHom (linearizeCoh r)) ∧
          ∀ x, B.sheaf.obj.map f.op (e U hU x) = e T hT (r x) := by
  intro K
  obtain ⟨B, u, e, he, hr⟩ := pointCrystal_chartExtensions G hs C X i hb
  let J (T : DeformationSiteObj G s) := (bc (coeff T)).obj K
  let H (T : DeformationSiteObj G s) := DerivedCategory.homologyFunctor (ModuleCat.{0} Γ(T.etale.left, ⊤)) i
  let v (T : DeformationSiteObj G s) (hT : IsAffine T.etale.left) :=
    ((H T).mapIso (D.baseChange T hT)).toLinearEquiv
  let e' (T : DeformationSiteObj G s) (hT : IsAffine T.etale.left) :=
    (v T hT).symm.trans (e T hT)
  refine ⟨B, u, e', ?_, ?_⟩
  · intro T hT j
    let j₀ := cohomologyUnit (coeff T) (𝟙 (J T)) i
    have hj (m : coh K i) : j m = v T hT (j₀ m) := by
      let b := (D.baseChange T hT).hom
      exact (congrArg (fun k => cohomologyUnit (coeff T) k i m) (Category.id_comp b).symm).trans
        (sw339_16_unit_post (coeff T) (𝟙 (J T)) b i m)
    have hi := (he T hT).1
    let w := (asIso (ModuleCat.ofHom (linearizeCoh j₀))).toLinearEquiv.trans (v T hT)
    have hw : linearizeCoh j = w.toLinearMap := by
      apply PullbackModule.semilinear_ext
      intro m
      rw [linearizeCoh_one]
      exact (hj m).trans (congrArg (v T hT) (linearizeCoh_one j₀ m).symm)
    refine ⟨(ConcreteCategory.isIso_iff_bijective _).mpr (hw.symm ▸ w.bijective), fun m => ?_⟩
    refine (congrArg (e' T hT) (hj m)).trans ?_
    exact (congrArg (e T hT) ((v T hT).symm_apply_apply _)).trans ((he T hT).2 m)
  · intro T U f hT hU r
    let q := f.schemeHom.appTop.hom
    let d := (pointChartDerivedChange G f K).hom
    let a := (D.baseChange U hU).hom
    let b := (D.baseChange T hT).hom
    have hd : (bc q).map a ≫ D.change f hT hU = d ≫ b :=
      D.baseChange_naturality f hT hU
    have hres (x : coh (J U) i) :
        r (v U hU x) = v T hT (cohomologyUnit q d i x) := by
      exact ((sw339_16_unit_pre q a (D.change f hT hU) i x).symm.trans
        (congrArg (fun m => cohomologyUnit q m i x) hd)).trans
          (sw339_16_unit_post q d b i x)
    have hh (x : coh (D.relative U) i) :
        B.sheaf.obj.map f.op (e' U hU x) = e' T hT (r x) := by
      obtain ⟨y, rfl⟩ := (v U hU).surjective x
      have hU' : e' U hU (v U hU y) = e U hU y :=
        congrArg (e U hU) ((v U hU).symm_apply_apply y)
      have hT' : e' T hT (r (v U hU y)) = e T hT (cohomologyUnit q d i y) :=
        (congrArg (e' T hT) (hres y)).trans
          (congrArg (e T hT) ((v T hT).symm_apply_apply _))
      exact ((congrArg (B.sheaf.obj.map f.op) hU').trans ((hr T U f hT hU).2 y)).trans hT'.symm
    exact ⟨sw339_16_restriction_isIso B f hT hU r (e' U hU) (e' T hT) hh, hh⟩

section Witness

private theorem sw328_69_emptyChart_parameter {s : Sm} (E : EmptyCharts G s) :
    coeff (E.T 0) PowerSeries.X = 0 ∧ coeff (E.T 1) PowerSeries.X ≠ 0 := by
  have hb : factorialSeries G 1 = 1 := by
    rw [factorialSeries]
    trans ∏ᶠ _ : IsDedekindDomain.HeightOneSpectrum (𝓞 F), (1 : S)
    · apply congrArg finprod
      funext v
      simp only [Finset.Icc_self, Finset.prod_singleton, pow_one,
        Nat.div_eq_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v), pow_zero]
    · exact finprod_one
  constructor
  · rw [← RingHom.mem_ker, (E.quotient 0).2, baseFactorialSystem_level, hb, pow_one, mul_one]
    exact Ideal.subset_span (Set.mem_singleton _)
  · intro he
    have hh : PowerSeries.X ∈ (baseFactorialSystem G).level 2 := by
      rw [← (E.quotient 1).2]
      exact he
    rw [baseFactorialSystem_level, Ideal.mem_span_singleton] at hh
    have hd := (PowerSeries.X_pow_dvd_iff.mp ((dvd_mul_right _ _).trans hh)) 1 (by decide)
    rw [PowerSeries.coeff_one_X] at hd
    exact one_ne_zero hd

/-- The joint witness is the degree-zero structure cohomology of the identity
family over the point. On the empty chart of level two the parameter times a
rank-one generator survives, and the reduction to level one kills it. -/
theorem pointCrystal_chartChanges_witness :
    ∃ (C : DeformedDeRhamAlgebraModel G) (A : FamilyAtPoint G C 0),
      let K := structureComplex G C A.fibre
      let E := A.empty
      let L (T : DeformationSiteObj G A.s) := (bc (coeff T)).obj K
      ∃ D : ChartImageWithChanges G A.s K,
        IsIso A.f.hom.left ∧ IsIso A.y.hom.left ∧ IsProper A.fibre.obj.hom ∧
        boundedProjectiveCohomology K ∧ Nonempty (coh K 0 ≃ₗ[S] S) ∧
        ∃ m : coh K 0,
          let f := E.step 0
          let z := cohomologyUnit (coeff (E.T 1)) (𝟙 (L (E.T 1))) 0 ((PowerSeries.X : S) • m)
          let w := cohomologyUnit (coeff (E.T 1)) (D.baseChange (E.T 1) (E.affine 1)).hom 0
            ((PowerSeries.X : S) • m)
          z ≠ 0 ∧ cohomologyUnit f.schemeHom.appTop.hom (pointChartDerivedChange G f K).hom 0 z = 0 ∧
          w ≠ 0 ∧ cohomologyUnit f.schemeHom.appTop.hom (D.change f (E.affine 0) (E.affine 1)) 0 w = 0 := by
  obtain ⟨C, _, A, hf, hy, hp, hb, _, ⟨v⟩, _⟩ := pointCrystal_witness G
  let K := structureComplex G C A.fibre
  let E := A.empty
  let L (T : DeformationSiteObj G A.s) := (bc (coeff T)).obj K
  let D : ChartImageWithChanges G A.s K :=
    { relative := L
      baseChange := fun _ _ ↦ Iso.refl _
      change := fun f _ _ ↦ (pointChartDerivedChange G f K).hom
      baseChange_naturality := by
        intro T U f hT hU
        simp only [Iso.refl_hom, Category.comp_id]
        let r := (pointChartDerivedChange G f K).hom
        exact (congrArg (· ≫ r) ((bc f.schemeHom.appTop.hom).map_id (L U))).trans
          (Category.id_comp r) }
  let a := coeff (E.T 1)
  let q := (E.step 0).schemeHom.appTop.hom
  let u := cohomologyUnit a (𝟙 (L (E.T 1))) 0
  let r := cohomologyUnit q (pointChartDerivedChange G (E.step 0) K).hom 0
  let m := v.symm 1
  obtain ⟨hzero, hnonzero⟩ := sw328_69_emptyChart_parameter G E
  have hn : u ((PowerSeries.X : S) • m) ≠ 0 := by
    intro hz
    have hinj := (pointImage_baseChange a K hb 0).injective
    have ht : PullbackModule.tmul a 1 ((PowerSeries.X : S) • m) = 0 :=
      hinj ((linearizeCoh_one u _).trans (hz.trans (map_zero _).symm))
    let e := (PullbackModule.mapEquiv a v).trans (PullbackModule.selfEquiv a)
    have he := (congrArg e ht).trans (map_zero e)
    rw [LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul, map_smul,
      LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one, PullbackModule.selfEquiv_tmul,
      one_mul] at he
    exact hnonzero he
  have hr : r (u ((PowerSeries.X : S) • m)) = 0 := by
    have hq : q (a PowerSeries.X) = 0 :=
      (RingHom.congr_fun (pointChart_coeff_comp G (E.step 0)) PowerSeries.X).trans hzero
    rw [map_smulₛₗ, map_smulₛₗ, hq, zero_smul]
  exact ⟨C, A, D, hf, hy, hp, hb, ⟨v⟩, m, hn, hr, hn, hr⟩

end Witness

end Masullo.PartIV.Shtukas
