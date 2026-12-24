module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralLocalization_Fibre
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.ZariskiCharts
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralLocalization_Model_Imports

/-! # A simultaneous model on smooth schemes

Complete Proposition I.3.1.4.2, pp. 80–81. Use a single pair of big-site
resolutions for all schemes. On each small site the strict maps under
the affine rule recover the prescribed Zariski and étale comparison.
-/

noncomputable section
namespace Masullo.ADII.Hab.PrimePower.SpectralConstruction

open CategoryTheory Limits HomologicalComplex DerivedCategory AlgebraicGeometry Opposite
open Masullo.ADII.Affine Masullo.Complete.Globalisation Masullo.Complete.UncompletedCrystalline
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "Sp" => smoothSpec.rightOp
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "CxH" => CochainComplex ModH ℤ
local notation "nerve" => (Original.ordinary ⋙ ComplexShape.embeddingUpNat.extendFunctor ModH)

local notation "Zar" => (Functor.restrictedTopology Descent.smoothSchemes.ι Scheme.zariskiTopology)
local notation "BigEt" => (Functor.restrictedTopology Descent.smoothSchemes.ι Scheme.etaleTopology)

attribute [local instance] SmoothSite.sheafifyZar SmoothSite.sheafifyEt

/-- Joint resolutions under the affine rule. In particular, the change
of topology is a single chain map natural on smooth schemes. -/
public structure LocalizationModel where
  rule : SmSchᵒᵖ ⥤ CxH
  affine : habiroCohomologyComplex ≅ Sp ⋙ rule
  zar : HyperModel Zar rule
  et : HyperModel BigEt rule
  zar_mono : ∀ i, Mono ((presheafToSheaf Zar ModH).map
    (Functor.whiskerRight zar.unit (HomologicalComplex.eval _ _ i)))
  et_mono : ∀ i, Mono ((presheafToSheaf BigEt ModH).map
    (Functor.whiskerRight et.unit (HomologicalComplex.eval _ _ i)))
  changeTopology : zar.val ⟶ et.val
  unit_change : zar.unit ≫ changeTopology = et.unit

namespace LocalizationModel

/-- Existence with the same resolutions for every prime and every scheme. -/
public theorem exists_model : Nonempty LocalizationModel := by
  have ff : (Sp).FullyFaithful :=
    (show smoothSpec.FullyFaithful from
      Functor.FullyFaithful.ofCompFaithful (G := Descent.smoothSchemes.ι)
        (smoothRings.fullyFaithfulι.op.comp _root_.AlgebraicGeometry.Spec.fullyFaithful)).rightOp
  obtain ⟨P, e, hP⟩ := ChartResolution.extend_rule ff
  obtain ⟨_, iz⟩ := SmoothSite.Zariski.sheaf_category
  obtain ⟨_, ie, _⟩ := SmoothSite.site
  obtain ⟨B, hb⟩ := ChartResolution.resolve_mono Zar P (-1) hP
  obtain ⟨E, he⟩ := ChartResolution.resolve_mono BigEt P (-1) hP
  obtain ⟨m, hm⟩ := SmoothSite.change_topology B hb E
  exact ⟨P, e, B, E, hb, he, m, hm⟩

variable (M : LocalizationModel)

/-- The completed unit followed by the smooth-site resolution. -/
@[expose] public def unit : nerve ⟶ Sp ⋙ M.et.val :=
  habiroCohomologyComplexUnit ≫ M.affine.hom ≫ Functor.whiskerLeft Sp M.et.unit

/-- On a chosen small site, evaluate the strict Zariski resolution by an
actual morphism under the affine unit, compatible with all projections. -/
public theorem zariski_comparison {Y : SmSch} (T : ThreeValues Y) :
    ∃ (b : ((openChart Y).op ⋙ Descent.chartRings Y ⋙ Sp) ⋙ M.zar.val ⟶ T.zar.val)
      (w : M.zar.val.obj (op Y) ⟶ limit T.zar.val),
      Functor.whiskerLeft ((openChart Y).op ⋙ Descent.chartRings Y)
        (M.affine.hom ≫ Functor.whiskerLeft Sp M.zar.unit) ≫ b = T.zar.unit ∧ QuasiIso w ∧ (∀ V, QuasiIso (b.app V)) ∧
      ∀ V, w ≫ limit.π T.zar.val V =
        M.zar.val.map (chartMap Y ((openChart Y).obj V.unop)).op ≫ b.app V :=
  SmoothSite.open_comparison_pointwise M.zar M.zar_mono M.affine Y T.zar

/-- Identify the common Zariski model with a given model on affine opens. -/
public def zariskiIso {Y : SmSch} (T : ThreeValues Y) :
    Q.obj (M.zar.val.obj (op Y)) ≅ T.zar.sections :=
  @asIso _ _ _ _ _ ((isIso_Q_map_iff_quasiIso _ _).mpr
    (M.zariski_comparison T).choose_spec.choose_spec.2.1)

/-- The Zariski identification uses the section map under the given affine unit. -/
public theorem zariskiIso_hom {Y : SmSch} (T : ThreeValues Y) :
    (M.zariskiIso T).hom = Q.map (M.zariski_comparison T).choose_spec.choose := by rfl

variable (p : Nat.Primes) (n : ℕ) [NeZero n]

/-- The strict change of topology is an equivalence on each localized fibre. -/
public theorem change_iso (hn : n = p.val) (Y : SmSch) :
    IsIso ((localFibreFunctor p n).map (Q.map (M.changeTopology.app (op Y)))) := by
  obtain ⟨T⟩ := exists_threeValues Y
  obtain ⟨b,w,hu,hw,_,hπ⟩ := M.zariski_comparison T
  obtain ⟨c,v,hc,_,hv,hvπ⟩ :=
    ChartResolution.simultaneous SmoothSite.site.2.2 M.affine M.et M.et_mono Y T.et
  have h := SmoothSite.second_arrow T M.affine M.zar.unit M.et.unit M.changeTopology M.unit_change
    (SmoothSite.local_open M.zar Y) b w hu hπ c v hc hvπ
  let G := localFibreFunctor p n
  have := isIso_localFibre_zariskiToEtale T p n hn
  have hcomp : IsIso (G.map (Q.map (M.changeTopology.app (op Y))) ≫ G.map (Q.map v)) := by
    erw [← G.map_comp, h, G.map_comp]
    exact IsIso.comp_isIso' (inferInstanceAs (IsIso (G.map (Q.map w)))) this
  exact IsIso.of_isIso_comp_right _ (G.map (Q.map v))

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. Change of topology on
localized fibres, natural for every pullback. -/
public def changeIso (hn : n = p.val) :
    M.zar.val ⋙ Q ⋙ localFibreFunctor p n ≅ M.et.val ⋙ Q ⋙ localFibreFunctor p n :=
  NatIso.ofComponents (fun Y => @asIso _ _ _ _ _ (M.change_iso p n hn Y.unop))
    (fun f => (Functor.whiskerRight M.changeTopology (Q ⋙ localFibreFunctor p n)).naturality f)

/-- The strict complex used both on a scheme and on its affine opens. -/
@[expose] public def model : SmSchᵒᵖ ⥤ CochainComplex (ModuleCat.{0} (localCycl p n)) ℤ :=
  M.et.val ⋙ strictFibre p n

/-- The strict model naturally realizes the localized Zariski sections. -/
public def modelIso (hn : n = p.val) :
    M.model p n ⋙ Q ≅ M.zar.val ⋙ Q ⋙ localFibreFunctor p n :=
  Functor.isoWhiskerLeft M.et.val (strictFibreIso p n (hn ▸ p.property.one_lt)) ≪≫
    (M.changeIso p n hn).symm

private theorem etale_unit (hn : n = p.val) (A : Sm) :
    IsIso ((localFibreFunctor p n).map
      (Q.map ((M.affine.hom ≫ Functor.whiskerLeft Sp M.et.unit).app A))) := by
  let Y := smoothSpec.obj (op A)
  obtain ⟨T⟩ := exists_threeValues Y
  obtain ⟨b,_,h,hb,_,_⟩ :=
    ChartResolution.simultaneous SmoothSite.site.2.2 M.affine M.et M.et_mono Y T.et
  let e : Y.obj ≅ Spec A.obj := Iso.refl _
  let U : Y.obj.AffineEtaleᵒᵖ := op (Scheme.AffineEtale.mk e.inv)
  let u := M.affine.hom ≫ Functor.whiskerLeft Sp M.et.unit
  let F := Q ⋙ localFibreFunctor p n
  have hc : cycl n ∈ primePowerScalars := by
    have ht := cycl_mem_primePowerScalars (p := p.val) p.property (le_refl 1)
    rwa [pow_one, ← hn] at ht
  have he : F.map (u.app A) ≫ F.map (b.app U) = F.map (T.et.unit.app U) :=
    (F.map_comp _ _).symm.trans (congrArg F.map (NatTrans.congr_app h U))
  have hi : IsIso (F.map (b.app U)) :=
    (localFibreFunctor p n).map_isIso (Q.map (b.app U))
  have hcomp : IsIso (F.map (u.app A) ≫ F.map (b.app U)) := by
    rw [he]
    exact isIso_localFibre_map p n (hn ▸ p.property.one_lt) _ (affine_unit_reduction hc T.et U)
  change IsIso (F.map (u.app A))
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hi hcomp

/-- The actual affine unit becomes a quasi-isomorphism after taking the strict fibre. -/
public theorem unit_quasiIso (hn : n = p.val) (A : Sm) :
    QuasiIso ((strictFibre p n).map (M.unit.app A)) := by
  have h : 1 < n := hn ▸ p.property.one_lt
  have ht : IsTaylorOrCyclotomic (cycl n) := Or.inr ⟨n, h, rfl⟩
  have hu := isIso_habiroCohomologyComplexUnit_reduction ht (s := 1) le_rfl
  rw [pow_one] at hu
  apply strictFibre_quasiIso p n h
  change IsIso ((localFibreFunctor p n).map (Q.map (habiroCohomologyComplexUnit.app A ≫
    (M.affine.hom ≫ Functor.whiskerLeft Sp M.et.unit).app A)))
  erw [Functor.map_comp, Functor.map_comp]
  exact IsIso.comp_isIso' (isIso_localFibre_map p n h _
    ((NatTrans.isIso_iff_isIso_app _).mp hu A)) (M.etale_unit p n hn A)

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The given Zariski unit
on every affine open induces an isomorphism on the localized fibre. -/
public theorem zariski_unit (hn : n = p.val) {Y : SmSch} (T : ThreeValues Y)
    (W : (AffOpens Y)ᵒᵖ) :
    IsIso ((localFibreFunctor p n).map (Q.map (T.zar.unit.app W))) := by
  let M := exists_model.some
  let F := Q ⋙ localFibreFunctor p n
  let a := M.affine.hom ≫ Functor.whiskerLeft Sp M.zar.unit
  let u := M.affine.hom ≫ Functor.whiskerLeft Sp M.et.unit
  let v := Functor.whiskerLeft Sp M.changeTopology
  have ha : a ≫ v = u := by
    dsimp only [a, v, u]
    rw [Category.assoc, ← Functor.whiskerLeft_comp, M.unit_change]
  let U := (openChart Y).op ⋙ Descent.chartRings Y
  let A := U.obj W
  have he : F.map (a.app A) ≫ F.map (v.app A) = F.map (u.app A) :=
    (F.map_comp _ _).symm.trans (congrArg F.map (NatTrans.congr_app ha A))
  have h : IsIso (F.map (a.app A) ≫ F.map (v.app A)) := by
    rw [he]
    exact M.etale_unit p n hn A
  have hv : IsIso (F.map (v.app A)) := M.change_iso p n hn (smoothSpec.obj (op A))
  have hi : IsIso (F.map (a.app A)) := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hv h
  obtain ⟨b,_,hu,_,hb,_⟩ := M.zariski_comparison T
  have ht : F.map (a.app A) ≫ F.map (b.app W) = F.map (T.zar.unit.app W) :=
    (F.map_comp _ _).symm.trans (congrArg F.map (NatTrans.congr_app hu W))
  change IsIso (F.map (T.zar.unit.app W))
  rw [← ht]
  exact IsIso.comp_isIso' hi ((localFibreFunctor p n).map_isIso (Q.map (b.app W)))

end LocalizationModel
end Masullo.ADII.Hab.PrimePower.SpectralConstruction
