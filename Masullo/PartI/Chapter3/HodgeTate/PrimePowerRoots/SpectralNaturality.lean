module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralFormsPullback
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralAbutments
public import Masullo.PartI.Chapter2.Crystals.RawSitePullback
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralNaturality_Imports

/-! # Pullbacks for both Hodge–Tate spectral sequences

Complete Proposition I.3.1.4.2, p. 81. Resolve the restriction of the strict
localized complex to the small affine charts. The unit of the right Kan
extension is a quasi-isomorphism by descent on affine opens. This identifies
the abutment of the chart spectral sequence as a diagram, including its maps.

Compare the étale model on the smooth site with the pairs of étale charts.
The site pullback is determined by the two restrictions after reduction at
the cyclotomic divisor.
-/

noncomputable section
namespace Masullo.ADII.Hab.PrimePower

open CategoryTheory Limits HomologicalComplex DerivedCategory AlgebraicGeometry Opposite
open Masullo.Complete Masullo.Complete.Globalisation Masullo.Complete.UncompletedCrystalline
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open Masullo.ADIV.Interpolation.HodgeTateSpectral
open Descent.SmallCharts

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SchFT" => (ObjectProperty.FullSubcategory
  (fun Y : SmSch => QuasiCompact (specZIsTerminal.from Y.obj)))
local notation "incl" => Functor.op (ObjectProperty.ι (fun Y : SmSch =>
  QuasiCompact (specZIsTerminal.from Y.obj)))
local notation "Mod" R:arg => (ModuleCat R : Type 1)
local notation "Cx" R:arg => CochainComplex (Mod R) ℤ
local notation "Sp" => smoothSpec.rightOp
local notation "upZ" => ComplexShape.up ℤ
local notation "H[" p "," n "," d "]" =>
  DerivedCategory.homologyFunctor (Mod (localCycl p n)) (d : ℤ)

namespace SpectralConstruction

section Charts

open Augmented
attribute [local instance] diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {R : Type} [CommRing R]

/-- Extend a map on the affine charts by adjunction in every degree. -/
private def extendCharts (F : SchFTᵒᵖ ⥤ Cx R) {J : CochainComplex (Cᵒᵖ ⥤ Mod R) ℤ}
    (a : transpose.obj (formsInclusion.op ⋙ F) ⟶ J) :
    F ⟶ ((chartRan R).mapHomologicalComplex upZ |>.obj J).asFunctor :=
  let A := formsInclusion.op.ranAdjunction (Mod R)
  let b (k : ℤ) := A.homEquiv (F ⋙ eval _ _ k) (J.X k) (a.f k)
  { app X :=
      { f := fun k => (b k).app X
        comm' := fun i j _ => NatTrans.congr_app
          (A.homEquiv_naturality_left_square (Functor.whiskerLeft F (dNatTrans _ _ i j))
            (a.f j) (a.f i) (J.d i j) (a.comm i j).symm).symm X }
    naturality := fun _ _ f => hom_ext _ _ fun k => (b k).naturality f }

private theorem extendCharts_π (F : SchFTᵒᵖ ⥤ Cx R) {J : CochainComplex (Cᵒᵖ ⥤ Mod R) ℤ}
    (a : transpose.obj (formsInclusion.op ⋙ F) ⟶ J) (k : ℤ)
    (X : SchFTᵒᵖ) (i : Cᵒᵖ) (f : X ⟶ formsInclusion.op.obj i) :
    ((extendCharts F a).app X).f k ≫ ((chartRan R).obj (J.X k)).map f ≫
        (formsInclusion.op.ranCounit.app (J.X k)).app i =
      (F.map f).f k ≫ (a.f k).app i := by
  let A := formsInclusion.op.ranAdjunction (Mod R)
  let b := A.homEquiv (F ⋙ eval _ _ k) (J.X k) (a.f k)
  have e : Functor.whiskerLeft formsInclusion.op b ≫ formsInclusion.op.ranCounit.app (J.X k) =
      a.f k := by
    rw [← Functor.ranAdjunction_counit]
    exact (A.homEquiv _ _).symm_apply_apply _
  change b.app X ≫ _ ≫ _ = _
  erw [← Category.assoc, ← b.naturality, Category.assoc]
  exact congrArg ((F.map f).f k ≫ ·) (NatTrans.congr_app e i)

variable (M : LocalizationModel) (p : Nat.Primes) (n : ℕ) [NeZero n]
local notation "O" => localCycl p n
local notation "D" => (equiv.functor.leftOp ⋙ Sp ⋙ M.model p n)
local notation "F" => (incl ⋙ M.model p n)

/-- Changing the chosen representatives of the spectra does not change the
augmentation. Here the arrows to the scheme include the spectrum isomorphisms. -/
private def representatives (Y : SchFT) :
    openRings Y.obj ⋙ Sp ≅ openCharts Y.obj ⋙ equiv.functor.leftOp ⋙ Sp :=
  NatIso.ofComponents (fun i => Iso.op (ObjectProperty.isoMk Descent.smoothSchemes
    (X := (openCharts Y.obj ⋙ equiv.functor.leftOp ⋙ Sp).obj i |>.unop)
    (Y := (openRings Y.obj ⋙ Sp).obj i |>.unop) (specIso ((openRings Y.obj).obj i))))
    (fun f => Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
      (specIso_hom_naturality ((openRings Y.obj).map f)).symm))

private theorem lift_quasi (Y : SchFT) (hn : n = p.val)
    (J : CochainComplex.Plus (Cᵒᵖ ⥤ Mod O))
    (hi : ∀ m, Injective (J.obj.X m))
    (a : transpose.obj D ⟶ J.obj) (ha : QuasiIso a) :
    let u := Functor.isoWhiskerRight (representatives Y) (M.model p n)
    let b := complexOfFunctorsToFunctorToComplex.map a
    QuasiIso (Augmented.lift ((Cone.postcompose
      (u.hom ≫ Functor.whiskerLeft (openCharts Y.obj) b)).obj (M.opens p n Y.obj))) := by
  intro u b
  let r := openCharts Y.obj
  let v := u.hom ≫ Functor.whiskerLeft r b
  have hb : CochainComplex.plus _ (transpose.obj (r ⋙ J.obj.asFunctor)) :=
    CochainComplex.plus_mapHomologicalComplex_obj ((Functor.whiskeringLeft _ _ (Mod O)).obj r) J.property
  have hv (i) : QuasiIso (v.app i) :=
    quasiIso_comp (u.hom.app i) (b.app (r.obj i))
      (hφ' := (HomologicalComplex.quasiIso_iff_evaluation a).mp ha (r.obj i))
  have hc := (post (M.opens p n Y.obj) v (M.model_bound p n (openRings Y.obj ⋙ Sp)) hb hv).mp
    (M.open_descent p n hn Y)
  exact (acyclic_iff _ hb (fun k => by
    have := openCharts_injective Y _ (hi k)
    exact lim.rightAcyclic_of_injective (r ⋙ J.obj.X k))).mp hc

private theorem extendCharts_quasi (Y : SchFT) (hn : n = p.val)
    (J : CochainComplex.Plus (Cᵒᵖ ⥤ Mod O)) (hi : ∀ m, Injective (J.obj.X m))
    (a : transpose.obj D ⟶ J.obj) (ha : QuasiIso a) (e : Plus.Q.obj J ≅ chartPlus p n) :
    QuasiIso ((extendCharts F a).app (op Y)) := by
  obtain ⟨g, hg, hπ⟩ := chartFibre_restrict_resolution p n hn Y J hi e
  let u := Functor.isoWhiskerRight (representatives Y) (M.model p n)
  let b := complexOfFunctorsToFunctorToComplex.map a
  let c := (Cone.postcompose (u.hom ≫ Functor.whiskerLeft (openCharts Y.obj) b)).obj
    (M.opens p n Y.obj)
  have h : (extendCharts F a).app (op Y) ≫ g.hom = Augmented.lift c := by
    apply (isLimitConeOfHasLimitEval (openCharts Y.obj ⋙ J.obj.asFunctor)).hom_ext
    intro i
    erw [Augmented.lift_π]
    apply hom_ext
    intro k
    let V := (openChart Y.obj).obj ((openIndex Y.obj).obj i).unop
    let s :
      smoothSpec.obj (op (equiv.functor.leftOp.obj ((openCharts Y.obj).obj i))) ⟶
        smoothSpec.obj (op ((openRings Y.obj).obj i)) :=
      ObjectProperty.homMk (specIso ((openRings Y.obj).obj i)).hom
    let t : formsInclusion.obj ((openCharts Y.obj).obj i).unop ⟶ Y :=
      ObjectProperty.homMk (s ≫ chartMap Y.obj V)
    change (((extendCharts F a).app (op Y)).f k ≫ g.hom.f k) ≫
        limit.π (openCharts Y.obj ⋙ J.obj.X k) i =
      ((M.model p n).map (chartMap Y.obj V).op ≫ (M.model p n).map s.op ≫
        b.app ((openCharts Y.obj).obj i)).f k
    erw [Category.assoc, hπ, ← Category.assoc ((M.model p n).map _), ← (M.model p n).map_comp]
    exact extendCharts_π F a k (op Y) _ t.op
  exact (quasiIso_iff_comp_right _ g.hom).mp (h.symm ▸ lift_quasi M p n Y hn J hi a ha)

private def homologyDiagram (K : CochainComplex (SchFTᵒᵖ ⥤ Mod R) ℤ) (d : ℤ) :
    K.asFunctor ⋙ Q ⋙ DerivedCategory.homologyFunctor _ d ≅ K.homology d := by
  let D₀ := K.sc d
  let ev := evaluation SchFTᵒᵖ (Mod R)
  refine Functor.isoWhiskerLeft K.asFunctor (homologyFunctorFactors _ d) ≪≫
    NatIso.ofComponents (fun X => D₀.mapHomologyIso (ev.obj X)) ?_
  intro X Y f
  change ShortComplex.homologyMap (D₀.mapNatTrans (ev.map f)) ≫
      (D₀.mapHomologyIso (ev.obj Y)).hom =
    (D₀.mapHomologyIso (ev.obj X)).hom ≫ (ev.map f).app D₀.homology
  rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The spectral sequence construction and the open model carry the same
total cohomology functor, via a single resolution on the small charts. -/
private theorem totalIso (hn : n = p.val) (d : ℕ) :
    Nonempty ((Plus.homologyFunctor _ (d : ℤ)).obj
      ((chartRan O).rightDerivedFunctorPlus.obj (chartPlus p n)) ≅
      M.openDiagram p n hn ⋙ H[p,n,d]) := by
  obtain ⟨b, hb⟩ := M.model_bound p n (equiv.functor.leftOp ⋙ Sp)
  have : (transpose.obj D).IsStrictlyGE b := hb
  obtain ⟨I, a, ha, hi, hI⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (transpose.obj D) b
  let J : CochainComplex.Plus (Cᵒᵖ ⥤ Mod O) := ⟨I, b, hI⟩
  let e : Plus.Q.obj J ≅ chartPlus p n :=
    Plus.ι.preimageIso (Y := Plus.Q.obj ⟨transpose.obj D, b, hb⟩) (asIso (Q.map a)).symm ≪≫
      M.affineIso p n hn equiv.functor.leftOp
  let K := ((chartRan O).mapHomologicalComplex upZ).obj I
  let w := Functor.whiskerRight (extendCharts F a) Q
  have hw : IsIso w := (NatTrans.isIso_iff_isIso_app _).mpr fun X =>
    (isIso_Q_map_iff_quasiIso _ _).mpr (extendCharts_quasi M p n X.unop hn J hi a ha e)
  let l := (M.openFibreNatIso p n hn) ≪≫
    Functor.isoWhiskerLeft incl (M.modelIso p n hn).symm ≪≫ asIso w
  have hu := CrystallineSite.PairedSite.limit_unit_isIso (chartRan O) J hi
  let v := (chartRan O).rightDerivedFunctorPlus.mapIso e.symm ≪≫
    (asIso ((chartRan O).rightDerivedFunctorPlusUnit.app J)).symm
  exact ⟨(Plus.homologyFunctor _ (d : ℤ)).mapIso v ≪≫ (homologyFunctorFactors _ _).app K ≪≫
    (homologyDiagram K (d : ℤ)).symm ≪≫ Functor.isoWhiskerRight l.symm H[p,n,d]⟩

end Charts

section Transport

variable {V : Type*} [Category* V] [Abelian V] {X Y : V}

private theorem transport_graded (e : X ≅ Y) {A B : Subobject X} (h : A ≤ B) :
    Nonempty (cokernel (Subobject.ofLE A B h) ≅
      cokernel (Subobject.ofLE _ _ ((Subobject.mapIsoToOrderIso e).monotone h))) := by
  let t := Subobject.mapIsoToOrderIso e
  have eq (P : Subobject X) : Subobject.mk (P.arrow ≫ e.hom) = t P :=
    (congrArg (Subobject.map e.hom).obj (Subobject.mk_arrow P))
  let a (P : Subobject X) : (P : V) ≅ (t P : V) :=
    (Subobject.underlyingIso (P.arrow ≫ e.hom)).symm ≪≫ Subobject.isoOfEq _ _ (eq P)
  have ha (P : Subobject X) : (a P).hom ≫ (t P).arrow = P.arrow ≫ e.hom := by
    dsimp only [a, Iso.trans_hom, Iso.symm_hom, Subobject.isoOfEq_hom]
    erw [Category.assoc, Subobject.ofLE_arrow, Subobject.underlyingIso_arrow]
  refine ⟨cokernel.mapIso _ _ (a A) (a B) ?_⟩
  apply (cancel_mono (t B).arrow).mp
  rw [Category.assoc, ha, Subobject.ofLE_arrow_assoc, Category.assoc, Subobject.ofLE_arrow, ha]

private theorem transportHT {R : Type} [CommRing R]
    {P P' : ℕ → ℕ → (SchFTᵒᵖ ⥤ Mod R)} {T T' : ℕ → (SchFTᵒᵖ ⥤ Mod R)}
    (h : NaturalHT R P T) (u : ∀ i j, P i j ≅ P' i j) (v : ∀ d, T d ≅ T' d) :
    NaturalHT R P' T' := by
  obtain ⟨E, h₂, hF⟩ := h
  refine ⟨E, fun i j => ⟨(h₂ i j).some ≪≫ u i j⟩, fun d => ?_⟩
  obtain ⟨F, hf, h₀, h₁, hg⟩ := hF d
  let t := Subobject.mapIsoToOrderIso (v d)
  refine ⟨fun i => t (F i), fun _ _ h => t.monotone (hf h),
    (congrArg t h₀).trans t.map_top, (congrArg t h₁).trans t.map_bot, fun i j hij => ?_⟩
  exact ⟨(hg i j hij).some ≪≫ (transport_graded (v d) (hf (Nat.le_succ i))).some⟩

end Transport

section OpenAbutment

attribute [local instance] diagram_injectives
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The filtration and
associated graded are natural for the restriction maps on the open model. -/
public theorem htOpenNatural (M : LocalizationModel) (p : Nat.Primes) (n : ℕ) [NeZero n]
    (hn : n = p.val) :
    NaturalHT (localCycl p n) (rows p n) (fun d => M.openDiagram p n hn ⋙ H[p,n,d]) := by
  let O := localCycl p n
  have : (chartPlus p n).IsGE 0 := by
    rw [← Plus.isGE_ι_obj_iff]
    change (Q.obj ((diagramComplex (chartInput p n)).extend ComplexShape.embeddingUpNat)).IsGE 0
    infer_instance
  let T := fun d : ℕ => (Plus.homologyFunctor _ (d : ℤ)).obj
    ((chartRan O).rightDerivedFunctorPlus.obj (chartPlus p n))
  have h : NaturalHT O (rows p n) T := diagram_hypercohomology (chartRan O) (chartPlus p n)
  exact transportHT h (fun _ _ => Iso.refl _) (fun d => (totalIso M p n hn d).some)

end OpenAbutment

open CrystallineSite CrystallineSite.PairedSite

local notation "Et(" Y ")" => Scheme.AffineEtale.topology (ObjectProperty.FullSubcategory.obj Y)
local notation "R(" Y ")" => (Descent.chartRings Y ⋙ Sp)
local notation "M₀" => LocalizationModel.exists_model.some

section Etale

attribute [local instance] SmoothSite.sheafifyEt
variable (M : LocalizationModel)

local notation "η" => (M.affine.hom ≫ Functor.whiskerLeft Sp M.et.unit)
local notation "res(" Y ")" => (Functor.whiskerLeft (Descent.chartRings Y) η)
local notation "comparison(" X "," T ")" =>
  (ChartResolution.simultaneous (And.right (And.right SmoothSite.site)) M.affine M.et M.et_mono X T)

private def etaleIso {X : SmSch} (T : HyperModel Et(X) (chartRule X)) :
    Q.obj (M.et.val.obj (op X)) ≅ T.sections :=
  @asIso _ _ _ _ _ ((isIso_Q_map_iff_quasiIso _ _).mpr
    comparison(X,T).choose_spec.choose_spec.2.2.1)

private theorem etale_local (X : SmSch) : IsLocalQuasiIso Et(X) res(X) := by
  intro n
  erw [Functor.whiskerLeft_comp, Functor.whiskerRight_comp]
  exact Et(X).W.comp_mem _ _ (ObjectProperty.isLocal_of_isIso _ _)
    ((SmoothSite.site.2.2.detect _).mp (M.et.isLocal n) X)

/-- On pairs of charts, both maps under the affine unit have the same
restriction. The projections of the simultaneous comparison compute their
effect on sections. -/
private theorem etale_nat (B : HabiroModel) {X Y : SmSch} (g : X ⟶ Y) :
    Q.map (M.et.val.map g.op) ≫ (etaleIso M (B.model X)).hom =
      (etaleIso M (B.model Y)).hom ≫ B.pullback g := by
  let l (W : SmSch) := comparison(W,B.model W).choose
  let w (W : SmSch) := comparison(W,B.model W).choose_spec.choose
  have hl (W : SmSch) : res(W) ≫ l W = (B.model W).unit :=
    comparison(W,B.model W).choose_spec.choose_spec.1
  have hw (W : SmSch) (U : W.obj.AffineEtaleᵒᵖ) :
      w W ≫ limit.π (B.model W).val U =
        M.et.val.map (chartMap W U.unop).op ≫ (l W).app U :=
    comparison(W,B.model W).choose_spec.choose_spec.2.2.2 U.unop
  let s := Functor.whiskerRight (pairRingMap g) (Sp ⋙ M.et.val) ≫
    Functor.whiskerLeft (pairSource g) (l X)
  let t := Functor.whiskerLeft (pairTarget g) (l Y) ≫ B.pull g
  have h : Functor.whiskerLeft (pairTarget g) res(Y) ≫ s =
      Functor.whiskerLeft (pairTarget g) res(Y) ≫ t := by
    apply NatTrans.ext
    funext p
    let u := (pairRingMap g).app p
    have ex := NatTrans.congr_app (hl X) ((pairSource g).obj p)
    have ey := NatTrans.congr_app (hl Y) ((pairTarget g).obj p)
    erw [NatTrans.comp_app, NatTrans.comp_app] at ex ey
    erw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
      ← Category.assoc, ← (η).naturality u, Category.assoc, ex,
      ← Category.assoc _ _ ((B.pull g).app p), ey, B.unit_pull_app]
  let q := limit.pre (B.model X).val (pairSource g)
  let r := limit.lift _ (ChartResolution.charts Y M.et.val)
  have hs : (M.et.val.map g.op ≫ w X) ≫ q = r ≫ limit.pre _ (pairTarget g) ≫ limMap s := by
    apply limit.hom_ext
    intro p
    let u := (pairRingMap g).app p
    let a := (chartMap Y ((pairTarget g).obj p).unop).op
    have eq : g.op ≫ (chartMap X ((pairSource g).obj p).unop).op =
        a ≫ (Sp).map u := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (pairArrow_over g p).symm)
    erw [Category.assoc, limit.pre_π, Category.assoc, hw, ← Category.assoc,
      ← M.et.val.map_comp, eq, M.et.val.map_comp, Category.assoc,
      Category.assoc r, Category.assoc (limit.pre _ _), limMap_π, limit.pre_π_assoc,
      ← Category.assoc r, limit.lift_π]
    rfl
  have ht : (w Y ≫ B.pullbackComplex g) ≫ q = r ≫ limit.pre _ (pairTarget g) ≫ limMap t := by
    apply limit.hom_ext
    intro p
    erw [Category.assoc, limit.pre_π, Category.assoc, B.pullbackComplex_π,
      ← Category.assoc, hw, Category.assoc, Category.assoc r, Category.assoc (limit.pre _ _),
      limMap_π, limit.pre_π_assoc, ← Category.assoc r, limit.lift_π]
    rfl
  have : IsIso q := pairSections_isIso g (B.model X)
  have he := QOmegaAlgebra.Paired.cancel_pairs g (M := B.model X) _ (etale_local M Y) s t h
  apply (cancel_mono (Q.map q)).mp
  change (Q.map _ ≫ Q.map (w X)) ≫ _ = (Q.map (w Y) ≫ Q.map (B.pullbackComplex g)) ≫ _
  erw [← Q.map_comp, ← Q.map_comp, hs, ← Q.map_comp (w Y),
    ← Q.map_comp, ht, Q.map_comp r, Q.map_comp r, he]
  rfl

private theorem second {X : SmSch} (T : ThreeValues X) :
    (M.zariskiIso T).hom ≫ T.zariskiToEtale =
      Q.map (M.changeTopology.app (op X)) ≫ (etaleIso M T.et).hom := by
  rw [M.zariskiIso_hom]
  obtain ⟨hu, _, _, hπ⟩ := (M.zariski_comparison T).choose_spec.choose_spec
  obtain ⟨hc, _, _, hvπ⟩ := comparison(X,T.et).choose_spec.choose_spec
  exact (SmoothSite.second_arrow T M.affine M.zar.unit M.et.unit M.changeTopology M.unit_change
    (SmoothSite.local_open M.zar X) _ _ hu hπ _ _ hc hvπ).symm

end Etale

section ChangeOfTopology

variable (B : HabiroModel)

/-- Identify two étale models via the same resolution on the smooth site.
Both legs are induced by chain maps under the affine unit. -/
public def etaleComparison {X : SmSch} (T : ThreeValues X) :
    T.et.sections ≅ B.sections X :=
  (etaleIso M₀ T.et).symm ≪≫ etaleIso M₀ (B.model X)

private theorem zar_etale {X Y : SmSch} (f : Y ⟶ X) (TX : ThreeValues X) (TY : ThreeValues Y) :
    (((M₀).zariskiIso TX).inv ≫ Q.map ((M₀).zar.val.map f.op) ≫ ((M₀).zariskiIso TY).hom) ≫
        TY.zariskiToEtale ≫ (etaleComparison B TY).hom =
      TX.zariskiToEtale ≫ (etaleComparison B TX).hom ≫ B.pullback f := by
  apply (cancel_epi ((M₀).zariskiIso TX).hom).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  erw [← Category.assoc ((M₀).zariskiIso TY).hom, second,
    ← Category.assoc ((M₀).zariskiIso TX).hom, second]
  have e {W : SmSch} (U : ThreeValues W) :
      (etaleIso M₀ U.et).hom ≫ (etaleComparison B U).hom =
        (etaleIso M₀ (B.model W)).hom := by
    change _ ≫ ((etaleIso M₀ U.et).inv ≫ (etaleIso M₀ (B.model W)).hom) = _
    exact Iso.hom_inv_id_assoc _ _
  erw [Category.assoc (Q.map ((M₀).changeTopology.app (op Y))), e,
    Category.assoc (Q.map ((M₀).changeTopology.app (op X))),
    ← Category.assoc (etaleIso M₀ TX.et).hom, e]
  erw [← etale_nat, ← Category.assoc, ← Q.map_comp, (M₀).changeTopology.naturality,
    Q.map_comp, Category.assoc]
  rfl

variable (p : Nat.Primes) (n : ℕ) [NeZero n]

private theorem open_etale (hn : n = p.val) {X Y : SchFT} (f : Y ⟶ X) (TX : ThreeValues X.obj)
    (TY : ThreeValues Y.obj) :
    let G := localFibreFunctor p n
    ((M₀).openDiagram p n hn).map f.op ≫ (openFibreIso p n hn TY).hom ≫
        G.map (TY.zariskiToEtale ≫ (etaleComparison B TY).hom) =
      (openFibreIso p n hn TX).hom ≫
        G.map (TX.zariskiToEtale ≫ (etaleComparison B TX).hom) ≫ G.map (B.pullback f.hom) := by
  intro G
  erw [← Category.assoc, openFibreIso_naturality p n hn f TX TY, Category.assoc, ← G.map_comp,
    zar_etale, ← G.map_comp, Category.assoc TX.zariskiToEtale]
  rfl

end ChangeOfTopology

section EtaleAbutment

variable (B : HabiroModel) (T : (X : SchFT) → ThreeValues X.obj)
  (b : (X : SchFT) → (T X).et.sections ≅
    (Descent.etaleSections X.obj habiroCohomologyShifted)⟦(1 : ℤ)⟧)

local notation "e(" X ")" => (Iso.symm (etaleComparison B (T X)) ≪≫ b X)

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The shifted étale
sections with the pullback induced on pairs of affine étale charts. -/
@[expose] public def etaleDiagram : SchFTᵒᵖ ⥤ DerivedCategory (Mod Habiro) where
  obj X := (Descent.etaleSections X.unop.obj habiroCohomologyShifted)⟦(1 : ℤ)⟧
  map {X Y} f := e(X.unop).inv ≫ B.pullback f.unop.hom ≫ e(Y.unop).hom
  map_id X := by
    erw [B.pullback_id, Category.id_comp, Iso.inv_hom_id]
  map_comp f g := by
    erw [B.pullback_comp g.unop.hom f.unop.hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

variable (p : Nat.Primes) (n : ℕ) [NeZero n]
local notation "G" => localFibreFunctor p n

private theorem to_shifted (hn : n = p.val) {X Y : SchFT} (f : Y ⟶ X) :
    ((M₀).openDiagram p n hn).map f.op ≫ (openFibreIso p n hn (T Y)).hom ≫
        (G).map ((T Y).zariskiToEtale ≫ (b Y).hom) =
      (openFibreIso p n hn (T X)).hom ≫
        (G).map ((T X).zariskiToEtale ≫ (b X).hom) ≫ (G).map ((etaleDiagram B T b).map f.op) := by
  have h := congrArg (· ≫ (G).map e(Y).hom) (open_etale B p n hn f (T X) (T Y))
  have hy : ((T Y).zariskiToEtale ≫ (etaleComparison B (T Y)).hom) ≫ e(Y).hom =
      (T Y).zariskiToEtale ≫ (b Y).hom := by
    change _ ≫ ((etaleComparison B (T Y)).inv ≫ (b Y).hom) = _
    erw [Category.assoc (T Y).zariskiToEtale, Iso.hom_inv_id_assoc]
  have hx : ((T X).zariskiToEtale ≫ (etaleComparison B (T X)).hom) ≫
      B.pullback f.hom ≫ e(Y).hom =
      ((T X).zariskiToEtale ≫ (b X).hom) ≫ (etaleDiagram B T b).map f.op := by
    change _ = _ ≫ ((b X).inv ≫ (etaleComparison B (T X)).hom) ≫ B.pullback f.hom ≫ e(Y).hom
    erw [Category.assoc (T X).zariskiToEtale, Category.assoc (T X).zariskiToEtale,
      Category.assoc (b X).inv, Iso.hom_inv_id_assoc]
  erw [Category.assoc (((M₀).openDiagram p n hn).map f.op),
    Category.assoc (openFibreIso p n hn (T Y)).hom,
    Category.assoc (openFibreIso p n hn (T X)).hom,
    Category.assoc ((G).map ((T X).zariskiToEtale ≫ (etaleComparison B (T X)).hom)),
    ← (G).map_comp _ e(Y).hom, hy, ← (G).map_comp _ e(Y).hom, ← (G).map_comp, hx,
    (G).map_comp _ ((etaleDiagram B T b).map f.op)] at h
  exact h

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The components of the
natural abutment identification are precisely the second comparison of
(I.2.3.1.3) on the specified shifted étale sections. -/
@[expose] public def etaleTargetNatIso (hn : n = p.val) (d : ℕ) :
    (M₀).openDiagram p n hn ⋙ H[p,n,d] ≅ etaleDiagram B T b ⋙ G ⋙ H[p,n,d] :=
  NatIso.ofComponents (fun X => openEtaleTargetIso hn (T X.unop) (b X.unop) d) (by
    intro X Y f
    let H := H[p,n,d]
    change H.map _ ≫ H.map ((openFibreIso p n hn (T Y.unop)).hom ≫
      (G).map (T Y.unop).zariskiToEtale ≫ (G).map (b Y.unop).hom) =
      H.map ((openFibreIso p n hn (T X.unop)).hom ≫
        (G).map (T X.unop).zariskiToEtale ≫ (G).map (b X.unop).hom) ≫ H.map _
    erw [← H.map_comp, ← H.map_comp, ← (G).map_comp, ← (G).map_comp,
      Category.assoc (openFibreIso p n hn (T X.unop)).hom]
    exact congrArg H.map (to_shifted B T b p n hn f.unop))

end EtaleAbutment

end SpectralConstruction

open SpectralConstruction CrystallineSite CrystallineSite.PairedSite

/-- Paper: Complete Proposition I.3.1.4.2, p. 81, clause c2. Naturality on
smooth finite-type schemes, with pullback of twisted forms on the second
page and étale pullback on the filtered abutment. This holds for every
choice of models and identifications with shifted étale sections. -/
public theorem hodgeTate_spectralSequence_etale_natural (p : Nat.Primes) (n : ℕ)
    [NeZero n] (hn : n = p.val) (B : HabiroModel) (T : ∀ X : SchFT, ThreeValues X.obj)
    (b : ∀ X : SchFT, (T X).et.sections ≅
      (Descent.etaleSections X.obj habiroCohomologyShifted)⟦(1 : ℤ)⟧) :
    NaturalHT (localCycl p n) (formsDiagram p n)
      (fun d => etaleDiagram B T b ⋙ localFibreFunctor p n ⋙ H[p,n,d]) :=
  transportHT (htOpenNatural LocalizationModel.exists_model.some p n hn)
    (formsDiagramIso p n hn) (etaleTargetNatIso B T b p n hn)

namespace SpectralConstruction

open Masullo.ADII.Affine Masullo.ADII.Higher Masullo.ADII.Scholze
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "M₀" => LocalizationModel.exists_model.some
local notation "Et(" Y ")" => Scheme.AffineEtale.topology (ObjectProperty.FullSubcategory.obj Y)
local notation "R(" Y ")" => (Descent.chartRings Y ⋙ Sp)

section ChartMaps

attribute [local instance] SmoothSite.sheafifyEt

variable (M : LocalizationModel) (X : SmSch)

private def restrictedEtale : HyperModel Et(X) (chartRule X) where
  val := R(X) ⋙ M.et.val
  isSheaf n := (SmoothSite.site.2.2.restrict ⟨_, M.et.isSheaf n⟩ (M.et.injective n) X).choose
  injective n :=
    (SmoothSite.site.2.2.restrict ⟨_, M.et.isSheaf n⟩ (M.et.injective n) X).choose_spec
  bounded := by
    obtain ⟨d, hd⟩ := M.et.bounded
    exact ⟨d, fun n hn U => hd n hn (R(X).obj U)⟩
  unit := Functor.whiskerLeft (Descent.chartRings X)
    (M.affine.hom ≫ Functor.whiskerLeft Sp M.et.unit)
  isLocal := etale_local M X

private theorem chart_iso :
    IsIso (limit.lift _ (ChartResolution.charts X M.et.val)) := by
  have : HasLimitsOfShape X.obj.AffineEtaleᵒᵖ ModH :=
    hasLimitsOfShape_of_essentiallySmall.{0} _ _
  apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
  intro n
  let K := R(X) ⋙ M.et.val
  let A := HomologicalComplex.eval ModH upZ n
  let e := preservesLimitIso A K
  obtain ⟨h⟩ := SmoothSite.site.2.2.sections ⟨_, M.et.isSheaf n⟩ (M.et.injective n) X
  let i := h.conePointUniqueUpToIso (limit.isLimit _)
  have he : A.map (limit.lift K (ChartResolution.charts X M.et.val)) ≫ e.hom = i.hom := by
    apply limit.hom_ext
    intro U
    rw [Category.assoc, preservesLimitIso_hom_π, ← A.map_comp, limit.lift_π]
    exact (h.conePointUniqueUpToIso_hom_comp (limit.isLimit _) U).symm
  change IsIso (A.map (limit.lift K _))
  rw [← isIso_comp_right_iff _ e.hom, he]
  exact i.isIso_hom

private theorem comparison_lift (T : HyperModel Et(X) (chartRule X)) :
    ∃ l : (restrictedEtale M X).val ⟶ T.val,
      (restrictedEtale M X).unit ≫ l = T.unit ∧
        Q.map (limit.lift _ (ChartResolution.charts X M.et.val)) ≫ Q.map (limMap l) =
          (etaleIso M T).hom := by
  let h := ChartResolution.simultaneous SmoothSite.site.2.2 M.affine M.et M.et_mono X T
  refine ⟨h.choose, h.choose_spec.choose_spec.1, ?_⟩
  erw [← Q.map_comp]
  change Q.map _ = Q.map h.choose_spec.choose
  apply congrArg Q.map
  apply limit.hom_ext
  intro U
  erw [Category.assoc, limMap_π, limit.lift_π_assoc]
  exact (h.choose_spec.choose_spec.2.2.2 U.unop).symm

end ChartMaps

section SiteModels

variable (X : SmSch)
private def monoUnit (I : HyperModel ⊥ (chartRule X)) : Prop :=
  ∀ n, Mono ((presheafToSheaf ⊥ ModH).map
    (Functor.whiskerRight I.unit (HomologicalComplex.eval _ _ n)))

private theorem site_model : ∃ I : HyperModel ⊥ (chartRule X), monoUnit X I := by
  have hb (n : ℤ) (hn : n < -1) (U : X.obj.AffineEtaleᵒᵖ) :
      IsZero (((chartRule X).obj U).X n) := by
    let K := (totalComplex habiroData ((Descent.chartRings X).obj U)).extend
      ComplexShape.embeddingUpNat
    have : (cyclotomicCompletionComplex.obj K).IsStrictlyGE (-1) := by
      simpa only [zero_sub] using cyclotomicCompletionComplex_isStrictlyGE K 0
    exact (cyclotomicCompletionComplex.obj K).isZero_of_isStrictlyGE (-1) n hn
  exact ChartResolution.resolve_mono ⊥ (chartRule X) (-1) hb

private theorem mono_bot {U V : X.obj.AffineEtaleᵒᵖ ⥤ ModH} (u : U ⟶ V)
    (h : Mono ((presheafToSheaf ⊥ ModH).map u)) : Mono u := by
  have h₁ := isIso_toSheafify ⊥ (Presheaf.isSheaf_bot U)
  have h₂ : Mono (sheafifyMap ⊥ u) := (sheafToPresheaf _ _).map_mono _
  have : Mono (u ≫ toSheafify ⊥ V) := by rw [toSheafify_naturality]; infer_instance
  exact mono_of_mono u (toSheafify ⊥ V)

private theorem bot_unit (I : HyperModel ⊥ (chartRule X)) (U : X.obj.AffineEtaleᵒᵖ) :
    IsIso (Q.map (I.unit.app U)) := by
  rw [isIso_Q_map_iff_quasiIso, quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h := (ObjectProperty.isLocal_iff_isIso _
    (Functor.whiskerRight I.unit (HomologicalComplex.homologyFunctor ModH upZ n))
    (Presheaf.isSheaf_bot _) (Presheaf.isSheaf_bot _)).mp (I.isLocal n)
  exact (NatTrans.isIso_iff_isIso_app _).1 h U

/-- The chart projections identify the map from the labelled model with
the section map induced by any extension of the unit. -/
private theorem labelled (N : NaturalComparison) (B : HabiroModel)
    (I : HyperModel ⊥ (chartRule X)) (hm : monoUnit X I)
    (d : I.val ⟶ (B.model X).val) (hd : I.unit ≫ d = (B.model X).unit) :
    ∃ a : Plus.ι.obj (cohomology X) ≅ I.sections,
      a.hom ≫ Q.map (limMap d) = siteToEtale N B X := by
  have hu := bot_unit X I
  let c (U : X.obj.AffineEtale) :=
    Q.map (limit.π I.val (op U)) ≫ inv (Q.map (I.unit.app (op U)))
  have hc (U : X.obj.AffineEtale) : c U ≫ Q.map (I.unit.app (op U)) =
      𝟙 I.sections ≫ Q.map (limit.π I.val (op U)) := by
    dsimp only [c]
    erw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  have h (S : HyperModel ⊥ (chartRule X)) : ∃ t : I.sections ≅ S.sections, ∀ U,
      c U ≫ Q.map (S.unit.app (op U)) = t.hom ≫ Q.map (limit.π S.val (op U)) := by
    obtain ⟨z, hz, _, hq⟩ := ChartResolution.strict_comparison I S hm
    have : IsIso (Q.map (limMap z)) := (isIso_Q_map_iff_quasiIso _ _).mpr hq
    refine ⟨@asIso _ _ _ _ _ this, fun U => ?_⟩
    erw [← hz, NatTrans.comp_app, Q.map_comp, ← Category.assoc, hc, Category.id_comp,
      ← Q.map_comp, asIso_hom, ← Q.map_comp, limMap_π]
  obtain ⟨i, _, hi⟩ := QOmegaAlgebra.Paired.site N B X I d hd c (Iso.refl _) hc h
  refine ⟨i.symm, ?_⟩
  erw [Iso.refl_hom, Category.id_comp] at hi
  erw [Iso.symm_hom, hi, Iso.inv_hom_id_assoc]

private theorem extend_unit (I : HyperModel ⊥ (chartRule X)) (hm : monoUnit X I) :
    ∃ z : I.val ⟶ (restrictedEtale M₀ X).val, I.unit ≫ z = (restrictedEtale M₀ X).unit := by
  apply ChartResolution.factor_mono I.unit _ _ (restrictedEtale M₀ X)
  · exact fun n T hT => I.isLocal n T (hT.of_le bot_le)
  · intro n
    have := mono_bot X _ (hm n)
    exact (presheafToSheaf Et(X) ModH).map_mono _

private theorem site_to_etale (N : NaturalComparison) (B : HabiroModel) (T : ThreeValues X)
    (hm : monoUnit X T.site) :
    ∃ a : Plus.ι.obj (cohomology X) ≅ T.site.sections,
      a.hom ≫ T.siteToZariski ≫ T.zariskiToEtale ≫ (etaleComparison B T).hom =
        siteToEtale N B X := by
  obtain ⟨z, hz⟩ := extend_unit X T.site hm
  obtain ⟨l, hl, el⟩ := comparison_lift M₀ X T.et
  obtain ⟨k, hk, ek⟩ := comparison_lift M₀ X (B.model X)
  obtain ⟨a, ha⟩ := labelled X N B T.site hm (z ≫ k) (by rw [← Category.assoc, hz, hk])
  let r := limit.lift _ (ChartResolution.charts X (M₀).et.val)
  have : IsIso r := chart_iso M₀ X
  have he : Q.map (limMap l) ≫ (etaleComparison B T).hom = Q.map (limMap k) := by
    apply (cancel_epi (Q.map r)).mp
    erw [← Category.assoc, el, ek]
    exact Iso.hom_inv_id_assoc _ _
  refine ⟨a, ?_⟩
  erw [← Category.assoc T.siteToZariski,
    T.siteToZariski_zariskiToEtale (z ≫ l) (by rw [← Category.assoc, hz, hl]), ← ha]
  change a.hom ≫ Q.map (limMap (z ≫ l)) ≫ _ = _
  have hcomp {V : X.obj.AffineEtaleᵒᵖ ⥤ Cx Habiro}
      (u : (restrictedEtale M₀ X).val ⟶ V) :
      Q.map (limMap (z ≫ u)) = Q.map (limMap z) ≫ Q.map (limMap u) := by
    rw [← Q.map_comp]
    exact congrArg Q.map ((lim : (X.obj.AffineEtaleᵒᵖ ⥤ Cx Habiro) ⥤ Cx Habiro).map_comp z u)
  erw [hcomp l, Category.assoc (Q.map (limMap z)), he, hcomp k]
  rfl

/-- Paper: Complete (I.2.3.1.3), p. 63. For any three models, choose
the site identification under the labelled comparison. The composite to
étale sections is the one used for the pullback on pairs of charts. -/
public theorem siteComparison (N : NaturalComparison) (B : HabiroModel) (T : ThreeValues X) :
    ∃ a : Plus.ι.obj (cohomology X) ≅ T.site.sections,
      a.hom ≫ T.siteToZariski ≫ T.zariskiToEtale ≫ (etaleComparison B T).hom =
        siteToEtale N B X := by
  obtain ⟨I, hm⟩ := site_model X
  obtain ⟨z, hz, _, hq⟩ := ChartResolution.strict_comparison I T.site hm
  let T' : ThreeValues X := { T with
    site := I
    siteZar := Functor.whiskerLeft (openChart X).op z ≫ T.siteZar
    unit_siteZar := by
      rw [← Category.assoc, ← Functor.whiskerLeft_comp, hz, T.unit_siteZar] }
  have he : Q.map (limMap z) ≫ T.siteToZariski = T'.siteToZariski := by
    dsimp only [T', ThreeValues.siteToZariski, sectionsRestrict, sectionsMap, globalSections]
    erw [← Q.map_comp, ← Q.map_comp, ← Q.map_comp]
    congr 1
    apply limit.hom_ext
    intro U
    simp only [Category.assoc, limMap_π, limit.pre_π_assoc,
      limMap_π_assoc, NatTrans.comp_app, Functor.whiskerLeft_app]
  obtain ⟨a, ha⟩ := site_to_etale X N B T' hm
  have : IsIso (Q.map (limMap z)) := (isIso_Q_map_iff_quasiIso _ _).mpr hq
  refine ⟨a ≪≫ @asIso _ _ _ _ _ this, ?_⟩
  erw [Iso.trans_hom, asIso_hom, Category.assoc a.hom, ← Category.assoc (Q.map (limMap z)), he]
  exact ha

end SiteModels

section Site

open RawSitePullback RawSiteRestriction

variable (p : Nat.Primes) (n : ℕ) [NeZero n]

private theorem branches {X Y : SmSch} (f : Y ⟶ X) (hn : n = p.val) :
    let F := Plus.ι ⋙ localFibreFunctor p n
    IsIso (F.map (targetRestrictionO f)) ∧
      F.map (targetRestrictionO f) ≫ F.map (rawPB f) = F.map (sourceRestrictionO f) := by
  intro F
  have hc : cycl n ∈ primePowerScalars := by
    have h := cycl_mem_primePowerScalars (p := p.val) p.property (le_refl 1)
    rwa [pow_one, ← hn] at h
  have ht : IsTaylorOrCyclotomic (cycl n) := Or.inr ⟨n, hn ▸ p.property.one_lt, rfl⟩
  obtain ⟨P, u, hb, hi, htarg, hu, hs⟩ := JointDescent.modelData_reduction f hc
  have hr : IsIso (F.map (targetRestrictionO f)) :=
    isIso_localFibre_map p n (hn ▸ p.property.one_lt) _
      (targetRestrictionO_reduction_at f ht P u hb hi htarg hu hs)
  have := tests_iso X
  have h : IsIso (F.map (restrictJoint f) ≫ F.map (targetRestrictionO f)) := by
    rw [← F.map_comp, restrictJoint_target]
    infer_instance
  have : IsIso (F.map (restrictJoint f)) :=
    IsIso.of_isIso_comp_right _ (F.map (targetRestrictionO f))
  refine ⟨hr, (cancel_epi (F.map (restrictJoint f))).mp ?_⟩
  rw [← F.map_comp (targetRestrictionO f), ← F.map_comp, ← F.map_comp, rawPB_joint]

variable (N : NaturalComparison) (B : HabiroModel)
  (T : (X : SchFT) → ThreeValues X.obj)
  (a : (X : SchFT) → Plus.ι.obj (cohomology X.obj) ≅ (T X).site.sections)

private theorem site_nat (hn : n = p.val) {X Y : SchFT} (f : Y ⟶ X)
    (ha : ∀ W, (a W).hom ≫ (T W).siteToZariski ≫ (T W).zariskiToEtale ≫
      (etaleComparison B (T W)).hom = siteToEtale N B W.obj) :
    let G := localFibreFunctor p n
    let e := fun W : SchFT => openSiteFibreIso p n hn (T W) ≪≫ G.mapIso (a W).symm
    ((M₀).openDiagram p n hn).map f.op ≫ (e Y).hom =
      (e X).hom ≫ G.map (Plus.ι.map (rawPB f.hom)) := by
  intro G e
  let s := (a X).inv ≫ Plus.ι.map (rawPB f.hom) ≫ (a Y).hom
  let z := ((M₀).zariskiIso (T X)).inv ≫ Q.map ((M₀).zar.val.map f.hom.op) ≫
    ((M₀).zariskiIso (T Y)).hom
  let u := (T Y).zariskiToEtale ≫ (etaleComparison B (T Y)).hom
  have h : (s ≫ (T Y).siteToZariski) ≫ u = ((T X).siteToZariski ≫ z) ≫ u := by
    have he := zar_etale B f.hom (T X) (T Y)
    dsimp only [s, u, z]
    rw [Category.assoc, Category.assoc, Category.assoc, ha, rawPB_etale,
      ← ha X, ← Category.assoc _ _ (B.pullback f.hom), Iso.inv_hom_id_assoc,
      Category.assoc (T X).siteToZariski z, he]
    simp only [Category.assoc]
  have hv : IsIso (G.map u) := by
    have h₀ := isIso_localFibre_zariskiToEtale (T Y) p n hn
    dsimp only [u]
    rw [G.map_comp]
    exact IsIso.comp_isIso' h₀ (G.map_isIso _)
  have hs := (openSiteFibreIso_naturality_iff p n hn f (T X) (T Y) (G.map s)).mpr (by
    apply (cancel_mono (G.map u)).mp
    erw [← G.map_comp, ← G.map_comp, h, ← G.map_comp, ← G.map_comp])
  change _ ≫ (openSiteFibreIso p n hn (T Y)).hom ≫ G.map (a Y).inv =
    ((openSiteFibreIso p n hn (T X)).hom ≫ G.map (a X).inv) ≫ _
  erw [← Category.assoc, hs, Category.assoc (openSiteFibreIso p n hn (T X)).hom,
    ← G.map_comp, Category.assoc (openSiteFibreIso p n hn (T X)).hom, ← G.map_comp]
  dsimp only [s]
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The two restrictions
on joint charts specify the site pullback. The site identification is
chosen compatibly with the labelled comparison to étale cohomology. -/
public theorem sitePull_clause (hn : n = p.val) :
    let G := localFibreFunctor p n
    ∃ a : ∀ X : SchFT, Plus.ι.obj (cohomology X.obj) ≅ (T X).site.sections,
      (∀ W, (a W).hom ≫ (T W).siteToZariski ≫ (T W).zariskiToEtale ≫
        (etaleComparison B (T W)).hom = siteToEtale N B W.obj) ∧
      ∀ (X Y : SchFT) (f : Y ⟶ X),
        let e := fun W : SchFT => openSiteFibreIso p n hn (T W) ≪≫ G.mapIso (a W).symm
        let r := G.map (Plus.ι.map (targetRestrictionO f.hom))
        let s := G.map (Plus.ι.map (sourceRestrictionO f.hom))
        IsIso r ∧ r ≫ (e X).inv ≫ ((M₀).openDiagram p n hn).map f.op ≫ (e Y).hom = s := by
  intro G
  choose a ha using fun W : SchFT => siteComparison W.obj N B (T W)
  refine ⟨a, ha, fun X Y f => ?_⟩
  intro e r s
  obtain ⟨hr, hs⟩ := branches p n f.hom hn
  refine ⟨hr, ?_⟩
  have h := site_nat p n N B T a hn f ha
  erw [h, Iso.inv_hom_id_assoc]
  exact hs

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. The uncompleted crystalline
sections with the pullback defined by postcomposing smooth affine tests. -/
@[expose] public def siteDiagram : SchFTᵒᵖ ⥤ DerivedCategory.Plus (Mod Habiro) where
  obj X := cohomology X.unop.obj
  map f := rawPB f.unop.hom
  map_id X := rawPB_id X.unop.obj
  map_comp f g := rawPB_comp g.unop.hom f.unop.hom

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. Use the same identifications
with the site for every degree. They are natural for the raw pullback. -/
@[expose] public def siteTargetNatIso (hn : n = p.val)
    (ha : ∀ W, (a W).hom ≫ (T W).siteToZariski ≫ (T W).zariskiToEtale ≫
      (etaleComparison B (T W)).hom = siteToEtale N B W.obj) (d : ℕ) :
    (M₀).openDiagram p n hn ⋙ H[p,n,d] ≅
      siteDiagram ⋙ Plus.ι ⋙ localFibreFunctor p n ⋙ H[p,n,d] :=
  NatIso.ofComponents (fun X => openSiteTargetIso hn (T X.unop) (a X.unop) d) (by
    intro X Y f
    let H := H[p,n,d]
    have h := congrArg H.map (site_nat p n N B T a hn f.unop ha)
    erw [H.map_comp, H.map_comp _ ((localFibreFunctor p n).map (Plus.ι.map (rawPB f.unop.hom)))] at h
    exact h)

/-- Paper: Complete Proposition I.3.1.4.2, p. 81, clauses c2 and c4.
Both geometric diagrams carry the spectral sequence and its finite
filtration. The natural comparison of their abutments has the components
of (I.2.3.1.3) on cohomology, with the same choices in every degree. -/
public theorem htNatural (hn : n = p.val)
    (b : ∀ X : SchFT, (T X).et.sections ≅
      (Descent.etaleSections X.obj habiroCohomologyShifted)⟦(1 : ℤ)⟧) :
    let S := fun d : ℕ => siteDiagram ⋙ Plus.ι ⋙ localFibreFunctor p n ⋙ H[p,n,d]
    let E := fun d : ℕ => etaleDiagram B T b ⋙ localFibreFunctor p n ⋙ H[p,n,d]
    NaturalHT (localCycl p n) (formsDiagram p n) E ∧
      NaturalHT (localCycl p n) (formsDiagram p n) S ∧
      ∃ a : ∀ X : SchFT, Plus.ι.obj (cohomology X.obj) ≅ (T X).site.sections,
        ∀ d, ∃ e : S d ≅ E d, ∀ X : SchFT,
          e.hom.app (op X) = hodgeTateTargetMap (T X) p n (a X) (b X) d := by
  intro S E
  obtain ⟨N⟩ := nonempty_naturalComparison
  choose a ha using fun X : SchFT => siteComparison X.obj N B (T X)
  let i := siteTargetNatIso p n N B T a hn ha
  refine ⟨hodgeTate_spectralSequence_etale_natural p n hn B T b,
    transportHT (htOpenNatural M₀ p n hn) (formsDiagramIso p n hn) i, a, fun d =>
      ⟨(i d).symm ≪≫ etaleTargetNatIso B T b p n hn d, fun X => ?_⟩⟩
  change (openSiteTargetIso hn (T X) (a X) d).inv ≫ (openEtaleTargetIso hn (T X) (b X) d).hom = _
  erw [← openSiteTargetIso_comp hn (T X) (a X) (b X) d, Iso.inv_hom_id_assoc]

end Site

end SpectralConstruction

end Masullo.ADII.Hab.PrimePower
