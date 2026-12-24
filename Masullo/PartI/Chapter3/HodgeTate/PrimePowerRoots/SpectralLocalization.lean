module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralLocalization_Geometry
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralLocalization_Imports

/-! # Localization and derived sections on smooth schemes of finite type

Complete Proposition I.3.1.4.2 (c1 and c3), pp. 80–82. We use one strict
model on smooth schemes. Its augmentation on affine opens is by pullback.
The perfect quotient is computed by a cone on a regular replacement.
Flat localization is applied on a finite family with affine refinements
on overlaps. Restriction from all opens is tested on homology by bounded
truncation, so no preservation of infinite products is required.

`openFibreIso` evaluates the comparison at any given Zariski model.
`openFibreNatIso` keeps the pullbacks of the simultaneous resolutions.
-/

noncomputable section
namespace Masullo.ADII.Hab.PrimePower.SpectralConstruction

open CategoryTheory Limits HomologicalComplex DerivedCategory AlgebraicGeometry Opposite
open Masullo.ADII.Affine Masullo.Complete.Globalisation Masullo.Complete.UncompletedCrystalline
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open Masullo.ADIV.Interpolation.HodgeTateSpectral

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SchFT" => (ObjectProperty.FullSubcategory
  (fun Y : SmSch => QuasiCompact (specZIsTerminal.from Y.obj)))
local notation "Sp" => smoothSpec.rightOp

open Descent.SmallCharts Augmented

attribute [local instance] diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

local notation "extN[" p "," n "]" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (localPoint p n)) (ComplexShape.up ℕ)

namespace LocalizationModel

variable (M : LocalizationModel) (p : Nat.Primes) (n : ℕ) [NeZero n]

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. Pullback to the affine
opens computes the derived limit after passage to the localized fibre. -/
public theorem open_descent (hn : n = p.val) (Y : SchFT) :
    Computes (M.opens p n Y.obj) := by
  have : Smooth (specZIsTerminal.from Y.obj.obj) := Y.obj.property
  have : QuasiCompact (specZIsTerminal.from Y.obj.obj) := Y.property
  have : AlgebraicGeometry.IsNoetherian Y.obj.obj :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (specZIsTerminal.from Y.obj.obj)
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (specZIsTerminal.from Y.obj.obj) }
  obtain ⟨P, hP, r, hf, hi⟩ := OpenCharts.exists_finite (Y := Y.obj.obj)
  let := Fintype.ofFinite P
  let D := equiv.functor.leftOp ⋙ Sp ⋙ M.model p n
  let e : openCharts Y.obj ⋙ D ≅ openRings Y.obj ⋙ Sp ⋙ M.model p n :=
    Functor.isoWhiskerLeft (openRings Y.obj)
      (Functor.isoWhiskerRight equiv.leftOp.counitIso (Sp ⋙ M.model p n))
  let c := M.opens p n Y.obj
  have hD := M.model_bound p n (equiv.functor.leftOp ⋙ Sp)
  let W := openRings Y.obj ⋙ Sp
  let V := openCharts Y.obj ⋙ equiv.functor.leftOp ⋙ Sp
  apply (post c e.inv (M.model_bound p n W) (M.model_bound p n V) (fun _ => by infer_instance)).mpr
  apply open_from_finite Y r p n hn hf (hi _) D hD (M.affineIso p n hn equiv.functor.leftOp)
  exact (post (c.whisker r) (Functor.whiskerLeft r e.inv)
    (M.model_bound p n (r ⋙ W)) (M.model_bound p n (r ⋙ V)) (fun _ => by infer_instance)).mp
      (M.finite_descent p n Y.obj r (hn ▸ p.property.one_lt) hf (hi Habiro))

section Zariski

/-- The actual restriction cone in a small-site Zariski hypermodel. -/
@[expose] public def zariskiOpens {Y : SchFT} (T : ThreeValues Y.obj) :
    Cone (openIndex Y.obj ⋙ T.zar.val ⋙ strictFibre p n) :=
  (strictFibre p n).mapCone ((limit.cone T.zar.val).whisker (openIndex Y.obj))

private theorem strict_of_quasi {K L : CochainComplex (ModuleCat.{0} Habiro) ℤ}
    (hn : 1 < n) (u : K ⟶ L) (h : QuasiIso u) : QuasiIso ((strictFibre p n).map u) :=
  strictFibre_quasiIso p n hn u ((localFibreFunctor p n).map_isIso (Q.map u))

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The comparison from
the localized fibre of sections to derived sections of the localized
fibres is invertible for the given Zariski resolution itself. -/
public theorem zariski_descent (hn : n = p.val) {Y : SchFT} (T : ThreeValues Y.obj) :
    Computes (zariskiOpens p n T) := by
  let M := exists_model.some
  let S := strictFibre p n
  let u := openRings Y.obj ⋙ Sp
  let c := S.mapCone ((ChartResolution.charts Y.obj M.zar.val).whisker
    (openIndex Y.obj ⋙ (openChart Y.obj).op))
  have h : 1 < n := hn ▸ p.property.one_lt
  have hb := fibre_bound p n (u ⋙ M.zar.val)
    (M.zar.bounded.imp fun _ hz j hj i => hz j hj (u.obj i))
  have hc : Computes c := by
    let a := Functor.whiskerLeft u M.changeTopology
    have ht (Z : SmSchᵒᵖ) : QuasiIso (S.map (M.changeTopology.app Z)) :=
      strictFibre_quasiIso p n h _ (M.change_iso p n hn Z.unop)
    apply (Augmented.congr c (M.opens p n Y.obj) hb (M.model_bound p n u)
      (Functor.whiskerRight a S) (S.map (M.changeTopology.app (op Y.obj)))
      (fun i => ht (u.obj i)) (ht _) ?_).mpr (M.open_descent p n hn Y)
    intro i
    let g := (chartMap Y.obj ((openChart Y.obj).obj ((openIndex Y.obj).obj i).unop)).op
    exact (S.map_comp _ _).symm.trans
      ((congrArg S.map (M.changeTopology.naturality g)).trans (S.map_comp _ _))
  obtain ⟨b,w,_,hw,hbq,hπ⟩ := M.zariski_comparison T
  have hd := fibre_bound p n (openIndex Y.obj ⋙ T.zar.val)
    (T.zar.bounded.imp fun _ hz j hj i => hz j hj ((openIndex Y.obj).obj i))
  apply (Augmented.congr c (zariskiOpens p n T) hb hd
    (Functor.whiskerRight (Functor.whiskerLeft (openIndex Y.obj) b) S) (S.map w)
    (fun i => strict_of_quasi p n h _ (hbq ((openIndex Y.obj).obj i)))
    (strict_of_quasi p n h w hw) ?_).mp hc
  intro i
  have he := hπ ((openIndex Y.obj).obj i)
  exact (S.map_comp _ _).symm.trans ((congrArg S.map he.symm).trans (S.map_comp _ _))

end Zariski

/-- The map into derived sections is induced by the augmentation from the
scheme, followed by the affine comparison on the diagram. -/
public def sectionsIso (hn : n = p.val) (Y : SchFT) :
    Q.obj ((M.model p n).obj (op Y.obj)) ≅
      derivedDiagram (openRings Y.obj ⋙ Original.ordinary ⋙ extN[p,n]) :=
  derivedIso (M.opens p n Y.obj) (M.model_bound p n (openRings Y.obj ⋙ Sp))
    (M.open_descent p n hn Y) ≪≫
    Plus.ι.mapIso (lim.rightDerivedFunctorPlus.mapIso (M.affineIso p n hn (openRings Y.obj)))

/-- Compatibility of the strict augmentation with every pair of opens
lying over a scheme morphism. There is no choice of a map on open posets. -/
public theorem opens_naturality {X Y : SchFT} (f : Y ⟶ X)
    (i : (↥X.obj.obj.affineOpens)ᵒᵈ) (j : (↥Y.obj.obj.affineOpens)ᵒᵈ)
    (g : (openRings X.obj).obj i ⟶ (openRings Y.obj).obj j)
    (h : smoothSpec.map g.op ≫ chartMap X.obj
        ((openChart X.obj).obj ((openIndex X.obj).obj i).unop) =
      chartMap Y.obj ((openChart Y.obj).obj ((openIndex Y.obj).obj j).unop) ≫ f.hom) :
    (M.opens p n X.obj).π.app i ≫ (Sp ⋙ M.model p n).map g =
      (M.model p n).map f.hom.op ≫ (M.opens p n Y.obj).π.app j := by
  let a := chartMap X.obj ((openChart X.obj).obj ((openIndex X.obj).obj i).unop)
  let b := chartMap Y.obj ((openChart Y.obj).obj ((openIndex Y.obj).obj j).unop)
  have he : a.op ≫ (Sp).map g = f.hom.op ≫ b.op := congrArg Quiver.Hom.op h
  let K := M.model p n
  exact (K.map_comp a.op ((Sp).map g)).symm.trans
    ((congrArg K.map he).trans (K.map_comp f.hom.op b.op))

/-- The derived sections of the localized affine diagram, with pullback
computed on the strict model via the restriction augmentation. -/
@[expose] public def openDiagram (hn : n = p.val) :
    SchFTᵒᵖ ⥤ DerivedCategory (ModuleCat.{0} (localCycl p n)) where
  obj Y := derivedDiagram (openRings Y.unop.obj ⋙ Original.ordinary ⋙ extN[p,n])
  map {X Y} f := (M.sectionsIso p n hn X.unop).inv ≫
    Q.map ((M.model p n).map f.unop.hom.op) ≫ (M.sectionsIso p n hn Y.unop).hom
  map_id X := by
    change (M.sectionsIso p n hn X.unop).inv ≫
      Q.map ((M.model p n).map (𝟙 (op X.unop.obj))) ≫ (M.sectionsIso p n hn X.unop).hom = _
    rw [(M.model p n).map_id, Q.map_id, Category.id_comp, Iso.inv_hom_id]
  map_comp {X Y Z} f g := by
    have h : (f ≫ g).unop.hom.op = f.unop.hom.op ≫ g.unop.hom.op := rfl
    rw [h, (M.model p n).map_comp, Q.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Pullback on localized Zariski sections, before choosing small-site models. -/
@[expose] public def zariskiDiagram :
    SchFTᵒᵖ ⥤ DerivedCategory (ModuleCat.{0} (localCycl p n)) :=
  (ObjectProperty.ι (fun Y : SmSch => QuasiCompact (specZIsTerminal.from Y.obj))).op ⋙
    M.zar.val ⋙ Q ⋙ localFibreFunctor p n

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The comparison is natural
on smooth finite-type schemes, via the strict change-of-topology map. -/
public def openFibreNatIso (hn : n = p.val) :
    M.openDiagram p n hn ≅ M.zariskiDiagram p n :=
  let u := (ObjectProperty.ι (fun Y : SmSch => QuasiCompact (specZIsTerminal.from Y.obj))).op
  let e : M.openDiagram p n hn ≅ u ⋙ M.model p n ⋙ Q :=
    NatIso.ofComponents (fun Y => (M.sectionsIso p n hn Y.unop).symm) (fun {X Y} f => by
      let a := M.sectionsIso p n hn X.unop
      let b := M.sectionsIso p n hn Y.unop
      let g := Q.map ((M.model p n).map f.unop.hom.op)
      change (a.inv ≫ g ≫ b.hom) ≫ b.inv = a.inv ≫ g
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  e ≪≫ Functor.isoWhiskerLeft u (M.modelIso p n hn)

end LocalizationModel

/-- Paper: Complete Proposition I.3.1.4.2, p. 81, c1 and c3. Identify
the derived sections of the localized affine nerve with the localized
fibre of the supplied Zariski hypercohomology model. -/
public def openFibreIso (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    {Y : SchFT} (T : ThreeValues Y.obj) :
    derivedDiagram (openRings Y.obj ⋙ Original.ordinary ⋙
      (ModuleCat.extendScalars (localPoint p n)).mapHomologicalComplex (.up ℕ)) ≅
      localFibre p n T.zar.sections :=
  let M := LocalizationModel.exists_model.some
  (M.openFibreNatIso p n hn).app (op Y) ≪≫ (localFibreFunctor p n).mapIso (M.zariskiIso T)

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. Compare arbitrary
small-site models by taking Zariski pullback through the common resolution. -/
public theorem openFibreIso_naturality (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    {X Y : SchFT} (f : Y ⟶ X) (TX : ThreeValues X.obj) (TY : ThreeValues Y.obj) :
    let M := LocalizationModel.exists_model.some
    (M.openDiagram p n hn).map f.op ≫ (openFibreIso p n hn TY).hom =
      (openFibreIso p n hn TX).hom ≫ (localFibreFunctor p n).map
        ((M.zariskiIso TX).inv ≫ Q.map (M.zar.val.map f.hom.op) ≫ (M.zariskiIso TY).hom) := by
  intro M
  let F := localFibreFunctor p n
  let e := M.openFibreNatIso p n hn
  let a := F.mapIso (M.zariskiIso TX)
  let b := F.mapIso (M.zariskiIso TY)
  have h := e.hom.naturality f.op
  rw [F.map_comp, F.map_comp]
  change _ ≫ e.hom.app (op Y) ≫ b.hom =
    (e.hom.app (op X) ≫ a.hom) ≫ a.inv ≫ (M.zariskiDiagram p n).map f.op ≫ b.hom
  erw [Category.assoc (e.hom.app (op X)) a.hom, a.hom_inv_id_assoc,
    ← Category.assoc ((M.openDiagram p n hn).map f.op) (e.hom.app (op Y)) b.hom, h,
    Category.assoc (e.hom.app (op X)) ((M.zariskiDiagram p n).map f.op) b.hom]
  rfl

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The site version uses
the first comparison of (I.2.3.1.3) after localization. -/
public def openSiteFibreIso (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    {Y : SchFT} (T : ThreeValues Y.obj) :
    derivedDiagram (openRings Y.obj ⋙ Original.ordinary ⋙ extN[p,n]) ≅
      localFibre p n T.site.sections :=
  openFibreIso p n hn T ≪≫ (@asIso _ _ _ _ _ (isIso_localFibre_siteToZariski T p n hn)).symm

/-- Compatibility with the given comparison from the site to Zariski sections. -/
public theorem openSiteFibreIso_comp (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    {Y : SchFT} (T : ThreeValues Y.obj) :
    (openSiteFibreIso p n hn T).hom ≫ (localFibreFunctor p n).map T.siteToZariski =
      (openFibreIso p n hn T).hom := by
  let e := @asIso _ _ _ _ _ (isIso_localFibre_siteToZariski T p n hn)
  change ((openFibreIso p n hn T).hom ≫ e.inv) ≫ e.hom = _
  erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Masullo.ADII.Hab.PrimePower.SpectralConstruction
