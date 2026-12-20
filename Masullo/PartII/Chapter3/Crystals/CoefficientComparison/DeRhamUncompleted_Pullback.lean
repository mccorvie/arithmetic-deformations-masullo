module
public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham
public import Masullo.PartII.Chapter3.Crystals.UncompletedTaylorBridge
import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineTilde
import Mathlib.RingTheory.LocalProperties.FinitePresentation
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!

Use the unit of pullback and pushforward to define the transition maps.
On affine schemes the unit is the scalar extension map on sections.
Finite projectivity is local on each affine étale chart.
-/

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.Realization
open AlgebraicGeometry CategoryTheory Opposite Masullo.PartII.Chapter2
open scoped AlgebraicGeometry TensorProduct
open Scheme.Modules
universe u

section
variable {X Y Z W : Scheme.{u}} (M : X.Modules)

-- Restriction of pullbacks along a triangle over X.
private def pullIso {g : Y ⟶ X} {h : Z ⟶ X} (a : Z ⟶ Y) (w : a ≫ g = h) :
    (pullback a).obj ((pullback g).obj M) ≅ (pullback h).obj M :=
  (pullbackComp a g).app M ≪≫ (pullbackCongr w).app M

private def res {g : Y ⟶ X} {h : Z ⟶ X} (a : Z ⟶ Y) (w : a ≫ g = h) :
    (pullback g).obj M ⟶ (pushforward a).obj ((pullback h).obj M) :=
  (pullbackPushforwardAdjunction a).unit.app _ ≫ (pushforward a).map (pullIso M a w).hom

private theorem res_unit {g : Y ⟶ X} {h : Z ⟶ X} (a : Z ⟶ Y) (w : a ≫ g = h) (U : X.Opens)
    (s : Γ(M, U)) :
    (res M a w).app (g ⁻¹ᵁ U) (((pullbackPushforwardAdjunction g).unit.app M).app U s) =
      ((pullback h).obj M).presheaf.map (eqToHom (show a ⁻¹ᵁ (g ⁻¹ᵁ U) = h ⁻¹ᵁ U by
        subst h; rfl)).op (((pullbackPushforwardAdjunction h).unit.app M).app U s) := by
  subst h
  have e := CategoryTheory.unit_conjugateEquiv
    ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction a))
    (pullbackPushforwardAdjunction (a ≫ g)) (pullbackComp a g).inv M
  rw [conjugateEquiv_pullbackComp_inv] at e
  have he := congrArg (fun k => k.app U s) e
  simp only [res, pullIso, Iso.trans_hom, Iso.app_hom, pullbackCongr, eqToIso_refl,
    Iso.refl_hom, NatTrans.id_app, Category.comp_id, Hom.comp_app, pushforward_map_app]
  have heq := ((pullback (a ≫ g)).obj M).presheaf.map_id (op ((a ≫ g) ⁻¹ᵁ U))
  refine Eq.trans ?_ (ConcreteCategory.congr_hom heq.symm _)
  exact (congrArg (((pullbackComp a g).hom.app M).app (a ⁻¹ᵁ g ⁻¹ᵁ U)) he).trans
    (congrArg (fun k => k.app _ (((pullbackPushforwardAdjunction (a ≫ g)).unit.app M).app U s))
      ((pullbackComp a g).app M).inv_hom_id)

private theorem res_ext {g : Y ⟶ X} {L : Y.Modules} {i j : (pullback g).obj M ⟶ L}
    (h : ∀ U (s : Γ(M,U)), i.app _ (((pullbackPushforwardAdjunction g).unit.app M).app U s) =
      j.app _ (((pullbackPushforwardAdjunction g).unit.app M).app U s)) : i = j := by
  apply ((pullbackPushforwardAdjunction g).homEquiv M L).injective
  apply Scheme.Modules.hom_ext
  intro U
  exact ConcreteCategory.hom_ext _ _ (h U)

private def unitAt (g : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (h : V ≤ g ⁻¹ᵁ U) :
    Γ(M,U) ⟶ Γ((pullback g).obj M,V) :=
  ((pullbackPushforwardAdjunction g).unit.app M).app U ≫
    ((pullback g).obj M).presheaf.map (homOfLE h).op

private theorem res_unitAt {g : Y ⟶ X} {h : Z ⟶ X} (a : Z ⟶ Y) (w : a ≫ g = h)
    (U : X.Opens) (V : Y.Opens) (hv : V ≤ g ⁻¹ᵁ U) (s : Γ(M,U)) :
    (res M a w).app V (unitAt M g U V hv s) =
      unitAt M h U (a ⁻¹ᵁ V) (by subst h; exact a.preimage_mono hv) s := by
  have e := NatTrans.naturality_apply (res M a w).mapPresheaf (homOfLE hv).op
    (((pullbackPushforwardAdjunction g).unit.app M).app U s)
  rw [mapPresheaf_app, mapPresheaf_app] at e
  refine e.trans ?_
  rw [res_unit]
  have hw : a ⁻¹ᵁ (g ⁻¹ᵁ U) = h ⁻¹ᵁ U := by subst h; rfl
  exact ConcreteCategory.congr_hom (((pullback h).obj M).presheaf.map_comp
    (eqToHom hw).op (homOfLE (a.preimage_mono hv)).op).symm
      (((pullbackPushforwardAdjunction h).unit.app M).app U s)

private theorem res_id {g : Y ⟶ X} (s : Γ((pullback g).obj M, ⊤)) :
    (res M (𝟙 Y) (Category.id_comp g)).app ⊤ s = s := by
  have e : res M (𝟙 Y) (Category.id_comp g) = (pushforwardId Y).inv.app _ := by
    apply res_ext
    intro U t
    refine (res_unit M _ _ _ _).trans ?_
    exact ConcreteCategory.congr_hom (((pullback g).obj M).presheaf.map_id (op (g ⁻¹ᵁ U))) _
  exact congrArg (fun l => l.app ⊤ s) e

private theorem res_comp {g : Y ⟶ X} {h : Z ⟶ X} {i : W ⟶ X}
    (a : Z ⟶ Y) (w : a ≫ g = h) (b : W ⟶ Z) (v : b ≫ h = i) (s : Γ((pullback g).obj M, ⊤)) :
    (res M (b ≫ a) (by rw [Category.assoc,w,v] : (b ≫ a) ≫ g = i)).app ⊤ s =
      (res M b v).app ⊤ ((res M a w).app ⊤ s) := by
  have e : res M (b ≫ a) (by rw [Category.assoc,w,v] : (b ≫ a) ≫ g = i) =
      res M a w ≫ (pushforward a).map (res M b v) ≫ (pushforwardComp b a).hom.app _ := by
    apply res_ext
    intro U t
    refine (res_unit M _ _ _ _).trans ?_
    exact ((congrArg ((res M b v).app (a ⁻¹ᵁ g ⁻¹ᵁ U)) (res_unit M a w U t)).trans
      (res_unitAt M b v U (a ⁻¹ᵁ g ⁻¹ᵁ U) (by subst h; exact le_rfl) t)).symm
  exact congrArg (fun l => l.app ⊤ s) e

private theorem res_congr {g : Y ⟶ X} {h : Z ⟶ X} {a b : Z ⟶ Y} (e : a = b)
    (w : a ≫ g = h) (s : Γ((pullback g).obj M, ⊤)) :
    (res M a w).app ⊤ s = (res M b (e ▸ w : b ≫ g = h)).app ⊤ s := by
  subst b
  rfl

end

section
variable {X : Scheme.{u}} (M : X.Modules)
local notation "O" => affineEtaleRings X
local notation "Zar" => zariskiToEtale X

private def value (U : X.AffineEtale) : ModuleCat.{u} U.left.unop :=
  moduleSpecΓFunctor.obj ((pullback U.hom).obj M)

private def transition {U V : X.AffineEtale} (g : V ⟶ U) :
    value M U ⟶ (ModuleCat.restrictScalars g.left.unop.hom).obj (value M V) :=
  moduleSpecΓFunctor.map (res M (Spec.map g.left.unop) (EtaleChart.affineEtale_w g)) ≫
    (pushforwardΓIso _ _ g.left.unop).hom.app _

private def topMap {Y Z : Scheme.{u}} {g : Y ⟶ X} {h : Z ⟶ X} (a : Z ⟶ Y)
    (w : a ≫ g = h) : Γ((pullback g).obj M, ⊤) → Γ((pullback h).obj M, ⊤) :=
  (res M a w).app ⊤

private theorem transition_top {U V : X.AffineEtale} (g : V ⟶ U) (s : value M U) :
    @Eq (value M V) (transition M g s)
      (topMap M (Spec.map g.left.unop) (EtaleChart.affineEtale_w g) s) := rfl

private theorem transition_apply {U V : X.AffineEtale} (g : V ⟶ U) (s : value M U) :
    transition M g s = (res M (Spec.map g.left.unop) (EtaleChart.affineEtale_w g)).app ⊤ s := rfl

private theorem res_id_aux {Y : Scheme.{u}} {g : Y ⟶ X} (a : Y ⟶ Y) (w : a ≫ g = g)
    (ha : a = 𝟙 Y) (s : Γ((pullback g).obj M, ⊤)) :
    topMap M a w s = s := by
  subst a
  exact res_id M s

private theorem transport_id {R : CommRingCat.{u}} (L : (Spec R).Modules)
    (q : Γ(L,⊤) → Γ(L,⊤)) (h : ∀ s, q s = s) (s : moduleSpecΓFunctor.obj L) :
    @Eq (moduleSpecΓFunctor.obj L) (q s) s := h s

private theorem transition_id (U : X.AffineEtale) (s : value M U) :
    @Eq (value M U) (transition M (𝟙 U) s) s := by
  have he := Spec.map_id U.left.unop
  have h := res_id_aux M (g := U.hom) (Spec.map (𝟙 U.left.unop))
    (EtaleChart.affineEtale_w (𝟙 U)) he
  have h' := transport_id ((pullback U.hom).obj M) _ h s
  exact (transition_top M (𝟙 U) s).trans h'

private theorem transition_comp {U V W : X.AffineEtale} (g : V ⟶ U) (h : W ⟶ V) (s : value M U) :
    transition M (h ≫ g) s = transition M h (transition M g s) := by
  refine (transition_apply M _ _).trans ?_
  refine (res_congr M (g := U.hom) (h := W.hom) (Spec.map_comp g.left.unop h.left.unop)
    (EtaleChart.affineEtale_w (h ≫ g)) s).trans ?_
  exact res_comp M _ (EtaleChart.affineEtale_w g) _ (EtaleChart.affineEtale_w h) s

private def mkExt (F : ∀ U : X.AffineEtale, ModuleCat.{u} U.left.unop)
    (t : ∀ {U V : X.AffineEtale} (g : V ⟶ U),
      F U ⟶ (ModuleCat.restrictScalars g.left.unop.hom).obj (F V))
    (hi : ∀ U (s : F U), @Eq (F U) (t (𝟙 U) s) s)
    (hc : ∀ {U V W} (g : V ⟶ U) (h : W ⟶ V) (s : F U),
      t (h ≫ g) s = t h (t g s)) : PresheafOfModulesOfCommRing.{u} (O) :=
  PresheafOfModulesOfCommRing.mk (R := O) (fun U => F U.unop)
    (fun g => t g.unop)
    (fun U => ModuleCat.hom_ext (LinearMap.ext (hi U.unop)))
    (fun {_ _ _} g h => ModuleCat.hom_ext (LinearMap.ext (hc g.unop h.unop)))

private def extension : PresheafOfModulesOfCommRing.{u} (O) :=
  mkExt (value M) (transition M) (transition_id M) (transition_comp M)

end

section
variable {R S : CommRingCat.{u}} (a : R ⟶ S) (L : (Spec R).Modules) [L.IsQuasicoherent]
local notation "P" => moduleSpecΓFunctor.obj L
local notation "B" => Functor.obj (ModuleCat.extendScalars a.hom) (P)

private def bc : (B) ≅ moduleSpecΓFunctor.obj ((pullback (Spec.map a)).obj L) :=
  let i := @asIso _ _ _ _ L.fromTildeΓ (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent L)
  let j := (pullback (Spec.map a)).mapIso i
  let e := ((pullbackTildeIso R S a).app (P)).symm
  let t := (moduleSpecΓFunctor (R := S)).mapIso (e ≪≫ j)
  tilde.isoTop (R := S) (B) ≪≫ t

private theorem bc_apply (x : P) :
    (bc a L).hom (ChartDescent.gen a.hom x) =
      ((pullbackPushforwardAdjunction (Spec.map a)).unit.app L).app ⊤ x := by
  let e := (pullbackTildeIso R S a).app (P)
  let η := (pullbackPushforwardAdjunction (Spec.map a)).unit
  let y := (η.app (tilde (P))).app ⊤ (tilde.toOpen (P) ⊤ x)
  have h : e.hom.app ⊤ y = (tilde.isoTop (B)).hom (ChartDescent.gen a.hom x) :=
    pullbackTildeIso_hom_app_unit_toOpen R S a (P) x
  have he : e.inv.app ⊤ ((tilde.isoTop (B)).hom (ChartDescent.gen a.hom x)) = y :=
    (congrArg (e.inv.app ⊤) h.symm).trans (congrArg (fun k => k.app ⊤ y) e.hom_inv_id)
  have ht : L.fromTildeΓ.app ⊤ (tilde.toOpen (P) ⊤ x) = x :=
    (ConcreteCategory.congr_hom (L.toOpen_fromTildeΓ_app ⊤) x).trans
      (ConcreteCategory.congr_hom ((modulesSpecToSheaf.obj L).obj.map_id (op ⊤)) x)
  exact (congrArg (((pullback (Spec.map a)).map L.fromTildeΓ).app ⊤) he).trans
    ((congrArg (fun k => k.app ⊤ (tilde.toOpen (P) ⊤ x)) (η.naturality L.fromTildeΓ).symm).trans
      (congrArg ((η.app L).app ⊤) ht))

end

section
variable {X : Scheme.{u}} (M : X.Modules)
local notation "O" => affineEtaleRings X
local notation "Zar" => zariskiToEtale X

private theorem extension_cart [M.IsQuasicoherent] {U V : X.AffineEtale} (g : V ⟶ U) :
    IsIso (chartPullback (O) (extension M) g.op) := by
  let e := bc g.left.unop ((pullback U.hom).obj M) ≪≫
    moduleSpecΓFunctor.mapIso (pullIso M (Spec.map g.left.unop) (EtaleChart.affineEtale_w g))
  have he : chartPullback (O) (extension M) g.op = e.hom := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    have h := chartPullback_one_tmul (O) (extension M) g.op x
    rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at h
    refine h.trans ?_
    exact congrArg ((pullIso M (Spec.map g.left.unop) (EtaleChart.affineEtale_w g)).hom.app ⊤)
      (bc_apply g.left.unop ((pullback U.hom).obj M) x).symm
  rw [he]
  exact e.isIso_hom

private theorem open_unit {Y : Scheme.{u}} (a : Y ⟶ X) [IsOpenImmersion a]
    (U : X.Opens) (h : a.opensRange = U) :
    IsIso (((pullbackPushforwardAdjunction a).unit.app M).app U) := by
  have e := Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction a)
    (pullbackPushforwardAdjunction a) M
  rw [← restrictFunctorIsoPullback] at e
  have he : a ''ᵁ a ⁻¹ᵁ U = U := by rw [a.image_preimage_eq_opensRange_inf, h, inf_idem]
  have hi : IsIso (homOfLE (a.image_preimage_le U)) :=
    show IsIso (eqToHom he) from inferInstance
  have hj : IsIso (M.presheaf.map (homOfLE (a.image_preimage_le U)).op) := by infer_instance
  rw [← e, Hom.comp_app, restrictAdjunction_unit_app_app]
  exact IsIso.comp_isIso' hj (Scheme.Modules.Hom.isIso_iff_isIso_app.mp
    ((pushforward a).map_isIso ((restrictFunctorIsoPullback a).hom.app M)) U)

private def sections (U : X.AffineZariskiSite) :
    M.val.obj (op U.toOpens) ≃+ fiber (extension M) ((Zar).obj U) :=
  letI := U.2.isOpenImmersion_fromSpec
  letI := open_unit M U.2.fromSpec _ U.2.opensRange_fromSpec
  let i := asIso (((pullbackPushforwardAdjunction U.2.fromSpec).unit.app M).app U.toOpens)
  let e := i ≪≫ ((pullback U.2.fromSpec).obj M).presheaf.mapIso (eqToIso U.2.fromSpec_preimage_self.symm).op
  { toFun := e.hom
    invFun := e.inv
    left_inv x := ConcreteCategory.congr_hom e.hom_inv_id x
    right_inv x := ConcreteCategory.congr_hom e.inv_hom_id x
    map_add' := map_add e.hom.hom }

private theorem sections_smul (U : X.AffineZariskiSite) (a : Γ(X,U.toOpens))
    (v : M.val.obj (op U.toOpens)) :
    sections M U (a • v) = (show ((Zar).obj U).left.unop from a) • sections M U v := by
  let i := U.2.fromSpec
  let L := (pullback i).obj M
  let t := (pullbackPushforwardAdjunction i).unit.app M
  let j := eqToHom U.2.fromSpec_preimage_self.symm
  have he : i.app U.toOpens ≫ (Spec Γ(X,U.toOpens)).presheaf.map j.op =
      (Scheme.ΓSpecIso Γ(X,U.toOpens)).inv := by
    rw [IsAffineOpen.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    exact (congrArg (_ ≫ ·) ((Spec Γ(X,U.toOpens)).presheaf.map_id (op ⊤))).trans (Category.comp_id _)
  refine (congrArg (L.presheaf.map j.op) (t.app_smul a v)).trans ?_
  exact (L.map_smul j (i.app U.toOpens a) (t.app _ v)).trans
    (congrArg (fun z : Γ(Spec Γ(X,U.toOpens), ⊤) => z • L.presheaf.map j.op (t.app _ v))
      (ConcreteCategory.congr_hom he a))

private theorem unitAt_res {Y : Scheme.{u}} (a : Y ⟶ X) {U V : X.Opens} (h : V ≤ U)
    (k : ⊤ ≤ a ⁻¹ᵁ V) (s : Γ(M,U)) :
    unitAt M a V ⊤ k (M.presheaf.map (homOfLE h).op s) =
      unitAt M a U ⊤ (k.trans (a.preimage_mono h)) s := by
  let η := (pullbackPushforwardAdjunction a).unit.app M
  have e := NatTrans.naturality_apply η.mapPresheaf (homOfLE h).op s
  refine (congrArg (((pullback a).obj M).presheaf.map (homOfLE k).op) e).trans ?_
  exact ConcreteCategory.congr_hom (((pullback a).obj M).presheaf.map_comp
    (homOfLE (a.preimage_mono h)).op (homOfLE k).op).symm (η.app U s)

private theorem unitAt_top {Y Z : Scheme.{u}} {g : Y ⟶ X} {h : Z ⟶ X} (a : Z ⟶ Y)
    (w : a ≫ g = h) {U V : X.Opens} (i : V ⟶ U)
    (u : ⊤ ≤ g ⁻¹ᵁ U) (v : ⊤ ≤ h ⁻¹ᵁ V) (s : Γ(M,U)) :
    unitAt M h V ⊤ v (M.presheaf.map i.op s) =
      topMap M a w (unitAt M g U ⊤ u s) :=
  (unitAt_res M h (leOfHom i) v s).trans (res_unitAt M a w U ⊤ u s).symm

private def toSec (W : X.AffineEtale) : Γ((pullback W.hom).obj M, ⊤) → fiber (extension M) W :=
  fun x => x

private def openTop (U : X.AffineZariskiSite) :
    M.val.obj (op U.toOpens) → Γ((pullback ((Zar).obj U).hom).obj M, ⊤) :=
  unitAt M ((Zar).obj U).hom U.toOpens ⊤ U.2.fromSpec_preimage_self.ge

private theorem sections_apply (U : X.AffineZariskiSite) (v : M.val.obj (op U.toOpens)) :
    sections M U v = toSec M ((Zar).obj U) (openTop M U v) := rfl

private theorem toSec_map {U V : X.AffineEtale} (g : V ⟶ U)
    (v : Γ((pullback U.hom).obj M, ⊤)) :
    toSec M V (topMap M (Spec.map g.left.unop) (EtaleChart.affineEtale_w g) v) =
      (extension M).map g.op (toSec M U v) := rfl

private theorem openTop_res {U V : X.AffineZariskiSite} (g : V ⟶ U) (v : M.val.obj (op U.toOpens)) :
    openTop M V (M.val.map ((Scheme.AffineZariskiSite.toOpensFunctor X).map g).op v) =
      topMap M (Spec.map ((Zar).map g).left.unop) (EtaleChart.affineEtale_w ((Zar).map g))
        (openTop M U v) :=
  unitAt_top M (Spec.map ((Zar).map g).left.unop)
    (EtaleChart.affineEtale_w ((Zar).map g)) ((Scheme.AffineZariskiSite.toOpensFunctor X).map g)
    U.2.fromSpec_preimage_self.ge V.2.fromSpec_preimage_self.ge v

-- Keep the pullback modules abstract while changing the scalar ring on
-- the target of the restriction map.
private theorem sections_res (P : PresheafOfModulesOfCommRing.{u} (affineEtaleRings X))
    (s : ∀ U : X.AffineZariskiSite, M.val.obj (op U.toOpens) ≃+ fiber P ((Zar).obj U))
    (t : ∀ W : X.AffineEtale, Γ((pullback W.hom).obj M, ⊤) → fiber P W)
    (hs : ∀ U v, s U v = t ((Zar).obj U) (openTop M U v))
    (ht : ∀ {U V : X.AffineEtale} (g : V ⟶ U) (v : Γ((pullback U.hom).obj M, ⊤)),
      t V (topMap M (Spec.map g.left.unop) (EtaleChart.affineEtale_w g) v) = P.map g.op (t U v))
    {U V : X.AffineZariskiSite} (g : V ⟶ U) (v : M.val.obj (op U.toOpens)) :
    s V (M.val.map ((Scheme.AffineZariskiSite.toOpensFunctor X).map g).op v) =
      P.map ((Zar).map g).op (s U v) := by
  refine (hs V _).trans ?_
  refine (congrArg (t ((Zar).obj V)) (openTop_res M g v)).trans ?_
  exact (ht ((Zar).map g) (openTop M U v)).trans
    (congrArg (P.map ((Zar).map g).op) (hs U v).symm)

private theorem local_projective {R : Type u} [CommRing R] (P : ModuleCat.{u} R)
    (h : ∀ p : PrimeSpectrum R, ∃ r ∉ p.asIdeal,
      Module.Finite (Localization.Away r) (Localization.Away r ⊗[R] P) ∧
      Module.Projective (Localization.Away r) (Localization.Away r ⊗[R] P)) :
    Module.Finite R P ∧ Module.Projective R P := by
  let s := {r : R | Module.Finite (Localization.Away r) (Localization.Away r ⊗[R] P) ∧
    Module.Projective (Localization.Away r) (Localization.Away r ⊗[R] P)}
  have hs : Ideal.span s = ⊤ := by
    rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff']
    apply top_unique
    intro x _
    obtain ⟨r,hr,hf⟩ := h x
    exact (le_iSup₂ (f := fun i (_ : i ∈ s) => PrimeSpectrum.basicOpen i) r hf) hr
  let B (i : s) := Localization.Away i.val
  let W (i : s) := B i ⊗[R] P
  let a (i : s) : P →ₗ[R] W i := TensorProduct.mk R (B i) P 1
  have hl (i : s) : IsLocalizedModule (.powers i.val) (a i) :=
    IsLocalization.tensorProduct_isLocalizedModule (.powers i.val) (B i)
  have fin (i : s) : Module.Finite (B i) (W i) := i.property.1
  have proj (i : s) : Module.Projective (B i) (W i) := i.property.2
  have hp : Module.FinitePresentation R P :=
    Module.FinitePresentation.of_localizationSpan' _ hs (Rₚ := B) a
      (fun i => Module.finitePresentation_of_projective (B i) (W i))
  have flat (i : s) : Module.Flat (B i) (W i) := by
    have := proj i
    exact Module.Flat.of_projective
  have hf : Module.Flat R P := Module.flat_of_isLocalized_span _ _ _ hs W a
    (fun i => Module.Flat.trans R (B i) (W i))
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩

private theorem equiv_tensor {R S : Type u} [CommRing R] [CommRing S] (a : R →+* S)
    (P : ModuleCat.{u} R) (Q : ModuleCat.{u} S) (i : (ModuleCat.extendScalars a).obj P ≅ Q) :
    letI := a.toAlgebra
    Nonempty ((S ⊗[R] P) ≃ₗ[S] Q) :=
  letI := a.toAlgebra
  ⟨i.toLinearEquiv⟩

private theorem localized {R : Type u} [CommRing R] (r : R) (P : ModuleCat.{u} R)
    (Q : ModuleCat.{u} (Localization.Away r))
    (e : (ModuleCat.extendScalars (algebraMap R (Localization.Away r))).obj P ≅ Q)
    (h : Module.Finite (Localization.Away r) Q ∧ Module.Projective (Localization.Away r) Q) :
    Module.Finite (Localization.Away r) (Localization.Away r ⊗[R] P) ∧
      Module.Projective (Localization.Away r) (Localization.Away r ⊗[R] P) := by
  have he := equiv_tensor _ _ _ e
  rw [toAlgebra_algebraMap] at he
  obtain ⟨e'⟩ := he
  obtain ⟨h₃,h₄⟩ := h
  exact ⟨Module.Finite.equiv e'.symm, Module.Projective.of_equiv e'.symm⟩

private theorem extension_finite [M.IsQuasicoherent]
    (h : ∀ U : X.AffineZariskiSite, Module.Finite Γ(X,U.toOpens) (M.val.obj (op U.toOpens)) ∧
      Module.Projective Γ(X,U.toOpens) (M.val.obj (op U.toOpens))) (U : X.AffineEtale) :
    Module.Finite U.left.unop (value M U) ∧ Module.Projective U.left.unop (value M U) := by
  apply local_projective
  intro p
  obtain ⟨B, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top X).ge (Set.mem_univ (U.hom p)))
  obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp
    ((U.hom ⁻¹ᵁ B.1).isOpen.mem_nhds (show p ∈ U.hom ⁻¹ᵁ B.1 from hx))
  let b := CommRingCat.ofHom (algebraMap U.left.unop (Localization.Away r))
  have : Etale U.hom := U.prop
  let V := Scheme.AffineEtale.mk (Spec.map b ≫ U.hom)
  let i : V ⟶ U := MorphismProperty.CostructuredArrow.homMk b.op trivial rfl
  have hh : Set.range V.hom ⊆ Set.range B.2.fromSpec := by
    rw [B.2.range_fromSpec]
    rintro _ ⟨z,rfl⟩
    apply hsub
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).le ⟨z,rfl⟩
  have := B.2.isOpenImmersion_fromSpec
  let l := IsOpenImmersion.lift B.2.fromSpec V.hom hh
  let g : V ⟶ (Zar).obj B := MorphismProperty.CostructuredArrow.homMk (Spec.preimage l).op trivial
    ((congrArg (· ≫ B.2.fromSpec) (Spec.map_preimage l)).trans (IsOpenImmersion.lift_fac _ _ hh))
  let Y : ModuleCat.{u} Γ(X,B.1) := value M ((Zar).obj B)
  let e : (M.val.obj (op B.1)) ≃ₗ[Γ(X,B.1)] Y := { sections M B with map_smul' := sections_smul M B }
  obtain ⟨h₁,h₂⟩ := h B
  have hf : Module.Finite Γ(X,B.1) Y ∧ Module.Projective Γ(X,B.1) Y :=
    ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩
  have hv : Module.Finite V.left.unop (value M V) ∧ Module.Projective V.left.unop (value M V) :=
    ChartDescent.extend_finite g.left.unop.hom (@asIso _ _ _ _ _ (extension_cart M g)) hf
  exact ⟨r,hr,localized r (value M U) (value M V)
    (@asIso _ _ _ _ _ (extension_cart M i)) hv⟩

end

section
open CompletionBridge
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) [Smooth f]
local notation "Zar" => zariskiToEtale X
local notation "Bundles" => UncompletedTaylorBundle N f
local notation "O" => affineEtaleRings X

/-- A finite cartesian étale module identified with the given bundle on affine opens. -/
public structure OpenModel (M : Bundles) where
  P : PresheafOfModulesOfCommRing.{u} (O)
  cart : FiniteCartesian (O) P
  s (U : X.AffineZariskiSite) :
    M.sheaf.val.obj (op U.toOpens) ≃+ fiber P ((Zar).obj U)
  scalar (U : X.AffineZariskiSite) (a : Γ(X, U.toOpens))
      (v : M.sheaf.val.obj (op U.toOpens)) :
    s U (a • v) = (show ((Zar).obj U).left.unop from a) • s U v
  restrict {U V : X.AffineZariskiSite} (g : V ⟶ U) (v : M.sheaf.val.obj (op U.toOpens)) :
    s V (M.sheaf.val.map ((Scheme.AffineZariskiSite.toOpensFunctor X).map g).op v) =
      P.map ((Zar).map g).op (s U v)

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. Pullback of the underlying
quasicoherent bundle realizes its sections on all affine opens. -/
public theorem openModel_nonempty (M : Bundles) : Nonempty (OpenModel f N M) := by
  have := M.qc
  exact ⟨{ P := extension M.sheaf
           cart := ⟨fun U => extension_finite M.sheaf (fun B => M.finite B.toOpens B.2) U.unop,
             fun {_ _} g => extension_cart M.sheaf g.unop⟩
           s := sections M.sheaf
           scalar := sections_smul M.sheaf
           restrict := sections_res M.sheaf (extension M.sheaf) (sections M.sheaf)
             (toSec M.sheaf) (sections_apply M.sheaf) (toSec_map M.sheaf) }⟩

end
end Masullo.ADIV.UncompletedCoefficientComparison.Realization
