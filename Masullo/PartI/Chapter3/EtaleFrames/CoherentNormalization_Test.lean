module

public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Arrows
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Ordinal
public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Realizes
public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Marking
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Family

/-!
# Testing scalar compatibility on constant reindexings
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CoherentNormalization

/-! ## Detecting a map across coefficients by all constant reindexings -/

section Test

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

open AlgebraScalar Holim Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
open Masullo.ADII.Hab.PrimePower.CosimplicialCup Masullo.Foundations.ChartSite
open Masullo.ADII.Scholze.RelativeTotal
attribute [local instance] modAdditive
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
variable (Z : SimplexCategory ⥤ CommAlgCat.{0} R) (W : SimplexCategory ⥤ CommAlgCat.{0} S)
local notation "Δ" => SimplexCategory
local notation "I" => (ULift (SimplexCategory ⥤ SimplexCategory) : Type 1)
local notation "J" => (ULift SimplexCategory : Type 1)
local notation "K" => nerve (J)

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)
local notation "U" T:max => TotalLoc.underlying T
local notation "t" T:max => TotalFamily.functor (RelativeTower.universal T)
local notation "A" T:max => t T ≫ U T
local notation "Q" T:max => toSingleton T
local notation "AC" T:max => Masullo.ADIV.PrimeComparison.affineCochains T ⋙
  ComplexShape.embeddingUpNat.extendFunctor (ModuleCat T : Type 1)

local notation "Z₀" => deltaIndex ⋙ Z
local notation "W₀" => deltaIndex ⋙ W
local notation "p" => nerveMap (AlgebraScalar.reindex Z) ≫ t R ≫ extend φ ≫ U S
local notation "q" => nerveMap (AlgebraScalar.reindex W) ≫ nerveMap (AC S) ≫ Q S

@[expose] def constants : J ⥤ I := deltaIndex ⋙ Functor.const Δ ⋙ ULift.upFunctor

@[expose] def front : constants ⟶ deltaIndex ⋙ indices where
  app m :=
    { app n := firstBlock m.down n
      naturality := by
        intro n l g
        have h := firstBlock_map (𝟙 m.down) g
        rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
        exact h.symm }
  naturality m l f := by
    apply NatTrans.ext
    funext n
    have h := firstBlock_map (show m.down ⟶ l.down from f) (𝟙 n)
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h.symm

theorem const_obj (m : J) :
    (AlgebraScalar.reindex Z).obj (constants.obj m) = (Functor.const Δ).obj (Z.obj m.down) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Z.map_id _

theorem const_reindex :
    constants ⋙ AlgebraScalar.reindex Z = (Z₀) ⋙ Functor.const Δ := by
  refine CategoryTheory.Functor.ext (const_obj Z) fun i j f => ?_
  apply NatTrans.ext
  funext k
  erw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app, eqToHom_refl,
    eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

theorem front_edge (m : J) :
    (nerveMap (AlgebraScalar.reindex Z)).app _ (nerve.edgeMk (front.app m)).edge =
      (nerve.edgeMk ((Holim.OrdinalResolution.levels Z).app m.down)).edge := by
  rw [nerve.edgeMk_edge, nerveMap_app_mk₁, nerve.edgeMk_edge]
  refine ComposableArrows.ext₁ (const_obj Z m) rfl ?_
  change (AlgebraScalar.reindex Z).map (front.app m) = eqToHom (const_obj Z m) ≫
    (Holim.OrdinalResolution.levels Z).app m.down ≫ eqToHom _
  apply NatTrans.ext
  funext n
  erw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app, eqToHom_refl,
    eqToHom_refl, Category.comp_id, Category.id_comp]
  exact (frontRow_app Z m.down n).symm

theorem front_equiv (m : J) : ((nerve.edgeMk (front.app m)).map (p)).IsEquivalence := by
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr
    (((level_algebra_equiv Z m.down).map (extend φ)).map (U S))
  change (U S).app _ ((extend φ).app _ ((t R).app _ ((nerveMap (AlgebraScalar.reindex Z)).app _
    (nerve.edgeMk (front.app m)).edge))) = _
  rw [front_edge]
  rfl

/-- The ordinal limit detects equality at the identity reindexing.
The test is on a morphism of diagrams on the whole simplex category. -/
theorem coefficient_test (a b : H(p) ⟶ H(q))
    (h : Arrow.mk (preArrow (nerveMap constants) a) =
      Arrow.mk (preArrow (nerveMap constants) b)) :
    (mapHomotopyCategory (evalAt (nerveEquiv.symm indexCone.pt) (fiber (derivedArity S) (FinPointed.vertex (FinPointed.mk 1))))).map a =
      (mapHomotopyCategory (evalAt (nerveEquiv.symm indexCone.pt) (fiber (derivedArity S) (FinPointed.vertex (FinPointed.mk 1))))).map b := by
  have := TotalLoc.quasicategory_singleton S
  have ht : Limits.IsTerminal (ULift.up.{1} (⦋0⦌ : SimplexCategory)) :=
    Limits.IsTerminal.ofUniqueHom (fun X => SimplexCategory.isTerminalZero.from X.down)
      fun X m => SimplexCategory.isTerminalZero.hom_ext _ _
  refine strict_test indices indexCone ht ?_ a b ?_
  · rw [← Category.assoc, ordinal_post]
    exact singleton_ordinal W
  · refine move_equality _ (pre_equivalence (p) front (front_equiv φ Z)) a b ?_
    rw [pre_mk, pre_mk] at h
    exact Arrow.mk_injective _ _ h

end Test

/-! ## The reduction edge on all reindexed level diagrams -/

section Indices

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

open AlgebraScalar Holim Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
open Masullo.ADII.Hab.PrimePower.CosimplicialCup Masullo.Foundations.ChartSite
open Masullo.ADII.Scholze.RelativeTotal
attribute [local instance] modAdditive
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
variable (Z : SimplexCategory ⥤ CommAlgCat.{0} R) (W : SimplexCategory ⥤ CommAlgCat.{0} S)
local notation "Δ" => SimplexCategory
local notation "I" => (ULift (SimplexCategory ⥤ SimplexCategory) : Type 1)
local notation "J" => (ULift SimplexCategory : Type 1)
local notation "K" => nerve (J)

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)
local notation "t" T:max => TotalFamily.functor (RelativeTower.universal T)
local notation "AC" T:max => Masullo.ADIV.PrimeComparison.affineCochains T ⋙
  ComplexShape.embeddingUpNat.extendFunctor (ModuleCat T : Type 1)

local notation "Z₀" => deltaIndex ⋙ Z
local notation "W₀" => deltaIndex ⋙ W

local notation "d" T:max => toCAlg (CommRingCat.of T)
local notation "lv" T:max Z:max => AlgebraTotalization.levels (R := CommRingCat.of T) (AlgebraScalar.reindex Z)
local notation "Zdg" => nerveMap (Z₀) ≫ d R ≫ extend φ
local notation "Wdg" => nerveMap (W₀) ≫ d S
local notation "X₀" => TotalLoc.derivedAlgebras S
local notation "i₀" => nerveEquiv.symm indexCone.pt
local notation "k₀" => nerveEquiv.symm (ULift.up (⦋0⦌ : Δ) : J)

/-- Evaluate the endofunctor at the simplex. -/
@[expose] def applyIndex : I ⥤ J ⥤ J :=
  ULift.downFunctor ⋙ (Functor.whiskeringLeft _ _ _).obj deltaIndex ⋙
    (Functor.whiskeringRight _ _ _).obj ULift.upFunctor

theorem apply_index :
    pairing applyIndex ≫ nerveMap (Z₀) = pairing (lv R Z) := by
  ext n x
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Z.map_comp _ _

theorem apply_identity :
    lift (SSet.const (i₀)) (𝟙 (K)) ≫ pairing applyIndex = 𝟙 _ := by
  rw [pairing_at]
  rfl

theorem apply_constants :
    nerveMap constants ≫ lift (𝟙 (nerve (I))) (SSet.const (k₀)) ≫ pairing applyIndex = 𝟙 _ := by
  ext n x
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Category.comp_id _

theorem indexed_vertex {T : Type} [CommRing T] (A : Δ ⥤ CommAlgCat.{0} T) {X : SSet.{1}}
    (l : nerve (CommAlgCat T : Type 1) ⟶ X) :
    ((pre (pairing applyIndex)).app X ≫ ihomCurry (nerve (I)) (K) X).app _
      pt(nerveMap (deltaIndex ⋙ A) ≫ l) = pt(families (lv T A) l) := by
  rw [NatTrans.comp_app_apply, pre_app_app_ihomObj₀Equiv_symm, currying_vertex,
    ← Category.assoc, apply_index]
  rfl

@[expose] def indexedEdge (b : Edge pt(Zdg) pt(Wdg)) : Edge pt(families (lv R Z) (d R ≫ extend φ)) pt(families (lv S W) (d S)) :=
  (b.map ((pre (pairing applyIndex)).app _ ≫ ihomCurry (nerve (I)) (K) _)).ofEq
    (indexed_vertex Z (d R ≫ extend φ)) (indexed_vertex W (d S))

theorem indexed_equiv (b : Edge pt(Zdg) pt(Wdg)) (hb : b.IsEquivalence) : (indexedEdge φ Z W b).IsEquivalence :=
  (Edge.isEquivalence_ofEq_iff _ _).mpr (hb.map _)

theorem index_at_id (b : Edge pt(Zdg) pt(Wdg)) :
    ((ihom (K)).map (evalAt («K» := nerve (I)) (i₀) (X₀).obj)).app _ (indexedEdge φ Z W b).edge = b.edge := by
  change ((pre (pairing applyIndex)).app _ ≫ ihomCurry (nerve (I)) (K) _ ≫
    (ihom (K)).map (evalAt («K» := nerve (I)) (i₀) (X₀).obj)).app _ b.edge = _
  erw [curry_first (X := nerve (I)) (Y := K) (Z := (X₀).obj) (i₀), ← NatTrans.comp_app, ← pre_map, apply_identity, pre_id]
  rfl

theorem constants_pre (X : SSet.{1}) :
    (pre (pairing applyIndex)).app X ≫ (pre (lift (𝟙 (nerve (I))) (SSet.const (k₀)))).app X ≫
      (pre (nerveMap constants)).app X = 𝟙 _ := by
  have h := congrArg (fun l => (pre l).app X) apply_constants
  rw [pre_map, pre_map, pre_id, NatTrans.comp_app, NatTrans.comp_app, Category.assoc] at h
  exact h

theorem index_at_constants (b : Edge pt(Zdg) pt(Wdg)) :
    ((pre (nerveMap constants)).app (X₀).obj).app _
      ((evalAt («K» := nerve (J)) (k₀) ((ihom (nerve (I))).obj (X₀).obj)).app _ (indexedEdge φ Z W b).edge) =
      b.edge := by
  change ((pre (pairing applyIndex)).app _ ≫ ihomCurry (nerve (I)) (K) _ ≫
    evalAt («K» := nerve (J)) (k₀) _ ≫ (pre (nerveMap constants)).app (X₀).obj).app _ b.edge = _
  erw [← Category.assoc (ihomCurry _ _ _), curry_second (X := nerve (I)) (Y := K) (Z := (X₀).obj) (k₀),
    constants_pre]
  rfl

end Indices

/-! ## The projection to the constant row of the ordinal comparison -/

section Leg

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

open AlgebraScalar Holim Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
open Masullo.ADII.Hab.PrimePower.CosimplicialCup Masullo.Foundations.ChartSite
open Masullo.ADII.Scholze.RelativeTotal
attribute [local instance] modAdditive
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
variable (Z : SimplexCategory ⥤ CommAlgCat.{0} R) (W : SimplexCategory ⥤ CommAlgCat.{0} S)
local notation "Δ" => SimplexCategory
local notation "I" => (ULift (SimplexCategory ⥤ SimplexCategory) : Type 1)
local notation "J" => (ULift SimplexCategory : Type 1)
local notation "K" => nerve (J)

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)
local notation "t" T:max => TotalFamily.functor (RelativeTower.universal T)
local notation "AC" T:max => Masullo.ADIV.PrimeComparison.affineCochains T ⋙
  ComplexShape.embeddingUpNat.extendFunctor (ModuleCat T : Type 1)

local notation "Z₀" => deltaIndex ⋙ Z
local notation "W₀" => deltaIndex ⋙ W

local notation "X₀" => TotalLoc.derivedAlgebras S
local notation "i₀" => nerveEquiv.symm indexCone.pt
local notation "k₀" => nerveEquiv.symm (ULift.up (⦋0⦌ : Δ) : J)

local notation "r" Z:max => nerveMap (AlgebraScalar.reindex Z)
local notation "tot" Z:max T:max => (r Z) ≫ t T
local notation "C" T:max => nerveMap (Functor.const Δ :
    (CommAlgCat T : Type 1) ⥤ Δ ⥤ (CommAlgCat T : Type 1))
local notation "ct" => nerveMap constants
local notation "L" => nerveMap (Z₀) ≫ C R ≫ t R
local notation "N" => nerveMap (W₀) ≫ C S ≫ t S
local notation "Top" Z:max T:max => restrict (RelativeTower.universal T) (AlgebraScalar.reindex Z)
local notation "c" => TotalFamily.cone (Top Z R) ≫ CategoryTheory.Functor.map (ihom (nerve (I))) (extend φ)
local notation "cc" T:max => TotalFamily.cone (RelativeTower.universal T)

theorem reindex_constants :
    (ct) ≫ (r Z) = nerveMap (Z₀) ≫ C R := by
  change nerveMap (constants ⋙ AlgebraScalar.reindex Z) = _
  rw [const_reindex]
  rfl

theorem total_constants :
    (ct) ≫ tot Z R = L := by
  rw [← Category.assoc, reindex_constants, Category.assoc]

theorem constant_component :
    ((pre (ct)).app _).app _ (((joinLeg (k₀)).map (Top Z R).cone).edge) =
      ((pre (nerveMap (Z₀))).app _).app _ (projection R).edge := by
  rw [projection_edge]
  change ((pre (r Z)).app _ ≫ (pre (ct)).app _).app _
    (((joinLeg (k₀)).map (cc R)).edge) =
    ((pre (C R)).app _ ≫ (pre (nerveMap (Z₀))).app _).app _
      (((joinLeg (k₀)).map (cc R)).edge)
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, reindex_constants]

theorem source_component :
    ((pre (ct)).app _).app _ (((joinLeg (k₀)).map (c)).edge) =
      ((ihom (K)).map (extend φ)).app _ (((pre (nerveMap (Z₀))).app _).app _ (projection R).edge) := by
  rw [← constant_component]
  change ((ihom (nerve (I))).map (extend φ) ≫ (pre (ct)).app _).app _ _ = _
  rw [← pre_comm_ihom_map, NatTrans.comp_app_apply]
  rfl

theorem move_endpoints {X Y : SSet.{1}} {f g f' g' : X ⟶ Y} (hf : f = f') (hg : g = g')
    (a : H(f) ⟶ H(g)) : ∃ b : H(f') ⟶ H(g'), Arrow.mk a = Arrow.mk b := by
  subst f' g'
  exact ⟨_,rfl⟩

theorem move_constants (u : H((tot Z R) ≫ extend φ) ⟶ H(tot W S)) :
    ∃ v : H((L) ≫ extend φ) ⟶ H(N), Arrow.mk (preArrow (ct) u) = Arrow.mk v := by
  exact move_endpoints ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ extend φ) (total_constants Z))) (total_constants W) _

end Leg

/-! ## Restriction and preservation of all the reindexed cones -/

section Limits

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

open AlgebraScalar Holim Masullo.ADII.Higher Masullo.ADIV.PrimeComparison
open Masullo.ADII.Hab.PrimePower.CosimplicialCup Masullo.Foundations.ChartSite
open Masullo.ADII.Scholze.RelativeTotal
attribute [local instance] modAdditive
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
variable (Z : SimplexCategory ⥤ CommAlgCat.{0} R) (W : SimplexCategory ⥤ CommAlgCat.{0} S)
local notation "Δ" => SimplexCategory
local notation "I" => (ULift (SimplexCategory ⥤ SimplexCategory) : Type 1)
local notation "J" => (ULift SimplexCategory : Type 1)
local notation "K" => nerve (J)

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "t" T:max => TotalFamily.functor (RelativeTower.universal T)
local notation "AC" T:max => Masullo.ADIV.PrimeComparison.affineCochains T ⋙
  ComplexShape.embeddingUpNat.extendFunctor (ModuleCat T : Type 1)

local notation "X₀" => TotalLoc.derivedAlgebras S
local notation "i₀" => nerveEquiv.symm indexCone.pt

local notation "r" Z:max => nerveMap (AlgebraScalar.reindex Z)
local notation "tot" Z:max T:max => (r Z) ≫ t T
local notation "Top" Z:max T:max => restrict (RelativeTower.universal T) (AlgebraScalar.reindex Z)
local notation "c" => TotalFamily.cone (Top Z R) ≫ CategoryTheory.Functor.map (ihom (nerve (I))) (extend φ)
local notation "cc" T:max => TotalFamily.cone (RelativeTower.universal T)

local notation "mu" T:max => DiscreteResolution.underlying (CommRingCat.of T)
local notation "Ex" => (ModuleCat.extendScalars φ :
    (ModuleCat R : Type 1) ⥤ (ModuleCat S : Type 1))
local notation "lin" => Z ⋙ mu R ⋙ Ex
local notation "ap" => joinApex (K)

theorem preserved (e : (lin) ≅ W ⋙ mu S)
    (h : ∀ i : I, IsIso ((derived φ).comparison.app ((AC R).obj ((AlgebraScalar.reindex Z).obj i)))) :
    IsLimitCone (c) := by
  have := (X₀).property
  refine family_limit φ (Top Z R) (fun i => ?_)
  let A := (AlgebraScalar.reindex Z).obj i
  let B := (AlgebraScalar.reindex W).obj i
  refine preserves_totalization φ A B (Functor.isoWhiskerLeft i.down e)
    (fun k => h (ULift.up (k.down ⋙ i.down))) _ (over_at (Top Z R).over i)
      ((Top Z R).isLimit_at i)

theorem top_functor :
    (Top Z R).functor = tot Z R := restrict_functor _ _

theorem top_vertex :
    (Top Z R).cone.app _ (ap) = pt(tot Z R) :=
  (SSet.yonedaEquiv_comp (join.inl Δ[0] (K)) (Top Z R).cone).symm.trans
    ((apexFunctor_symm (Top Z R).cone).symm.trans
      (congrArg (ihomObj₀Equiv _ _).symm (top_functor Z)))

theorem extended_vertex :
    (c).app _ (ap) = pt((tot Z R) ≫ extend φ) := by
  rw [NatTrans.comp_app_apply, top_vertex, post_vertex]

theorem top_at :
    (Top Z R).cone ≫ evalAt (i₀) _ = (cc R) ≫ evalAt (nerveEquiv.symm Z) _ := by
  change ((cc R) ≫ (pre (r Z)).app _) ≫ _ = _
  erw [Category.assoc, pre_eval, nerveMap_app_nerveEquiv_symm]
  rfl

theorem extended_at :
    (c) ≫ evalAt (i₀) _ = ((cc R) ≫ evalAt (nerveEquiv.symm Z) _) ≫ extend φ := by
  erw [Category.assoc, CAlgEndpoint.evalAt_natural, ← Category.assoc, top_at]

end Limits

end Masullo.Complete.EInfinity.CoherentNormalization
