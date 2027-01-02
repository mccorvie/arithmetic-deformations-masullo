module

public import Masullo.PartI.Chapter3.CompletedCrystals.PairedSiteNaturalityExact_Charts
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.CosimplicialCup
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra
import Masullo.PartI.Chapter2.Crystals.SiteMultiplication_Imports
public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Staircase
import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Restrict

/-!
# Multiplication on the site resolution (Complete I.2.1.2.1, pp. 55–56)

Take the precision limit in algebras. Resolve the resulting cosimplicial
diagram by products over strings of labels and take the diagonal. The same
resolution applied to the common affine nerve gives a second cup product.
The map between them is induced by the residue maps and the inclusions
into the common nerve.
-/

noncomputable section
namespace Masullo.Complete.CrystallineSite.SiteMultiplication

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicTopology Masullo.ADII
  Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Scholze Masullo.ADII.Higher
  Masullo.ADII.Site.ChartLabels Masullo.Foundations Masullo.Complete.Crystals
  Masullo.Complete.Globalisation Masullo.ADII.Hab.PrimePower.CosimplicialCup
  Masullo.ADIV.PrimeComparison PairedSite
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "AlgH" => (CommAlgCat Habiro : Type 1)
local notation "Cx" => CochainComplex ModH ℤ
local notation "CA" => ChainAlgebra (CommRingCat.of Habiro)
local notation "Wq" => RelativeAlgebra.weakEquivalences Habiro
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of Habiro)
local notation "EvD" => (Ev ⋙ DerivedCategory.Q)
local notation "RA" => RelativeAlgebra.functor Habiro
local notation "U₀" => (forget₂ AlgH (AlgCat Habiro) ⋙ forget₂ (AlgCat Habiro) ModH)
local notation "Δ" => SimplexCategory
local notation "upN" => ComplexShape.embeddingUpNat
local notation "Alt" => alternatingCofaceMapComplex ModH
local notation "AC" => (affineCochains Habiro ⋙ ComplexShape.embeddingUpNat.extendFunctor ModH)
open DerivedCategory (Q)
local notation "Q₊" => DerivedCategory.Plus.Q
local notation "ιD" => DerivedCategory.Plus.ι

section Strings
open Masullo.Roos
variable {J : Type} [SmallCategory J] (F : J ⥤ AlgH)

/-- Products over pointed strings, with precomposition at the first vertex. -/
private def pointed (n : ℕ) : J ⥤ AlgH where
  obj k := CommAlgCat.of Habiro (∀ s : Fin (n+1) ⥤ J, (k ⟶ s.obj 0) → F.obj (s.obj (Fin.last n)))
  map {k l} u := CommAlgCat.ofHom {
    toFun x s h := x s (u ≫ h)
    map_add' _ _ := rfl
    map_mul' _ _ := rfl
    map_one' := rfl
    map_zero' := rfl
    commutes' _ := rfl }
  map_id k := by
    ext x s h
    exact congrArg (x s) (Category.id_comp h)
  map_comp u v := by
    ext x s h
    exact congrArg (x s) (Category.assoc u v h)

/-- Cobar differential operators. The last edge acts by restriction of rings. -/
private def pointedMap {a b : Δ} (u : a ⟶ b) : pointed F a.len ⟶ pointed F b.len where
  app k := CommAlgCat.ofHom (AlgHom.ofLinearMap
    (cbMapApp (F ⋙ U₀) u.toOrderHom k)
    (funext fun s => funext fun _ => map_one (F.map (s.map
      (homOfLE (Fin.le_last (u.toOrderHom (Fin.last a.len)))))).hom)
    (fun x y => funext fun s => funext fun g => map_mul (F.map (s.map
      (homOfLE (Fin.le_last (u.toOrderHom (Fin.last a.len)))))).hom
        (x (u.toOrderHom.monotone.functor ⋙ s) (g ≫ s.map (homOfLE (Fin.zero_le (u.toOrderHom 0)))))
        (y (u.toOrderHom.monotone.functor ⋙ s) (g ≫ s.map (homOfLE (Fin.zero_le (u.toOrderHom 0)))))))
  naturality _ _ f := (U₀).map_injective ((cbMap (F ⋙ U₀) u.toOrderHom).naturality f)

private def pointedRows : Δ ⥤ J ⥤ AlgH where
  obj a := pointed F a.len
  map u := pointedMap F u
  map_id a := NatTrans.ext (funext fun k =>
    (U₀).map_injective (congr_app (cbMap_id (F ⋙ U₀) a.len) k))
  map_comp u v := NatTrans.ext (funext fun k =>
    (U₀).map_injective (congr_app (cbMap_comp (F ⋙ U₀) u.toOrderHom v.toOrderHom) k))

private def changeRow {G : J ⥤ AlgH} (f : F ⟶ G) : pointedRows F ⟶ pointedRows G where
  app a := {
    app k := CommAlgCat.ofHom {
      toFun x s g := (f.app (s.obj (Fin.last a.len))).hom (x s g)
      map_one' := funext fun _ => funext fun _ => map_one _
      map_mul' _ _ := funext fun _ => funext fun _ => map_mul _ _ _
      map_zero' := funext fun _ => funext fun _ => map_zero _
      map_add' _ _ := funext fun _ => funext fun _ => map_add _ _ _
      commutes' r := funext fun _ => funext fun _ => AlgHom.commutes _ r }
    naturality _ _ _ := rfl }
  naturality a b u := by
    ext k x
    funext s g
    exact ConcreteCategory.congr_hom (f.naturality (s.map
      (homOfLE (Fin.le_last (u.toOrderHom (Fin.last a.len)))))) _

private def pointedFunctor (J : Type) [SmallCategory J] : (J ⥤ AlgH) ⥤ Δ ⥤ J ⥤ AlgH where
  obj := pointedRows
  map := changeRow _
  map_id _ := NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => rfl))
  map_comp _ _ := NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => rfl))

private def augmentRow : (Functor.const Δ).obj F ⟶ pointedRows F where
  app a := {
    app k := CommAlgCat.ofHom {
      toFun x s g := (F.map (g ≫ s.map (homOfLE (Fin.zero_le (Fin.last a.len))))).hom x
      map_one' := funext fun _ => funext fun _ => map_one _
      map_mul' _ _ := funext fun _ => funext fun _ => map_mul _ _ _
      map_zero' := funext fun _ => funext fun _ => map_zero _
      map_add' _ _ := funext fun _ => funext fun _ => map_add _ _ _
      commutes' r := funext fun _ => funext fun _ => AlgHom.commutes _ r }
    naturality i j f := by
      ext x
      funext s g
      exact ConcreteCategory.congr_hom ((F.map_comp f _).symm.trans
        (congrArg F.map (Category.assoc f g _).symm)) x }
  naturality a b u := by
    ext k x
    funext s g
    let t := u.toOrderHom
    let p := homOfLE (Fin.zero_le (t 0))
    let q := homOfLE (t.monotone (Fin.zero_le (Fin.last a.len)))
    let r := homOfLE (Fin.le_last (t (Fin.last a.len)))
    have h : F.map (g ≫ s.map (p ≫ q ≫ r)) =
        F.map ((g ≫ s.map p) ≫ s.map q) ≫ F.map (s.map r) := by
      rw [← F.map_comp, s.map_comp, s.map_comp, Category.assoc, Category.assoc]
    exact ConcreteCategory.congr_hom h x

end Strings

section Resolution
open Masullo.Roos HomologicalComplex

variable {J : Type} [SmallCategory J]

/-- The diagonal of the resolution over each label. -/
private def resolution (F : J ⥤ Δ ⥤ AlgH) : J ⥤ Δ ⥤ AlgH :=
  (Functor.diag Δ ⋙ Functor.uncurry.obj (F.flip ⋙ pointedFunctor J)).flip

private def rowsAug (F : J ⥤ Δ ⥤ AlgH) :
    F.flip ⋙ Functor.const Δ ⟶ F.flip ⋙ pointedFunctor J where
  app a := augmentRow (F.flip.obj a)
  naturality a b f := by
    ext c j x
    funext s g
    exact ConcreteCategory.congr_hom ((F.flip.map f).naturality
      (g ≫ s.map (homOfLE (Fin.zero_le (Fin.last c.len))))).symm x

private def augment (F : J ⥤ Δ ⥤ AlgH) : F ⟶ resolution F where
  app k := {
    app a := ((augmentRow (F.flip.obj a)).app a).app k
    naturality a b u := by
      have e := congr_app (congr_app ((rowsAug F).naturality u) a) k
      have h := congr_app ((augmentRow (F.flip.obj b)).naturality u) k
      let t := ((augmentRow (F.flip.obj b)).app a).app k
      let v := ((pointedRows (F.flip.obj b)).map u).app k
      have h' : ((augmentRow (F.flip.obj b)).app b).app k = t ≫ v :=
        (Category.id_comp _).symm.trans h
      exact (congrArg ((F.obj k).map u ≫ ·) h').trans
        ((Category.assoc _ t v).symm.trans ((congrArg (· ≫ v) e).trans
          (Category.assoc _ _ _))) }
  naturality _ _ u := NatTrans.ext (funext fun a =>
    ((augmentRow (F.flip.obj a)).app a).naturality u)

private def changeResolution {F G : J ⥤ Δ ⥤ AlgH} (f : F ⟶ G) : resolution F ⟶ resolution G :=
  (flipFunctor _ _ _).map (Functor.whiskerLeft (Functor.diag Δ)
    (Functor.uncurry.map (Functor.whiskerRight ((flipFunctor _ _ _).map f) (pointedFunctor J))))

private theorem augment_natural {F G : J ⥤ Δ ⥤ AlgH} (f : F ⟶ G) :
    augment F ≫ changeResolution f = f ≫ augment G := by
  ext j a x
  funext s g
  exact ConcreteCategory.congr_hom (((flipFunctor _ _ _).map f).app a |>.naturality
    (g ≫ s.map (homOfLE (Fin.zero_le (Fin.last a.len))))) x

section
variable {C : Type*} [Category* C] [Abelian C]
private def augNat (X : C) :
    (CochainComplex.single₀ _).obj X ⟶ constantAlternatingCofaceMapComplex X :=
  (CochainComplex.fromSingle₀Equiv _ X).symm
    ⟨(show X ⟶ (constantAlternatingCofaceMapComplex X).X 0 from 𝟙 X),
      by rw [constantAlternatingCofaceMapComplex_d_zero_one, Limits.comp_zero]⟩

private theorem augNat_zero (X : C) : (augNat X).f 0 = 𝟙 X :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

private theorem quasiIso_augNat (X : C) : QuasiIso (augNat X) := by
  let K := constantAlternatingCofaceMapComplex X
  have hd : K.d 0 1 = 0 := constantAlternatingCofaceMapComplex_d_zero_one X
  constructor
  intro j
  rcases j with _ | j
  · rw [CochainComplex.quasiIsoAt₀_iff]
    let q := (shortComplexFunctor' C (.up ℕ) 0 0 1).map (augNat X)
    let hq := ShortComplex.LeftHomologyMapData.ofZeros q
      (single_obj_d (.up ℕ) 0 X 0 0) (single_obj_d (.up ℕ) 0 X 0 1)
      (K.shape 0 0 (by simp)) hd
    apply hq.quasiIso_iff.mpr
    show IsIso ((augNat X).f 0)
    rw [augNat_zero]
    exact inferInstanceAs (IsIso (𝟙 X))
  · apply (quasiIsoAt_iff_exactAt (augNat X) _
      (exactAt_single_obj _ _ X _ (Nat.succ_ne_zero _))).mpr
    exact constantAlternatingCofaceMapComplex_exactAt X _ (Nat.succ_pos _)

end

private theorem row_quasi (F : J ⥤ AlgH) :
    QuasiIso ((alternatingCofaceMapComplex (J ⥤ ModH)).map
      (Functor.whiskerRight (augmentRow F) ((Functor.whiskeringRight J _ _).obj U₀))) := by
  let M := F ⋙ U₀
  have h := quasiIso_augNat M
  let a : (Functor.const Δ).obj M ⟶ cbCosimp M :=
    Functor.whiskerRight (augmentRow F) ((Functor.whiskeringRight J _ _).obj U₀)
  have e : augNat M ≫ (alternatingCofaceMapComplex _).map a = cobarι M := by
    apply from_single_hom_ext
    erw [comp_f, augNat_zero, Category.id_comp]
    ext k x
    funext s g
    change (F.map (g ≫ s.map (𝟙 _))).hom x = (F.map g).hom x
    rw [s.map_id, Category.comp_id]
  have hc : QuasiIso (augNat M ≫ (alternatingCofaceMapComplex _).map a) := by
    rw [e]
    exact quasiIso_cobarι M
  exact (quasiIso_iff_comp_left (augNat M) ((alternatingCofaceMapComplex _).map a)).mp hc


private theorem row_eval_quasi (F : J ⥤ AlgH) (k : J) :
    QuasiIso ((Alt).map (Functor.whiskerRight (augmentRow F) ((evaluation J AlgH).obj k ⋙ U₀))) := by
  let L := (evaluation J ModH).obj k
  let a := Functor.whiskerRight (augmentRow F) ((Functor.whiskeringRight J _ _).obj U₀)
  let e := Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso L
  let G := alternatingCofaceMapComplex (J ⥤ ModH) ⋙ L.mapHomologicalComplex (.up ℕ)
  have h : QuasiIso (G.map a) :=
    (HomologicalComplex.quasiIso_iff_evaluation _).mp (row_quasi F) k
  have he := e.hom.naturality a
  have ht := quasiIso_comp (G.map a) (e.hom.app _) (hφ := h)
  erw [he] at ht
  exact (quasiIso_iff_comp_left _ _).mp ht

private theorem augment_quasi (F : J ⥤ Δ ⥤ AlgH) (k : J) :
    QuasiIso (Amap ((augment F).app k)) := by
  let L := (evaluation J AlgH).obj k ⋙ U₀
  let W := (Functor.whiskeringRight Δ _ _).obj L
  let b := Functor.whiskerRight (rowsAug F) W
  let d := Functor.whiskerLeft (Functor.diag Δ) (Functor.uncurry.map b)
  have hd : QuasiIso ((Alt).map d) :=
    Descent.quasiIso_diagonal_of_rows b (fun a => row_eval_quasi (F.flip.obj a) k)
  let i : F.obj k ⋙ U₀ ≅ Functor.diag Δ ⋙ Functor.uncurry.obj ((F.flip ⋙ Functor.const Δ) ⋙ W) :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro a b u
      change (U₀).map ((F.obj k).map u) ≫ 𝟙 _ =
        𝟙 _ ≫ (U₀).map ((F.obj k).map u) ≫ (U₀).map (𝟙 _)
      rw [(U₀).map_id, Category.id_comp, Category.comp_id])
  let j : Functor.diag Δ ⋙ Functor.uncurry.obj ((F.flip ⋙ pointedFunctor J) ⋙ W) ≅
      (resolution F).obj k ⋙ U₀ :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro a b u
      change (L.map _ ≫ L.map _) ≫ 𝟙 _ = 𝟙 _ ≫ L.map (_ ≫ _)
      rw [L.map_comp, Category.comp_id, Category.id_comp])
  have h : Functor.whiskerRight ((augment F).app k) U₀ = i.hom ≫ d ≫ j.hom := by
    refine NatTrans.ext (funext fun a => ?_)
    exact ((Category.id_comp _).trans (Category.comp_id (d.app a))).symm
  apply (quasiIso_extendMap_iff _ upN).mpr
  change QuasiIso ((Alt).map (Functor.whiskerRight ((augment F).app k) U₀))
  rw [h, Functor.map_comp, Functor.map_comp]
  exact quasiIso_comp _ _ (hφ' := quasiIso_comp _ _ (hφ := hd))

end Resolution

section Computation
open Masullo.Roos HomologicalComplex
variable {J : Type} [SmallCategory J]

local notation "L" => (lim : (J ⥤ ModH) ⥤ ModH)
local notation "Lℤ" => Functor.mapHomologicalComplex L (ComplexShape.up ℤ)

private theorem preserveModules : PreservesLimits U₀ := by
  have : PreservesLimits (forget AlgH) :=
    inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of Habiro)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat))
  have : PreservesLimits (U₀ ⋙ forget ModH) := inferInstanceAs (PreservesLimits (forget AlgH))
  exact preservesLimits_of_reflects_of_preserves U₀ (forget ModH)

/-- Alternating cochains extended by zero preserve small limits, in
particular the inverse limit along the powers of a scalar. -/
public theorem preserveAC : PreservesLimitsOfShape J AC := by
  have := preserveModules
  have : PreservesLimitsOfShape J (affineCochains Habiro) := by
    apply HomologicalComplex.preservesLimitsOfShape_of_eval
    intro n
    exact inferInstanceAs (PreservesLimitsOfShape J ((evaluation Δ AlgH).obj ⦋n⦌ ⋙ U₀))
  have : PreservesLimitsOfShape J (ComplexShape.embeddingUpNat.extendFunctor ModH) := by
    let e := ComplexShape.embeddingUpNat
    apply HomologicalComplex.preservesLimitsOfShape_of_eval
    intro n
    by_cases hn : ∃ i, e.f i = n
    · obtain ⟨i, hi⟩ := hn
      exact preservesLimitsOfShape_of_natIso (e.extendFunctorCompEvalIso ModH hi).symm
    · refine Functor.preservesLimitsOfShape_of_isZero _ ?_ _
      rw [Functor.isZero_iff]
      exact fun K => K.isZero_extend_X e n (fun i hi => hn ⟨i, hi⟩)
  infer_instance

private theorem complex_zero (F : J ⥤ Δ ⥤ AlgH) (n : ℤ) (hn : n < 0) :
    IsZero ((diagramComplex (F ⋙ AC)).X n) :=
  (Functor.isZero_iff _).mpr fun k => isZero_extend_X_neg ((affineCochains Habiro).obj (F.obj k)) n hn

private def cochains (F : J ⥤ Δ ⥤ AlgH) : CochainComplex.Plus (J ⥤ ModH) :=
  ⟨diagramComplex (F ⋙ AC), 0, (CochainComplex.isStrictlyGE_iff _ _).mpr (complex_zero F)⟩

private def onCochains {F G : J ⥤ Δ ⥤ AlgH} (f : F ⟶ G) : cochains F ⟶ cochains G :=
  ObjectProperty.homMk (toDiagramComplex (Functor.whiskerRight f AC))

private theorem onCochains_iso {F G : J ⥤ Δ ⥤ AlgH} (f : F ⟶ G)
    (h : ∀ k, QuasiIso (Amap (f.app k))) : IsIso (Q₊.map (onCochains f)) :=
  Localization.inverts Q₊ (CochainComplex.Plus.quasiIso _) _
    ((quasiIso_iff_evaluation (onCochains f).hom).mpr h)

/-- After evaluation in degree n, the diagonal resolution consists of
co-representables indexed by n-strings, with values at their last vertices. -/
private theorem acyclic (F : J ⥤ Δ ⥤ AlgH) (n : ℤ) :
    RoAcyclic ((cochains (resolution F)).obj.X n) := by
  rcases lt_or_ge n 0 with h|h
  · exact roAcyclic_of_isZero (complex_zero _ _ h)
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
  let e := Functor.isoWhiskerLeft (resolution F ⋙ affineCochains Habiro)
    ((upN).extendFunctorCompEvalIso ModH (ComplexShape.embeddingUpNat_f m))
  exact roAcyclic_of_iso e (roAcyclic_cbObj (F.flip.obj ⦋m⦌ ⋙ U₀) m)

private theorem acyclic_unit (K : CochainComplex.Plus (J ⥤ ModH)) (hK : K.obj.IsStrictlyGE 0)
    (h : ∀ n, RoAcyclic (K.obj.X n)) : IsIso ((L).rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨I, -, hI⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0 K.obj
  let T : CochainComplex.Plus (J ⥤ ModH) := ⟨I.cocomplex, I.boundedBelow⟩
  let f : K ⟶ T := ObjectProperty.homMk I.ι
  have qi : QuasiIso ((Lℤ).map f.hom) :=
    lim_quasiIso I.ι (fun i hi => K.obj.isZero_of_isStrictlyGE 0 i hi)
      (fun i hi => I.cocomplex.isZero_of_isStrictlyGE 0 i hi) h (fun _ => roAcyclic_injective _)
  have h₁ : IsIso (Q₊.map ((L).mapCochainComplexPlus.map f)) :=
    Localization.inverts Q₊ (CochainComplex.Plus.quasiIso _) _ qi
  have h₂ : IsIso (Q₊.map f) :=
    Localization.inverts Q₊ (CochainComplex.Plus.quasiIso _) _ (inferInstanceAs (QuasiIso I.ι))
  have h₃ := limit_unit_isIso (L) T (fun i => inferInstanceAs (Injective (I.cocomplex.X i)))
  rw [← isIso_comp_right_iff _ ((L).rightDerivedFunctorPlus.map (Q₊.map f))]
  erw [← (L).rightDerivedFunctorPlusUnit.naturality f]
  exact IsIso.comp_isIso' h₁ h₃

private theorem lim_compare {K T : J ⥤ Cx} (u : K ⟶ T) :
    lim.map u ≫ limitToLim T = limitToLim K ≫ (Lℤ).map (toDiagramComplex u) := by
  ext n : 1
  apply limit.hom_ext
  intro j
  erw [comp_f, comp_f, Category.assoc, limit.post_π, Category.assoc, limMap_π,
    ← Category.assoc, limit.post_π, ← comp_f, limMap_π, comp_f]
  rfl

private def legs (F : J ⥤ Δ ⥤ AlgH) :
    A (limit F) ⟶ (Lℤ).obj (cochains F).obj :=
  limit.post F AC ≫ limitToLim (F ⋙ AC)

private theorem legs_iso (F : J ⥤ Δ ⥤ AlgH) : IsIso (legs F) := by
  have := preserveAC (J := J)
  exact IsIso.comp_isIso' (inferInstanceAs (IsIso (limit.post F AC))) (limitToLim_isIso _)

private theorem legs_natural {F G : J ⥤ Δ ⥤ AlgH} (f : F ⟶ G) :
    Amap (lim.map f) ≫ legs G = legs F ≫ (Lℤ).map (onCochains f).hom := by
  have h : (AC).map (lim.map f) ≫ limit.post G AC =
      limit.post F AC ≫ lim.map (Functor.whiskerRight f AC) := by
    refine limit.hom_ext fun j => ?_
    erw [Category.assoc, limit.post_π, ← Functor.map_comp, limMap_π, Functor.map_comp,
      Category.assoc, limMap_π, ← Category.assoc, limit.post_π]
    rfl
  unfold legs
  erw [← Category.assoc, h, Category.assoc, lim_compare, Category.assoc]
  rfl

end Computation

section Models
open Masullo.Roos HomologicalComplex
variable {J : Type} [SmallCategory J]

local notation "Dlim" => (Q₊ ⋙ ChartSite.derivedLimit Habiro J ⋙ ιD)
local notation "limH" => (lim : (J ⥤ ModH) ⥤ ModH)
local notation "mL" => Functor.mapHomologicalComplex limH (ComplexShape.up ℤ)

/-- Paper: Complete I.2.1.2.1, p. 56. The diagonal of the augmented
resolution. Taking the limit removes the pointing of each string. -/
public def bar (F : J ⥤ Δ ⥤ AlgH) : Δ ⥤ AlgH := limit (resolution F)

/-- Scalar regularity on every chart survives the bar resolution. -/
public theorem bar_regular (F : J ⥤ Δ ⥤ AlgH) (t : Habiro)
    (hF : ∀ j a, IsSMulRegular ((F.obj j).obj a) t) (a : Δ) :
    IsSMulRegular ((bar F).obj a) t := by
  have : PreservesLimits (forget AlgH) :=
    inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of Habiro)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat))
  let v := (evaluation Δ AlgH).obj a
  have hr (j : J) : IsSMulRegular (((resolution F).obj j).obj a) t :=
    IsSMulRegular.pi fun s : Fin (a.len + 1) ⥤ J =>
      IsSMulRegular.pi fun _ : j ⟶ s.obj 0 => hF (s.obj (Fin.last a.len)) a
  intro x y h
  refine Concrete.isLimit_ext _ (isLimitOfPreserves v (limit.isLimit (resolution F))) x y
    fun j => hr j ?_
  let g := ((limit.π (resolution F) j).app a).hom
  exact (map_smul g t x).symm.trans ((congrArg g h).trans (map_smul g t y))

/-- Change coefficients at the last vertex of every string. -/
public def barMap {F G : J ⥤ Δ ⥤ AlgH} (f : F ⟶ G) : bar F ⟶ bar G :=
  lim.map (changeResolution f)

section BarCoordinates
variable {J : Type} [SmallCategory J] (F : J ⥤ Δ ⥤ AlgH) (a : Δ)
local notation "Strings" => (Fin (a.len + 1) ⥤ J)

private def evalString (s : Strings) :
    ((resolution F).obj (s.obj 0)).obj a ⟶ (F.obj (s.obj (Fin.last a.len))).obj a :=
  CommAlgCat.ofHom {
    toFun x := x s (𝟙 _)
    map_add' _ _ := rfl
    map_mul' _ _ := rfl
    map_one' := rfl
    map_zero' := rfl
    commutes' _ := rfl }

/-- Evaluate the algebra of unpointed strings on one string. -/
public def barCoordinate (s : Strings) :
    (bar F).obj a ⟶ (F.obj (s.obj (Fin.last a.len))).obj a :=
  (limit.π (resolution F) (s.obj 0)).app a ≫ evalString F a s

private theorem barCoordinate_eq (x : (bar F).obj a) (s : Strings)
    {j : J} (g : j ⟶ s.obj 0) :
    ((limit.π (resolution F) j).app a).hom x s g = (barCoordinate F a s).hom x := by
  have h := ConcreteCategory.congr_hom (congr_app (limit.w (resolution F) g) a) x
  exact (congrArg (((limit.π (resolution F) j).app a).hom x s) (Category.comp_id g)).symm.trans
    (congrArg (fun v => v s (𝟙 _)) h)

private def stringsCone : Cone (resolution F ⋙ (evaluation Δ AlgH).obj a) where
  pt := CommAlgCat.of Habiro (∀ s : Strings, (F.obj (s.obj (Fin.last a.len))).obj a)
  π :=
    { app := fun _ => CommAlgCat.ofHom {
        toFun x s _ := x s
        map_add' _ _ := rfl
        map_mul' _ _ := rfl
        map_one' := rfl
        map_zero' := rfl
        commutes' _ := rfl }
      naturality := fun _ _ _ => by
        erw [Functor.const_obj_map, Category.id_comp] }

/-- In every cosimplicial degree the bar is the product over all strings,
with no compatibility relations between different strings. -/
public theorem barCoordinate_bijective :
    Function.Bijective (fun x : (bar F).obj a => fun s : Strings =>
      (barCoordinate F a s).hom x) := by
  have : PreservesLimits (forget AlgH) :=
    inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of Habiro)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat))
  let h := isLimitOfPreserves ((evaluation Δ AlgH).obj a) (limit.isLimit (resolution F))
  constructor
  · intro x y e
    refine Concrete.isLimit_ext _ h x y fun j => ?_
    funext s g
    exact (barCoordinate_eq F a x s g).trans
      ((congrFun e s).trans (barCoordinate_eq F a y s g).symm)
  · intro x
    refine ⟨(h.lift (stringsCone F a)).hom x, ?_⟩
    funext s
    exact congrArg (fun v => v s (𝟙 _))
      (ConcreteCategory.congr_hom (h.fac (stringsCone F a) (s.obj 0)) x)

/-- Changing coefficients on the bar acts on the last object of the string. -/
public theorem barCoordinate_natural {G : J ⥤ Δ ⥤ AlgH} (f : F ⟶ G) (s : Strings) :
    (barMap f).app a ≫ barCoordinate G a s =
      barCoordinate F a s ≫ (f.app (s.obj (Fin.last a.len))).app a := by
  unfold barCoordinate barMap
  erw [← Category.assoc, ← NatTrans.comp_app, limMap_π]
  rfl

end BarCoordinates

private def toDerived (F : J ⥤ Δ ⥤ AlgH) :
    Q.obj (A (limit F)) ⟶ (Dlim).obj (cochains F) :=
  Q.map (legs F) ≫ (ιD).map ((limH).rightDerivedFunctorPlusUnit.app (cochains F))

private theorem toDerived_natural {F G : J ⥤ Δ ⥤ AlgH} (f : F ⟶ G) :
    Q.map (Amap (lim.map f)) ≫ toDerived G =
      toDerived F ≫ (Dlim).map (onCochains f) := by
  unfold toDerived
  erw [← Category.assoc, ← Q.map_comp, legs_natural, Q.map_comp, Category.assoc,
    Functor.comp_map, Functor.comp_map, Category.assoc, ← (ιD).map_comp,
    ← (limH).rightDerivedFunctorPlusUnit.naturality, (ιD).map_comp]
  rfl

private theorem toDerived_iso (F : J ⥤ Δ ⥤ AlgH) : IsIso (toDerived (resolution F)) := by
  have h := legs_iso (resolution F)
  have h' := acyclic_unit (cochains (resolution F))
    ((CochainComplex.isStrictlyGE_iff _ _).mpr (complex_zero _)) (acyclic F)
  exact IsIso.comp_isIso' (Q.map_isIso _) ((ιD).map_isIso _)

private def derivedIso {K T : CochainComplex.Plus (J ⥤ ModH)} (f : K ⟶ T)
    (h : IsIso (Q₊.map f)) : (Dlim).obj K ≅ (Dlim).obj T :=
  (ChartSite.derivedLimit Habiro J ⋙ ιD).mapIso (asIso (Q₊.map f))

private def barIso (F : J ⥤ Δ ⥤ AlgH) :
    Q.obj (A (bar F)) ≅ (Dlim).obj (cochains F) :=
  @asIso _ _ _ _ _ (toDerived_iso F) ≪≫
    (derivedIso (onCochains (augment F)) (onCochains_iso _ (augment_quasi F))).symm

private theorem barIso_natural {F G : J ⥤ Δ ⥤ AlgH} (f : F ⟶ G) :
    Q.map (Amap (barMap f)) ≫ (barIso G).hom =
      (barIso F).hom ≫ (Dlim).map (onCochains f) := by
  let i := derivedIso (onCochains (augment F)) (onCochains_iso _ (augment_quasi F))
  let j := derivedIso (onCochains (augment G)) (onCochains_iso _ (augment_quasi G))
  have h : i.hom ≫ (Dlim).map (onCochains (changeResolution f)) =
      (Dlim).map (onCochains f) ≫ j.hom := by
    change (Dlim).map (onCochains (augment F)) ≫ _ =
      _ ≫ (Dlim).map (onCochains (augment G))
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg (Dlim).map
    apply ObjectProperty.hom_ext
    ext n : 1
    refine NatTrans.ext (funext fun k => ?_)
    have ht := congrArg (fun t => ((AC).map (t.app k)).f n)
      (augment_natural f)
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.map_comp, Functor.map_comp] at ht
    exact ht
  change _ ≫ toDerived (resolution G) ≫ j.inv =
    (toDerived (resolution F) ≫ i.inv) ≫ _
  apply (cancel_mono j.hom).mp
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    toDerived_natural]
  rw [Category.assoc, ← h, Category.assoc, Iso.inv_hom_id_assoc]

end Models

section AlgebraLimit
open Masullo.Roos HomologicalComplex Comparison IAlgebra
variable {J : Type} [SmallCategory J]

private theorem weak_algebra {P T : Δ ⥤ AlgH} (f : P ⟶ T) (hf : QuasiIso (Amap f)) :
    (Wq) ((RA).map f) := by
  have h := (RelativeAlgebra.toAlternating Habiro).naturality f
  have h₁ := RelativeAlgebra.quasiIso_toAlternating_app Habiro P
  have h₂ := RelativeAlgebra.quasiIso_toAlternating_app Habiro T
  change QuasiIso ((RA ⋙ Ev).map f)
  apply (quasiIso_iff_comp_right _ ((RelativeAlgebra.toAlternating Habiro).app T) (hφ' := h₂)).mp
  rw [h]
  exact quasiIso_comp _ _ (hφ := h₁) (hφ' := hf)

private theorem resolved_limit (F : J ⥤ Δ ⥤ AlgH)
    (hF : ∀ n, RoAcyclic ((cochains F).obj.X n)) :
    IsHomotopyLimitCone Wq ((RA).mapCone (limit.cone F)).π := by
  let K := (cochains F).obj
  have : K.IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff _ _).mpr (complex_zero F)
  obtain ⟨I, -, hI⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0 K
  let N := I.cocomplex.asFunctor
  let z : F ⋙ AC ⟶ N := complexOfFunctorsToFunctorToComplex.map I.ι
  have hz (i : J) : QuasiIso (z.app i) :=
    (quasiIso_iff_evaluation I.ι).mp inferInstance i
  have hl : QuasiIso (lim.map z) := by
    have := limitToLim_isIso N
    have hT := limitToLim_isIso (F ⋙ AC)
    rw [← quasiIso_iff_comp_right _ (limitToLim N), lim_compare]
    exact quasiIso_comp _ _ (hφ := quasiIso_of_isIso (limitToLim (F ⋙ AC))) (hφ' := lim_quasiIso I.ι (complex_zero F)
      (fun i hi => I.cocomplex.isZero_of_isStrictlyGE 0 i hi) hF (fun _ => roAcyclic_injective _))
  let u : (F ⋙ RA) ⋙ Ev ⟶ N :=
    Functor.whiskerLeft F (RelativeAlgebra.toAlternating Habiro) ≫ z
  have hu (i : J) : QuasiIso (u.app i) :=
    quasiIso_comp _ _ (hφ := RelativeAlgebra.quasiIso_toAlternating_app Habiro (F.obj i))
      (hφ' := hz i)
  let d := (RelativeAlgebra.toAlternating Habiro).app (limit F) ≫ limit.post F AC ≫ lim.map z
  let e := opOpEquivalence J
  apply Replacement.of_test e
  apply (Replacement.injective_iff e _ u hu 0 (fun n hn i =>
    (Functor.isZero_iff _).mp (I.cocomplex.isZero_of_isStrictlyGE 0 n hn) i)
    (fun n => inferInstanceAs (Injective (I.cocomplex.X n))) _ (limit.isLimit N) d
      (fun i => ?_)).mpr
  · have := preserveAC (J := J)
    exact quasiIso_comp _ _ (hφ := RelativeAlgebra.quasiIso_toAlternating_app Habiro _)
      (hφ' := quasiIso_comp (limit.post F AC) (lim.map z))
  · unfold d
    erw [Category.assoc, Category.assoc, limMap_π, ← Category.assoc (limit.post F AC),
      limit.post_π, ← Category.assoc, ← (RelativeAlgebra.toAlternating Habiro).naturality,
      Category.assoc]

/-- The actual algebra cone is the projection to pointed strings followed by
the inverse of the augmentation in the localization of diagrams. -/
private theorem bar_limit (F : J ⥤ Δ ⥤ AlgH) :
    IsHomotopyLimit Wq (F ⋙ RA) ((RA).obj (bar F)) :=
  (Comparison.transportCone Wq _ (resolved_limit (resolution F) (acyclic F))
    (Functor.whiskerRight (augment F) RA)
    (fun k => weak_algebra _ (augment_quasi F k))).1

end AlgebraLimit

section Precision
open HomologicalComplex
variable {J : Type} [SmallCategory J]

/-- Paper: Complete I.2.1.2.1, p. 56. Take the inverse limit in the
precision variable in commutative algebras, retaining all substitutions. -/
@[expose] public def completed (D : (J × Δ) × ℕ+ᵒᵈ ⥤ AlgH) : J ⥤ Δ ⥤ AlgH :=
  Functor.curry.obj (Functor.curry.obj D ⋙ lim)

attribute [local instance] preserveModules

private def precisionIso (D : (J × Δ) × ℕ+ᵒᵈ ⥤ AlgH) :
    completed D ⋙ (Functor.whiskeringRight Δ _ _).obj U₀ ≅ ChartSite.completedLevels D :=
  Functor.curry.mapIso (Functor.isoWhiskerLeft (Functor.curry.obj D) (preservesLimitNatIso U₀))

private theorem precision_π (D : (J × Δ) × ℕ+ᵒᵈ ⥤ AlgH) (k : J) (a : Δ) (r : ℕ+ᵒᵈ) :
    ((precisionIso D).hom.app k).app a ≫
      limit.π ((Functor.curry.obj (ChartSite.levelModules D)).obj (k,a)) r =
    (U₀).map (limit.π ((Functor.curry.obj D).obj (k,a)) r) :=
  preservesLimitIso_hom_π U₀ _ r

private theorem extend_component (K : CochainComplex (J ⥤ ModH) ℕ) (k : J) (n : ℕ) :
    let E := (evaluation J ModH).obj k
    (mapExtendIso E K upN).hom.f n ≫
      (((E.mapHomologicalComplex (.up ℕ)).obj K).extendXIso upN (i := n) rfl).hom =
    (K.extendXIso upN (i := n) rfl).hom.app k := by
  intro E
  rw [mapExtendIso_hom_f]
  suffices ∀ (o : Option ℕ) (ho : o = some n),
      (mapExtendXIso E K o).hom ≫
        (extend.XIso ((E.mapHomologicalComplex (.up ℕ)).obj K) ho).hom =
      E.map (extend.XIso K ho).hom from this _ ((upN).r_eq_some (i := n) rfl)
  rintro _ rfl
  rw [mapExtendXIso_hom_some]
  exact (Category.id_comp _).trans (E.map_id _).symm

variable (D : (J × Δ) × ℕ+ᵒᵈ ⥤ AlgH)
local notation "Norm" => ChartSite.normalizedCochains (ChartSite.completedLevels D)

private def normalizeAt (k : J) :
    (ChartSite.cechDiagram D).obj.asFunctor.obj k ⟶ A ((completed D).obj k) :=
  (mapExtendIso ((evaluation J ModH).obj k) (Norm) upN).hom ≫ extendMap
    ((ChartSite.NormalizedLimit.normalizedCochainsEval (ChartSite.completedLevels D) k).hom ≫
      ChartSite.NormalizedLimit.inclusion _ ≫ (Alt).map ((precisionIso D).inv.app k)) upN

private theorem normalizeAt_quasi (k : J) : QuasiIso (normalizeAt D k) := by
  have h := ChartSite.NormalizedLimit.inclusion_quasiIso ((ChartSite.completedLevels D).obj k)
  exact quasiIso_comp (mapExtendIso ((evaluation J ModH).obj k) (Norm) upN).hom _
    (hφ' := (quasiIso_extendMap_iff _ upN).mpr
      (quasiIso_comp (ChartSite.NormalizedLimit.normalizedCochainsEval
        (ChartSite.completedLevels D) k).hom _
        (hφ' := quasiIso_comp _ ((Alt).map ((precisionIso D).inv.app k)) (hφ := h))))

private theorem amap_f {B B' : Δ ⥤ AlgH} (f : B ⟶ B') (n : ℕ) :
    (Amap f).f n ≫ (((affineCochains Habiro).obj B').extendXIso upN (i := n) rfl).hom =
      (((affineCochains Habiro).obj B).extendXIso upN (i := n) rfl).hom ≫
        (U₀).map (f.app ⦋n⦌) := by
  erw [Amap, extendMap_f _ upN (i := n) rfl, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rfl

private theorem normalizeAt_f (k : J) (n : ℕ) :
    (normalizeAt D k).f n ≫ (((affineCochains Habiro).obj ((completed D).obj k)).extendXIso
      upN (i := n) rfl).hom = ((Norm).extendXIso upN (i := n) rfl).hom.app k ≫
        normalizedIncl ((ChartSite.completedLevels D).obj k) n ≫ ((precisionIso D).inv.app k).app ⦋n⦌ := by
  erw [normalizeAt, comp_f, extendMap_f _ upN (i := n) rfl, Category.assoc,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← Category.assoc, extend_component]
  erw [comp_f, Category.id_comp]
  rfl

private theorem normalize_nat {i j : J} (u : i ⟶ j) :
    (ChartSite.cechDiagram D).obj.asFunctor.map u ≫ normalizeAt D j =
      normalizeAt D i ≫ Amap ((completed D).map u) := by
  ext m : 1
  rcases lt_or_ge m 0 with hm|hm
  · exact ((Functor.isZero_iff _).mp (Masullo.Roos.isZero_extend_X_neg (Norm) m hm) i).eq_of_src _ _
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  let e := ((affineCochains Habiro).obj ((completed D).obj j)).extendXIso upN (i := n) rfl
  apply (cancel_mono e.hom).mp
  have h := congr_app ((precisionIso D).inv.naturality u) ⦋n⦌
  have ht := ((Norm).extendXIso upN (i := n) rfl).hom.naturality u
  rw [comp_f, comp_f]
  erw [Category.assoc, normalizeAt_f, Category.assoc ((normalizeAt D i).f _),
    amap_f, ← Category.assoc ((normalizeAt D i).f _), normalizeAt_f, ← Category.assoc, ht]
  rw [NatTrans.comp_app, NatTrans.comp_app] at h
  erw [Category.assoc, Category.assoc, Category.assoc (normalizedIncl _ _), h,
    Category.assoc (normalizedIncl _ _)]
  rfl

private def normalize : ChartSite.cechDiagram D ⟶ cochains (completed D) :=
  ObjectProperty.homMk (toDiagramComplex {
    app := normalizeAt D
    naturality := fun _ _ u => normalize_nat D u })

private theorem normalize_iso : IsIso (Q₊.map (normalize D)) :=
  Localization.inverts Q₊ (CochainComplex.Plus.quasiIso _) _
    ((quasiIso_iff_evaluation (normalize D).hom).mpr (normalizeAt_quasi D))

end Precision

section Substitution
open scoped Classical
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat
local notation "S" => Polynomial ℤ

-- A section of the relabelling suffices since the composite to the common
-- nerve is the weak equivalence for a list. The construction of the section
-- is the one used in HabiroNormalizedTieExact.
private theorem split_listToValues (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) : IsSplitEpi (listToValues A V hV) := by
  classical
  let W := listValues A V hV
  let v := listValueIndex A V hV
  have hs : Function.Surjective v := by
    intro j
    have hj : (W.val.equivFin.symm j).val ∈ Finset.univ.image V := by
      rw [← listValues_val A V hV]
      exact (W.val.equivFin.symm j).property
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hj
    exact ⟨i, (congrArg W.val.equivFin (Subtype.ext hi)).trans (W.val.equivFin.apply_symm_apply j)⟩
  choose w hw using hs
  let P := listPresentation A V hV
  let T := stage A W
  have he (j) : (AlgHom.id S _) (T.ε (MvPolynomial.X j)) = P.ε (MvPolynomial.X (w j)) :=
    (congrArg (fun k => T.ε (MvPolynomial.X k)) (hw j).symm).trans
      (listValueIndex_eval A V hV (w j)).symm
  refine IsSplitEpi.mk' ⟨substitution habiroData T P (AlgHom.id S _) w he,
    NatTrans.ext (funext fun a => ?_)⟩
  obtain ⟨f, hf, ef, af⟩ := substitution_app habiroData T P _ w he a
  obtain ⟨g, hg, eg, ag⟩ := substitution_app habiroData P T _ v (listValueIndex_eval A V hV) a
  refine (congrArg₂ (· ≫ ·) af ag).trans ?_
  refine (habiroData.map_eq_comp f g _ hf hg (id_mem_J (T.blocks a.len)) ?_).symm.trans
    (habiroData.map_id _)
  apply (PresentationMap.mk.injEq ..).mpr
  apply TauCeti.PreLambdaHom.ext
  intro x
  rw [TauCeti.PreLambdaHom.coe_id, id_eq, TauCeti.PreLambdaHom.comp_apply]
  change x = g.toRingHom (f.toRingHom x)
  rw [ef, eg]
  erw [MvPolynomial.rename_rename]
  refine (MvPolynomial.rename_id_apply x).symm.trans ?_
  apply congrArg (fun u : Fin ((a.len + 1) * W.val.card) → _ => MvPolynomial.rename u x)
  funext i
  simp only [Function.comp_apply, Equiv.symm_apply_apply, hw, Prod.mk.eta,
    Equiv.apply_symm_apply, id_eq]

private theorem cancel_split {C : Type*} [Category* C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsSplitEpi f] (h : IsIso (f ≫ g)) : IsIso g := by
  have := mono_of_mono f g
  have := isIso_of_mono_of_isSplitEpi f
  exact IsIso.of_isIso_comp_left f g

private theorem stage_quasi (B : SmoothZ) (W : generatingSets B.obj) :
    QuasiIso (Amap (colimit.ι (stages habiroData B) W)) := by
  let V : Fin W.val.card → B.obj := fun i => (W.val.equivFin.symm i).val
  have hr : Set.range V = (W.val : Set B.obj) := by
    ext x
    exact ⟨by rintro ⟨i, rfl⟩; exact (W.val.equivFin.symm i).property,
      fun hx => ⟨W.val.equivFin ⟨x, hx⟩, congrArg Subtype.val (W.val.equivFin.symm_apply_apply _)⟩⟩
  have hV : Algebra.adjoin ℤ (Set.range V) = ⊤ := hr.symm ▸ W.property
  have he : listValues B V hV = W := by
    refine Subtype.ext ?_
    rw [listValues_val]
    exact Finset.coe_injective (by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hr])
  let f := listToValues B V hV
  let g := colimit.ι (stages habiroData B) (listValues B V hV)
  let T := RA ⋙ EvD
  have hs : IsSplitEpi f := split_listToValues B V hV
  have hw : IsIso (T.map (f ≫ g)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (listAlg_weak B V hV)
  have hg := cancel_split (T.map f) (T.map g) (by rw [← T.map_comp]; exact hw)
  have h : QuasiIso ((RA ⋙ Ev).map g) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hg
  rw [← he]
  have h₁ := RelativeAlgebra.quasiIso_toAlternating_app Habiro
    ((stages habiroData B).obj (listValues B V hV))
  have h₂ := RelativeAlgebra.quasiIso_toAlternating_app Habiro (colimit (stages habiroData B))
  have ht := quasiIso_comp _ _ (hφ := h) (hφ' := h₂)
  erw [(RelativeAlgebra.toAlternating Habiro).naturality g] at ht
  exact (quasiIso_iff_comp_left _ _ (hφ := h₁)).mp ht

-- Reuse the residue computation of PairedSiteNaturalityExact_Comparison.
-- The inverse is fixed by its coordinate at 3r.
section StageIso

variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R) (a : SimplexCategory)

private theorem coord (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) (r : ℕ+) :
    Ideal.Quotient.factor (((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.H_three_le_G r.val)
      ((stageValue R ℓ a x).val (3 * r.val)) =
      limit.π ((Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj (ℓ, a)) (OrderDual.toDual r) x := by
  let n := 3 * r.val
  have hr : r ≤ n.succPNat := by
    change r.val ≤ 3 * r.val + 1
    omega
  obtain ⟨y, hy⟩ := Index.res_surjective _ (levelCoordinate R ℓ a n x)
  have h := ConcreteCategory.congr_hom (limit.w
    ((Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj (ℓ, a))
    (homOfLE hr : OrderDual.toDual n.succPNat ⟶ OrderDual.toDual r)) x
  refine Eq.trans ?_ h
  exact (congrArg (fun z => Ideal.Quotient.factor
    (((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.H_three_le_G r.val)
    (levelResidue R ℓ a n z)) hy.symm).trans
      ((Index.ringMap_precision ℓ a hr y).symm.trans
        (congrArg (Index.ringMap (X := ⟨⟨ℓ, r⟩, a⟩) (Y := towerAt R ℓ a n)
          ⟨⟨𝟙 ℓ, hr⟩, 𝟙 a⟩).hom hy))

private theorem stage_surj (z : ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.GSystem.limit) :
    ∃ x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a,
      stageValue R ℓ a x = ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.GHEquiv z := by
  let T := (Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj (ℓ, a)
  let e := Types.isLimitEquivSections (isLimitOfPreserves (forget ModH) (limit.isLimit T))
  let B := ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional
  let s : (T ⋙ forget ModH).sections := by
    refine ⟨fun r => z.val (OrderDual.ofDual r).val, ?_⟩
    intro i j f
    have h : OrderDual.ofDual j ≤ OrderDual.ofDual i := leOfHom f
    refine Eq.trans ?_ (B.GSystem.compat z (show (OrderDual.ofDual j).val ≤
      (OrderDual.ofDual i).val from h))
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (z.val (OrderDual.ofDual i).val)
    exact (congrArg (Index.ringMap (X := ⟨⟨ℓ, OrderDual.ofDual j⟩, a⟩)
      (Y := ⟨⟨ℓ, OrderDual.ofDual i⟩, a⟩) ⟨⟨𝟙 ℓ, h⟩, 𝟙 a⟩).hom hy.symm).trans
        ((Index.ringMap_precision ℓ a h y).trans
          (congrArg (Ideal.Quotient.factor (B.GSystem.anti
            (show (OrderDual.ofDual j).val ≤ (OrderDual.ofDual i).val from h))) hy))
  refine ⟨e.symm s, Subtype.ext (funext fun n => ?_)⟩
  have h : levelCoordinate R ℓ a n (e.symm s) = z.val (n+1) :=
    congrArg (fun t => t.val (OrderDual.toDual n.succPNat)) (e.apply_symm_apply s)
  refine (congrArg (levelResidue R ℓ a n) h).trans ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (z.val (n+1))
  have hz := (congrArg (Ideal.Quotient.factor (B.GSystem.anti n.le_succ)) hy).trans
    (B.GSystem.compat z n.le_succ)
  exact (congrArg (levelResidue R ℓ a n) hy.symm).trans
    (congrArg (Ideal.quotientMap _ (RingHom.id _)
      (B.G_le_H n)) hz)

private theorem stage_iso : IsIso (chartStageMap R ℓ) := by
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun b => (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩
  · intro x y h
    refine Concrete.limit_ext ((Functor.curry.obj (ChartSite.levelModules
      (chartAlgebras R))).obj (ℓ, b)) x y fun r => ?_
    exact (coord R ℓ b x (OrderDual.ofDual r)).symm.trans
      ((congrArg (fun z : ((stage (R.obj ℓ.chart) ℓ.generators).blocks b.len).fractional.HSystem.limit =>
        Ideal.Quotient.factor
        (((stage (R.obj ℓ.chart) ℓ.generators).blocks b.len).fractional.H_three_le_G
          (OrderDual.ofDual r).val) (z.val (3 * (OrderDual.ofDual r).val)))
        (show stageValue R ℓ b x = stageValue R ℓ b y from h)).trans
          (coord R ℓ b y (OrderDual.ofDual r)))
  · intro y
    obtain ⟨z, hz⟩ := ((stage (R.obj ℓ.chart) ℓ.generators).blocks b.len).fractional.GHEquiv.surjective y
    obtain ⟨x, hx⟩ := stage_surj R ℓ b z
    exact ⟨x, hx.trans hz⟩

end StageIso

variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ)
local notation "D₀" => chartAlgebras R
local notation "P" => completed D₀
local notation "commonR" => (projection R ⋙ R ⋙ Hab.commonFunctor habiroData)

private theorem coordinate (ℓ : Label R) (a : Δ) (n : ℕ)
    (x : ((P).obj ℓ).obj a) :
    levelCoordinate R ℓ a n (((precisionIso D₀).hom.app ℓ).app a x) =
      (limit.π ((Functor.curry.obj D₀).obj (ℓ, a)) (OrderDual.toDual n.succPNat)).hom x :=
  ConcreteCategory.congr_hom (precision_π D₀ ℓ a (OrderDual.toDual n.succPNat)) x

private def stageAlg (ℓ : Label R) : (P).obj ℓ ⟶ (stages habiroData (R.obj ℓ.chart)).obj ℓ.generators where
  app a := CommAlgCat.ofHom (X := ((P).obj ℓ).obj a)
    (Y := ((stages habiroData (R.obj ℓ.chart)).obj ℓ.generators).obj a)
    (AlgHom.ofLinearMap
    (A := ((P).obj ℓ).obj a)
    (B := ((stages habiroData (R.obj ℓ.chart)).obj ℓ.generators).obj a)
    (R := Habiro)
    ((((precisionIso D₀).hom.app ℓ) ≫ chartStageMap R ℓ).app a).hom
    (Subtype.ext (funext fun n =>
      (congrArg (levelResidue R ℓ a n) ((coordinate R ℓ a n 1).trans
        (map_one (limit.π ((Functor.curry.obj D₀).obj (ℓ, a)) (OrderDual.toDual n.succPNat)).hom))).trans
          (map_one _)))
    (fun x y => Subtype.ext (funext fun n => by
      let q := (limit.π ((Functor.curry.obj D₀).obj (ℓ, a)) (OrderDual.toDual n.succPNat)).hom
      let v (z : ((P).obj ℓ).obj a) :=
        levelCoordinate R ℓ a n (((precisionIso D₀).hom.app ℓ).app a z)
      have hv (z) : v z = q z := coordinate R ℓ a n z
      change levelResidue R ℓ a n (v (x * y)) =
        levelResidue R ℓ a n (v x) * levelResidue R ℓ a n (v y)
      erw [hv, hv, hv, map_mul q, map_mul (levelResidue R ℓ a n)])))
  naturality a b u := (U₀).map_injective
    ((((precisionIso D₀).hom.app ℓ) ≫ chartStageMap R ℓ).naturality u)

/-- A regular scalar on a finite presentation stays regular after forming
the precision limit of the site coefficients. -/
public theorem completed_regular (ℓ : Label R) (a : Δ) (t : Habiro)
    (h : IsSMulRegular (((stages habiroData (R.obj ℓ.chart)).obj ℓ.generators).obj a) t) :
    IsSMulRegular (((completed (chartAlgebras R)).obj ℓ).obj a) t := by
  let f := (precisionIso D₀).hom.app ℓ ≫ chartStageMap R ℓ
  have hf : IsIso f := IsIso.comp_isIso' (inferInstanceAs
    (IsIso ((precisionIso D₀).hom.app ℓ))) (stage_iso R ℓ)
  exact (((asIso f).app a).toLinearEquiv.isSMulRegular_congr t).mpr h

private theorem stageAlg_coord (k : Label R) (a : Δ) (n : ℕ) (x : ((P).obj k).obj a) :
    (((stageAlg R k).app a).hom x).val n = levelResidue R k a n
      ((limit.π ((Functor.curry.obj D₀).obj (k, a)) (OrderDual.toDual n.succPNat)).hom x) :=
  congrArg (levelResidue R k a n) (coordinate R k a n x)

/-- Paper: Complete I.2.1.2.1, p. 56. Take residues in the factorial
completion and include the chosen generating set into the common nerve. -/
public def substitutionMap : P ⟶ commonR where
  app ℓ := stageAlg R ℓ ≫ colimit.ι (stages habiroData (R.obj ℓ.chart)) ℓ.generators
  naturality i j u := by
    refine NatTrans.ext (funext fun a => (U₀).map_injective ?_)
    have h := congr_app ((precisionIso D₀).hom.naturality u) a
    have h' := congr_app (chartNerveMap_natural R u) a
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans (Category.assoc _ _ _).symm)))

private theorem substitution_quasi (ℓ : Label R) :
    QuasiIso (Amap ((substitutionMap R).app ℓ)) := by
  let t := (precisionIso D₀).hom.app ℓ ≫ chartStageMap R ℓ
  have ht : IsIso t := IsIso.comp_isIso' (inferInstanceAs
    (IsIso ((precisionIso D₀).hom.app ℓ))) (stage_iso R ℓ)
  let L := Alt ⋙ ComplexShape.embeddingUpNat.extendFunctor ModH
  let g := colimit.ι (stages habiroData (R.obj ℓ.chart)) ℓ.generators
  change QuasiIso (L.map (t ≫ Functor.whiskerRight g U₀))
  erw [L.map_comp]
  exact quasiIso_comp (L.map t) _ (hφ' := stage_quasi _ _)

end Substitution

section Site
open IAlgebra
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

-- The tower argument of Comparison_Stages, before any change of coefficients.
local notation "E" => DiscreteAlgebras.embed (RelativeAlgebra.discrete Habiro)

-- Pass from the positive precisions to an ordinary inverse sequence.
private theorem positive :
    ∃ (d : ℕᵒᵖ ⥤ ℕ+ᵒᵈ) (m : ℕ+ᵒᵈ ⥤ ℕᵒᵖ), Nonempty (d ⊣ m) ∧
      ∀ k, d.obj k = k.unop.succPNat := by
  let l (n : ℕᵒᵈ) : ℕ+ᵒᵈ := (OrderDual.ofDual n).succPNat
  let r (p : ℕ+ᵒᵈ) : ℕᵒᵈ := OrderDual.toDual (OrderDual.ofDual p).natPred
  have h : GaloisConnection l r := by
    intro n p
    change (OrderDual.ofDual p).val ≤ OrderDual.ofDual n + 1 ↔
      (OrderDual.ofDual p).natPred ≤ OrderDual.ofDual n
    dsimp only [PNat.natPred]
    omega
  exact ⟨_, _, ⟨(orderDualEquivalence ℕ).symm.toAdjunction.comp h.adjunction⟩, fun _ => rfl⟩

private theorem preserves : PreservesLimitsOfShape ℕᵒᵖ ((E) ⋙ Ev) := by
  have := preserveModules
  rw [RelativeAlgebra.discrete_evaluation]
  unfold RelativeAlgebra.underlying
  infer_instance

private theorem epi_map {X Y : AlgH} (f : X ⟶ Y) (hf : Function.Surjective f) :
    Epi ((Ev).map ((E).map f)) := by
  change Epi (((E) ⋙ Ev).map f)
  rw [RelativeAlgebra.discrete_evaluation, Functor.comp_map]
  have : Epi ((RelativeAlgebra.underlying Habiro).map f) :=
    (ModuleCat.epi_iff_surjective _).mpr hf
  infer_instance

variable {J : Type} [SmallCategory J]

private def precisionCone (F : J × ℕ+ᵒᵈ ⥤ AlgH) :
    Cone (Functor.curry.obj (F ⋙ E)).flip where
  pt := (Functor.curry.obj F ⋙ lim) ⋙ E
  π := {
    app r := {
      app j := (E).map (limit.π ((Functor.curry.obj F).obj j) r)
      naturality i j f := by
        exact ((E).map_comp _ _).symm.trans ((congrArg (E).map
          (limMap_π ((Functor.curry.obj F).map f) r)).trans ((E).map_comp _ _)) }
    naturality i j f := by
      refine NatTrans.ext (funext fun k => ?_)
      exact (Category.id_comp _).trans ((congrArg (E).map
        (limit.w ((Functor.curry.obj F).obj k) f)).symm.trans ((E).map_comp _ _)) }

private theorem precision (F : J × ℕ+ᵒᵈ ⥤ AlgH)
    (hF : ∀ j (r : ℕ+), Function.Surjective (((Functor.curry.obj F).obj j).map
      (homOfLE (PNat.lt_add_right r 1).le : OrderDual.toDual (r+1) ⟶ OrderDual.toDual r))) :
    IsHomotopyLimit (diagramEquivalences Wq J) (Functor.curry.obj (F ⋙ E)).flip
      ((Functor.curry.obj F ⋙ lim) ⋙ E) := by
  let V := diagramEquivalences Wq J
  let c := precisionCone F
  refine ⟨eqToHom (Functor.congr_obj (Localization.Construction.fac _
    (const_inverts V ℕ+ᵒᵈ)) c.pt) ≫ (diagramEquivalences V ℕ+ᵒᵈ).Q.map c.π, ?_⟩
  change IsHomotopyLimitCone V c.π
  obtain ⟨d, m, ⟨adj⟩, hd⟩ := positive
  have := Functor.initial_of_adjunction adj
  have := preserves
  apply Precision.of_restriction _ adj
  apply Comparison.tower_family Habiro
  · intro i
    exact isLimitOfPreserves ((E) ⋙ Ev) ((Functor.Initial.isLimitWhiskerEquiv d _).symm
      (limit.isLimit ((Functor.curry.obj F).obj i)))
  · intro i n
    apply epi_map
    change Function.Surjective (((Functor.curry.obj F).obj i).map
      (d.map (homOfLE (Nat.le_succ n)).op))
    generalize d.map (homOfLE (Nat.le_succ n)).op = f
    revert f
    rw [hd, hd]
    intro f
    exact hF i n.succPNat

/-- Paper: Complete I.2.1.2.1, p. 56. The two simplex directions are
the presentation and the resolution by strings of labels. -/
@[expose] public def siteNerve (X : SmSch) : Δ ⥤ AlgH := bar (completed (diagram X))

/-- Paper: Complete I.2.1.2.1, p. 56. Multiplicative totalization on the
site side, before passage to the common affine nerve. -/
@[expose] public def siteAlg (X : SmSch) : CA := (RA).obj (siteNerve X)

/-- Paper: Complete I.2.1.2.1, p. 56. The algebra represents the limit of
the full diagram with indices U, V, simplex and precision. -/
public theorem site_limit (X : SmSch) :
    IsHomotopyLimit Wq (diagram X ⋙ (RelativeAlgebra.discrete Habiro).embed) (siteAlg X) := by
  have hp := precision (diagram X)
    (fun i => chartAlgebras_surjectivePrecision (etaleRings X) i.1 i.2)
  refine (Precision.product_limit_iff Wq _ hp _).mpr ?_
  exact (Precision.product_limit_iff Wq _
    (RelativeAlgebra.limit_family Habiro (completed (diagram X))) _).mpr
      (bar_limit (completed (diagram X)))

/-- Fix a simultaneous chart-section comparison, including its values on
ordinary sections and its compatibility with reindexing. -/
public def charts : NaturalComparison := nonempty_naturalComparison.some

local notation "SiteD" X:arg => DerivedCategory.Plus.ι.obj (cohomology X)
local notation "RL" X:arg => (Q₊ ⋙ ChartSite.derivedLimit Habiro (Label (etaleRings X)) ⋙ ιD)

private def chartResolution (X : SmSch) : SiteD X ≅ (RL X).obj (labelComplex X) :=
  (ιD).mapIso (charts.iso (diagram X) (chartAlgebras_surjectivePrecision (etaleRings X)))

/-- Paper: Complete I.2.1.2.1, p. 56, (I.2.1.2.2). Resolve the sections
of the structure sheaf by the precision limits, normalization and the
pointed-string augmentation. -/
public def siteCochains (X : SmSch) : Q.obj (A (siteNerve X)) ≅ SiteD X :=
  barIso (completed (diagram X)) ≪≫
    (derivedIso (normalize (chartAlgebras (etaleRings X))) (normalize_iso _)).symm ≪≫ (chartResolution X).symm

/-- Paper: Complete I.2.1.2.1, pp. 55–56. Evaluate the site algebra at
the singleton and compare with the structure sheaf resolution. -/
@[expose] public def siteRealize (X : SmSch) : (EvD).obj (siteAlg X) ≅ SiteD X :=
  @asIso _ _ _ _ _ ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    (RelativeAlgebra.quasiIso_toAlternating_app Habiro (siteNerve X))) ≪≫ siteCochains X

end Site

section Geometry
open HomologicalComplex
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

private theorem at_chart {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R) :
    chartCochainMap R ℓ = normalizeAt (chartAlgebras R) ℓ ≫ Amap ((substitutionMap R).app ℓ) := by
  ext m : 1
  rcases lt_or_ge m 0 with hm|hm
  · exact ((Functor.isZero_iff _).mp (Masullo.Roos.isZero_extend_X_neg
      (ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))) m hm) ℓ).eq_of_src _ _
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  apply (cancel_mono ((((affineCochains Habiro).obj
    ((Hab.commonFunctor habiroData).obj (R.obj ℓ.chart))).extendXIso upN (i := n) rfl).hom)).mp
  rw [comp_f]
  erw [chartCochainMap_f, Category.assoc (f := (normalizeAt _ _).f _),
    amap_f, ← Category.assoc ((normalizeAt _ _).f _), normalizeAt_f]
  let i := ((precisionIso (chartAlgebras R)).app ℓ).app ⦋n⦌
  have h : (U₀).map (((substitutionMap R).app ℓ).app ⦋n⦌) =
      i.hom ≫ (chartNerveMap R ℓ).app ⦋n⦌ := rfl
  erw [h, Category.assoc, Category.assoc (normalizedIncl _ _), i.inv_hom_id_assoc]
  rfl

variable (X : SmSch) (M : HyperModel ⊥ (chartRule X))
local notation "Rₓ" => etaleRings X
local notation "Common" => (projection Rₓ ⋙ Rₓ ⋙ Hab.commonFunctor habiroData)
local notation "values" => (forgetGenerators X ⋙ M.val)
local notation "RLₓ" => (Q₊ ⋙ ChartSite.derivedLimit Habiro (Label Rₓ) ⋙ ιD)

/-- Paper: Complete I.2.1.2.1, p. 56. The bar resolution with the common
affine nerve at each chart, independent of the choice of generators. -/
@[expose] public def chartNerve : Δ ⥤ AlgH := bar Common

private theorem boundedValues :
    ∃ m : ℤ, ∀ n < m, ∀ ℓ, IsZero (((values).obj ℓ).X n) :=
  M.bounded.imp fun _ hm n hn ℓ => hm n hn ((forgetGenerators X).obj ℓ)

private def sectionsToLabels : M.sections ⟶
    (RLₓ).obj (diagramPlus values (boundedValues X M)) :=
  Q.map (limit.pre M.val (forgetGenerators X)) ≫
    limitToDerivedLimit values (boundedValues X M)

private theorem sections_iso : IsIso (sectionsToLabels X M) := by
  let p := projection (etaleRings X)
  let e := equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)
  have hp := filtered_lan_mono p (Masullo.ADII.Site.ChartLabels.filtered (etaleRings X))
  have hinj (n : ℤ) : Injective ((diagramPlus values (boundedValues X M)).obj.X n) :=
    (p.lanAdjunction (ModuleCat.{0} Habiro)).map_injective _
      ((e.symm.toAdjunction.whiskerLeft (ModuleCat.{0} Habiro)).map_injective _
        ((sheafificationAdjunction ⊥ (ModuleCat.{0} Habiro)).map_injective _ (M.injective n)))
  have hunit := limit_unit_isIso (lim : (Label (etaleRings X) ⥤ ModuleCat.{0} Habiro) ⥤ _)
    (diagramPlus values (boundedValues X M)) hinj
  have hlim := limitToLim_isIso values
  have hpre : IsIso (limit.pre M.val (forgetGenerators X)) :=
    Functor.Initial.limit_pre_isIso (forgetGenerators X)
  rw [sectionsToLabels, limitToDerivedLimit]
  exact IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ Q _ hpre)
    (IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ Q _ hlim)
      (@Functor.map_isIso _ _ _ _ _ _ DerivedCategory.Plus.ι _ hunit))

private theorem unit_quasi (U : X.obj.AffineEtaleᵒᵖ) : QuasiIso (M.unit.app U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h := (ObjectProperty.isLocal_iff_isIso _
    (Functor.whiskerRight M.unit (HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℤ) n))
    (Presheaf.isSheaf_bot _) (Presheaf.isSheaf_bot _)).mp (M.isLocal n)
  exact (NatTrans.isIso_iff_isIso_app _).1 h U

private def onCommon : cochains Common ⟶ diagramPlus values (boundedValues X M) :=
  ObjectProperty.homMk (toDiagramComplex
    (Functor.whiskerLeft (projection Rₓ ⋙ Rₓ) habiroCohomologyComplexUnit ≫
      Functor.whiskerLeft (forgetGenerators X) M.unit))

private theorem common_iso : IsIso (Q₊.map (onCommon X M)) :=
  Localization.inverts Q₊ (CochainComplex.Plus.quasiIso _) _
    ((quasiIso_iff_evaluation (onCommon X M).hom).mpr fun k =>
      quasiIso_comp _ _ (hφ := Comparison.actual_unit ((Rₓ).obj k.chart))
        (hφ' := unit_quasi X M ((forgetGenerators X).obj k)))

private def geoMap : labelComplex X ⟶ diagramPlus values (boundedValues X M) :=
  ObjectProperty.homMk (toDiagramComplex (labelToRule Rₓ ≫
    Functor.whiskerLeft (forgetGenerators X) M.unit))

private theorem factor_comp {A B C D E : Cx}
    {z : A ⟶ C} {x : A ⟶ B} {y : B ⟶ C} (u : C ⟶ D) (v : D ⟶ E)
    (h : z = x ≫ y) : (z ≫ u) ≫ v = x ≫ y ≫ u ≫ v := by
  rw [h, Category.assoc, Category.assoc]

private theorem geoMap_factor : geoMap X M =
    normalize (chartAlgebras (etaleRings X)) ≫ onCochains (substitutionMap Rₓ) ≫ onCommon X M := by
  apply ObjectProperty.hom_ext
  ext n : 1
  refine NatTrans.ext (funext fun k => ?_)
  exact congrArg (fun z => z.f n) (factor_comp
    (habiroCohomologyComplexUnit.app ((Rₓ).obj k.chart))
    (M.unit.app ((forgetGenerators X).obj k)) (at_chart Rₓ k))

private theorem geo_iso : IsIso (Q₊.map (geoMap X M)) := by
  erw [geoMap_factor, Functor.map_comp, Functor.map_comp]
  exact IsIso.comp_isIso' (normalize_iso _) (IsIso.comp_isIso'
    (onCochains_iso _ (substitution_quasi Rₓ)) (common_iso X M))

/-- Paper: Complete I.2.1.2.1, p. 56. Resolve the common chart rule and
forget the generating sets using the initial projection. -/
public def chartRealize : Q.obj (A (chartNerve X)) ≅ M.sections :=
  (barIso Common ≪≫ derivedIso (onCommon X M) (common_iso X M)) ≪≫
    (@asIso _ _ _ _ _ (sections_iso X M)).symm

/-- Paper: Complete I.2.1.2.1, pp. 55–56. The geometric comparison uses
the chart map from normalized cochains to the affine rule, followed by
the unit of the chosen injective resolution. -/
public def e : DerivedCategory.Plus.ι.obj (cohomology X) ≅ M.sections :=
  chartResolution X ≪≫ derivedIso (geoMap X M) (geo_iso X M) ≪≫
    (@asIso _ _ _ _ _ (sections_iso X M)).symm

/-- Paper: Complete I.2.1.2.1, p. 56. On the derived limit of the
labelled charts the comparison is given by the normalized chart maps
and the unit of the injective model. This formula specifies its arrow
without referring to either multiplication. -/
public theorem comparison_sections :
    ∃ h : ∃ m : ℤ, ∀ n < m, ∀ ℓ, IsZero (((values).obj ℓ).X n),
      (e X M).hom ≫ Q.map (limit.pre M.val (forgetGenerators X)) ≫
        limitToDerivedLimit values h =
      (ιD).map (charts.iso (diagram X) (chartAlgebras_surjectivePrecision Rₓ)).hom ≫
        (RLₓ).map (show labelComplex X ⟶ diagramPlus values h from
          ObjectProperty.homMk (toDiagramComplex (labelToRule Rₓ ≫
            Functor.whiskerLeft (forgetGenerators X) M.unit))) := by
  refine ⟨boundedValues X M, ?_⟩
  let j := @asIso _ _ _ _ _ (sections_iso X M)
  let a := derivedIso (geoMap X M) (geo_iso X M)
  change ((chartResolution X).hom ≫ a.hom ≫ j.inv) ≫ j.hom =
    (chartResolution X).hom ≫ a.hom
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. The common bar is the limit
of a diagram of cosimplicial algebras with a pointwise quasi-isomorphic
augmentation. Its projection to the derived limit of the common cochains
agrees with both the bar projections and the comparison on sections. -/
public theorem chartRealize_resolution :
    ∃ (F : Label Rₓ ⥤ Δ ⥤ AlgH) (a : Common ⟶ F) (i : chartNerve X ≅ limit F)
      (h : ∃ m : ℤ, ∀ n < m, ∀ k, IsZero (((F ⋙ AC).obj k).X n))
      (b : ∃ m : ℤ, ∀ n < m, ∀ k, IsZero (((Common ⋙ AC).obj k).X n))
      (d : ∃ m : ℤ, ∀ n < m, ∀ k, IsZero (((values).obj k).X n))
      (t : Q.obj (A (chartNerve X)) ⟶ (RLₓ).obj (diagramPlus (Common ⋙ AC) b)),
      (∀ k, QuasiIso (Amap (a.app k))) ∧
      t ≫ (RLₓ).map (show diagramPlus (Common ⋙ AC) b ⟶ diagramPlus (F ⋙ AC) h from
        ObjectProperty.homMk (toDiagramComplex (Functor.whiskerRight a AC))) =
        Q.map (Amap i.hom ≫ limit.post F AC ≫ limitToLim (F ⋙ AC)) ≫
          (ιD).map ((lim : (Label Rₓ ⥤ ModH) ⥤ _).rightDerivedFunctorPlusUnit.app
            (diagramPlus (F ⋙ AC) h)) ∧
      (chartRealize X M).hom ≫ Q.map (limit.pre M.val (forgetGenerators X)) ≫
          limitToDerivedLimit values d =
        t ≫ (RLₓ).map (show diagramPlus (Common ⋙ AC) b ⟶ diagramPlus values d from
          ObjectProperty.homMk (toDiagramComplex
            (Functor.whiskerLeft (projection Rₓ ⋙ Rₓ) habiroCohomologyComplexUnit ≫
              Functor.whiskerLeft (forgetGenerators X) M.unit))) := by
  have hb (G : Label Rₓ ⥤ Δ ⥤ AlgH) : ∃ m : ℤ, ∀ n < m, ∀ k, IsZero (((G ⋙ AC).obj k).X n) :=
    ⟨0, fun n hn k => (Functor.isZero_iff _).mp (complex_zero G n hn) k⟩
  refine ⟨resolution Common, augment Common, Iso.refl _, hb _, hb _, boundedValues X M,
    (barIso Common).hom, augment_quasi Common, ?_, ?_⟩
  · let j := derivedIso (onCochains (augment Common)) (onCochains_iso _ (augment_quasi Common))
    change (toDerived (resolution Common) ≫ j.inv) ≫ j.hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.refl_hom]
    have he : Amap (𝟙 (chartNerve X)) = 𝟙 _ := (AC).map_id _
    erw [he, Category.id_comp]
    rfl
  · let j := @asIso _ _ _ _ _ (sections_iso X M)
    let k := derivedIso (onCommon X M) (common_iso X M)
    change (((barIso Common).hom ≫ k.hom) ≫ j.inv) ≫ j.hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl

private theorem compare_step {C : Type*} [Category* C] {A B D E F G H : C}
    (a : A ≅ B) (b : D ≅ B) (c : E ≅ D) (d : D ≅ F) (u : G ≅ F)
    (v : H ≅ F) (f : A ⟶ H) (g : B ⟶ F)
    (h : d.hom = b.hom ≫ g) (k : f ≫ v.hom = a.hom ≫ g) :
    (a ≪≫ b.symm ≪≫ c.symm).hom ≫ (c ≪≫ d ≪≫ u.symm).hom =
      f ≫ (v ≪≫ u.symm).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, h, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc f, k, Category.assoc]

/-- Paper: Complete I.2.1.2.1, p. 56. The geometric comparison acts on
strings by the algebra map at the last vertex. -/
public theorem comparison_bar :
    (siteCochains X).hom ≫ (e X M).hom =
      Q.map (Amap (barMap (substitutionMap Rₓ))) ≫ (chartRealize X M).hom := by
  have h : (derivedIso (geoMap X M) (geo_iso X M)).hom =
      (derivedIso (normalize (chartAlgebras (etaleRings X))) (normalize_iso _)).hom ≫
        (RLₓ).map (onCochains (substitutionMap Rₓ)) ≫
        (derivedIso (onCommon X M) (common_iso X M)).hom := by
    change (RLₓ).map (geoMap X M) = (RLₓ).map (normalize (chartAlgebras (etaleRings X))) ≫
      _ ≫ (RLₓ).map (onCommon X M)
    erw [geoMap_factor, Functor.map_comp, Functor.map_comp]
    rfl
  refine compare_step (barIso (completed (diagram X)))
    (derivedIso (normalize (chartAlgebras Rₓ)) (normalize_iso _)) (chartResolution X)
    (derivedIso (geoMap X M) (geo_iso X M)) (@asIso _ _ _ _ _ (sections_iso X M))
    (barIso Common ≪≫ derivedIso (onCommon X M) (common_iso X M)) (Q.map (Amap (barMap (substitutionMap Rₓ)))) _ h ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (derivedIso (onCommon X M) (common_iso X M)).hom)
      (barIso_natural (substitutionMap Rₓ))).trans (Category.assoc _ _ _))

section ConstantStrings

private def atConstantString {J : Type} [SmallCategory J] (F : J ⥤ Δ ⥤ AlgH) (j : J) :
    (resolution F).obj j ⟶ F.obj j where
  app a := CommAlgCat.ofHom {
    toFun x := x ((Functor.const (Fin (a.len+1))).obj j) (𝟙 j)
    map_one' := rfl
    map_mul' _ _ := rfl
    map_zero' := rfl
    map_add' _ _ := rfl
    commutes' _ := rfl }
  naturality a b u := by
    ext x
    change ((F.map (𝟙 j)).app b).hom (((F.obj j).map u).hom
      (x ((Functor.const (Fin (a.len+1))).obj j) (𝟙 j ≫ 𝟙 j))) = _
    rw [F.map_id, Category.id_comp]
    rfl

private theorem augment_atConstantString {J : Type} [SmallCategory J] (F : J ⥤ Δ ⥤ AlgH) (j : J) :
    (augment F).app j ≫ atConstantString F j = 𝟙 _ := by
  ext a x
  change ((F.map (𝟙 j ≫ 𝟙 j)).app a).hom x = x
  rw [Category.id_comp, F.map_id]
  rfl

end ConstantStrings

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. The common bar is the limit
of a diagram of cosimplicial algebras with a pointwise quasi-isomorphic
augmentation. Its projection to the derived limit of the common cochains
agrees with both the bar projections and the comparison on sections. -/
public theorem chartRealize_resolution_split :
    ∃ (F : Label Rₓ ⥤ Δ ⥤ AlgH) (a : Common ⟶ F) (i : chartNerve X ≅ limit F)
      (h : ∃ m : ℤ, ∀ n < m, ∀ k, IsZero (((F ⋙ AC).obj k).X n))
      (b : ∃ m : ℤ, ∀ n < m, ∀ k, IsZero (((Common ⋙ AC).obj k).X n))
      (d : ∃ m : ℤ, ∀ n < m, ∀ k, IsZero (((values).obj k).X n))
      (t : Q.obj (A (chartNerve X)) ⟶ (RLₓ).obj (diagramPlus (Common ⋙ AC) b)),
      (∀ k, QuasiIso (Amap (a.app k))) ∧
      (∀ k, ∃ v, a.app k ≫ v = 𝟙 _) ∧
      t ≫ (RLₓ).map (show diagramPlus (Common ⋙ AC) b ⟶ diagramPlus (F ⋙ AC) h from
        ObjectProperty.homMk (toDiagramComplex (Functor.whiskerRight a AC))) =
        Q.map (Amap i.hom ≫ limit.post F AC ≫ limitToLim (F ⋙ AC)) ≫
          (ιD).map ((lim : (Label Rₓ ⥤ ModH) ⥤ _).rightDerivedFunctorPlusUnit.app
            (diagramPlus (F ⋙ AC) h)) ∧
      (chartRealize X M).hom ≫ Q.map (limit.pre M.val (forgetGenerators X)) ≫
          limitToDerivedLimit values d =
        t ≫ (RLₓ).map (show diagramPlus (Common ⋙ AC) b ⟶ diagramPlus values d from
          ObjectProperty.homMk (toDiagramComplex
            (Functor.whiskerLeft (projection Rₓ ⋙ Rₓ) habiroCohomologyComplexUnit ≫
              Functor.whiskerLeft (forgetGenerators X) M.unit))) := by
  have hb (G : Label Rₓ ⥤ Δ ⥤ AlgH) : ∃ m : ℤ, ∀ n < m, ∀ k, IsZero (((G ⋙ AC).obj k).X n) :=
    ⟨0, fun n hn k => (Functor.isZero_iff _).mp (complex_zero G n hn) k⟩
  refine ⟨resolution Common, augment Common, Iso.refl _, hb _, hb _, boundedValues X M,
    (barIso Common).hom, augment_quasi Common,
    fun k => ⟨_, augment_atConstantString Common k⟩, ?_, ?_⟩
  · let j := derivedIso (onCochains (augment Common)) (onCochains_iso _ (augment_quasi Common))
    change (toDerived (resolution Common) ≫ j.inv) ≫ j.hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.refl_hom]
    have he : Amap (𝟙 (chartNerve X)) = 𝟙 _ := (AC).map_id _
    erw [he, Category.id_comp]
    rfl
  · let j := @asIso _ _ _ _ _ (sections_iso X M)
    let k := derivedIso (onCommon X M) (common_iso X M)
    change (((barIso Common).hom ≫ k.hom) ≫ j.inv) ≫ j.hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl

end Geometry

section Cups
open CochainComplex.DerivedTensor MonoidalCategory
local notation "T" => canonicalDerivedTensorProduct Habiro
local notation "sq(" Z ")" => Functor.obj (Functor.obj (DerivedTensorProduct.tensor T) Z) Z
local notation "I₀" => 𝟙_ (CochainComplex (ModuleCat Habiro) ℤ)
local notation "siteD" X:arg => DerivedCategory.Plus.ι.obj (cohomology X)

variable {B B' : Δ ⥤ AlgH} {Z Z' : DerivedCategory ModH}

/-- Alexander–Whitney multiplication in the coordinates of a resolution. -/
@[expose] public def product (i : Q.obj (A B) ≅ Z) : sq(Z) ⟶ Z :=
  tensorMap i.inv i.inv ≫ cupD B ≫ i.hom

private theorem product_map (i : Q.obj (A B) ≅ Z) (j : Q.obj (A B') ≅ Z')
    (f : B ⟶ B') (g : Z ⟶ Z') (h : i.hom ≫ g = Q.map (Amap f) ≫ j.hom) :
    product i ≫ g = tensorMap g g ≫ product j := by
  have h' : i.inv ≫ Q.map (Amap f) = g ≫ j.inv := by
    apply (cancel_epi i.hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [product, product, Category.assoc, Category.assoc, h,
    ← Category.assoc (cupD B), cupD_map f, Category.assoc, tensorMap_comp_assoc,
    h', tensorMap_comp_assoc]

variable (X : SmSch) (M : HyperModel ⊥ (chartRule X))

/-- Paper: Complete I.2.1.2.1, pp. 55–56. Multiply on the completed
structure sheaf resolution, splitting strings by Alexander–Whitney. -/
@[expose] public def μsite : sq(siteD X) ⟶ siteD X := product (siteCochains X)

/-- Paper: Complete I.2.1.2.1, pp. 55–56. Multiply on the bar of the
common affine nerves, realized on the sections of the chart rule. -/
@[expose] public def μcharts : sq(M.sections) ⟶ M.sections := product (chartRealize X M)

/-- The constant one on the site resolution. -/
@[expose] public def ηsite : Q.obj I₀ ⟶ siteD X := unitD (siteNerve X) ≫ (siteCochains X).hom

/-- The constant one on the common affine nerves. -/
@[expose] public def ηcharts : Q.obj I₀ ⟶ M.sections := unitD (chartNerve X) ≫ (chartRealize X M).hom

/-- Paper: Complete I.2.1.2.1, p. 55. The geometric comparison preserves
the derived cup product. -/
public theorem comparison_cup : μsite X ≫ (e X M).hom =
    tensorMap (e X M).hom (e X M).hom ≫ μcharts X M :=
  product_map _ _ (barMap (substitutionMap (etaleRings X))) _ (comparison_bar X M)

/-- Paper: Complete I.2.1.2.1, p. 55. The geometric comparison preserves one. -/
public theorem comparison_unit : ηsite X ≫ (e X M).hom = ηcharts X M := by
  rw [ηsite, ηcharts, Category.assoc, comparison_bar]
  erw [← Category.assoc, unitD_map]
  rfl

end Cups

section Restriction
open scoped CategoryTheory.Prod
variable {J K : Type} [SmallCategory J] [SmallCategory K] (u : K ⥤ J)

/-- Restrict a pointed string by applying the functor to every vertex,
every edge and the pointing. -/
private def restrictResolution (F : J ⥤ Δ ⥤ AlgH) :
    u ⋙ resolution F ⟶ resolution (u ⋙ F) where
  app k := {
    app a := CommAlgCat.ofHom {
      toFun x s h := x (s ⋙ u) (u.map h)
      map_add' _ _ := rfl
      map_mul' _ _ := rfl
      map_one' := rfl
      map_zero' := rfl
      commutes' _ := rfl }
    naturality a b g := by
      ext x
      funext s h
      let t := g.toOrderHom
      let p := homOfLE (Fin.zero_le (t 0))
      let q := homOfLE (Fin.le_last (t (Fin.last a.len)))
      exact congrArg (fun z => ((F.obj (u.obj (s.obj (t (Fin.last a.len))))).map g ≫
        (F.map (u.map (s.map q))).app b).hom (x (t.monotone.functor ⋙ s ⋙ u) z))
          (u.map_comp h (s.map p)).symm }
  naturality k l g := by
    ext a x
    funext s h
    exact congrArg (x (s ⋙ u)) (u.map_comp g h).symm

/-- Restriction of the bar along a functor of indexing categories. -/
public def restrictBar (F : J ⥤ Δ ⥤ AlgH) : bar F ⟶ bar (u ⋙ F) :=
  limit.pre (resolution F) u ≫ lim.map (restrictResolution u F)

private theorem restrict_natural {F G : J ⥤ Δ ⥤ AlgH} (f : F ⟶ G) :
    restrictBar u F ≫ barMap (Functor.whiskerLeft u f) =
      barMap f ≫ restrictBar u G := by
  have h : restrictResolution u F ≫ changeResolution (Functor.whiskerLeft u f) =
      Functor.whiskerLeft u (changeResolution f) ≫ restrictResolution u G := by
    ext k a x
    rfl
  have h' : limit.pre (resolution F) u ≫ lim.map (Functor.whiskerLeft u (changeResolution f)) =
      lim.map (changeResolution f) ≫ limit.pre (resolution G) u := by
    refine limit.hom_ext fun k => ?_
    erw [Category.assoc, limMap_π, ← Category.assoc, limit.pre_π, Category.assoc,
      limit.pre_π, limMap_π]
    rfl
  unfold restrictBar barMap
  erw [Category.assoc, ← Functor.map_comp, h, Functor.map_comp, ← Category.assoc, h',
    Category.assoc]

private theorem bar_comp {F G H : J ⥤ Δ ⥤ AlgH} (f : F ⟶ G) (g : G ⟶ H) :
    barMap f ≫ barMap g = barMap (f ≫ g) := by
  have h : changeResolution (f ≫ g) = changeResolution f ≫ changeResolution g := by
    ext k a x
    rfl
  exact (lim.map_comp _ _).symm.trans (congrArg lim.map h.symm)

/-- Currying after reindexing moves the identity on each vertex through u. -/
private def curryPre {I : Type} [SmallCategory I] {C : Type*} [Category* C]
    (D : J × I ⥤ C) :
    u ⋙ Functor.curry.obj D ⟶ Functor.curry.obj (u.prod (𝟭 I) ⋙ D) where
  app k := {
    app i := 𝟙 _
    naturality i j f := by
      change D.map (𝟙 (u.obj k) ×ₘ f) ≫ 𝟙 _ = 𝟙 _ ≫ D.map (u.map (𝟙 k) ×ₘ f)
      rw [u.map_id, Category.id_comp, Category.comp_id] }
  naturality k l f := by
    refine NatTrans.ext (funext fun i => ?_)
    exact (Category.comp_id _).trans (Category.id_comp _).symm

local notation "tower" u:arg => Functor.prod (Functor.prod u (𝟭 Δ)) (𝟭 ℕ+ᵒᵈ)

private def reindexCompleted (D : (J × Δ) × ℕ+ᵒᵈ ⥤ AlgH) :
    u ⋙ completed D ⟶ completed (tower u ⋙ D) :=
  curryPre u (Functor.curry.obj D ⋙ lim) ≫
    Functor.curry.map (Functor.whiskerRight (curryPre (u.prod (𝟭 Δ)) D) lim)

private theorem reindex_π (D : (J × Δ) × ℕ+ᵒᵈ ⥤ AlgH) (k : K) (a : Δ) (r : ℕ+ᵒᵈ) :
    ((reindexCompleted u D).app k).app a ≫
      limit.π ((Functor.curry.obj (tower u ⋙ D)).obj (k, a)) r =
    limit.π ((Functor.curry.obj D).obj (u.obj k, a)) r := by
  let m := (curryPre (u.prod (𝟭 Δ)) D).app (k, a)
  exact (congrArg (· ≫ _) (Category.id_comp (lim.map m))).trans
    ((limMap_π m r).trans (Category.comp_id _))

local notation "B₁" R:arg => bar (completed (chartAlgebras R))
local notation "B₂" R:arg => bar (projection R ⋙ R ⋙ Hab.commonFunctor habiroData)
local notation "cmp" R:arg => barMap (substitutionMap R)
private def reindexTo (D : (J × Δ) × ℕ+ᵒᵈ ⥤ AlgH) (D' : (K × Δ) × ℕ+ᵒᵈ ⥤ AlgH)
    (h : tower u ⋙ D = D') : u ⋙ completed D ⟶ completed D' :=
  reindexCompleted u D ≫ eqToHom (congrArg completed h)

private theorem reindexTo_π (D : (J × Δ) × ℕ+ᵒᵈ ⥤ AlgH) (D' : (K × Δ) × ℕ+ᵒᵈ ⥤ AlgH)
    (h : tower u ⋙ D = D') (k : K) (a : Δ) (r : ℕ+ᵒᵈ) :
    HEq (((reindexTo u D D' h).app k).app a ≫
      limit.π ((Functor.curry.obj D').obj (k, a)) r)
      (limit.π ((Functor.curry.obj D).obj (u.obj k, a)) r) := by
  subst D'
  rw [reindexTo, eqToHom_refl, Category.comp_id]
  exact heq_of_eq (reindex_π u D k a r)

variable (R : J ⥤ SmoothZ)
local notation "v₀" => labelReindex u R
local notation "m₀" => reindexTo v₀ (chartAlgebras R) (chartAlgebras (u ⋙ R))
  (towerReindex_chartAlgebras u R)

private theorem map_coordinate (k : Label (u ⋙ R)) (a : Δ) (r : ℕ+ᵒᵈ) :
    (((m₀).app k).app a) ≫
      limit.π ((Functor.curry.obj (chartAlgebras (u ⋙ R))).obj (k, a)) r =
    limit.π ((Functor.curry.obj (chartAlgebras R)).obj ((v₀).obj k, a)) r :=
  eq_of_heq (reindexTo_π (v₀) (chartAlgebras R) (chartAlgebras (u ⋙ R))
    (towerReindex_chartAlgebras u R) k a r)

private theorem restrict_stage_at (k : Label (u ⋙ R)) (a : Δ)
    (g : ((completed (chartAlgebras R)).obj ((v₀).obj k)).obj a ⟶
      ((completed (chartAlgebras (u ⋙ R))).obj k).obj a)
    (hg : ∀ r, g ≫ limit.π ((Functor.curry.obj (chartAlgebras (u ⋙ R))).obj (k, a)) r =
      limit.π ((Functor.curry.obj (chartAlgebras R)).obj ((v₀).obj k, a)) r) :
    g ≫ (stageAlg (u ⋙ R) k).app a = (stageAlg R ((v₀).obj k)).app a := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  refine Subtype.ext (funext fun n => ?_)
  exact (stageAlg_coord (u ⋙ R) k a n (g.hom x)).trans
    ((congrArg (levelResidue (u ⋙ R) k a n) (ConcreteCategory.congr_hom
      (hg (OrderDual.toDual n.succPNat)) x)).trans
        (stageAlg_coord R ((v₀).obj k) a n x).symm)

private theorem restrict_stage (k : Label (u ⋙ R)) :
    (m₀).app k ≫ stageAlg (u ⋙ R) k = stageAlg R ((v₀).obj k) :=
  NatTrans.ext (funext fun a => restrict_stage_at u R k a _ (map_coordinate u R k a))

private theorem restrict_coefficients :
    (m₀) ≫ substitutionMap (u ⋙ R) = Functor.whiskerLeft v₀ (substitutionMap R) := by
  refine NatTrans.ext (funext fun k => ?_)
  let g := colimit.ι (stages habiroData ((u ⋙ R).obj k.chart)) k.generators
  exact (Category.assoc _ _ g).symm.trans (congrArg (· ≫ g) (restrict_stage u R k))

/-- Restrict the resolution of the structure sheaf to the charts indexed by K. -/
public def restrictSite : B₁ R ⟶ B₁ (u ⋙ R) :=
  restrictBar (labelReindex u R) (completed (chartAlgebras R)) ≫ barMap m₀

/-- Restrict the common chart nerves to the charts indexed by K. -/
@[expose] public def restrictCharts : B₂ R ⟶ B₂ (u ⋙ R) :=
  restrictBar (labelReindex u R) (projection R ⋙ R ⋙ Hab.commonFunctor habiroData)

/-- The comparison commutes with restriction of diagrams, before localization. -/
public theorem restrict_substitution :
    restrictSite u R ≫ cmp (u ⋙ R) = cmp R ≫ restrictCharts u R := by
  have h : barMap (m₀) ≫ cmp (u ⋙ R) = barMap (Functor.whiskerLeft v₀ (substitutionMap R)) :=
    (bar_comp (m₀) (substitutionMap (u ⋙ R))).trans (congrArg barMap (restrict_coefficients u R))
  let i := restrictBar (labelReindex u R) (completed (chartAlgebras R))
  exact (Category.assoc i (barMap m₀) (cmp (u ⋙ R))).trans
    ((congrArg (i ≫ ·) h).trans (restrict_natural (labelReindex u R) (substitutionMap R)))

end Restriction

section Schemes
open CochainComplex.DerivedTensor
local notation "cmp" R:arg => barMap (substitutionMap R)
local notation "qa" f:arg => DerivedCategory.Q.map (Amap f)

/-- A map from a cosimplicial resolution to a realized comparison
respects the two products, both units, and the comparison itself. -/
@[expose] public def Compatible {B C : Δ ⥤ AlgH} (f : B ⟶ C) (X : SmSch) (M : HyperModel ⊥ (chartRule X))
    (a : B ⟶ siteNerve X) (b : C ⟶ chartNerve X) : Prop :=
  let s := qa a ≫ (siteCochains X).hom
  let t := qa b ≫ (chartRealize X M).hom
  s ≫ (e X M).hom = qa f ≫ t ∧
    cupD B ≫ s = tensorMap s s ≫ μsite X ∧
    cupD C ≫ t = tensorMap t t ≫ μcharts X M ∧
    unitD B ≫ s = ηsite X ∧ unitD C ≫ t = ηcharts X M

private theorem to_product {B C : Δ ⥤ AlgH} {Z : DerivedCategory ModH}
    (i : Q.obj (A C) ≅ Z) (f : B ⟶ C) :
    cupD B ≫ qa f ≫ i.hom =
      tensorMap (qa f ≫ i.hom) (qa f ≫ i.hom) ≫ product i := by
  rw [product, tensorMap_comp_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    ← Category.assoc (cupD B), cupD_map f, Category.assoc]

private theorem compatible {B C : Δ ⥤ AlgH} (f : B ⟶ C)
    (X : SmSch) (M : HyperModel ⊥ (chartRule X)) (a : B ⟶ siteNerve X) (b : C ⟶ chartNerve X)
    (h : a ≫ cmp (etaleRings X) = f ≫ b) : Compatible f X M a b := by
  refine ⟨?_, to_product _ a, to_product _ b, ?_, ?_⟩
  · have h' : qa a ≫ qa (cmp (etaleRings X)) = qa f ≫ qa b :=
      (Functor.map_comp (AC ⋙ Q) a _).symm.trans
        ((congrArg (AC ⋙ Q).map h).trans (Functor.map_comp (AC ⋙ Q) f b))
    erw [Category.assoc, comparison_bar, ← Category.assoc, h', Category.assoc]
    rfl
  · rw [← Category.assoc, unitD_map]
    rfl
  · rw [← Category.assoc, unitD_map]
    rfl

/-- Paper: Complete I.2.1.2.1, p. 56. For any morphism of smooth schemes
the two restrictions from its joint diagram commute with the geometric
comparisons and preserve the products and units on both sides. -/
public theorem comparison_natural {X Y : SmSch} (g : X ⟶ Y)
    (M : HyperModel ⊥ (chartRule X)) (N : HyperModel ⊥ (chartRule Y)) :
    Compatible (cmp (jointRings g)) Y N (restrictSite (targetCharts g) (jointRings g))
      (restrictCharts (targetCharts g) (jointRings g)) ∧
    Compatible (cmp (jointRings g)) X M (restrictSite (sourceCharts g) (jointRings g))
      (restrictCharts (sourceCharts g) (jointRings g)) :=
  ⟨compatible _ Y N _ _ (restrict_substitution (targetCharts g) (jointRings g)),
   compatible _ X M _ _ (restrict_substitution (sourceCharts g) (jointRings g))⟩

end Schemes

section CoherentBar
open Masullo.Roos
variable {J : Type} [SmallCategory J]

/-- Paper: Complete I.2.1.2.1, pp. 55–56. The bar algebra is the apex of a
strict resolution whose underlying alternating complexes are uniformly
bounded below and acyclic for the limit functor in each degree. -/
public theorem bar_resolution (F : J ⥤ Δ ⥤ AlgH) :
    ∃ (U : J ⥤ Δ ⥤ AlgH) (a : F ⟶ U) (B : Cone U),
      B.pt = bar F ∧ (∀ j, QuasiIso (Amap (a.app j))) ∧
      (∀ j, ∃ r, a.app j ≫ r = 𝟙 _) ∧ Nonempty (IsLimit ((AC).mapCone B)) ∧
      (∀ d, RoAcyclic ((U ⋙ AC) ⋙ HomologicalComplex.eval _ _ d)) ∧
      ∀ d : ℤ, d < 0 → ∀ j, IsZero (((U ⋙ AC).obj j).X d) := by
  have := preserveAC (J := J)
  exact ⟨resolution F, augment F, limit.cone _, rfl, augment_quasi F,
    fun j => ⟨_, augment_atConstantString F j⟩, ⟨isLimitOfPreserves AC (limit.isLimit _)⟩,
    acyclic F, fun d hd => (Functor.isZero_iff _).mp (complex_zero _ d hd)⟩

variable {K : Type} [SmallCategory K] (u : K ⥤ J)

private theorem restrict_augment (F : J ⥤ Δ ⥤ AlgH) (k : K) :
    (augment F).app (u.obj k) ≫ (restrictResolution u F).app k =
      (augment (u ⋙ F)).app k := by
  ext a x
  funext s g
  exact congrArg (fun h => ((F.map h).app a).hom x)
    (u.map_comp g (s.map (homOfLE (Fin.zero_le (Fin.last a.len))))).symm

private theorem restrict_quasi (F : J ⥤ Δ ⥤ AlgH) (k : K) :
    QuasiIso (Amap ((restrictResolution u F).app k)) := by
  have := augment_quasi F (u.obj k)
  apply (quasiIso_iff_comp_left (Amap ((augment F).app (u.obj k))) _).mp
  change QuasiIso ((AC).map _ ≫ (AC).map _)
  rw [← Functor.map_comp, restrict_augment]
  exact augment_quasi _ _

private theorem restrict_acyclic (F : J ⥤ Δ ⥤ AlgH)
    (hu : ∀ j, IsFiltered (CostructuredArrow u j)) (n : ℤ) :
    RoAcyclic ((cochains (u ⋙ resolution F)).obj.X n) := by
  rcases lt_or_ge n 0 with h|h
  · exact roAcyclic_of_isZero (complex_zero _ _ h)
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
  let e := Functor.isoWhiskerLeft ((u ⋙ resolution F) ⋙ affineCochains Habiro)
    ((upN).extendFunctorCompEvalIso ModH (ComplexShape.embeddingUpNat_f m))
  have hc (j : J) : IsConnected (CostructuredArrow u j) := by
    have := hu j
    exact IsFiltered.isConnected _
  have hi (G : J ⥤ ModH) (h : Injective G) : Injective (u ⋙ G) := by
    have := filtered_lan_mono u hu
    exact (u.lanAdjunction ModH).map_injective G h
  exact roAcyclic_of_iso e (Reindex.acyclic_cb u hc hi (F.flip.obj ⦋m⦌ ⋙ U₀) m)

private theorem restrict_lim_quasi (F : J ⥤ Δ ⥤ AlgH)
    (hu : ∀ j, IsFiltered (CostructuredArrow u j)) :
    QuasiIso (Amap (lim.map (restrictResolution u F))) := by
  have h := (HomologicalComplex.quasiIso_iff_evaluation
    (onCochains (restrictResolution u F)).hom).mpr (restrict_quasi u F)
  have h' := lim_quasiIso (onCochains (restrictResolution u F)).hom
    (complex_zero _) (complex_zero _) (restrict_acyclic u F hu) (acyclic _)
  have := legs_iso (resolution (u ⋙ F))
  have := legs_iso (u ⋙ resolution F)
  rw [← quasiIso_iff_comp_right _ (legs (resolution (u ⋙ F))), legs_natural]
  exact quasiIso_comp _ _ (hφ' := h')

/-- Paper: Complete I.2.1.2.1, pp. 55–56. An indexing functor with filtered
costructured arrow categories preserves the bar up to quasi-isomorphism. -/
public theorem restrictBar_quasiIso (F : J ⥤ Δ ⥤ AlgH)
    (hu : ∀ j, IsFiltered (CostructuredArrow u j)) :
    QuasiIso (Amap (restrictBar u F)) := by
  have : u.Initial := by
    constructor
    intro j
    have := hu j
    exact IsFiltered.isConnected _
  have : IsIso (limit.pre (resolution F) u) := Functor.Initial.limit_pre_isIso _
  change QuasiIso ((AC).map (limit.pre (resolution F) u ≫ lim.map (restrictResolution u F)))
  rw [Functor.map_comp]
  have h₁ : IsIso ((AC).map (limit.pre (resolution F) u)) :=
    (AC).map_isIso (limit.pre (resolution F) u)
  exact quasiIso_comp _ _ (hφ := quasiIso_of_isIso
    ((AC).map (limit.pre (resolution F) u))) (hφ' := restrict_lim_quasi u F hu)

end CoherentBar

section CoherentProjections
open HomologicalComplex Masullo.Roos
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat
variable (X : SmSch) (M : HyperModel ⊥ (chartRule X))
local notation "Rₓ" => etaleRings X
local notation "Common" => (projection Rₓ ⋙ Rₓ ⋙ Hab.commonFunctor habiroData)
local notation "values" => (forgetGenerators X ⋙ M.val)
local notation "RLₓ" => (Q₊ ⋙ ChartSite.derivedLimit Habiro (Label Rₓ) ⋙ ιD)
local notation "Raw" => (Rₓ ⋙ Hab.commonFunctor habiroData)

/-- Paper: Complete I.2.1.2.1, pp. 55–56. The ordinary bar resolution over
the small model and the one on labelled charts are related by a map of spans
at each chart. The second span uses the resolution of the actual comparison. -/
public theorem chartRealize_coherent :
    ∃ (G : SmallModel.{0} (X.obj.AffineEtaleᵒᵖ) ⥤ Δ ⥤ AlgH) (u : Raw ⟶ G)
      (π : (Functor.const _).obj (bar Raw) ⟶ G),
      (∀ j, QuasiIso (Amap (u.app j))) ∧
      Nonempty (IsLimit ((AC).mapCone (⟨bar Raw, π⟩ : Cone G))) ∧
      (∀ d, RoAcyclic ((G ⋙ AC) ⋙ HomologicalComplex.eval _ _ d)) ∧
      (∀ d : ℤ, d < 0 → ∀ j, IsZero (((G ⋙ AC).obj j).X d)) ∧
    ∃ (F : Label Rₓ ⥤ Δ ⥤ AlgH) (a : Common ⟶ F) (i : chartNerve X ≅ limit F)
      (h : ∃ m : ℤ, ∀ n < m, ∀ k, IsZero (((F ⋙ AC).obj k).X n))
      (b : ∃ m : ℤ, ∀ n < m, ∀ k, IsZero (((Common ⋙ AC).obj k).X n))
      (d : ∃ m : ℤ, ∀ n < m, ∀ k, IsZero (((values).obj k).X n))
      (t : Q.obj (A (chartNerve X)) ⟶ (RLₓ).obj (diagramPlus (Common ⋙ AC) b)),
      (∀ k, QuasiIso (Amap (a.app k))) ∧
      (∀ k, ∃ v : G.obj k.chart ⟶ F.obj k,
        u.app k.chart ≫ v = a.app k ∧
        π.app k.chart ≫ v = restrictBar (projection Rₓ) Raw ≫ i.hom ≫ limit.π F k) ∧
      t ≫ (RLₓ).map (show diagramPlus (Common ⋙ AC) b ⟶ diagramPlus (F ⋙ AC) h from
        ObjectProperty.homMk (toDiagramComplex (Functor.whiskerRight a AC))) =
        Q.map (Amap i.hom ≫ limit.post F AC ≫ limitToLim (F ⋙ AC)) ≫
          (ιD).map ((lim : (Label Rₓ ⥤ ModH) ⥤ _).rightDerivedFunctorPlusUnit.app
            (diagramPlus (F ⋙ AC) h)) ∧
      (chartRealize X M).hom ≫ Q.map (limit.pre M.val (forgetGenerators X)) ≫
          limitToDerivedLimit values d =
        t ≫ (RLₓ).map (show diagramPlus (Common ⋙ AC) b ⟶ diagramPlus values d from
          ObjectProperty.homMk (toDiagramComplex
            (Functor.whiskerLeft (projection Rₓ ⋙ Rₓ) habiroCohomologyComplexUnit ≫
              Functor.whiskerLeft (forgetGenerators X) M.unit))) := by
  have hb (G : Label Rₓ ⥤ Δ ⥤ AlgH) : ∃ m : ℤ, ∀ n < m, ∀ k, IsZero (((G ⋙ AC).obj k).X n) :=
    ⟨0, fun n hn k => (Functor.isZero_iff _).mp (complex_zero G n hn) k⟩
  have := preserveAC (J := SmallModel.{0} (X.obj.AffineEtaleᵒᵖ))
  refine ⟨resolution Raw, augment Raw, (limit.cone (resolution Raw)).π,
    augment_quasi _, ⟨isLimitOfPreserves AC (limit.isLimit _)⟩, acyclic Raw,
    fun d hd => (Functor.isZero_iff _).mp (complex_zero _ d hd),
    resolution Common, augment Common, Iso.refl _, hb _, hb _, boundedValues X M,
    (barIso Common).hom, augment_quasi Common,
    ?_, ?_, ?_⟩
  · intro k
    refine ⟨(restrictResolution (projection Rₓ) Raw).app k, restrict_augment _ _ k, ?_⟩
    change limit.π (resolution Raw) k.chart ≫ _ =
      (limit.pre (resolution Raw) (projection Rₓ) ≫
        lim.map (restrictResolution (projection Rₓ) Raw)) ≫ 𝟙 _ ≫ limit.π (resolution Common) k
    erw [Category.id_comp, Category.assoc, limMap_π, ← Category.assoc, limit.pre_π] <;> rfl
  · let j := derivedIso (onCochains (augment Common)) (onCochains_iso _ (augment_quasi Common))
    change (toDerived (resolution Common) ≫ j.inv) ≫ j.hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.refl_hom]
    have he : Amap (𝟙 (chartNerve X)) = 𝟙 _ := (AC).map_id _
    erw [he, Category.id_comp]
    rfl
  · let j := @asIso _ _ _ _ _ (sections_iso X M)
    let k := derivedIso (onCommon X M) (common_iso X M)
    change (((barIso Common).hom ≫ k.hom) ≫ j.inv) ≫ j.hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl

end CoherentProjections

end Masullo.Complete.CrystallineSite.SiteMultiplication
