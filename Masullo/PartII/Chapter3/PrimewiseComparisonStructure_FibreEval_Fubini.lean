module

public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Basic
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Products.Basic
import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Compare
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Alternating
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import StacksFrontier.Algebra.Homology.Embedding.ExtendMapQuasiIso

/-!
# String cochains over charts and simplices

A map of diagrams on `C × Δ` which induces a quasi-isomorphism on the alternating complex over
each object of `C` induces a quasi-isomorphism on string cochains over `C × Δ`. We compute the
derived limit over the product by the derived limit in the simplex direction, followed by the
limit of injectives over `C`.
-/

public section
noncomputable section

namespace Masullo.ADIV.FibreEval

open CategoryTheory Limits Masullo.Roos HomologicalComplex AlgebraicTopology
open Masullo.ADIV.UncompletedCoefficientComparison
attribute [local instance] HasDerivedCategory.standard

universe u

section Homotopies
variable {C : Type*} [Category* C] [Abelian C] {K L : CochainComplex C ℕ}

private theorem homotopy_iff {a b : K ⟶ L} (H : Homotopy a b) : QuasiIso a ↔ QuasiIso b := by
  simp only [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap, H.homologyMap_eq]

private theorem localize_iff (g : K ⟶ L) :
    IsIso ((Extension.localize C).map g) ↔ QuasiIso g := by
  refine ⟨fun h => ?_, Extension.inverts g⟩
  have : IsIso (DerivedCategory.Plus.ι.map ((Extension.localize C).map g)) := inferInstance
  exact (quasiIso_extendMap_iff g ComplexShape.embeddingUpNat).mp
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _
      (extendMap g ComplexShape.embeddingUpNat)).mp this)

end Homotopies

section Images
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (T : C ⥤ D) [T.Additive]

private def image_augmentation {X : C} {K : CochainComplex C ℕ}
    (i : (CochainComplex.single₀ C).obj X ⟶ K) :
    (CochainComplex.single₀ D).obj (T.obj X) ⟶ (T.mapHomologicalComplex _).obj K :=
  (singleMapHomologicalComplex T (.up ℕ) 0).inv.app X ≫ (T.mapHomologicalComplex _).map i

private theorem image_quasiIso {X : C} {K : CochainComplex C ℕ}
    [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (i : (CochainComplex.single₀ C).obj X ⟶ K) (hi : QuasiIso i) :
    QuasiIso (image_augmentation T i) := by
  have : QuasiIso ((T.mapHomologicalComplex _).map i) := inferInstance
  exact (quasiIso_iff_comp_left ((singleMapHomologicalComplex T (.up ℕ) 0).symm.app X).hom _).mpr
    this

private theorem image_square {X X' : C} (f : X ⟶ X') {K K' : CochainComplex C ℕ}
    (i : (CochainComplex.single₀ C).obj X ⟶ K) (i' : (CochainComplex.single₀ C).obj X' ⟶ K')
    (φ : K ⟶ K') (h : i ≫ φ = (CochainComplex.single₀ C).map f ≫ i') :
    image_augmentation T i ≫ (T.mapHomologicalComplex _).map φ =
      (CochainComplex.single₀ D).map (T.map f) ≫ image_augmentation T i' := by
  have n := (singleMapHomologicalComplex T (.up ℕ) 0).inv.naturality f
  dsimp only [image_augmentation]
  rw [Category.assoc, ← Functor.map_comp, h, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (T.mapHomologicalComplex _).map i') n.symm

end Images

section Strings

variable {B : Type u} [CommRing B] {J : Type u} [Category.{u} J] {V V' : J ⥤ ModuleCat.{u} B}

private def cobarMap (f : V ⟶ V') : cobar V ⟶ cobar V' :=
  (alternatingCofaceMapComplex _).map
    { app := fun a => coRepFam _ fun σ => f.app _
      naturality := fun a b θ => by
        refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
          cbObj_ext V' fun σ g => ?_))
        exact ConcreteCategory.congr_hom
          (f.naturality (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last a.len)))))) _ }

private theorem cobarMap_aug (f : V ⟶ V') :
    cobarι V ≫ cobarMap f = (CochainComplex.single₀ _).map f ≫ cobarι V' := by
  apply (CochainComplex.fromSingle₀Equiv _ _).injective
  apply Subtype.ext
  simp only [CochainComplex.fromSingle₀Equiv_apply_coe, comp_f, cobarι]
  change cbAug V ≫ (cobarMap f).f 0 = f ≫ cbAug V'
  refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
    cbObj_ext V' fun σ g => ?_))
  exact ConcreteCategory.congr_hom (f.naturality g) x

private theorem lim_cobarMap (f : V ⟶ V') :
    (lim.mapHomologicalComplex _).map (cobarMap f) ≫ (limCobarIso V').hom =
      (limCobarIso V).hom ≫ complexFunctor.map f := by
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => ?_)
  let h : cbObj V n ⟶ cbObj V' n := (cobarMap f).f n
  exact congrArg (cbEv V' σ (𝟙 (σ.obj 0)))
    (ConcreteCategory.congr_hom (limMap_π h (σ.obj 0)) x)

private theorem roos_iff (f : V ⟶ V') (I : InjectiveResolution V) (I' : InjectiveResolution V')
    (φ : I.cocomplex ⟶ I'.cocomplex)
    (h : I.ι ≫ φ = (CochainComplex.single₀ _).map f ≫ I'.ι) :
    QuasiIso (complexFunctor.map f) ↔ QuasiIso ((lim.mapHomologicalComplex _).map φ) := by
  have key {V : J ⥤ ModuleCat.{u} B} (I : InjectiveResolution V) :
      ∃ g : cobar V ⟶ I.cocomplex, cobarι V ≫ g = I.ι ∧
        QuasiIso ((lim.mapHomologicalComplex _).map g) := by
    obtain ⟨g, hg⟩ := CochainComplex.exists_desc_of_quasiIso (cobarι V) I.ι
    have : QuasiIso (cobarι V ≫ g) := hg.symm ▸ I.quasiIso
    have : QuasiIso g := quasiIso_of_comp_left (cobarι V) g
    have : QuasiIso (extendMap g ComplexShape.embeddingUpNat) :=
      (quasiIso_extendMap_iff _ _).mpr inferInstance
    exact ⟨g, hg, (quasiIso_mapHomologicalComplex_map_extendMap_iff lim
      ComplexShape.embeddingUpNat g).mp (lim_quasiIso _ (isZero_extend_X_neg _)
        (isZero_extend_X_neg _) (roAcyclic_extend_X _ (roAcyclic_cbObj V))
          (roAcyclic_extend_X _ fun n => roAcyclic_injective _))⟩
  obtain ⟨g, hg, hq⟩ := key I
  obtain ⟨g', hg', hq'⟩ := key I'
  obtain ⟨H⟩ := CochainComplex.nonempty_homotopy_of_precomp_quasiIso (cobarι V)
    (Homotopy.ofEq (show cobarι V ≫ g ≫ φ = cobarι V ≫ cobarMap f ≫ g' by
      rw [← Category.assoc, hg, h, ← Category.assoc, cobarMap_aug, Category.assoc, hg']))
  have H' := lim.mapHomotopy H
  rw [Functor.map_comp, Functor.map_comp] at H'
  have e1 := quasiIso_iff_comp_left ((lim.mapHomologicalComplex _).map g)
    ((lim.mapHomologicalComplex _).map φ)
  have e2 := quasiIso_iff_comp_right ((lim.mapHomologicalComplex _).map (cobarMap f))
    ((lim.mapHomologicalComplex _).map g')
  have e3 := quasiIso_iff_comp_right ((lim.mapHomologicalComplex _).map (cobarMap f))
    (limCobarIso V').hom
  have e4 := quasiIso_iff_comp_left (limCobarIso V).hom (complexFunctor.map f)
  rw [← e4, ← lim_cobarMap, e3, ← e2, ← e1]
  exact homotopy_iff H'.symm

end Strings

section Simplices
variable {V : Type*} [Category* V] [Abelian V] [HasLimitsOfShape SimplexCategory V]
  [HasCountableCoproducts V]
  [EnoughInjectives (SimplexCategory ⥤ V)] [(lim (J := SimplexCategory) (C := V)).Additive]

private theorem nat_iff {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (e : F ≅ G)
    {X Y : C} (f : X ⟶ Y) : IsIso (F.map f) ↔ IsIso (G.map f) :=
  NatIso.isIso_map_iff e f

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso in
private theorem simplex_iff {X X' : SimplexCategory ⥤ V} (f : X ⟶ X')
    {I I' : CochainComplex (SimplexCategory ⥤ V) ℕ}
    (hI : ∀ n, Injective (I.X n)) (hI' : ∀ n, Injective (I'.X n))
    (i : (CochainComplex.single₀ _).obj X ⟶ I) (i' : (CochainComplex.single₀ _).obj X' ⟶ I')
    (hi : QuasiIso i) (hi' : QuasiIso i') (φ : I ⟶ I')
    (h : i ≫ φ = (CochainComplex.single₀ _).map f ≫ i') :
    QuasiIso ((alternatingCofaceMapComplex V).map f) ↔
      QuasiIso ((lim.mapHomologicalComplex _).map φ) := by
  let W := lim (J := SimplexCategory) (C := V)
  obtain ⟨α⟩ := Alternating.comparison (V := V)
  let F := Extension.localize (SimplexCategory ⥤ V) ⋙ W.rightDerivedFunctorPlus
  have : IsIso (F.map i) := by
    have := Extension.inverts i hi
    exact W.rightDerivedFunctorPlus.map_isIso _
  have : IsIso (F.map i') := by
    have := Extension.inverts i' hi'
    exact W.rightDerivedFunctorPlus.map_isIso _
  have hu := Extension.unit_iso W I fun n => W.rightAcyclic_of_injective _
  have hu' := Extension.unit_iso W I' fun n => W.rightAcyclic_of_injective _
  rw [← localize_iff, ← localize_iff]
  refine (nat_iff α f).symm.trans ((nat_iff
    (Functor.isoWhiskerRight Extension.single W.rightDerivedFunctorPlus) f).trans ?_)
  have sq : F.map i ≫ F.map φ = F.map ((CochainComplex.single₀ _).map f) ≫ F.map i' := by
    rw [← F.map_comp, ← F.map_comp, h]
  have sq' := (Extension.unit W).naturality φ
  have e1 : IsIso (F.map ((CochainComplex.single₀ _).map f)) ↔ IsIso (F.map φ) := by
    rw [← isIso_comp_right_iff _ (F.map i'), ← sq, isIso_comp_left_iff]
  refine e1.trans ?_
  have e2 := isIso_comp_right_iff ((Extension.localize V).map ((W.mapHomologicalComplex _).map φ))
    ((Extension.unit W).app I')
  have e3 := isIso_comp_left_iff ((Extension.unit W).app I) (F.map φ)
  exact e3.symm.trans ((iff_of_eq (congrArg IsIso sq'.symm)).trans e2)

end Simplices

section Product
variable {A : Type u} [CommRing A] {C : Type u} [Category.{u} C]

private def projectΔ : ((C × SimplexCategory) ⥤ ModuleCat.{u} A) ⥤ C ⥤ ModuleCat.{u} A :=
  Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj lim

private instance projectΔAdd : (projectΔ (C := C) (A := A)).Additive where
  map_add {F G f g} := by
    refine NatTrans.ext (funext fun j => ?_)
    suffices lim.map (((Functor.curry.map f).app j) + ((Functor.curry.map g).app j)) =
        lim.map ((Functor.curry.map f).app j) + lim.map ((Functor.curry.map g).app j) from this
    refine limit.hom_ext fun r => ?_
    simp only [limit.map_π, Preadditive.add_comp, Preadditive.comp_add, NatTrans.app_add]

private theorem projectΔInjective (X : C × SimplexCategory ⥤ ModuleCat.{u} A) (hX : Injective X) :
    Injective (projectΔ.obj X) :=
  ((constLimAdj (J := SimplexCategory) (C := ModuleCat.{u} A)).whiskerRight C).map_injective _
    (Functor.currying.symm.functor.injective_obj X)

private def fubini : (lim (J := C × SimplexCategory) (C := ModuleCat.{u} A)) ≅
    projectΔ ⋙ lim :=
  NatIso.ofComponents (fun D => limitIsoLimitCurryCompLim D) (by
    intro D E f
    refine limit.hom_ext (fun L => limit.hom_ext (fun i => ?_))
    let g := Functor.whiskerRight (Functor.curry.map f) lim
    change ((lim.map f ≫ (limitIsoLimitCurryCompLim E).hom) ≫
        limit.π (Functor.curry.obj E ⋙ lim) L) ≫ _ =
      (((limitIsoLimitCurryCompLim D).hom ≫ lim.map g) ≫
        limit.π (Functor.curry.obj E ⋙ lim) L) ≫ _
    simp only [Category.assoc, limitIsoLimitCurryCompLim_hom_π_π, limit.map_π]
    change _ = _ ≫ _ ≫ lim.map ((Functor.curry.map f).app L) ≫ _
    rw [limit.map_π, limitIsoLimitCurryCompLim_hom_π_π_assoc]
    rfl)

private theorem eval_injectives (c : C) :
    ((evaluation C (SimplexCategory ⥤ ModuleCat.{u} A)).obj c).PreservesInjectiveObjects := by
  have : (evaluationLeftAdjoint (SimplexCategory ⥤ ModuleCat.{u} A) c).PreservesMonomorphisms := by
    constructor
    intro M M' g hg
    have (j : C) : Mono (((evaluationLeftAdjoint (SimplexCategory ⥤ ModuleCat.{u} A) c).map g).app j) := by
      let D := Discrete (c ⟶ j)
      let t := (Functor.const D).map g
      have : Mono t := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := D) (C := SimplexCategory ⥤ ModuleCat.{u} A)).map t))
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight _ c)

private theorem limit_additive :
    (lim (J := SimplexCategory) (C := ModuleCat.{u} A)).Additive where
  map_add {F G f g} := by
    refine limit.hom_ext fun r => ?_
    simp only [limit.map_π, Preadditive.add_comp, Preadditive.comp_add, NatTrans.app_add]

private theorem simplex_enough : EnoughInjectives (SimplexCategory ⥤ ModuleCat.{u} A) :=
  EnoughInjectives.of_equivalence
    (AsSmall.equiv.{0, 0, u} (C := SimplexCategory)).congrLeft.functor

/-- Restriction to the simplex direction over an object. -/
private def slice (c : C) : (C × SimplexCategory ⥤ ModuleCat.{u} A) ⥤
    SimplexCategory ⥤ ModuleCat.{u} A := Functor.curry ⋙ (evaluation _ _).obj c

private instance sliceAdd (c : C) : (slice (A := A) c).Additive where
  map_add := rfl

private theorem slice_injective (c : C) (X : C × SimplexCategory ⥤ ModuleCat.{u} A)
    (h : Injective X) : Injective ((slice c).obj X) := by
  have := eval_injectives (A := A) c
  exact ((evaluation C (SimplexCategory ⥤ ModuleCat.{u} A)).obj c).injective_obj_of_injective
    (Functor.currying.symm.functor.injective_obj X)

private theorem slice_exact (c : C) : PreservesFiniteLimits (slice (A := A) c) ∧
    PreservesFiniteColimits (slice (A := A) c) := by
  have : (Functor.curry : (C × SimplexCategory ⥤ ModuleCat.{u} A) ⥤ _).IsEquivalence :=
    inferInstanceAs Functor.currying.symm.functor.IsEquivalence
  constructor <;> (unfold slice; infer_instance)

/-- Quasi-isomorphisms on alternating complexes over every object of `C` give a
quasi-isomorphism on string cochains over the product. -/
theorem quasiIso_product {E E' : C × SimplexCategory ⥤ ModuleCat.{u} A} (f : E ⟶ E')
    (hf : ∀ c, QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{u} A)).map
      ((Functor.curry.map f).app c))) :
    QuasiIso (complexFunctor.map f) := by
  let I := injectiveResolution E
  let I' := injectiveResolution E'
  let φ := InjectiveResolution.desc f I' I
  have h : I.ι ≫ φ = (CochainComplex.single₀ _).map f ≫ I'.ι :=
    InjectiveResolution.desc_commutes f I' I
  rw [roos_iff f I I' φ h]
  let P := projectΔ (C := C) (A := A)
  let ψ := (P.mapHomologicalComplex (.up ℕ)).map φ
  have hψ : QuasiIso ψ := by
    have hs (c : C) : QuasiIso (((slice c ⋙ lim).mapHomologicalComplex (.up ℕ)).map φ) := by
      obtain ⟨_, _⟩ := slice_exact (A := A) c
      have := simplex_enough (A := A)
      have : (lim (J := SimplexCategory) (C := ModuleCat.{u} A)).Additive :=
        limit_additive
      exact (simplex_iff ((slice c).map f)
        (fun n => slice_injective c _ (I.injective n))
        (fun n => slice_injective c _ (I'.injective n))
        (image_augmentation (slice c) I.ι) (image_augmentation (slice c) I'.ι)
        (image_quasiIso _ _ I.quasiIso) (image_quasiIso _ _ I'.quasiIso) _
        (image_square (slice c) f _ _ φ h)).mp (hf c)
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    exact hs
  have hl : QuasiIso ((lim.mapHomologicalComplex _).map ψ) := by
    have : QuasiIso (extendMap ψ ComplexShape.embeddingUpNat) :=
      (quasiIso_extendMap_iff _ _).mpr hψ
    exact (quasiIso_mapHomologicalComplex_map_extendMap_iff lim
      ComplexShape.embeddingUpNat ψ).mp (lim_quasiIso _ (isZero_extend_X_neg _)
        (isZero_extend_X_neg _)
        (roAcyclic_extend_X _ fun n =>
          have := projectΔInjective (I.cocomplex.X n) (I.injective n)
          roAcyclic_injective (P.obj (I.cocomplex.X n)))
        (roAcyclic_extend_X _ fun n =>
          have := projectΔInjective (I'.cocomplex.X n) (I'.injective n)
          roAcyclic_injective (P.obj (I'.cocomplex.X n))))
  let e := NatIso.mapHomologicalComplex (fubini (C := C) (A := A)) (.up ℕ)
  have n := e.hom.naturality φ
  have e1 := quasiIso_iff_comp_right ((lim.mapHomologicalComplex _).map φ) (e.hom.app I'.cocomplex)
  rw [← e1]
  erw [n]
  have : QuasiIso (((P ⋙ lim).mapHomologicalComplex (.up ℕ)).map φ) := hl
  infer_instance

end Product

end Masullo.ADIV.FibreEval
