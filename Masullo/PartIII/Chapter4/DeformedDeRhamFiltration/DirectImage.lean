module

public import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration.Models
import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import StacksFrontier.CategoryTheory.Preadditive.Injective.GrothendieckFunctorial
import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianUnivLE
import StacksFrontier.CategoryTheory.Sites.Topos.LocalizationShriekExact

/-! Complete §III.4.2.4.3, p. 323. Étale restriction on the deformation site, derived direct image, and the h-power image and quotient sheaves. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open scoped TensorProduct

section HFiltration

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)

attribute [local instance] HasDerivedCategory.standard

section PushforwardHelpers

private theorem etaleSmoothBSubscheme_smooth (X : (smoothBSchemes H).FullSubcategory)
    (U : X.obj.left.Etale) :
    AlgebraicGeometry.Smooth (U.hom ≫ X.obj.hom) := by
  have hX : AlgebraicGeometry.Smooth X.obj.hom := X.property
  have hU : AlgebraicGeometry.Etale U.hom := U.prop
  have hUSm : AlgebraicGeometry.Smooth U.hom := SmoothOfRelativeDimension.smooth 0 U.hom
  exact MorphismProperty.comp_mem @AlgebraicGeometry.Smooth _ _ hUSm hX

/-- View an étale scheme `U → X` over a smooth `B`-scheme `X` as a smooth `B`-scheme. -/
def etaleSmoothBSubscheme (X : (smoothBSchemes H).FullSubcategory) (U : X.obj.left.Etale) :
    (smoothBSchemes H).FullSubcategory :=
  ⟨Over.mk (U.hom ≫ X.obj.hom), etaleSmoothBSubscheme_smooth X U⟩

private theorem etale_comp {A B C : Scheme.{0}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : AlgebraicGeometry.Etale f) (hg : AlgebraicGeometry.Etale g) :
    AlgebraicGeometry.Etale (f ≫ g) :=
  @AlgebraicGeometry.Etale.etale_comp A B f C g hf hg

private theorem etale_eqToHom {A B : Scheme.{0}} (h : A = B) :
    AlgebraicGeometry.Etale (eqToHom h) := by
  subst h
  exact (inferInstance : AlgebraicGeometry.Etale (𝟙 A))

private theorem deformationRestrictChart_gen (X : (smoothBSchemes H).FullSubcategory)
    (U : X.obj.left.Etale) (ch : DeformationChart (etaleSmoothBSubscheme X U)) :
    let Y' : X.obj.left.AffineEtale :=
      @Scheme.AffineEtale.mk X.obj.left ch.Y.left.unop (ch.Y.hom ≫ U.hom)
        (etale_comp ch.Y.prop U.prop)
    let U' : Finset Y'.left.unop := ch.U
    letI : Algebra (𝓞 H) Y'.left.unop :=
      (Scheme.Spec.preimage (Y'.hom ≫ X.obj.hom)).unop.hom.toAlgebra
    Algebra.adjoin (𝓞 H) (U' : Set Y'.left.unop) = ⊤ := by
  have hpre : (Scheme.Spec.preimage ((ch.Y.hom ≫ U.hom) ≫ X.obj.hom)).unop.hom =
      (Scheme.Spec.preimage (ch.Y.hom ≫ (etaleSmoothBSubscheme X U).obj.hom)).unop.hom :=
    congrArg (fun f ↦ (Scheme.Spec.preimage f).unop.hom) (Category.assoc _ _ _)
  exact Eq.mpr
    (congrArg (fun (f : 𝓞 H →+* ch.Y.left.unop) ↦
      letI : Algebra (𝓞 H) ch.Y.left.unop := f.toAlgebra
      Algebra.adjoin (𝓞 H) (ch.U : Set ch.Y.left.unop) = ⊤)
      hpre)
    ch.gen

/-- Chart transfer `DeformationChart U ⥤ DeformationChart X` for an étale scheme `U → X`. -/
def deformationRestrictChartFunctor (X : (smoothBSchemes H).FullSubcategory)
    (U : X.obj.left.Etale) :
    DeformationChart (etaleSmoothBSubscheme X U) ⥤ DeformationChart X where
  obj ch :=
    let Y' : X.obj.left.AffineEtale :=
      @Scheme.AffineEtale.mk X.obj.left ch.Y.left.unop (ch.Y.hom ≫ U.hom)
        (etale_comp ch.Y.prop U.prop)
    ⟨Y', ch.U, deformationRestrictChart_gen X U ch, ch.a, ch.r⟩
  map f :=
    ⟨MorphismProperty.CostructuredArrow.homMk f.y.left trivial
      ((Category.assoc (Scheme.Spec.map f.y.left) _ U.hom).symm.trans
        (congrArg (· ≫ U.hom) f.y.w)), f.genMap, f.θ, f.levelLE⟩
  map_id _ := DeformationChartHom.ext
    (MorphismProperty.Comma.Hom.ext rfl (Subsingleton.elim _ _)) rfl
  map_comp _ _ := DeformationChartHom.ext
    (MorphismProperty.Comma.Hom.ext rfl (Subsingleton.elim _ _)) rfl

section RestrictionData

private theorem restricted_chart_ker (X : (smoothBSchemes H).FullSubcategory)
    (U : X.obj.left.Etale) (ch : DeformationChart (etaleSmoothBSubscheme X U)) :
    deformationChartKer ((deformationRestrictChartFunctor X U).obj ch) = deformationChartKer ch := by
  exact congrArg (fun (v : Scheme.Spec.obj ch.Y.left ⟶ specB H) ↦
    letI : Algebra (𝓞 H) ch.Y.left.unop := (Scheme.Spec.preimage v).unop.hom.toAlgebra
    RingHom.ker (presentationMap H fun p : Fin (ch.a.len + 1) × ch.U ↦ p.2.val))
    (Category.assoc ch.Y.hom U.hom X.obj.hom)

private theorem restricted_arrow_data (X : (smoothBSchemes H).FullSubcategory)
    (U : X.obj.left.Etale) {a b : DeformationChart (etaleSmoothBSubscheme X U)} (f : a ⟶ b) :
    chartArrowData ((deformationRestrictChartFunctor X U).map f) = chartArrowData f := by
  exact congrArg₂ (fun K L ↦
    (⟨Fin (b.a.len + 1) × b.U, Fin (a.a.len + 1) × a.U, K, L, b.r.val, a.r.val,
      fun p ↦ (f.θ.toOrderHom p.1, ⟨f.y.left.unop.hom p.2.val, f.genMap p.2.val p.2.property⟩)⟩ :
      Σ i j : Type, Ideal (MvPolynomial i S) × Ideal (MvPolynomial j S) × ℕ × ℕ × (i → j)))
      (restricted_chart_ker X U b) (restricted_chart_ker X U a)

end RestrictionData

private theorem deformationRestrictChartRing_eq (X : (smoothBSchemes H).FullSubcategory)
    (U : X.obj.left.Etale) (ch : DeformationChart (etaleSmoothBSubscheme X U)) :
    deformationChartScheme M ((deformationRestrictChartFunctor X U).obj ch) =
      deformationChartScheme M ch :=
  congrArg Arrow.left (chartArrow_congr M _ _ (restricted_arrow_data X U (𝟙 ch)))

section RestrictionSquare

private theorem restriction_chart_square (X : (smoothBSchemes H).FullSubcategory)
    (U : X.obj.left.Etale) {a b : DeformationChart (etaleSmoothBSubscheme X U)} (f : a ⟶ b) :
    deformationChartSchemeMap M f ≫ eqToHom (deformationRestrictChartRing_eq M X U b).symm =
      eqToHom (deformationRestrictChartRing_eq M X U a).symm ≫
        deformationChartSchemeMap M ((deformationRestrictChartFunctor X U).map f) := by
  apply Arrow.mk_injective
  rw [Arrow.arrow_mk_comp_eqToHom, Arrow.arrow_mk_eqToHom_comp,
    ← chartArrow_congr M _ _ (restricted_arrow_data X U f)]

end RestrictionSquare

private theorem deformationRestrictFunctor_comm (X : (smoothBSchemes H).FullSubcategory)
    (U : X.obj.left.Etale) {o' o : DeformationSiteObj M (etaleSmoothBSubscheme X U)}
    (f : DeformationSiteHom M o' o) :
    f.schemeHom ≫ (o.etale.hom ≫ eqToHom (deformationRestrictChartRing_eq M X U o.chart).symm) =
      (o'.etale.hom ≫ eqToHom (deformationRestrictChartRing_eq M X U o'.chart).symm) ≫
        deformationChartSchemeMap M ((deformationRestrictChartFunctor X U).map f.chartHom) := by
  rw [← Category.assoc, f.comm, Category.assoc, Category.assoc]
  exact congrArg (o'.etale.hom ≫ ·) (restriction_chart_square M X U f.chartHom)

/-- Paper: Complete III.4.2.4.3, p. 323. Restriction functor `𝒮_G(U) ⥤ 𝒮_G(X)` for an étale
scheme `U → X`. -/
def deformationRestrictFunctor (X : (smoothBSchemes H).FullSubcategory)
    (U : X.obj.left.Etale) :
    DeformationSiteObj M (etaleSmoothBSubscheme X U) ⥤ DeformationSiteObj M X where
  obj o :=
    ⟨(deformationRestrictChartFunctor X U).obj o.chart,
      MorphismProperty.Over.mk ⊤
        (o.etale.hom ≫ eqToHom (deformationRestrictChartRing_eq M X U o.chart).symm)
        (etale_comp o.etale.prop
          (etale_eqToHom (deformationRestrictChartRing_eq M X U o.chart).symm))⟩
  map f :=
    ⟨(deformationRestrictChartFunctor X U).map f.chartHom, f.schemeHom,
      deformationRestrictFunctor_comm M X U f⟩
  map_id _ := DeformationSiteHom.ext ((deformationRestrictChartFunctor X U).map_id _) rfl
  map_comp f g :=
    DeformationSiteHom.ext ((deformationRestrictChartFunctor X U).map_comp f.chartHom g.chartHom) rfl

/-- Restriction to an étale object keeps the factorial level. -/
theorem deformationRestrictFunctor_level (X : (smoothBSchemes H).FullSubcategory)
    (U : X.obj.left.Etale) (o : DeformationSiteObj M (etaleSmoothBSubscheme X U)) :
    ((deformationRestrictFunctor M X U).obj o).chart.r = o.chart.r := by rfl

private def overEtale {X : (smoothBSchemes H).FullSubcategory}
    {U V : X.obj.left.Etale} (g : U ⟶ V) : (etaleSmoothBSubscheme X V).obj.left.Etale :=
  MorphismProperty.Over.mk ⊤ g.left (by
    have : Etale (g.left ≫ V.hom) := by rw [CategoryTheory.Over.w]; exact U.prop
    have : Etale V.hom := V.prop
    exact Etale.of_comp g.left V.hom)

private theorem overEtale_eq (X : (smoothBSchemes H).FullSubcategory)
    {U V : X.obj.left.Etale} (g : U ⟶ V) :
    etaleSmoothBSubscheme (etaleSmoothBSubscheme X V) (overEtale (X := X) g) =
      etaleSmoothBSubscheme X U := by
  have hw : g.left ≫ V.hom = U.hom := by rw [CategoryTheory.Over.w]
  apply ObjectProperty.FullSubcategory.ext
  exact congrArg Over.mk
    ((Category.assoc g.left V.hom X.obj.hom).symm.trans (congrArg (· ≫ X.obj.hom) hw))

private def alongEtale (X : (smoothBSchemes H).FullSubcategory)
    {U V : X.obj.left.Etale} (g : U ⟶ V) :
    DeformationSiteObj M (etaleSmoothBSubscheme X U) ⥤
      DeformationSiteObj M (etaleSmoothBSubscheme X V) :=
  (overEtale_eq X g) ▸
    deformationRestrictFunctor M (etaleSmoothBSubscheme X V) (overEtale (X := X) g)

section

-- Package the underlying data so that it can be compared across changes of base.
private def deformationSiteObjData {X : (smoothBSchemes H).FullSubcategory}
    (o : DeformationSiteObj M X) {Z : Scheme.{0}} (v : X.obj.left ⟶ Z) :
    (Σ R : CommRingCat.{0}ᵒᵖ, (Scheme.Spec.obj R ⟶ Z) × Finset R.unop) ×
      SimplexCategory × ℕ+ × Arrow Scheme.{0} :=
  (⟨o.chart.Y.left, o.chart.Y.hom ≫ v, o.chart.U⟩, o.chart.a, o.chart.r, Arrow.mk o.etale.hom)

private theorem deformationSiteObjData_injective (X : (smoothBSchemes H).FullSubcategory) :
    Function.Injective (fun o : DeformationSiteObj M X ↦ deformationSiteObjData M o (𝟙 X.obj.left)) := by
  intro o o' h
  rcases o with ⟨⟨⟨⟨R, ⟨⟨⟩⟩, y⟩, hy⟩, U, hU, a, r⟩, ⟨⟨W, ⟨⟨⟩⟩, t⟩, ht⟩⟩
  rcases o' with ⟨⟨⟨⟨R', ⟨⟨⟩⟩, y'⟩, hy'⟩, U', hU', a', r'⟩, ⟨⟨W', ⟨⟨⟩⟩, t'⟩, ht'⟩⟩
  simp only [deformationSiteObjData, Prod.mk.injEq, Sigma.mk.injEq] at h
  obtain ⟨⟨eR, hu⟩, ea, er, hW⟩ := h
  subst R' a' r'
  have hpair : (y ≫ 𝟙 X.obj.left, U) = (y' ≫ 𝟙 X.obj.left, U') := eq_of_heq hu
  have hyEq : y = y' :=
    (Category.comp_id y).symm.trans ((congrArg Prod.fst hpair).trans (Category.comp_id y'))
  have hUEq : U = U' := congrArg Prod.snd hpair
  subst y' U'
  have hWW' : W = W' := congrArg Arrow.left hW
  subst W'
  have htEq : t = t' := Arrow.mk_injective _ _ hW
  subst t'
  rfl

private theorem deformationRestrictFunctor_objData (X : (smoothBSchemes H).FullSubcategory)
    (U : X.obj.left.Etale) (o : DeformationSiteObj M (etaleSmoothBSubscheme X U))
    {Z : Scheme.{0}} (v : X.obj.left ⟶ Z) :
    deformationSiteObjData M ((deformationRestrictFunctor M X U).obj o) v =
      deformationSiteObjData M o (U.hom ≫ v) := by
  exact congrArg₂
    (fun (w : Scheme.Spec.obj o.chart.Y.left ⟶ Z) (t : Arrow Scheme.{0}) ↦
      ((⟨o.chart.Y.left, w, o.chart.U⟩ : Σ R : CommRingCat.{0}ᵒᵖ,
        (Scheme.Spec.obj R ⟶ Z) × Finset R.unop), o.chart.a, o.chart.r, t))
    (Category.assoc o.chart.Y.hom U.hom v)
    (Arrow.arrow_mk_comp_eqToHom o.etale.hom (deformationRestrictChartRing_eq M X U o.chart).symm)

private theorem alongEtale_objData (X : (smoothBSchemes H).FullSubcategory)
    {U V : X.obj.left.Etale} (g : U ⟶ V) (o : DeformationSiteObj M (etaleSmoothBSubscheme X U))
    {Z : Scheme.{0}} (v : V.left ⟶ Z) :
    deformationSiteObjData M ((alongEtale M X g).obj o) v =
      deformationSiteObjData M o (g.left ≫ v) := by
  have transport {A A' B : (smoothBSchemes H).FullSubcategory} (e : A = A')
      (J : DeformationSiteObj M A ⥤ DeformationSiteObj M B)
      (s : A.obj.left ⟶ Z) (s' : A'.obj.left ⟶ Z) (hs : s ≍ s') (t : B.obj.left ⟶ Z)
      (hJ : ∀ a, deformationSiteObjData M (J.obj a) t = deformationSiteObjData M a s) :
      ∀ a', deformationSiteObjData M ((e ▸ J).obj a') t = deformationSiteObjData M a' s' := by
    cases e
    cases eq_of_heq hs
    exact hJ
  exact transport (overEtale_eq X g)
    (deformationRestrictFunctor M (etaleSmoothBSubscheme X V) (overEtale g))
    ((overEtale g).hom ≫ v) (g.left ≫ v) HEq.rfl v
    (fun a ↦ deformationRestrictFunctor_objData M (etaleSmoothBSubscheme X V) (overEtale g) a v) o

private def deformationSiteHomData {X : (smoothBSchemes H).FullSubcategory}
    {o p : DeformationSiteObj M X} (f : o ⟶ p) :
    Arrow (CommRingCat.{0}ᵒᵖ) × Arrow SimplexCategory × Arrow Scheme.{0} :=
  (Arrow.mk f.chartHom.y.left, Arrow.mk f.chartHom.θ, Arrow.mk f.schemeHom)

private theorem deformationSiteHomData_heq {X : (smoothBSchemes H).FullSubcategory}
    {o o' p p' : DeformationSiteObj M X} {f : o ⟶ p} {f' : o' ⟶ p'}
    (ho : o = o') (hp : p = p') (h : deformationSiteHomData M f = deformationSiteHomData M f') :
    f ≍ f' := by
  subst o' p'
  apply heq_of_eq
  apply DeformationSiteHom.ext
  · apply DeformationChartHom.ext
    · exact MorphismProperty.Comma.Hom.ext
        (Arrow.mk_injective _ _ (congrArg Prod.fst h)) (Subsingleton.elim _ _)
    · exact Arrow.mk_injective _ _ (congrArg (fun d ↦ d.2.1) h)
  · exact Arrow.mk_injective _ _ (congrArg (fun d ↦ d.2.2) h)

private theorem deformationRestrictFunctor_homData (X : (smoothBSchemes H).FullSubcategory)
    (U : X.obj.left.Etale) {o p : DeformationSiteObj M (etaleSmoothBSubscheme X U)}
    (f : o ⟶ p) :
    deformationSiteHomData M ((deformationRestrictFunctor M X U).map f) =
      deformationSiteHomData M f := rfl

private theorem alongEtale_homData (X : (smoothBSchemes H).FullSubcategory)
    {U V : X.obj.left.Etale} (g : U ⟶ V) {o p : DeformationSiteObj M (etaleSmoothBSubscheme X U)}
    (f : o ⟶ p) :
    deformationSiteHomData M ((alongEtale M X g).map f) = deformationSiteHomData M f := by
  have transport {A A' B : (smoothBSchemes H).FullSubcategory} (e : A = A')
      (J : DeformationSiteObj M A ⥤ DeformationSiteObj M B)
      (hJ : ∀ {a b}, (f : a ⟶ b) →
        deformationSiteHomData M (J.map f) = deformationSiteHomData M f) :
      ∀ {a' b'}, (f : a' ⟶ b') →
        deformationSiteHomData M ((e ▸ J).map f) = deformationSiteHomData M f := by
    cases e
    exact hJ
  exact transport (overEtale_eq X g) _
    (deformationRestrictFunctor_homData M (etaleSmoothBSubscheme X V) (overEtale g)) f

private theorem alongEtale_id (X : (smoothBSchemes H).FullSubcategory) (U : X.obj.left.Etale) :
    alongEtale M X (𝟙 U) = 𝟭 _ := by
  have hObj (o : DeformationSiteObj M (etaleSmoothBSubscheme X U)) :
      (alongEtale M X (𝟙 U)).obj o = o := by
    apply deformationSiteObjData_injective M (etaleSmoothBSubscheme X U)
    exact (alongEtale_objData M X (𝟙 U) o (𝟙 U.left)).trans
      (congrArg (deformationSiteObjData M o) (Category.id_comp (𝟙 U.left)))
  refine CategoryTheory.Functor.hext hObj (fun o p f ↦ ?_)
  exact deformationSiteHomData_heq M (hObj o) (hObj p) (alongEtale_homData M X (𝟙 U) f)

private theorem alongEtale_comp (X : (smoothBSchemes H).FullSubcategory)
    {U V W : X.obj.left.Etale} (g : U ⟶ V) (h : V ⟶ W) :
    alongEtale M X (g ≫ h) = alongEtale M X g ⋙ alongEtale M X h := by
  have hObj (o : DeformationSiteObj M (etaleSmoothBSubscheme X U)) :
      (alongEtale M X (g ≫ h)).obj o = (alongEtale M X g ⋙ alongEtale M X h).obj o := by
    apply deformationSiteObjData_injective M (etaleSmoothBSubscheme X W)
    calc
      _ = deformationSiteObjData M o ((g ≫ h).left ≫ 𝟙 W.left) :=
        alongEtale_objData M X (g ≫ h) o (𝟙 W.left)
      _ = deformationSiteObjData M o (g.left ≫ h.left ≫ 𝟙 W.left) :=
        congrArg (deformationSiteObjData M o) (Category.assoc g.left h.left (𝟙 W.left))
      _ = deformationSiteObjData M ((alongEtale M X g).obj o) (h.left ≫ 𝟙 W.left) :=
        (alongEtale_objData M X g o (h.left ≫ 𝟙 W.left)).symm
      _ = _ := (alongEtale_objData M X h ((alongEtale M X g).obj o) (𝟙 W.left)).symm
  refine CategoryTheory.Functor.hext hObj (fun o p f ↦ ?_)
  apply deformationSiteHomData_heq M (hObj o) (hObj p)
  simp only [Functor.comp_map, alongEtale_homData]

end

private theorem restrict_comp (X : (smoothBSchemes H).FullSubcategory)
    {U V : X.obj.left.Etale} (g : U ⟶ V) :
    alongEtale M X g ⋙ deformationRestrictFunctor M X V =
      deformationRestrictFunctor M X U := by
  have hObj (o : DeformationSiteObj M (etaleSmoothBSubscheme X U)) :
      (alongEtale M X g ⋙ deformationRestrictFunctor M X V).obj o =
        (deformationRestrictFunctor M X U).obj o := by
    apply deformationSiteObjData_injective M X
    have hw : g.left ≫ V.hom = U.hom := by rw [Over.w]
    simp only [Functor.comp_obj, deformationRestrictFunctor_objData]
    refine (alongEtale_objData M X g o (V.hom ≫ 𝟙 X.obj.left)).trans ?_
    exact congrArg (deformationSiteObjData M o)
      ((Category.assoc g.left V.hom (𝟙 X.obj.left)).symm.trans
        (congrArg (· ≫ 𝟙 X.obj.left) hw))
  refine CategoryTheory.Functor.hext hObj (fun o p f ↦ ?_)
  apply deformationSiteHomData_heq M (hObj o) (hObj p)
  simp only [Functor.comp_map, deformationRestrictFunctor_homData, alongEtale_homData]

private def sectionsAlong {C D E A : Type*} [Category* C] [Category* D] [Category* E] [Category* A]
    [HasLimitsOfShape Cᵒᵖ A] [HasLimitsOfShape Dᵒᵖ A]
    (j : C ⥤ E) (k : D ⥤ E) (F : D ⥤ C) (hF : F ⋙ j = k) (P : Eᵒᵖ ⥤ A) :
    lim.obj (j.op ⋙ P) ⟶ lim.obj (k.op ⋙ P) :=
  limit.pre (j.op ⋙ P) F.op ≫
    lim.map (eqToHom ((Functor.assoc F.op j.op P).symm.trans
      (congrArg (fun G : Dᵒᵖ ⥤ Eᵒᵖ ↦ G ⋙ P) (congrArg Functor.op hF))))

section

private theorem sectionsAlong_rfl {C D E A : Type*}
    [Category* C] [Category* D] [Category* E] [Category* A]
    [HasLimitsOfShape Cᵒᵖ A] [HasLimitsOfShape Dᵒᵖ A]
    (j : C ⥤ E) (F : D ⥤ C) (P : Eᵒᵖ ⥤ A) :
    sectionsAlong j (F ⋙ j) F rfl P = limit.pre (j.op ⋙ P) F.op := by
  have h := (lim : (Dᵒᵖ ⥤ A) ⥤ A).map_id (F.op ⋙ j.op ⋙ P)
  exact (congrArg (limit.pre (j.op ⋙ P) F.op ≫ ·) h).trans (Category.comp_id _)

private theorem sectionsAlong_id {C E A : Type*} [Category* C] [Category* E] [Category* A]
    [HasLimitsOfShape Cᵒᵖ A] (j : C ⥤ E) (F : C ⥤ C) (h : F = 𝟭 C)
    (hF : F ⋙ j = j) (P : Eᵒᵖ ⥤ A) :
    sectionsAlong j j F hF P = 𝟙 _ := by
  subst F
  exact (sectionsAlong_rfl j (𝟭 C) P).trans
    ((limit.pre_id (j.op ⋙ P)).trans ((lim : (Cᵒᵖ ⥤ A) ⥤ A).map_id (j.op ⋙ P)))

private theorem sectionsAlong_comp {B C D E A : Type*}
    [Category* B] [Category* C] [Category* D] [Category* E] [Category* A]
    [HasLimitsOfShape Bᵒᵖ A] [HasLimitsOfShape Cᵒᵖ A] [HasLimitsOfShape Dᵒᵖ A]
    (j : C ⥤ E) (k : D ⥤ E) (l : B ⥤ E)
    (F : D ⥤ C) (G : B ⥤ D) (L : B ⥤ C) (hL : L = G ⋙ F)
    (hF : F ⋙ j = k) (hG : G ⋙ k = l) (h : L ⋙ j = l) (P : Eᵒᵖ ⥤ A) :
    sectionsAlong j l L h P = sectionsAlong j k F hF P ≫ sectionsAlong k l G hG P := by
  subst L k l
  calc
    _ = limit.pre (j.op ⋙ P) (G.op ⋙ F.op) := sectionsAlong_rfl j (G ⋙ F) P
    _ = limit.pre (j.op ⋙ P) F.op ≫ limit.pre (F.op ⋙ j.op ⋙ P) G.op :=
      (limit.pre_pre (j.op ⋙ P) F.op G.op).symm
    _ = _ := congrArg₂ (· ≫ ·) (sectionsAlong_rfl j F P).symm
      (sectionsAlong_rfl (F ⋙ j) G P).symm

private theorem sectionsAlong_naturality {C D E A : Type*}
    [Category* C] [Category* D] [Category* E] [Category* A]
    [HasLimitsOfShape Cᵒᵖ A] [HasLimitsOfShape Dᵒᵖ A]
    (j : C ⥤ E) (k : D ⥤ E) (F : D ⥤ C) (hF : F ⋙ j = k)
    {P Q : Eᵒᵖ ⥤ A} (η : P ⟶ Q) :
    sectionsAlong j k F hF P ≫ lim.map (Functor.whiskerLeft k.op η) =
      lim.map (Functor.whiskerLeft j.op η) ≫ sectionsAlong j k F hF Q := by
  subst k
  calc
    _ = limit.pre (j.op ⋙ P) F.op ≫ lim.map (Functor.whiskerLeft (F ⋙ j).op η) :=
      congrArg (· ≫ _) (sectionsAlong_rfl j F P)
    _ = lim.map (Functor.whiskerLeft j.op η) ≫ limit.pre (j.op ⋙ Q) F.op :=
      (limit.map_pre (Functor.whiskerLeft j.op η) F.op).symm
    _ = _ := congrArg (_ ≫ ·) (sectionsAlong_rfl j F Q).symm

end

private def deformationPushforwardDegMap (X : (smoothBSchemes H).FullSubcategory)
    (ℱ : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)))
    {U V : X.obj.left.Etaleᵒᵖ} (g : U ⟶ V) :
    lim.obj ((deformationRestrictFunctor M X U.unop).op ⋙ ℱ.obj) ⟶
      lim.obj ((deformationRestrictFunctor M X V.unop).op ⋙ ℱ.obj) :=
  sectionsAlong (deformationRestrictFunctor M X U.unop) (deformationRestrictFunctor M X V.unop)
    (alongEtale M X g.unop) (restrict_comp M X g.unop) ℱ.obj

private theorem deformationPushforwardDegPresheaf_id (X : (smoothBSchemes H).FullSubcategory)
    (ℱ : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)))
    (U : X.obj.left.Etaleᵒᵖ) :
    deformationPushforwardDegMap M X ℱ (𝟙 U) = 𝟙 _ := by
  exact sectionsAlong_id _ _ (alongEtale_id M X U.unop) _ ℱ.obj

private theorem deformationPushforwardDegPresheaf_comp (X : (smoothBSchemes H).FullSubcategory)
    (ℱ : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)))
    {U V W : X.obj.left.Etaleᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) :
    deformationPushforwardDegMap M X ℱ (f ≫ g) =
      deformationPushforwardDegMap M X ℱ f ≫ deformationPushforwardDegMap M X ℱ g := by
  exact sectionsAlong_comp _ _ _ _ _ _ (alongEtale_comp M X g.unop f.unop) _ _ _ ℱ.obj

private def deformationPushforwardDegPresheaf (X : (smoothBSchemes H).FullSubcategory)
    (ℱ : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))) :
    X.obj.left.Etaleᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} S) where
  obj U := lim.obj ((deformationRestrictFunctor M X U.unop).op ⋙ ℱ.obj)
  map g := deformationPushforwardDegMap M X ℱ g
  map_id U := deformationPushforwardDegPresheaf_id M X ℱ U
  map_comp f g := deformationPushforwardDegPresheaf_comp M X ℱ f g

private theorem deformationPushforwardFunctor_nat (X : (smoothBSchemes H).FullSubcategory)
    {ℱ 𝒢 : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))} (f : ℱ ⟶ 𝒢)
    {U V : X.obj.left.Etaleᵒᵖ} (g : U ⟶ V) :
    deformationPushforwardDegMap M X ℱ g ≫
        lim.map (Functor.whiskerLeft (deformationRestrictFunctor M X V.unop).op f.hom) =
      lim.map (Functor.whiskerLeft (deformationRestrictFunctor M X U.unop).op f.hom) ≫
        deformationPushforwardDegMap M X 𝒢 g :=
  sectionsAlong_naturality _ _ _ (restrict_comp M X g.unop) f.hom

private def deformationPushforwardPresheafHom (X : (smoothBSchemes H).FullSubcategory)
    {ℱ 𝒢 : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))} (f : ℱ ⟶ 𝒢) :
    deformationPushforwardDegPresheaf M X ℱ ⟶ deformationPushforwardDegPresheaf M X 𝒢 where
  app U := lim.map (Functor.whiskerLeft (deformationRestrictFunctor M X U.unop).op f.hom)
  naturality _ _ g := deformationPushforwardFunctor_nat M X f g

private theorem deformationPushforwardPresheafFunctor_id (X : (smoothBSchemes H).FullSubcategory)
    (ℱ : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))) :
    deformationPushforwardPresheafHom M X (𝟙 ℱ) = 𝟙 (deformationPushforwardDegPresheaf M X ℱ) := by
  apply NatTrans.ext
  funext U
  exact lim.map_id ((deformationRestrictFunctor M X U.unop).op ⋙ ℱ.obj)

private theorem deformationPushforwardPresheafFunctor_comp (X : (smoothBSchemes H).FullSubcategory)
    {ℱ 𝒢 ℋ : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))}
    (f : ℱ ⟶ 𝒢) (g : 𝒢 ⟶ ℋ) :
    deformationPushforwardPresheafHom M X (f ≫ g) =
      deformationPushforwardPresheafHom M X f ≫ deformationPushforwardPresheafHom M X g := by
  apply NatTrans.ext
  funext U
  exact lim.map_comp
    (Functor.whiskerLeft (deformationRestrictFunctor M X U.unop).op f.hom)
    (Functor.whiskerLeft (deformationRestrictFunctor M X U.unop).op g.hom)

private def deformationPushforwardPresheafFunctor (X : (smoothBSchemes H).FullSubcategory) :
    Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)) ⥤
      (X.obj.left.Etaleᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} S)) where
  obj ℱ := deformationPushforwardDegPresheaf M X ℱ
  map f := deformationPushforwardPresheafHom M X f
  map_id ℱ := deformationPushforwardPresheafFunctor_id M X ℱ
  map_comp f g := deformationPushforwardPresheafFunctor_comp M X f g

/-- Paper: Complete III.4.2.4.3, p. 323. Direct image is the étale sheafification of
`U ↦ Γ(𝒮_G(U), ℱ|_{𝒮_G(U)})`. For general coefficients the displayed section formula
requires sheafification. -/
def deformationPushforwardFunctor (X : (smoothBSchemes H).FullSubcategory) :
    Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)) ⥤
      Sheaf X.obj.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} S)) :=
  deformationPushforwardPresheafFunctor M X ⋙ presheafToSheaf X.obj.left.smallEtaleTopology _

section

private theorem deformationPushforwardPresheafFunctor_map_zero (X : (smoothBSchemes H).FullSubcategory)
    (ℱ 𝒢 : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))) :
    (deformationPushforwardPresheafFunctor M X).map (0 : ℱ ⟶ 𝒢) = 0 := by
  apply NatTrans.ext
  funext U
  exact lim.map_zero ((deformationRestrictFunctor M X U.unop).op ⋙ ℱ.obj)
    ((deformationRestrictFunctor M X U.unop).op ⋙ 𝒢.obj)

end

private theorem deformationPushforwardFunctor_map_zero (X : (smoothBSchemes H).FullSubcategory)
    (ℱ 𝒢 : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))) :
    (deformationPushforwardFunctor M X).map (0 : ℱ ⟶ 𝒢) = 0 := by
  simp only [deformationPushforwardFunctor, Functor.comp_map,
    deformationPushforwardPresheafFunctor_map_zero, Functor.map_zero]
  rfl

private instance instDeformationPushforwardZero (X : (smoothBSchemes H).FullSubcategory) :
    (deformationPushforwardFunctor M X).PreservesZeroMorphisms where
  map_zero ℱ 𝒢 := deformationPushforwardFunctor_map_zero M X ℱ 𝒢

end PushforwardHelpers

-- As in RamifiedCrystallineSite.Pushforward, work in the endofunctor
-- category before evaluating at any particular coefficient sheaf.
section DeformationResolutions

variable {C : Type*} [Category* C] [Abelian C]

-- In an evaluated resolution the two arrows agree with the constructed maps
-- by the differential and augmentation formulas.
private theorem resolutionExact_of_eq {L : ShortComplex C} (h : L.Exact)
    {f : L.X₁ ⟶ L.X₂} {g : L.X₂ ⟶ L.X₃} (hf : f = L.f) (hg : g = L.g) :
    (ShortComplex.mk f g (by rw [hf, hg, L.zero])).Exact := by
  subst f g
  exact h

-- Composing the cokernel sequence on the left by an epi and on the right
-- by a mono preserves exactness at its middle term.
private theorem resolutionExact {A B D E : C} (p : E ⟶ A) [Epi p]
    (i : A ⟶ B) (j : cokernel i ⟶ D) (hj : Mono j) :
    (ShortComplex.mk (p ≫ i) (cokernel.π i ≫ j)
      (by simp only [Category.assoc, cokernel.condition_assoc, zero_comp, comp_zero])).Exact := by
  let L := ShortComplex.mk (p ≫ i) (cokernel.π i) (by simp only [Category.assoc,
    cokernel.condition, comp_zero])
  let T := ShortComplex.mk (p ≫ i) (cokernel.π i ≫ j)
    (by simp only [Category.assoc, cokernel.condition_assoc, zero_comp, comp_zero])
  let a : L ⟶ ShortComplex.cokernelSequence i :=
    ⟨p, 𝟙 _, 𝟙 _, (Category.comp_id _).symm, (Category.id_comp _).trans (Category.comp_id _).symm⟩
  let b : L ⟶ T := ⟨𝟙 _, 𝟙 _, j,
    (Category.id_comp _).trans (Category.comp_id _).symm, Category.id_comp _⟩
  have : Epi a.τ₁ := ‹Epi p›
  have : IsIso a.τ₂ := inferInstanceAs (IsIso (𝟙 B))
  have : Mono a.τ₃ := inferInstanceAs (Mono (𝟙 (cokernel i)))
  have : Epi b.τ₁ := inferInstanceAs (Epi (𝟙 E))
  have : IsIso b.τ₂ := inferInstanceAs (IsIso (𝟙 B))
  have : Mono b.τ₃ := hj
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono b).mp
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).mpr (ShortComplex.cokernelSequence_exact i))

variable {J : C ⥤ C} (η : 𝟭 C ⟶ J)

-- Form successive cokernels in the functor category to retain naturality.
private def resolutionQuotient : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n + 1 => cokernel (Functor.whiskerLeft (resolutionQuotient n) η)

private def resolutionDifferential (n : ℕ) :
    resolutionQuotient η n ⋙ J ⟶ resolutionQuotient η (n + 1) ⋙ J :=
  cokernel.π (Functor.whiskerLeft (resolutionQuotient η n) η) ≫
    Functor.whiskerLeft (resolutionQuotient η (n + 1)) η

private theorem resolutionDifferential_sq (n : ℕ) :
    resolutionDifferential η n ≫ resolutionDifferential η (n + 1) = 0 := by
  let u := Functor.whiskerLeft (resolutionQuotient η n) η
  let v := Functor.whiskerLeft (resolutionQuotient η (n + 1)) η
  let w := Functor.whiskerLeft (resolutionQuotient η (n + 2)) η
  calc
    _ = cokernel.π u ≫ (v ≫ cokernel.π v ≫ w) := Category.assoc _ _ _
    _ = cokernel.π u ≫ (0 ≫ w) :=
      congrArg (cokernel.π u ≫ ·) (cokernel.condition_assoc v w)
    _ = 0 := (congrArg (cokernel.π u ≫ ·) zero_comp).trans comp_zero

private def resolutionOfEmbedding : CochainComplex (C ⥤ C) ℕ :=
  CochainComplex.of (fun n ↦ resolutionQuotient η n ⋙ J) (resolutionDifferential η)
    (resolutionDifferential_sq η)

private theorem resolutionOfEmbedding_d (n : ℕ) :
    (resolutionOfEmbedding η).d n (n + 1) = resolutionDifferential η n :=
  CochainComplex.of_d (fun k ↦ resolutionQuotient η k ⋙ J) (resolutionDifferential η) n

private theorem exists_resolutionAugmentation :
    ∃ ι : CochainComplex.single₀ C ⟶ (resolutionOfEmbedding η).asFunctor,
      ∀ A : C, (ι.app A).f 0 = η.app A := by
  let ι : CochainComplex.single₀ C ⟶ (resolutionOfEmbedding η).asFunctor :=
    { app A := (CochainComplex.fromSingle₀Equiv _ A).symm ⟨η.app A, by
        refine (congrArg (η.app A ≫ ·) (congr_app (resolutionOfEmbedding_d η 0) A)).trans ?_
        exact congr_app ((cokernel.condition_assoc
          (Functor.whiskerLeft (resolutionQuotient η 0) η)
          (Functor.whiskerLeft (resolutionQuotient η 1) η)).trans zero_comp) A⟩
      naturality A B f := by
        apply (CochainComplex.fromSingle₀Equiv _ A).injective
        apply Subtype.ext
        simp only [CochainComplex.fromSingle₀Equiv_apply_coe, HomologicalComplex.comp_f,
          CochainComplex.single₀_map_f_zero]
        exact (congrArg (f ≫ ·) (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
          (C := (resolutionOfEmbedding η).asFunctor.obj B) (η.app B) _)).trans
          ((η.naturality f).trans (congrArg (· ≫ J.map f)
            (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
              (C := (resolutionOfEmbedding η).asFunctor.obj A) (η.app A) _).symm)) }
  exact ⟨ι, fun _ ↦ CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _⟩

private theorem resolutionAugmentation_quasiIso (hmono : ∀ A : C, Mono (η.app A))
    (ι : CochainComplex.single₀ C ⟶ (resolutionOfEmbedding η).asFunctor)
    (hι : ∀ A : C, (ι.app A).f 0 = η.app A) (A : C) : QuasiIso (ι.app A) := by
  have hmonos (n : ℕ) : Mono (Functor.whiskerLeft (resolutionQuotient η n) η) := by
    have (B : C) : Mono ((Functor.whiskerLeft (resolutionQuotient η n) η).app B) :=
      hmono ((resolutionQuotient η n).obj B)
    exact NatTrans.mono_of_mono_app _
  let K := (resolutionOfEmbedding η).asFunctor.obj A
  have hd (n : ℕ) : K.d n (n + 1) = (resolutionDifferential η n).app A :=
    congr_app (resolutionOfEmbedding_d η n) A
  have hzero := hι A
  let E := (CategoryTheory.evaluation C C).obj A
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · constructor
      · have hex := (resolutionExact (𝟙 (𝟭 C)) (Functor.whiskerLeft (resolutionQuotient η 0) η)
          (Functor.whiskerLeft (resolutionQuotient η 1) η) (hmonos 1)).map E
        have hfirst := congr_app (Category.id_comp (Functor.whiskerLeft
          (resolutionQuotient η 0) η)) A
        exact resolutionExact_of_eq hex (hzero.trans hfirst.symm) (hd 0)
      · exact (congrArg (fun f ↦ Mono f) hzero).mpr (hmono A)
    all_goals rfl
  | succ n =>
    apply (quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj A n)).mpr
    rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
    have hex := (resolutionExact
      (cokernel.π (Functor.whiskerLeft (resolutionQuotient η n) η))
      (Functor.whiskerLeft (resolutionQuotient η (n + 1)) η)
      (Functor.whiskerLeft (resolutionQuotient η (n + 2)) η) (hmonos (n + 2))).map E
    exact resolutionExact_of_eq hex (hd n) (hd (n + 1))

end DeformationResolutions

/-- Paper: Complete III.4.2.4.3, p. 323. A single functorial resolution can be used
for the coefficient sheaves and all maps between them. -/
theorem exists_deformationResolutions (X : (smoothBSchemes H).FullSubcategory) :
    Nonempty (Resolutions (Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)))) := by
  let A := ModuleCat.{1} (ULift.{1} S)
  let C := Sheaf (deformationSiteTopology M X) A
  have : HasCoproducts.{0} A := hasCoproducts_shrink.{0, 1}
  have : IsGrothendieckAbelian.{1} C :=
    Sheaf.isGrothendieckAbelian_of_small (deformationSiteTopology M X) A
  let η := Stacks.Injectives.FunctorialEmbedding.unit.{1} C
  obtain ⟨ι, hι⟩ := exists_resolutionAugmentation η
  refine ⟨⟨(resolutionOfEmbedding η).asFunctor, ι,
    resolutionAugmentation_quasiIso η (Stacks.Injectives.FunctorialEmbedding.mono_unit_app C)
      ι hι, fun B n ↦ ?_⟩⟩
  exact Stacks.Injectives.FunctorialEmbedding.injective_embedding_obj.{1}
    C ((resolutionQuotient η n).obj B)

section LiftProjection

-- Over each object, the discrete category of lifts is final in the
-- comma category computing the pointwise left Kan extension.
open _root_.Stacks.Sites.LocalizationShriek

private theorem liftProjection_injective {D : Type 1} [Category.{0} D] (P : Dᵒᵖ ⥤ Type)
    {A : Type 2} [Category.{1} A] [Abelian A] [HasCoproducts.{0} A] [AB4OfSize.{0} A]
    (I : Dᵒᵖ ⥤ A) (hi : Injective I) :
    Injective ((CostructuredArrow.proj yoneda P).op ⋙ I) := by
  let j := (CostructuredArrow.proj yoneda P).op
  have (d : Dᵒᵖ) : HasColimitsOfShape (CostructuredArrow j d) A :=
    Functor.Final.hasColimitsOfShape_of_final (Fiber.functor P d)
  have (Q : (CostructuredArrow yoneda P)ᵒᵖ ⥤ A) : j.HasPointwiseLeftKanExtension Q :=
    fun _ ↦ inferInstance
  have : PreservesFiniteLimits (j.lan :
      ((CostructuredArrow yoneda P)ᵒᵖ ⥤ A) ⥤ (Dᵒᵖ ⥤ A)) := by
    apply preservesFiniteLimits_of_evaluation
    intro d
    have : HasExactColimitsOfShape (CostructuredArrow j d) A :=
      hasExactColimitsOfShape_of_final A (Fiber.functor P d)
    have : PreservesFiniteLimits (colim (J := CostructuredArrow j d) (C := A)) :=
      HasExactColimitsOfShape.preservesFiniteLimits
    exact preservesFiniteLimits_of_natIso (lanCompEvaluationIsoColim (E := A) j d).symm
  exact (j.lanAdjunction A).map_injective I hi

private theorem injective_on_lifts {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (P : Dᵒᵖ ⥤ Type) (E : C ⥤ CostructuredArrow yoneda P) [E.IsEquivalence]
    {A : Type 2} [Category.{1} A] [Abelian A] [HasCoproducts.{0} A] [AB4OfSize.{0} A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [HasSheafify K A] [HasSheafify J A]
    (hc : J ≤ E.inducedTopology (Stacks.Topos.Localized.topology P K))
    (I : Sheaf K A) (hi : Injective I) :
    ∃ h : Presheaf.IsSheaf J (E.op ⋙ (CostructuredArrow.proj yoneda P).op ⋙ I.obj),
      Injective (⟨_, h⟩ : Sheaf J A) := by
  have := Functor.le_inducedTopology_iff.mp hc
  have h := (CostructuredArrow.proj yoneda P).op_comp_isSheaf
    (Stacks.Topos.Localized.topology P K) K I
  refine ⟨E.op_comp_isSheaf_of_isSheaf J _ _ h, ?_⟩
  apply (sheafToPresheaf J A).injective_of_map_injective
  have hI : Injective I.obj := (sheafificationAdjunction K A).map_injective I hi
  exact ((Functor.whiskeringLeft _ _ A).obj E.op).injective_obj_of_injective
    (liftProjection_injective P I.obj hI)

end LiftProjection

section DeformationLifts

variable (X : (smoothBSchemes H).FullSubcategory) (U : X.obj.left.Etale)

-- The choice of a lift to U depends only on the affine chart Y.
private def deformationLifts : (DeformationSiteObj M X)ᵒᵖ ⥤ Type where
  obj o := {v : Scheme.Spec.obj o.unop.chart.Y.left ⟶ U.left // v ≫ U.hom = o.unop.chart.Y.hom}
  map f := TypeCat.ofHom fun v ↦ ⟨Scheme.Spec.map f.unop.chartHom.y.left ≫ v.val, by
    rw [Category.assoc, v.property]
    exact f.unop.chartHom.y.w⟩
  map_id o := by
    apply ConcreteCategory.hom_ext
    intro v
    apply Subtype.ext
    exact (congrArg (· ≫ v.val) (Scheme.Spec.map_id o.unop.chart.Y.left)).trans
      (Category.id_comp _)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro v
    apply Subtype.ext
    exact (congrArg (· ≫ v.val)
      (Scheme.Spec.map_comp g.unop.chartHom.y.left f.unop.chartHom.y.left)).trans
        (Category.assoc _ _ _)

private def markedChart (ch : DeformationChart X) (v : Scheme.Spec.obj ch.Y.left ⟶ U.left)
    (hv : v ≫ U.hom = ch.Y.hom) (W : (deformationChartScheme M ch).Etale) :
    CostructuredArrow yoneda (deformationLifts M X U) :=
  CostructuredArrow.mk (Y := (⟨ch, W⟩ : DeformationSiteObj M X))
    (yonedaEquiv.symm ⟨v, hv⟩)

private def markDeformationLift :
    DeformationSiteObj M (etaleSmoothBSubscheme X U) ⥤
      CostructuredArrow yoneda (deformationLifts M X U) where
  obj o := markedChart M X U ((deformationRestrictChartFunctor X U).obj o.chart)
    o.chart.Y.hom rfl ((deformationRestrictFunctor M X U).obj o).etale
  map f := CostructuredArrow.homMk ((deformationRestrictFunctor M X U).map f) (by
    exact (yonedaEquiv_symm_naturality_left _ (deformationLifts M X U) _).trans
      (congrArg yonedaEquiv.symm (Subtype.ext f.chartHom.y.w)))
  map_id o := CostructuredArrow.hom_ext _ _ ((deformationRestrictFunctor M X U).map_id o)
  map_comp f g := CostructuredArrow.hom_ext _ _ ((deformationRestrictFunctor M X U).map_comp f g)

private theorem liftedChart_gen (R : CommRingCat.{0}ᵒᵖ) (v : Scheme.Spec.obj R ⟶ U.left)
    (V : Finset R.unop)
    (h : letI : Algebra (𝓞 H) R.unop :=
           (Scheme.Spec.preimage ((v ≫ U.hom) ≫ X.obj.hom)).unop.hom.toAlgebra
         Algebra.adjoin (𝓞 H) (V : Set R.unop) = ⊤) :
    letI : Algebra (𝓞 H) R.unop :=
      (Scheme.Spec.preimage (v ≫ (etaleSmoothBSubscheme X U).obj.hom)).unop.hom.toAlgebra
    Algebra.adjoin (𝓞 H) (V : Set R.unop) = ⊤ :=
  Eq.mp (congrArg (fun (w : Scheme.Spec.obj R ⟶ specB H) ↦
    letI : Algebra (𝓞 H) R.unop := (Scheme.Spec.preimage w).unop.hom.toAlgebra
    Algebra.adjoin (𝓞 H) (V : Set R.unop) = ⊤) (Category.assoc v U.hom X.obj.hom)) h

private theorem markedChart_in_range (ch : DeformationChart (etaleSmoothBSubscheme X U))
    (W : (deformationChartScheme M ((deformationRestrictChartFunctor X U).obj ch)).Etale) :
    markedChart M X U ((deformationRestrictChartFunctor X U).obj ch) ch.Y.hom rfl W ∈
      Set.range (markDeformationLift M X U).obj := by
  let e := deformationRestrictChartRing_eq M X U ch
  let W' : (deformationChartScheme M ch).Etale :=
    MorphismProperty.Over.mk ⊤ (W.hom ≫ eqToHom e) (etale_comp W.prop (etale_eqToHom e))
  let o : DeformationSiteObj M (etaleSmoothBSubscheme X U) := ⟨ch, W'⟩
  refine ⟨o, congrArg (markedChart M X U ((deformationRestrictChartFunctor X U).obj ch)
    ch.Y.hom rfl) ?_⟩
  have h : (W.hom ≫ eqToHom e) ≫ eqToHom e.symm = W.hom := by
    rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact congrArg (fun p : {p : W.left ⟶ _ // AlgebraicGeometry.Etale p} ↦
      MorphismProperty.Over.mk ⊤ p.val p.property)
    (Subtype.ext (a1 := ⟨_, etale_comp W'.prop (etale_eqToHom e.symm)⟩)
      (a2 := ⟨_, W.prop⟩) h)

private theorem markDeformationLift_surjective :
    Function.Surjective (markDeformationLift M X U).obj := by
  intro Z
  obtain ⟨o, f, rfl⟩ := Z.mk_surjective
  obtain ⟨t, rfl⟩ := (yonedaEquiv (X := o) (F := deformationLifts M X U)).symm.surjective f
  rcases o with ⟨⟨⟨⟨R, ⟨⟨⟩⟩, y⟩, hy⟩, V, hV, a, r⟩, W⟩
  obtain ⟨v, hv⟩ := t
  change Scheme.Spec.obj R ⟶ U.left at v
  have he : v ≫ U.hom = y := hv
  subst y
  have : AlgebraicGeometry.Etale (v ≫ U.hom) := hy
  have : AlgebraicGeometry.Etale U.hom := U.prop
  let ch : DeformationChart (etaleSmoothBSubscheme X U) :=
    ⟨@Scheme.AffineEtale.mk U.left R.unop v (AlgebraicGeometry.Etale.of_comp v U.hom),
      V, liftedChart_gen X U R v V hV, a, r⟩
  exact markedChart_in_range M X U ch W

private theorem cancel_chart_square {A B C D C' D' : Scheme.{0}}
    (w : A ⟶ B) (i : A ⟶ C) (j : B ⟶ D) (k : C ⟶ D) (l : C' ⟶ D')
    (x : C ⟶ C') (e : D = D') (h : k ≫ eqToHom e = x ≫ l)
    (hc : w ≫ j ≫ eqToHom e = (i ≫ x) ≫ l) : w ≫ j = i ≫ k := by
  apply (cancel_mono (eqToHom e)).mp
  rw [Category.assoc w, hc, Category.assoc i x, Category.assoc i k, h]

private theorem restriction_reflects_square
    {a b : DeformationSiteObj M (etaleSmoothBSubscheme X U)}
    (f : (deformationRestrictFunctor M X U).obj a ⟶ (deformationRestrictFunctor M X U).obj b)
    (g : a.chart ⟶ b.chart) (hg : (deformationRestrictChartFunctor X U).map g = f.chartHom) :
    f.schemeHom ≫ b.etale.hom = a.etale.hom ≫ deformationChartSchemeMap M g := by
  let e := eqToHom (deformationRestrictChartRing_eq M X U a.chart).symm
  let e' := eqToHom (deformationRestrictChartRing_eq M X U b.chart).symm
  have h : deformationChartSchemeMap M g ≫ e' = e ≫ deformationChartSchemeMap M f.chartHom :=
    (restriction_chart_square M X U g).trans
      (congrArg (fun k ↦ e ≫ deformationChartSchemeMap M k) hg)
  exact cancel_chart_square f.schemeHom a.etale.hom b.etale.hom (deformationChartSchemeMap M g)
    (deformationChartSchemeMap M f.chartHom) e
    (deformationRestrictChartRing_eq M X U b.chart).symm h f.comm

private theorem markDeformationLift_full :
    (markDeformationLift M X U).Full := by
  constructor
  intro a b f
  let p : (deformationRestrictFunctor M X U).obj a ⟶
      (deformationRestrictFunctor M X U).obj b := f.left
  have hw : Scheme.Spec.map p.chartHom.y.left ≫ b.chart.Y.hom = a.chart.Y.hom := by
    have h := (yonedaEquiv_symm_naturality_left p (deformationLifts M X U)
      ⟨b.chart.Y.hom, rfl⟩).symm.trans (CostructuredArrow.w f)
    exact congrArg Subtype.val (yonedaEquiv.symm.injective h)
  let g : a.chart ⟶ b.chart :=
    ⟨MorphismProperty.CostructuredArrow.homMk p.chartHom.y.left trivial hw,
      p.chartHom.genMap, p.chartHom.θ, p.chartHom.levelLE⟩
  have hg : (deformationRestrictChartFunctor X U).map g = p.chartHom :=
    DeformationChartHom.ext (MorphismProperty.Comma.Hom.ext rfl (Subsingleton.elim _ _)) rfl
  exact ⟨⟨g, p.schemeHom, restriction_reflects_square M X U p g hg⟩,
    CostructuredArrow.hom_ext _ _ (DeformationSiteHom.ext hg rfl)⟩

private theorem markDeformationLift_equivalence :
    (markDeformationLift M X U).IsEquivalence where
  faithful := by
    constructor
    intro a b f g h
    have e : (deformationRestrictFunctor M X U).map f = (deformationRestrictFunctor M X U).map g :=
      congrArg (fun k ↦ k.left) h
    exact DeformationSiteHom.ext (DeformationChartHom.ext
      (MorphismProperty.Comma.Hom.ext (congrArg (fun k ↦ k.chartHom.y.left) e)
        (Subsingleton.elim _ _)) (congrArg (fun k ↦ k.chartHom.θ) e))
      (congrArg (fun k ↦ k.schemeHom) e)
  full := markDeformationLift_full M X U
  essSurj := Functor.essSurj_of_surj (markDeformationLift_surjective M X U)

private theorem restrict_deformation_cover
    (o : DeformationSiteObj M (etaleSmoothBSubscheme X U)) (s : Sieve o)
    (hs : ContainsDeformationCover M o s) :
    ContainsDeformationCover M ((deformationRestrictFunctor M X U).obj o)
      (s.functorPushforward (deformationRestrictFunctor M X U)) := by
  intro x
  obtain ⟨W, f, hf, he, ht, hx⟩ := hs x
  let a : DeformationSiteObj M (etaleSmoothBSubscheme X U) := ⟨o.chart, W⟩
  let j := deformationRestrictFunctor M X U
  refine ⟨(j.obj a).etale, j.map (f : a ⟶ o), Sieve.image_mem_functorPushforward j s hf,
    ?_, ht, hx⟩
  exact (congrArg (deformationRestrictChartFunctor X U).map he).trans
    ((deformationRestrictChartFunctor X U).map_id _)

private theorem markDeformationLift_continuous :
    deformationSiteTopology M (etaleSmoothBSubscheme X U) ≤
      (markDeformationLift M X U).inducedTopology
        (Stacks.Topos.Localized.topology (deformationLifts M X U) (deformationSiteTopology M X)) := by
  have := markDeformationLift_equivalence M X U
  apply sInf_le
  intro o s hs
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense,
    Stacks.Topos.Localized.mem_topology_iff, ← Sieve.functorPushforward_comp]
  apply (GrothendieckTopology.mem_sInf _ _).mpr
  intro J hJ
  exact hJ _ _ (restrict_deformation_cover M X U o s hs)

end DeformationLifts

/-- Paper: Complete III.4.2.4.3, p. 323. Restriction to a small étale chart takes an
injective deformation-site sheaf to an injective sheaf there. -/
theorem deformationRestrict_preserves_injective (X : (smoothBSchemes H).FullSubcategory)
    (U : X.obj.left.Etale)
    (I : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)))
    (_ : Injective I) :
    ∃ h : Presheaf.IsSheaf (deformationSiteTopology M (etaleSmoothBSubscheme X U))
        ((deformationRestrictFunctor M X U).op ⋙ I.obj),
      Injective (⟨_, h⟩ : Sheaf (deformationSiteTopology M (etaleSmoothBSubscheme X U))
        (ModuleCat.{1} (ULift.{1} S))) := by
  let A := ModuleCat.{1} (ULift.{1} S)
  have : HasCoproducts.{0} A := hasCoproducts_shrink.{0, 1}
  have : AB4OfSize.{0} A := AB4OfSize_shrink.{0, 1} A
  have := markDeformationLift_equivalence M X U
  exact injective_on_lifts (deformationLifts M X U) (markDeformationLift M X U)
    (deformationSiteTopology M (etaleSmoothBSubscheme X U)) (deformationSiteTopology M X)
    (markDeformationLift_continuous M X U) I (by assumption)

/-- Paper: Complete III.4.2.4.3, p. 323. The cochain functor computing `Rν_*` by
sheafifying restricted sections of a functorial injective resolution. -/
def deformationPushforwardComplexFunctor (X : (smoothBSchemes H).FullSubcategory) :
    Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)) ⥤
      CochainComplex (Sheaf X.obj.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} S))) ℤ :=
  (exists_deformationResolutions M X).some.I ⋙
    (deformationPushforwardFunctor M X).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
    ComplexShape.embeddingUpNat.extendFunctor _

/-- Paper: Complete III.4.2.4.3, p. 323. The derived direct image complex of a
deformation-site sheaf. -/
def deformationPushforwardComplex (X : (smoothBSchemes H).FullSubcategory)
    (ℳ : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))) :
    CochainComplex (Sheaf X.obj.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} S))) ℤ :=
  (deformationPushforwardComplexFunctor M X).obj ℳ

/-- Paper: Complete III.4.2.4.3, p. 323. The map of derived direct image complexes
induced by a map of deformation-site sheaves. -/
def deformationPushforwardMap (X : (smoothBSchemes H).FullSubcategory)
    {ℳ 𝒩 : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))} (f : ℳ ⟶ 𝒩) :
    deformationPushforwardComplex M X ℳ ⟶ deformationPushforwardComplex M X 𝒩 :=
  (deformationPushforwardComplexFunctor M X).map f

/-- Paper: Complete III.4.2.4.3, (III.4.2.4.6), p. 323. The subsheaf `ℱ^m 𝒪 = h^m 𝒪` of the
structure sheaf on `𝒮_G(X)`, defined as the image of multiplication by `h^m`. -/
@[expose] def hPowerSubsheaf (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)) :=
  Limits.image
    ((ULift.up (PowerSeries.X ^ m : S)) • 𝟙 (deformationStructureSheaf M X))

/-- Paper: Complete III.4.2.4.3, (III.4.2.4.6), p. 323. Canonical inclusion `h^{m+1} 𝒪 ↪ h^m 𝒪`
between consecutive steps of the `h`-power filtration on `𝒪`. -/
def hPowerSubsheafStep (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    hPowerSubsheaf M X (m + 1) ⟶ hPowerSubsheaf M X m :=
  Limits.image.map
    (Arrow.homMk
      (f := Arrow.mk ((ULift.up (PowerSeries.X ^ (m + 1) : S)) • 𝟙 (deformationStructureSheaf M X)))
      (g := Arrow.mk ((ULift.up (PowerSeries.X ^ m : S)) • 𝟙 (deformationStructureSheaf M X)))
      ((ULift.up (PowerSeries.X : S)) • 𝟙 (deformationStructureSheaf M X))
      (𝟙 (deformationStructureSheaf M X)) (by
        simp only [Arrow.mk_hom, Linear.smul_comp, Linear.comp_smul, smul_smul]
        congr 1))

/-- Paper: Complete III.4.2.4.3, Proposition III.4.2.4.4, p. 324. Multiplication-by-`h^m` map
`h^0 𝒪 ⟶ h^m 𝒪` on `𝒮_G(X)`. -/
def hPowerSubsheafFromZero (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    hPowerSubsheaf M X 0 ⟶ hPowerSubsheaf M X m :=
  Limits.image.map
    (Arrow.homMk
      (f := Arrow.mk ((ULift.up (PowerSeries.X ^ 0 : S)) • 𝟙 (deformationStructureSheaf M X)))
      (g := Arrow.mk ((ULift.up (PowerSeries.X ^ m : S)) • 𝟙 (deformationStructureSheaf M X)))
      (𝟙 (deformationStructureSheaf M X))
      ((ULift.up (PowerSeries.X ^ m : S)) • 𝟙 (deformationStructureSheaf M X)) (by
        simp only [Arrow.mk_hom, Linear.comp_smul, Linear.smul_comp, smul_smul]
        congr 1
        apply ULift.ext
        dsimp only [ULift.mul_down]
        ring))

/-- Paper: Complete III.4.2.4.3, Proposition III.4.2.4.4, p. 324. Multiplication-by-`h` morphism
`h^m 𝒪 ⟶ h^{m+1} 𝒪` on `𝒮_G(X)`. -/
def hPowerSubsheafMulH (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    hPowerSubsheaf M X m ⟶ hPowerSubsheaf M X (m + 1) :=
  Limits.image.map
    (Arrow.homMk
      (f := Arrow.mk ((ULift.up (PowerSeries.X ^ m : S)) • 𝟙 (deformationStructureSheaf M X)))
      (g := Arrow.mk ((ULift.up (PowerSeries.X ^ (m + 1) : S)) • 𝟙 (deformationStructureSheaf M X)))
      (𝟙 (deformationStructureSheaf M X))
      ((ULift.up (PowerSeries.X : S)) • 𝟙 (deformationStructureSheaf M X)) (by
        simp only [Arrow.mk_hom, Linear.comp_smul, Linear.smul_comp, smul_smul]
        congr 1
        apply ULift.ext
        dsimp only [ULift.mul_down]
        ring))

/-- Paper: Complete III.4.2.4.3, (III.4.2.4.7), p. 323. The quotient sheaf `h^m 𝒪 / h^{m+1} 𝒪`
on `𝒮_G(X)`. -/
def hPowerQuotSheaf (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S)) :=
  Limits.cokernel (hPowerSubsheafStep M X m)

section

private theorem image_maps_eq_of_comp_eq {C : Type*} [Category* C] [HasImages C] [HasImageMaps C]
    {a b d : Arrow C} {f : b ⟶ a} {g : a ⟶ b} {h : b ⟶ d} {k : d ⟶ b}
    (e : f ≫ g = h ≫ k) :
    Limits.image.map f ≫ Limits.image.map g = Limits.image.map h ≫ Limits.image.map k :=
  (Limits.image.map_comp f g).symm.trans
    ((congrArg (fun t : b ⟶ b ↦ Limits.image.map t) e).trans (Limits.image.map_comp h k))

end

/-- Paper: Complete III.4.2.4.3, Proposition III.4.2.4.4, p. 324. Multiplication by
`h` commutes with inclusion on the coefficient subsheaves themselves. -/
theorem hPowerSubsheafMulH_sq (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    hPowerSubsheafStep M X m ≫ hPowerSubsheafMulH M X m =
      hPowerSubsheafMulH M X (m + 1) ≫ hPowerSubsheafStep M X (m + 1) := by
  dsimp only [hPowerSubsheafStep, hPowerSubsheafMulH]
  refine image_maps_eq_of_comp_eq (Arrow.hom_ext _ _ ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Compute the inclusion of successive images. -/
theorem hPowerSubsheafStep_def (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    hPowerSubsheafStep M X m =
      Limits.image.map
        (Arrow.homMk
          (f := Arrow.mk ((ULift.up (PowerSeries.X ^ (m + 1) : S)) • 𝟙 (deformationStructureSheaf M X)))
          (g := Arrow.mk ((ULift.up (PowerSeries.X ^ m : S)) • 𝟙 (deformationStructureSheaf M X)))
          ((ULift.up (PowerSeries.X : S)) • 𝟙 (deformationStructureSheaf M X))
          (𝟙 (deformationStructureSheaf M X)) (by
            simp only [Arrow.mk_hom, Linear.smul_comp, Linear.comp_smul, smul_smul]
            congr 1)) := by rfl

/-- Compute the map from degree zero as a map of images. -/
theorem hPowerSubsheafFromZero_def (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    hPowerSubsheafFromZero M X m =
      Limits.image.map
        (Arrow.homMk
          (f := Arrow.mk ((ULift.up (PowerSeries.X ^ 0 : S)) • 𝟙 (deformationStructureSheaf M X)))
          (g := Arrow.mk ((ULift.up (PowerSeries.X ^ m : S)) • 𝟙 (deformationStructureSheaf M X)))
          (𝟙 (deformationStructureSheaf M X))
          ((ULift.up (PowerSeries.X ^ m : S)) • 𝟙 (deformationStructureSheaf M X)) (by
            simp only [Arrow.mk_hom, Linear.comp_smul, Linear.smul_comp, smul_smul]
            congr 1
            apply ULift.ext
            dsimp only [ULift.mul_down]
            ring)) := by rfl

/-- Compute multiplication by h as a map of images. -/
theorem hPowerSubsheafMulH_def (X : (smoothBSchemes H).FullSubcategory) (m : ℕ) :
    hPowerSubsheafMulH M X m =
      Limits.image.map
        (Arrow.homMk
          (f := Arrow.mk ((ULift.up (PowerSeries.X ^ m : S)) • 𝟙 (deformationStructureSheaf M X)))
          (g := Arrow.mk ((ULift.up (PowerSeries.X ^ (m + 1) : S)) • 𝟙 (deformationStructureSheaf M X)))
          (𝟙 (deformationStructureSheaf M X))
          ((ULift.up (PowerSeries.X : S)) • 𝟙 (deformationStructureSheaf M X)) (by
            simp only [Arrow.mk_hom, Linear.comp_smul, Linear.smul_comp, smul_smul]
            congr 1
            apply ULift.ext
            dsimp only [ULift.mul_down]
            ring)) := by rfl

private theorem deformationPushforwardPresheafFunctor_zero (X : (smoothBSchemes H).FullSubcategory) :
    (deformationPushforwardPresheafFunctor M X).PreservesZeroMorphisms :=
  ⟨deformationPushforwardPresheafFunctor_map_zero M X⟩

private instance instDeformationPushforwardPresheafZero (X : (smoothBSchemes H).FullSubcategory) :
    (deformationPushforwardPresheafFunctor M X).PreservesZeroMorphisms :=
  deformationPushforwardPresheafFunctor_zero M X

/-- Before sheafification, evaluation at an étale object takes the limit over its
deformation site, functorially in the coefficients. -/
theorem deformationPushforwardFunctor_def (X : (smoothBSchemes H).FullSubcategory) :
    let A := ModuleCat.{1} (ULift.{1} S)
    ∃ P : Sheaf (deformationSiteTopology M X) A ⥤ (X.obj.left.Etaleᵒᵖ ⥤ A),
      deformationPushforwardFunctor M X = P ⋙ presheafToSheaf X.obj.left.smallEtaleTopology A ∧
      ∀ U : X.obj.left.Etale, P ⋙ (evaluation _ A).obj (op U) =
        sheafToPresheaf (deformationSiteTopology M X) A ⋙
          (Functor.whiskeringLeft _ _ A).obj (deformationRestrictFunctor M X U).op ⋙ lim :=
  ⟨deformationPushforwardPresheafFunctor M X, rfl, fun _ ↦ rfl⟩

/-- Compute the derived direct image using the common resolution. -/
theorem deformationPushforwardComplexFunctor_def (X : (smoothBSchemes H).FullSubcategory)
    [(deformationPushforwardFunctor M X).PreservesZeroMorphisms] :
    deformationPushforwardComplexFunctor M X =
      (exists_deformationResolutions M X).some.I ⋙
        (deformationPushforwardFunctor M X).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        ComplexShape.embeddingUpNat.extendFunctor _ := by rfl

/-- Paper: Complete III.4.2.4.3, p. 323. The affine comparison for a coefficient
sheaf uses the sheafification unit and computes sections with the same deformation-site
resolution restricted along the étale arrow. -/
def HasAffineDeformationDescent (X : (smoothBSchemes H).FullSubcategory) (U : X.obj.left.Etale)
    (ℳ : Sheaf (deformationSiteTopology M X) (ModuleCat.{1} (ULift.{1} S))) : Prop :=
  let I := (exists_deformationResolutions M X).some.I.obj ℳ
  let J := X.obj.left.smallEtaleTopology
  let A := ModuleCat.{1} (ULift.{1} S)
  let ev := (evaluation _ A).obj (op U)
  let Γ := sheafToPresheaf J A ⋙ ev
  let raw := deformationPushforwardPresheafFunctor M X
  let η := Functor.whiskerRight (Functor.whiskerLeft raw (sheafificationAdjunction J A).unit) ev
  let α := HomologicalComplex.extendMap
    ((NatTrans.mapHomologicalComplex η (ComplexShape.up ℕ)).app I) ComplexShape.embeddingUpNat
  let N := ((deformationPushforwardFunctor M X).mapHomologicalComplex (ComplexShape.up ℕ)).obj I
  let e := HomologicalComplex.mapHomologicalComplexExtendIso Γ N ComplexShape.embeddingUpNat
  ∃ (K : CochainComplex (Sheaf J A) ℤ) (ι : N.extend ComplexShape.embeddingUpNat ⟶ K),
    K.IsKInjective ∧ QuasiIso ι ∧
    QuasiIso (α ≫ e.hom ≫ (Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map ι)

/-- Paper: Complete III.4.2.4.3, pp. 323–324. The structure sheaf, its `h`-power images,
and their successive quotients satisfy the affine formula for derived direct image. -/
theorem deformationPushforward_affine_descent (X : (smoothBSchemes H).FullSubcategory)
    (U : X.obj.left.Etale) (_ : IsAffine U.left) :
    HasAffineDeformationDescent M X U (deformationStructureSheaf M X) ∧
    ∀ m : ℕ, HasAffineDeformationDescent M X U (hPowerSubsheaf M X m) ∧
      HasAffineDeformationDescent M X U (hPowerQuotSheaf M X m) := by sorry

end HFiltration

end Masullo.ADIII
