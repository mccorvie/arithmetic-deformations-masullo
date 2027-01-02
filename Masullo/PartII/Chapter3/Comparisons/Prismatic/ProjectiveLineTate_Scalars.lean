module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsUnit
public import StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveCorepresents
import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp

/-!
# Units in degree zero and extension of scalars

Complete, Definition II.3.8.1.1 and Theorem II.3.8.1.2, pp. 206–207 (setup). A map out of the base
ring placed in degree zero is determined by the image of `1` in cohomology (`unitValue`). For a
ring map `φ : A → S`, flat or not, the derived extension of scalars of `A` in degree zero is `S` in
degree zero, with `1` going to `1` (`scalarIso`, `scalarIso_class`).
-/

public section
noncomputable section

namespace Masullo.ADIV.ProjectiveLineTate

open CategoryTheory CategoryTheory.Limits ModuleCat
open Masullo.ADIV.StringCobar Masullo.PartII.Chapter2
open CategoryTheory.Pretriangulated CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

universe u

variable {A S : Type u} [CommRing A] [CommRing S]

private theorem plt_paste {K K' D D' : Type*} [Category* K] [Category* K'] [Category* D]
    [Category* D'] (Q : K ⥤ D) (Q' : K' ⥤ D') (V : D' ⥤ D) (V₀ : K' ⥤ K) {P : K} {P' R : K'}
    {Y : D'} (η : P ⟶ V₀.obj P') (y : P' ⟶ R) (x : P ⟶ V₀.obj R) (hx : η ≫ V₀.map y = x)
    (i : V₀ ⋙ Q ⟶ Q' ⋙ V) (w : Q.obj P ⟶ V.obj Y) (c : Y ⟶ Q'.obj P')
    (h : w ≫ V.map c = Q.map η ≫ i.app P') :
    w ≫ V.map (c ≫ Q'.map y) = Q.map x ≫ i.app R := by
  have n := i.naturality y
  simp only [Functor.comp_map] at n
  rw [V.map_comp, reassoc_of% h, ← n, ← hx, Q.map_comp, Category.assoc]

/-- A map of complexes which is universal in every degree is universal in the derived category,
when its source computes the derived extension of scalars. -/
private theorem plt_termwise (φ : A →+* S) {P : CochainComplex (ModuleCat.{u} A) ℤ}
    {R : CochainComplex (ModuleCat.{u} S) ℤ}
    (hc : IsIso ((totalDerivedExtensionScalars.{u, u, 0} φ).comparison.app P))
    (x : P ⟶ ((restrictScalars.{u} φ).mapHomologicalComplex (.up ℤ)).obj R)
    (h : ∀ n, UniversalMap (restrictScalars.{u} φ) (x.f n)) :
    UniversalMap (restrictScalars.{u} φ).mapDerivedCategory
      (DerivedCategory.Q.map x ≫ (restrictScalars.{u} φ).mapDerivedCategoryFactors.inv.app R) := by
  let ad := extendRestrictScalarsAdj.{u, u, u} φ
  have := ad.left_adjoint_additive
  let ac := ad.mapHomologicalComplex (ComplexShape.up ℤ)
  let y := (ac.homEquiv P R).symm x
  have hx : ac.unit.app P ≫ ((restrictScalars.{u} φ).mapHomologicalComplex (.up ℤ)).map y = x :=
    (ac.homEquiv_unit P R y).symm.trans ((ac.homEquiv P R).apply_symm_apply x)
  have hy (n : ℤ) : IsIso (y.f n) := by
    obtain ⟨e, he⟩ := (UniversalMap.unit ad (P.X n)).iso (h n)
    have : y.f n = e.hom := (UniversalMap.unit ad (P.X n)).ext
      ((HomologicalComplex.congr_hom hx n).trans he.symm)
    exact this ▸ e.isIso_hom
  have hi : IsIso y := HomologicalComplex.Hom.isIso_of_components y
  let D := totalDerivedExtensionScalars.{u, u, 0} φ
  have h₁ := @derivedExtensionScalarsAdjunction_unit_app.{u, u, 0} A S _ _ φ _ _ D.functor
    D.comparison D.isLeftDerived P
  have h₂ := UniversalMap.unit D.adjunction (DerivedCategory.Q.obj P)
  let e := asIso (D.comparison.app P) ≪≫ DerivedCategory.Q.mapIso (asIso y)
  have h₃ := h₂.comp_iso e
  refine cast (congrArg (UniversalMap _) ?_) h₃
  exact plt_paste DerivedCategory.Q DerivedCategory.Q _ _ _ y x hx
    (restrictScalars.{u} φ).mapDerivedCategoryFactors.inv _ _ h₁

private theorem plt_single {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {V : D ⥤ C} [V.Additive] {X : C} {Y : D} (g : X ⟶ V.obj Y) (h : UniversalMap V g) (n : ℤ) :
    UniversalMap V (((HomologicalComplex.single C (.up ℤ) 0).map g ≫
      (HomologicalComplex.singleMapHomologicalComplex V (.up ℤ) 0).inv.app Y).f n) := by
  by_cases hn : n = 0
  · subst n
    have h' := (h.comp_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).symm).iso_comp
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X)
    refine cast (congrArg (UniversalMap V) ?_) h'
    rw [HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      HomologicalComplex.single_map_f_self]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.symm_hom]
  · exact universalMap_zero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X n hn)
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 Y n hn) _

private theorem plt_single_paste {K D : Type*} [Category* K] [Category* D] (Q : K ⥤ D)
    {X Y Z : K} (g : X ⟶ Y) (s : Y ⟶ Z) {T : D} (i : Q.obj Z ⟶ T) (i' : T ⟶ Q.obj Z)
    (t : Q.obj Y ⟶ T) (h : t ≫ i' = Q.map s) (h' : i' ≫ i = 𝟙 T) :
    Q.map (g ≫ s) ≫ i = Q.map g ≫ t := by
  rw [Q.map_comp, Category.assoc, ← h, Category.assoc, h', Category.comp_id]

private theorem plt_universal [Algebra A S] :
    UniversalMap (restrictScalars.{u} (algebraMap A S)).mapDerivedCategory (baseClass A S) := by
  let φ := algebraMap A S
  let P : CochainComplex (ModuleCat.{u} A) ℤ :=
    (HomologicalComplex.single (ModuleCat.{u} A) (.up ℤ) 0).obj (ModuleCat.of A A)
  have hP : ∀ i, Projective (P.X i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      have : Projective (ModuleCat.of A A) := ModuleCat.projective_of_categoryTheory_projective _
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).symm this
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ i hi).projective
  have hl : CochainComplex.IsStrictlyLE P 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyLE ((CochainComplex.singleFunctor _ 0).obj _) 0)
  have h₁ := plt_termwise φ (P := P)
    ((totalDerivedExtensionScalars.{u, u, 0} φ).comparison_isIso_of_projective P 0)
    ((HomologicalComplex.single _ (.up ℤ) 0).map (baseOne A S) ≫
      (HomologicalComplex.singleMapHomologicalComplex (restrictScalars.{u} φ) (.up ℤ) 0).inv.app
        (ModuleCat.of S S))
    (plt_single _ (universalMap_one S))
  refine cast (congrArg (UniversalMap _) ?_) h₁
  exact plt_single_paste DerivedCategory.Q _ _ _ _ _
    (Functor.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app
      (restrictScalars.{u} φ)
      (ModuleCat.of S S))
    ((restrictScalars.{u} φ).mapDerivedCategoryFactors.hom_inv_id_app
      ((HomologicalComplex.single _ (.up ℤ) 0).obj (ModuleCat.of S S)))

/-- Paper: Complete, Definition II.3.8.1.1, p. 206 (setup). A ring map `A → S` as a map of
`A`-modules in degree zero of the derived category. -/
@[expose] def scalarClass (φ : A →+* S) :
    (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶
      (restrictScalars.{u} φ).mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S S)) :=
  letI := φ.toAlgebra
  baseClass A S

/-- Paper: Complete, Definition II.3.8.1.1, p. 206 (setup). A map out of `S` in degree zero of the
derived category of `S` is determined by the image of `1`, for every ring map `A → S`, flat or
not. -/
theorem scalarClass_universal (φ : A →+* S) :
    UniversalMap (restrictScalars.{u} φ).mapDerivedCategory (scalarClass φ) :=
  letI := φ.toAlgebra
  plt_universal

private theorem plt_scalarIso (φ : A →+* S) :
    ∃ e : (derivedBaseChange φ).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S S),
      (totalDerivedExtensionScalars.{u, u, 0} φ).adjunction.unit.app _ ≫
        (restrictScalars.{u} φ).mapDerivedCategory.map e.hom = scalarClass φ :=
  (UniversalMap.unit (totalDerivedExtensionScalars.{u, u, 0} φ).adjunction _).iso
    (scalarClass_universal φ)

/-- Paper: Complete, Definition II.3.8.1.1, p. 206 (setup). The derived extension of scalars of the
base ring in degree zero is the new base ring in degree zero, for every ring map. -/
def scalarIso (φ : A →+* S) : (derivedBaseChange φ).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) ≅
    (DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S S) :=
  (plt_scalarIso φ).choose

/-- Paper: Complete, Definition II.3.8.1.1, p. 206 (setup). The isomorphism `scalarIso` sends `1`
to `1`. -/
theorem scalarIso_class (φ : A →+* S) :
    (totalDerivedExtensionScalars.{u, u, 0} φ).adjunction.unit.app _ ≫
      (restrictScalars.{u} φ).mapDerivedCategory.map (scalarIso φ).hom = scalarClass φ :=
  (plt_scalarIso φ).choose_spec

section Value

variable {R : Type u} [CommRing R]

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). The class in degree zero cohomology of a
map out of the base ring in degree zero: the image of `1`. -/
@[expose] def unitValue {T : DerivedCategory (ModuleCat.{u} R)}
    (f : (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R) ⟶ T) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).obj T :=
  (DerivedCategory.homologyFromSingle (ModuleCat.of R R) T 0 f).hom (1 : R)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). The class of a map followed by `g` is the
image of the class under `g`. -/
theorem unitValue_comp {T T' : DerivedCategory (ModuleCat.{u} R)}
    (f : (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R) ⟶ T)
    (g : T ⟶ T') :
    unitValue (f ≫ g) =
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).map g).hom (unitValue f) :=
  congrArg (fun h => h.hom (1 : R)) (DerivedCategory.homologyFromSingle_comp _ _ _ f g)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). Maps out of the base ring in degree zero
are the classes in degree zero cohomology. -/
theorem unitValue_bijective (T : DerivedCategory (ModuleCat.{u} R)) :
    Function.Bijective (unitValue (T := T)) := by
  have : Projective (ModuleCat.of R R) := ModuleCat.projective_of_categoryTheory_projective _
  have h := DerivedCategory.bijective_homologyFromSingle_of_projective (ModuleCat.of R R) T 0
  refine Function.Bijective.comp (g := fun g : ModuleCat.of R R ⟶
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).obj T => g.hom (1 : R)) ⟨?_, ?_⟩ h
  · exact fun a b hab => ModuleCat.hom_ext (LinearMap.ext_ring hab)
  · exact fun x => ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x), one_smul R x⟩

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). The class of a scalar multiple. -/
theorem homologyFromSingle_value {T : DerivedCategory (ModuleCat.{u} R)}
    (f : (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R) ⟶ T) (a : R) :
    (DerivedCategory.homologyFromSingle (ModuleCat.of R R) T 0 f).hom a = a • unitValue f := by
  refine Eq.trans ?_ (map_smul
    (DerivedCategory.homologyFromSingle (ModuleCat.of R R) T 0 f).hom a (1 : R))
  exact congrArg (DerivedCategory.homologyFromSingle (ModuleCat.of R R) T 0 f).hom
    (mul_one a).symm

end Value

end Masullo.ADIV.ProjectiveLineTate
