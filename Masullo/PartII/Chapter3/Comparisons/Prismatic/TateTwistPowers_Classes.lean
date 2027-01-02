module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsUnit
public import StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveCorepresents
import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp

/-!
# Cohomology classes as maps, and change of rings

Complete, Proposition II.3.8.3.2, p. 210, second assertion (setup). For a ring `S` and an object `K` of
the derived category of `S`-modules, the group `H^q(K)` is the group of maps `S[-q] ⟶ K`. For a ring
map `φ : R → S`, flat or not, the map `R[-q] ⟶ S[-q]` is universal among maps to complexes of
`S`-modules. Thus classes of `K` over `R` and over `S` correspond.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits ModuleCat
open Masullo.ADIV.StringCobar
open CategoryTheory.Pretriangulated CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

universe u

section Along

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (F : D ⥤ C) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- A map `g : X ⟶ F(Y)` placed in degree `q` of the derived categories. -/
@[expose] def singleAlong {X : C} {Y : D} (g : X ⟶ F.obj Y) (q : ℤ) :
    (DerivedCategory.singleFunctor C q).obj X ⟶
      F.mapDerivedCategory.obj ((DerivedCategory.singleFunctor D q).obj Y) :=
  (DerivedCategory.singleFunctor C q).map g ≫ (F.mapDerivedCategorySingleFunctor q).inv.app Y

theorem singleAlong_isIso {X : C} {Y : D} (g : X ⟶ F.obj Y) [IsIso g] (q : ℤ) :
    IsIso (singleAlong F g q) := by
  unfold singleAlong
  infer_instance

end Along

section Universal

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

private theorem paste {K K' D D' : Type*} [Category* K] [Category* K'] [Category* D]
    [Category* D'] (Q : K ⥤ D) (Q' : K' ⥤ D') (V : D' ⥤ D) (V₀ : K' ⥤ K) {P : K} {P' T : K'}
    {Y : D'} (η : P ⟶ V₀.obj P') (y : P' ⟶ T) (x : P ⟶ V₀.obj T) (hx : η ≫ V₀.map y = x)
    (i : V₀ ⋙ Q ⟶ Q' ⋙ V) (w : Q.obj P ⟶ V.obj Y) (c : Y ⟶ Q'.obj P')
    (h : w ≫ V.map c = Q.map η ≫ i.app P') :
    w ≫ V.map (c ≫ Q'.map y) = Q.map x ≫ i.app T := by
  have n := i.naturality y
  simp only [Functor.comp_map] at n
  rw [V.map_comp, reassoc_of% h, ← n, ← hx, Q.map_comp, Category.assoc]

/-- A map of complexes which is universal in every degree is universal in the derived category,
when its source computes the derived extension of scalars. -/
private theorem universal_termwise {P : CochainComplex (ModuleCat.{u + 1} R) ℤ}
    {T : CochainComplex (ModuleCat.{u + 1} S) ℤ}
    (hc : IsIso ((totalDerivedExtensionScalars.{u, u, u + 1} φ).comparison.app P))
    (x : P ⟶ ((restrictScalars.{u + 1} φ).mapHomologicalComplex (.up ℤ)).obj T)
    (h : ∀ n, UniversalMap (restrictScalars.{u + 1} φ) (x.f n)) :
    UniversalMap (restrictScalars.{u + 1} φ).mapDerivedCategory
      (DerivedCategory.Q.map x ≫ (restrictScalars.{u + 1} φ).mapDerivedCategoryFactors.inv.app T) := by
  let ad := extendRestrictScalarsAdj.{u + 1, u, u} φ
  have := ad.left_adjoint_additive
  let ac := ad.mapHomologicalComplex (ComplexShape.up ℤ)
  let y := (ac.homEquiv P T).symm x
  have hx : ac.unit.app P ≫ ((restrictScalars.{u + 1} φ).mapHomologicalComplex (.up ℤ)).map y = x :=
    (ac.homEquiv_unit P T y).symm.trans ((ac.homEquiv P T).apply_symm_apply x)
  have hy (n : ℤ) : IsIso (y.f n) := by
    obtain ⟨e, he⟩ := (UniversalMap.unit ad (P.X n)).iso (h n)
    have : y.f n = e.hom := (UniversalMap.unit ad (P.X n)).ext
      ((HomologicalComplex.congr_hom hx n).trans he.symm)
    exact this ▸ e.isIso_hom
  have hi : IsIso y := HomologicalComplex.Hom.isIso_of_components y
  let D := totalDerivedExtensionScalars.{u, u, u + 1} φ
  have h₁ := @derivedExtensionScalarsAdjunction_unit_app.{u, u, u + 1} R S _ _ φ _ _ D.functor
    D.comparison D.isLeftDerived P
  have h₂ := UniversalMap.unit D.adjunction (DerivedCategory.Q.obj P)
  let e := asIso (D.comparison.app P) ≪≫ DerivedCategory.Q.mapIso (asIso y)
  have h₃ := h₂.comp_iso e
  refine cast (congrArg (UniversalMap _) ?_) h₃
  exact paste DerivedCategory.Q DerivedCategory.Q _ _ _ y x hx
    (restrictScalars.{u + 1} φ).mapDerivedCategoryFactors.inv _ _ h₁

private theorem universal_single {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {V : D ⥤ C} [V.Additive] {X : C} {Y : D} (g : X ⟶ V.obj Y) (h : UniversalMap V g) (q n : ℤ) :
    UniversalMap V (((HomologicalComplex.single C (.up ℤ) q).map g ≫
      (HomologicalComplex.singleMapHomologicalComplex V (.up ℤ) q).inv.app Y).f n) := by
  by_cases hn : n = q
  · subst hn
    have h' := (h.comp_iso (HomologicalComplex.singleObjXSelf (.up ℤ) n Y).symm).iso_comp
      (HomologicalComplex.singleObjXSelf (.up ℤ) n X)
    refine cast (congrArg (UniversalMap V) ?_) h'
    rw [HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      HomologicalComplex.single_map_f_self]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.symm_hom]
  · exact universalMap_zero (HomologicalComplex.isZero_single_obj_X (.up ℤ) q X n hn)
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) q Y n hn) _

private theorem single_paste {K D : Type*} [Category* K] [Category* D] (Q : K ⥤ D)
    {X Y Z : K} (g : X ⟶ Y) (s : Y ⟶ Z) {T : D} (i : Q.obj Z ⟶ T) (i' : T ⟶ Q.obj Z)
    (t : Q.obj Y ⟶ T) (h : t ≫ i' = Q.map s) (h' : i' ≫ i = 𝟙 T) :
    Q.map (g ≫ s) ≫ i = Q.map g ≫ t := by
  rw [Q.map_comp, Category.assoc, ← h, Category.assoc, h', Category.comp_id]

private theorem single_factor {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (V : D ⥤ C) [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V] (Y : D) (q : ℤ) :
    (V.mapDerivedCategorySingleFunctor q).inv.app Y ≫
        V.mapDerivedCategoryFactors.hom.app ((HomologicalComplex.single D (.up ℤ) q).obj Y) =
      DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex V (.up ℤ) q).inv.app Y) := by
  simp [Functor.mapDerivedCategorySingleFunctor, DerivedCategory.singleFunctorIsoCompQ]

/-- A universal map out of a projective module is universal in each degree of the derived
category. -/
theorem singleAlong_universal {X : ModuleCat.{u + 1} R} [Projective X] {Y : ModuleCat.{u + 1} S}
    (g : X ⟶ (restrictScalars.{u + 1} φ).obj Y) (h : UniversalMap (restrictScalars.{u + 1} φ) g)
    (q : ℤ) : UniversalMap (restrictScalars.{u + 1} φ).mapDerivedCategory
      (singleAlong (restrictScalars.{u + 1} φ) g q) := by
  let P : CochainComplex (ModuleCat.{u + 1} R) ℤ :=
    (HomologicalComplex.single (ModuleCat.{u + 1} R) (.up ℤ) q).obj X
  have hP : ∀ i, Projective (P.X i) := by
    intro i
    by_cases hi : i = q
    · subst hi
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) i _).symm inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) q _ i hi).projective
  have hl : CochainComplex.IsStrictlyLE P q :=
    inferInstanceAs (CochainComplex.IsStrictlyLE ((CochainComplex.singleFunctor _ q).obj _) q)
  have h₁ := universal_termwise φ (P := P)
    ((totalDerivedExtensionScalars.{u, u, u + 1} φ).comparison_isIso_of_projective P q)
    ((HomologicalComplex.single _ (.up ℤ) q).map g ≫
      (HomologicalComplex.singleMapHomologicalComplex (restrictScalars.{u + 1} φ) (.up ℤ) q).inv.app Y)
    (universal_single g h q)
  refine cast (congrArg (UniversalMap _) ?_) h₁
  exact single_paste DerivedCategory.Q _ _ _ _ _
    (single_factor (restrictScalars.{u + 1} φ) Y q)
    ((restrictScalars.{u + 1} φ).mapDerivedCategoryFactors.hom_inv_id_app
      ((HomologicalComplex.single _ (.up ℤ) q).obj Y))

end Universal

section Free

variable (S : Type u) [CommRing S]

/-- The free module of rank one over `S`, in the next universe. -/
@[expose] def freeOne : ModuleCat.{u + 1} S := (ModuleCat.uliftFunctor.{u + 1, u} S).obj (ModuleCat.of S S)

/-- The generator of the free module. -/
@[expose] def freeGen : freeOne S := ULift.up (1 : S)

variable {S}

theorem freeOne_ext {N : ModuleCat.{u + 1} S} {f g : freeOne S ⟶ N}
    (h : f.hom (freeGen S) = g.hom (freeGen S)) : f = g := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have hx : x = x.down • freeGen S := ULift.ext (mul_one x.down).symm
  rw [hx, map_smul, map_smul, h]

/-- The map out of the free module with a given value. -/
@[expose] def freeTo {N : ModuleCat.{u + 1} S} (y : N) : freeOne S ⟶ N :=
  ModuleCat.ofHom ((LinearMap.toSpanSingleton S N y).comp
    (ULift.moduleEquiv : ULift.{u + 1} S ≃ₗ[S] S).toLinearMap)

theorem freeTo_gen {N : ModuleCat.{u + 1} S} (y : N) : (freeTo y).hom (freeGen S) = y :=
  one_smul S y

instance freeOne_projective : Projective (freeOne S) := by
  refine ⟨fun {E X} f e _ => ?_⟩
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective e).mp inferInstance (f.hom (freeGen S))
  exact ⟨freeTo y, freeOne_ext ((congrArg e.hom (freeTo_gen y)).trans hy)⟩

/-- Maps out of the free module are elements. -/
@[expose] def freeEquiv (N : ModuleCat.{u + 1} S) : (freeOne S ⟶ N) ≃ₗ[S] N where
  toFun f := f.hom (freeGen S)
  invFun := freeTo
  left_inv _ := freeOne_ext (freeTo_gen _)
  right_inv := freeTo_gen
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {R : Type u} [CommRing R] (φ : R →+* S)

/-- The ring map as a map of free modules. -/
@[expose] def freeAlong : freeOne R ⟶ (restrictScalars.{u + 1} φ).obj (freeOne S) :=
  freeTo (N := (restrictScalars.{u + 1} φ).obj (freeOne S)) (freeGen S)

theorem freeAlong_gen : (freeAlong φ).hom (freeGen R) = freeGen S :=
  freeTo_gen (N := (restrictScalars.{u + 1} φ).obj (freeOne S)) _

/-- The ring map is universal among `φ`-linear maps of modules. -/
theorem freeAlong_universal : UniversalMap (restrictScalars.{u + 1} φ) (freeAlong φ) := by
  intro E
  refine ⟨fun s t h => freeOne_ext ?_, fun y => ⟨freeTo (N := E) (y.hom (freeGen R)), freeOne_ext ?_⟩⟩
  · have h' := ConcreteCategory.congr_hom h (freeGen R)
    have hg := freeAlong_gen φ
    exact (congrArg s.hom hg).symm.trans (h'.trans (congrArg t.hom hg))
  · have hg := freeAlong_gen φ
    exact (congrArg (freeTo (N := E) (y.hom (freeGen R))).hom hg).trans (freeTo_gen _)

/-- The map `R[-q] ⟶ S[-q]`. -/
@[expose] def classAlong (q : ℤ) : (DerivedCategory.singleFunctor _ q).obj (freeOne R) ⟶
    (restrictScalars.{u + 1} φ).mapDerivedCategory.obj
      ((DerivedCategory.singleFunctor _ q).obj (freeOne S)) :=
  singleAlong (restrictScalars.{u + 1} φ) (freeAlong φ) q

theorem classAlong_universal (q : ℤ) :
    UniversalMap (restrictScalars.{u + 1} φ).mapDerivedCategory (classAlong φ q) :=
  singleAlong_universal φ _ (freeAlong_universal φ) q

end Free

section Classes

variable {S : Type u} [CommRing S]

/-- The module of maps `S[-q] ⟶ K`. -/
@[expose] def classModule (K : DerivedCategory (ModuleCat.{u + 1} S)) (q : ℤ) : Type (u + 2) :=
  (DerivedCategory.singleFunctor _ q).obj (freeOne S) ⟶ K

instance classModule_group (K : DerivedCategory (ModuleCat.{u + 1} S)) (q : ℤ) :
    AddCommGroup (classModule K q) :=
  inferInstanceAs (AddCommGroup ((DerivedCategory.singleFunctor _ q).obj (freeOne S) ⟶ K))

instance classModule_module (K : DerivedCategory (ModuleCat.{u + 1} S)) (q : ℤ) :
    Module S (classModule K q) :=
  inferInstanceAs (Module S ((DerivedCategory.singleFunctor _ q).obj (freeOne S) ⟶ K))

/-- Maps `S[-q] ⟶ K` are classes in `H^q(K)`. -/
def classEquiv (K : DerivedCategory (ModuleCat.{u + 1} S)) (q : ℤ) :
    classModule K q ≃ₗ[S] (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) q).obj K :=
  (DerivedCategory.homologyFromSingleLinearEquiv (freeOne S) K q S).trans (freeEquiv _)

theorem classEquiv_natural {K K' : DerivedCategory (ModuleCat.{u + 1} S)} (g : K ⟶ K') (q : ℤ)
    (x : classModule K q) : classEquiv K' q (x ≫ g) =
      ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) q).map g).hom (classEquiv K q x) :=
  congrArg (fun h => h.hom (freeGen S)) (DerivedCategory.homologyFromSingle_comp _ _ q x g)

/-- The map on classes induced by a map of complexes. -/
@[expose] def classMap {K K' : DerivedCategory (ModuleCat.{u + 1} S)} (g : K ⟶ K') (q : ℤ) :
    classModule K q →ₗ[S] classModule K' q where
  toFun x := x ≫ g
  map_add' x y := Preadditive.add_comp _ _ _ x y g
  map_smul' r x := Linear.smul_comp _ _ _ r x g

end Classes

section Semilinear

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

/-- Restriction of scalars is semilinear on maps of complexes up to quasi-isomorphism. -/
theorem restrict_smul {K K' : DerivedCategory (ModuleCat.{u + 1} S)} (r : R) (f : K ⟶ K') :
    (restrictScalars.{u + 1} φ).mapDerivedCategory.map (φ r • f) =
      r • (restrictScalars.{u + 1} φ).mapDerivedCategory.map f := by
  let V := restrictScalars.{u + 1} φ
  have h (P : CochainComplex (ModuleCat.{u + 1} S) ℤ) :
      V.mapDerivedCategory.map (φ r • 𝟙 (DerivedCategory.Q.obj P)) = r • 𝟙 _ := by
    have n := V.mapDerivedCategoryFactors.hom.naturality (φ r • 𝟙 P)
    have h₁ : (V.mapHomologicalComplex (.up ℤ)).map (φ r • 𝟙 P) = r • 𝟙 _ := by
      ext i x
      rfl
    have h₂ : DerivedCategory.Q.map (φ r • 𝟙 P) = φ r • 𝟙 _ := by
      rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    have h₃ : DerivedCategory.Q.map (r • 𝟙 ((V.mapHomologicalComplex (.up ℤ)).obj P)) = r • 𝟙 _ := by
      rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    rw [Functor.comp_map, Functor.comp_map, h₁, h₂, h₃, Linear.comp_smul] at n
    rw [← cancel_mono (V.mapDerivedCategoryFactors.hom.app P), n, Linear.smul_comp, Category.id_comp]
    exact congrArg (r • ·) (Category.comp_id _)
  have h' : V.mapDerivedCategory.map (φ r • 𝟙 K) = r • 𝟙 _ := by
    let i := DerivedCategory.Q.objObjPreimageIso K
    have : φ r • 𝟙 K = i.inv ≫ (φ r • 𝟙 _) ≫ i.hom := by
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]
    rw [this, V.mapDerivedCategory.map_comp, V.mapDerivedCategory.map_comp, h, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, ← V.mapDerivedCategory.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
  have h'' : φ r • f = (φ r • 𝟙 K) ≫ f := by rw [Linear.smul_comp, Category.id_comp]
  rw [h'', V.mapDerivedCategory.map_comp, h', Linear.smul_comp, Category.id_comp]

/-- The map on classes given by restriction of scalars. -/
private def classRestrictHom (K : DerivedCategory (ModuleCat.{u + 1} S)) (q : ℤ) : classModule K q →+
    classModule ((restrictScalars.{u + 1} φ).mapDerivedCategory.obj K) q where
  toFun x := classAlong φ q ≫ (restrictScalars.{u + 1} φ).mapDerivedCategory.map x
  map_zero' := by
    refine (congrArg _ ((restrictScalars.{u + 1} φ).mapDerivedCategory.map_zero _ _)).trans ?_
    exact comp_zero
  map_add' x y := by
    refine (congrArg _ ((restrictScalars.{u + 1} φ).mapDerivedCategory.map_add)).trans ?_
    exact Preadditive.comp_add _ _ _ _ _ _

/-- Classes over `S` of a complex of `S`-modules are classes over `R`. -/
def classRestrict (K : DerivedCategory (ModuleCat.{u + 1} S)) (q : ℤ) : classModule K q ≃+
    classModule ((restrictScalars.{u + 1} φ).mapDerivedCategory.obj K) q :=
  AddEquiv.ofBijective (classRestrictHom φ K q) (classAlong_universal φ q K)

theorem classRestrict_apply (K : DerivedCategory (ModuleCat.{u + 1} S)) (q : ℤ)
    (x : classModule K q) : classRestrict φ K q x =
      classAlong φ q ≫ (restrictScalars.{u + 1} φ).mapDerivedCategory.map x := by rfl

theorem classRestrict_smul (K : DerivedCategory (ModuleCat.{u + 1} S)) (q : ℤ) (r : R)
    (x : classModule K q) : classRestrict φ K q (φ r • x) = r • classRestrict φ K q x :=
  (congrArg (classAlong φ q ≫ ·) (restrict_smul φ r x)).trans (Linear.comp_smul _ _ _ _ _ _)

/-- Classes over `R` of a complex of `S`-modules, as classes over `S`. -/
def classExtend (K : DerivedCategory (ModuleCat.{u + 1} S)) (q : ℤ) :
    classModule ((restrictScalars.{u + 1} φ).mapDerivedCategory.obj K) q →ₛₗ[φ] classModule K q where
  toFun := (classRestrict φ K q).symm
  map_add' := map_add _
  map_smul' r x := by
    rw [AddEquiv.symm_apply_eq, classRestrict_smul, AddEquiv.apply_symm_apply]

theorem classExtend_spec (K : DerivedCategory (ModuleCat.{u + 1} S)) (q : ℤ)
    (x : classModule ((restrictScalars.{u + 1} φ).mapDerivedCategory.obj K) q) :
    classAlong φ q ≫ (restrictScalars.{u + 1} φ).mapDerivedCategory.map (classExtend φ K q x) = x :=
  (classRestrict φ K q).apply_symm_apply x

end Semilinear

end Masullo.ADIV.TateTwist

namespace Masullo.ADIV.TateTwist

section Evaluation
universe u
open CategoryTheory
attribute [local instance] HasDerivedCategory.standard

/-- Evaluation of a degree-`q` class at the free generator. -/
theorem classEquiv_apply {S : Type u} [CommRing S]
    (K : DerivedCategory (ModuleCat.{u + 1} S)) (q : ℤ) (x : classModule K q) :
    classEquiv K q x = (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) q).map x
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ q).inv.app (freeOne S) (freeGen S)) := by
  rfl

end Evaluation
end Masullo.ADIV.TateTwist
