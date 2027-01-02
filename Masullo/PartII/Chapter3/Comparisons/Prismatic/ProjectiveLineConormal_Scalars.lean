module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsUnit
public import StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveCorepresents
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineConormal_Truncation
import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp

/-!
# Extension of scalars in the next universe

Complete, Proposition II.3.8.3.2, p. 210 (setup). Let `φ : R → S` be a ring map, flat or not. The functor
`extendRaise φ` sends a complex `K` of `R`-modules to `S ⊗ᴸ_R K`, where the result is read in the next
universe. This is the universe of the Hodge–Tate complexes.

* The extension of scalars of `R` is `S`, with `1` going to `1` (`scalarIso`, `scalarIso_unit`).
* The functor is triangulated and preserves upper bounds of the cohomology (`extendRaise_le`).
* Let `R → K → W` be a distinguished triangle. Then `R` does not contribute to `H²`, and
  `H²(S ⊗ᴸ K) → H²(S ⊗ᴸ W)` is an isomorphism (`isIso_toCofiber`).
-/

public section
noncomputable section

namespace Masullo.ADIV.LineConormal

open CategoryTheory CategoryTheory.Limits ModuleCat
open Masullo.ADIV.StringCobar
open CategoryTheory.Pretriangulated CochainComplex.DerivedExtensionScalars
open Masullo.ADIV.CompletedSupplements Masullo.PartII.Chapter2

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

theorem freeOne_projective : Projective (freeOne S) := by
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
  have := freeOne_projective (S := R)
  singleAlong_universal φ _ (freeAlong_universal φ) q

end Free

section Extend

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210 (setup). The derived extension of scalars
`K ↦ S ⊗ᴸ_R K`, read in the next universe. -/
@[expose] def extendRaise : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u + 1} S) :=
  (uliftFunctor.{u + 1, u} R).mapDerivedCategory ⋙ (totalDerivedExtensionScalars.{u, u, u + 1} φ).functor

/-- The extension of scalars commutes with shifts. -/
@[expose, instance_reducible] def extendRaiseShift : (extendRaise φ).CommShift ℤ :=
  inferInstanceAs (((uliftFunctor.{u + 1, u} R).mapDerivedCategory ⋙
    (totalDerivedExtensionScalars.{u, u, u + 1} φ).functor).CommShift ℤ)

attribute [local instance] extendRaiseShift

variable (S) in
/-- Cohomology in degree `q`, in the universe of the Hodge–Tate complexes. -/
@[expose] def cohomologyAt (q : ℤ) : DerivedCategory (ModuleCat.{u + 1} S) ⥤ ModuleCat.{u + 1} S :=
  DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) q

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210 (setup). The cohomology `Hᵠ(S ⊗ᴸ_R K)`. -/
@[expose] def reducedHomology (q : ℤ) :
    DerivedCategory (ModuleCat.{u} R) ⥤ ModuleCat.{u + 1} S :=
  extendRaise φ ⋙ cohomologyAt S q

theorem extendRaise_triangulated : (extendRaise φ).IsTriangulated :=
  inferInstanceAs (((uliftFunctor.{u + 1, u} R).mapDerivedCategory ⋙
    (totalDerivedExtensionScalars.{u, u, u + 1} φ).functor).IsTriangulated)

/-- The ring `R` in degree zero, in the two universes. -/
def raiseOne : (raise R).obj ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R R)) ≅
    (DerivedCategory.singleFunctor _ 0).obj (freeOne R) :=
  ((uliftFunctor.{u + 1, u} R).mapDerivedCategorySingleFunctor 0).app (ModuleCat.of R R)

private theorem exists_scalarIso : ∃ e : (extendRaise φ).obj
      ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R R)) ≅
        (DerivedCategory.singleFunctor _ 0).obj (freeOne S),
    (totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction.unit.app ((raise R).obj _) ≫
      (restrictScalars.{u + 1} φ).mapDerivedCategory.map e.hom =
        (raiseOne (R := R)).hom ≫ classAlong φ 0 :=
  (UniversalMap.unit (totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction ((raise R).obj _)).iso
    ((classAlong_universal φ 0).iso_comp raiseOne)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210 (setup). The derived extension of scalars of `R` is
`S`. -/
def scalarIso : (extendRaise φ).obj ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R R)) ≅
    (DerivedCategory.singleFunctor _ 0).obj (freeOne S) :=
  (exists_scalarIso φ).choose

/-- The isomorphism `scalarIso` sends `1` to `1`. -/
theorem scalarIso_unit :
    (totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction.unit.app ((raise R).obj _) ≫
      (restrictScalars.{u + 1} φ).mapDerivedCategory.map (scalarIso φ).hom =
        (raiseOne (R := R)).hom ≫ classAlong φ 0 :=
  (exists_scalarIso φ).choose_spec

/-- The extension of scalars of `R` has no cohomology in nonzero degrees. -/
theorem isZero_scalar {q : ℤ} (h : q ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) q).obj ((extendRaise φ).obj
      ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R R)))) := by
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ q).mapIso (scalarIso φ))
  rcases lt_or_gt_of_ne h with h | h
  · exact DerivedCategory.isZero_of_isGE _ 0 q h
  · exact DerivedCategory.isZero_of_isLE _ 0 q h

variable {K W : DerivedCategory (ModuleCat.{u} R)}
  {a : (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R R) ⟶ K} {j : K ⟶ W}
  {δ : W ⟶ ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R R))⟦(1 : ℤ)⟧}

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The unit `R → K` contributes zero to the second
cohomology after extension of scalars, and so does the boundary map of its cofibre. Hence the map to
the cofibre is an isomorphism on the second cohomology. -/
theorem isIso_toCofiber (hT : Triangle.mk a j δ ∈ distTriang (DerivedCategory (ModuleCat.{u} R))) :
    (reducedHomology φ 2).map a = 0 ∧ (reducedHomology φ 2).map δ = 0 ∧
      IsIso ((reducedHomology φ 2).map j) := by
  have := extendRaise_triangulated φ
  have h₂ := isZero_scalar φ (two_ne_zero : (2 : ℤ) ≠ 0)
  have h₃ := isZero_scalar φ (three_ne_zero : (3 : ℤ) ≠ 0)
  refine ⟨h₂.eq_of_src _ _, ?_, isIso_homology_second ((extendRaise φ).map_distinguished _ hT)
    (show (2 : ℤ) + 1 = 3 by norm_num) h₂ h₃⟩
  refine IsZero.eq_of_tgt (h₃.of_iso ?_) _ _
  exact (DerivedCategory.homologyFunctor _ 2).mapIso (((extendRaise φ).commShiftIso (1 : ℤ)).app _) ≪≫
    ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) 0).shiftIso 1 2 3 (by norm_num)).app _

end Extend

end Masullo.ADIV.LineConormal
