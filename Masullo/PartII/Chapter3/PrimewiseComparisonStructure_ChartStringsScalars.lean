module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStrings
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_PrecisionTwist
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsScalars_Imports

/-!
# The unit of a flat extension of scalars is universal

Complete, Theorem II.3.7.1.2, p. 202 (setup). A map `x : X ⟶ V Y` is universal (`UniversalMap`) if
every map `X ⟶ V E` factors uniquely through it. For an adjunction of exact functors a map of
complexes which is universal in every degree is universal in the derived category
(`universalMap_termwise`). For the restriction of scalars along a flat map `φ : A → S`, the lift to
the next universe of a universal map is universal (`universalMap_raise`), although the target of the
test maps need not come from the smaller universe. In particular this applies to the unit of the
derived extension of scalars.
-/

public section
noncomputable section

namespace Masullo.ADIV.StringCobar

open CategoryTheory CategoryTheory.Limits
attribute [local instance] HasDerivedCategory.standard

universe u v

section Universal

variable {C D : Type*} [Category* C] [Category* D] (V : D ⥤ C)

/-- A map `x : X ⟶ V Y` is universal if every map `X ⟶ V E` factors uniquely through `x`. -/
@[expose] def UniversalMap {X : C} {Y : D} (x : X ⟶ V.obj Y) : Prop :=
  ∀ E : D, Function.Bijective fun t : Y ⟶ E => x ≫ V.map t

variable {V}

/-- Two maps out of `Y` which agree after a universal map are equal. -/
theorem UniversalMap.ext {X : C} {Y E : D} {x : X ⟶ V.obj Y} (h : UniversalMap V x) {s t : Y ⟶ E}
    (e : x ≫ V.map s = x ≫ V.map t) : s = t := (h E).1 e

/-- Every map `X ⟶ V E` factors through a universal map. -/
theorem UniversalMap.exists {X : C} {Y E : D} {x : X ⟶ V.obj Y} (h : UniversalMap V x)
    (y : X ⟶ V.obj E) : ∃ t : Y ⟶ E, x ≫ V.map t = y := (h E).2 y

/-- A universal map followed by an isomorphism is universal. -/
theorem UniversalMap.comp_iso {X : C} {Y Y' : D} {x : X ⟶ V.obj Y} (h : UniversalMap V x)
    (e : Y ≅ Y') : UniversalMap V (x ≫ V.map e.hom) := fun E => by
  have : (fun t : Y' ⟶ E => (x ≫ V.map e.hom) ≫ V.map t) =
      (fun t => x ≫ V.map t) ∘ fun t => e.hom ≫ t :=
    funext fun t => by simp
  rw [this]
  exact (h E).comp ⟨fun s t hst => (cancel_epi e.hom).mp hst,
    fun t => ⟨e.inv ≫ t, e.hom_inv_id_assoc t⟩⟩

/-- A universal map preceded by an isomorphism is universal. -/
theorem UniversalMap.iso_comp {X X' : C} {Y : D} {x : X ⟶ V.obj Y} (h : UniversalMap V x)
    (e : X' ≅ X) : UniversalMap V (e.hom ≫ x) := fun E => by
  have : (fun t : Y ⟶ E => (e.hom ≫ x) ≫ V.map t) =
      (fun t => e.hom ≫ t) ∘ fun t => x ≫ V.map t :=
    funext fun t => by simp
  rw [this]
  exact Function.Bijective.comp ⟨fun s t hst => (cancel_epi e.hom).mp hst,
    fun t => ⟨e.inv ≫ t, e.hom_inv_id_assoc t⟩⟩ (h E)

/-- Two universal maps out of the same object differ by an isomorphism. -/
theorem UniversalMap.iso {X : C} {Y Y' : D} {x : X ⟶ V.obj Y} {y : X ⟶ V.obj Y'}
    (h : UniversalMap V x) (h' : UniversalMap V y) : ∃ e : Y ≅ Y', x ≫ V.map e.hom = y := by
  obtain ⟨s, hs⟩ := h.exists y
  obtain ⟨t, ht⟩ := h'.exists x
  exact ⟨⟨s, t, h.ext (by simp [reassoc_of% hs, ht]), h'.ext (by simp [reassoc_of% ht, hs])⟩, hs⟩

/-- The unit of an adjunction is universal. -/
theorem UniversalMap.unit {F : C ⥤ D} (ad : F ⊣ V) (X : C) : UniversalMap V (ad.unit.app X) :=
  fun E => by
    have h := (ad.homEquiv X E).bijective
    have : (fun t => ad.unit.app X ≫ V.map t) = ad.homEquiv X E :=
      funext fun t => (ad.homEquiv_unit X E t).symm
    rw [this]
    exact h

/-- A map between zero objects is universal. -/
theorem universalMap_zero [HasZeroMorphisms C] [HasZeroMorphisms D] {X : C} {Y : D} (hX : IsZero X) (hY : IsZero Y) (x : X ⟶ V.obj Y) :
    UniversalMap V x := fun _ => ⟨fun _ _ _ => hY.eq_of_src _ _, fun _ => ⟨0, hX.eq_of_src _ _⟩⟩

end Universal

section Termwise

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F : C ⥤ D} {V : D ⥤ C} [F.Additive] [V.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [PreservesFiniteLimits V] [PreservesFiniteColimits V]

private theorem css_unit {K D' E : Type*} [Category* K] [Category* D'] [Category* E] (Q : K ⥤ E)
    (V : D' ⥤ E) {P P' R : K} {X Y Z : D'} (a : P ⟶ P') (b : P' ⟶ R) (x : P ⟶ R)
    (i : Q.obj P' ⟶ V.obj X) (i' : Q.obj R ⟶ V.obj Z) (f : X ⟶ Y) (g : Y ⟶ X)
    (hx : a ≫ b = x) (y : X ⟶ Z) (w : Q.obj P ⟶ V.obj Y) (z : Y ⟶ Z) (hz : z = g ≫ y)
    (h₁ : w = Q.map a ≫ i ≫ V.map f) (h₂ : f ≫ g = 𝟙 X) (h₄ : Q.map b ≫ i' = i ≫ V.map y) :
    w ≫ V.map z = Q.map x ≫ i' := by
  rw [h₁, hz, ← hx, Q.map_comp, Category.assoc, Category.assoc, Category.assoc, h₄,
    ← V.map_comp, reassoc_of% h₂]

/-- A map of complexes which is universal in every degree is universal in the derived category. -/
theorem universalMap_termwise (ad : F ⊣ V) {P : CochainComplex C ℤ} {R : CochainComplex D ℤ}
    (x : P ⟶ (V.mapHomologicalComplex (.up ℤ)).obj R)
    (h : ∀ n, UniversalMap V (x.f n)) :
    UniversalMap V.mapDerivedCategory
      (DerivedCategory.Q.map x ≫ V.mapDerivedCategoryFactors.inv.app R) := by
  let ac := ad.mapHomologicalComplex (ComplexShape.up ℤ)
  let y := (ac.homEquiv P R).symm x
  have hx : ac.unit.app P ≫ (V.mapHomologicalComplex (.up ℤ)).map y = x := by
    exact (ac.homEquiv_unit P R y).symm.trans ((ac.homEquiv P R).apply_symm_apply x)
  have hy (n : ℤ) : IsIso (y.f n) := by
    obtain ⟨e, he⟩ := (UniversalMap.unit ad (P.X n)).iso (h n)
    have : y.f n = e.hom := (UniversalMap.unit ad (P.X n)).ext
      ((HomologicalComplex.congr_hom hx n).trans he.symm)
    exact this ▸ e.isIso_hom
  have hi : IsIso y := HomologicalComplex.Hom.isIso_of_components y
  have h₁ := mapDerivedCategoryAdjunction_unit_app_Q ad P
  have h₂ := UniversalMap.unit (CategoryTheory.Adjunction.mapDerivedCategory ad)
    (DerivedCategory.Q.obj P)
  let e := F.mapDerivedCategoryFactors.app P ≪≫ DerivedCategory.Q.mapIso (asIso y)
  have h₃ := h₂.comp_iso e
  have h₄ := V.mapDerivedCategoryFactors.inv.naturality y
  refine cast (congrArg (UniversalMap _) ?_) h₃
  exact css_unit DerivedCategory.Q V.mapDerivedCategory _ _ _ _ _ _ _ hx _ _ _ rfl h₁
    (F.mapDerivedCategoryFactors.inv_hom_id_app P) h₄

end Termwise

section Modules

open ModuleCat
open scoped TensorProduct

variable {A S : Type u} [CommRing A] [CommRing S] (φ : A →+* S)

/-- Extension of scalars along a flat map is exact. -/
theorem extendScalars_exact (hφ : φ.Flat) :
    (extendScalars.{u, u, max u v} φ).Additive ∧ PreservesFiniteLimits (extendScalars.{u, u, max u v} φ) ∧
      PreservesFiniteColimits (extendScalars.{u, u, max u v} φ) := by
  have h := (extendRestrictScalarsAdj.{max u v, u, u} φ).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits (extendScalars.{u, u, max u v} φ) :=
    inferInstance
  exact ⟨(extendRestrictScalarsAdj.{max u v, u, u} φ).left_adjoint_additive, extendScalars_preservesFiniteLimits_of_flat φ hφ, this⟩

variable (S) in
/-- The unit `A → S` is universal among `A`-linear maps to `S`-modules. -/
theorem universalMap_one [Algebra A S] : UniversalMap (restrictScalars.{u} (algebraMap A S))
    (X := ModuleCat.of A A) (Y := ModuleCat.of S S)
    (ModuleCat.ofHom (Y := (restrictScalars.{u} (algebraMap A S)).obj (ModuleCat.of S S))
      { toFun := algebraMap A S
        map_add' := map_add (algebraMap A S)
        map_smul' := map_mul (algebraMap A S) }) := by
  intro E
  refine ⟨fun s t h => ?_, fun y => ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    have := ConcreteCategory.congr_hom h (1 : A)
    change s.hom (algebraMap A S 1) = t.hom (algebraMap A S 1) at this
    rwa [map_one] at this
  · let e : E := y.hom (1 : A)
    refine ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton S E e), ?_⟩
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change algebraMap A S 1 • e = e
    rw [map_one, one_smul]

/-- The identity from restriction followed by the universe lift. -/
@[expose] def liftRestrict : restrictScalars.{u} φ ⋙ uliftFunctor.{u + 1, u} A ≅
    uliftFunctor.{u + 1, u} S ⋙ restrictScalars.{u + 1} φ :=
  NatIso.ofComponents (fun M => LinearEquiv.toModuleIso
    (show (uliftFunctor.{u+1,u} A).obj ((restrictScalars.{u} φ).obj M) ≃ₗ[A]
        (restrictScalars.{u+1} φ).obj ((uliftFunctor.{u+1,u} S).obj M) from
      { toFun := id
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })) (fun _ => rfl)

/-- Extension of scalars commutes with the universe lift. -/
theorem universalMap_lift (M : ModuleCat.{u} A) : UniversalMap (restrictScalars.{u + 1} φ)
    ((uliftFunctor.{u + 1, u} A).map ((extendRestrictScalarsAdj.{u, u, u} φ).unit.app M) ≫
      (liftRestrict φ).hom.app _) := by
  let ad := extendRestrictScalarsAdj.{u + 1, u, u} φ
  let W := (uliftFunctor.{u + 1, u} A)
  let x := W.map ((extendRestrictScalarsAdj.{u, u, u} φ).unit.app M) ≫ (liftRestrict φ).hom.app _
  let g := (ad.homEquiv _ _).symm x
  have hx : ad.unit.app (W.obj M) ≫ (restrictScalars φ).map g = x :=
    (ad.homEquiv_unit _ _ g).symm.trans (Equiv.apply_symm_apply _ _)
  have hg : IsIso g := by
    let := φ.toAlgebra
    let e := TensorProduct.congr (LinearEquiv.refl A S) (ULift.moduleEquiv : ULift.{u + 1} M ≃ₗ[A] M)
    have he (z : (extendScalars.{u, u, u + 1} φ).obj (W.obj M)) : (g.hom z).down = e z := by
      induction z using TensorProduct.inductionOn with
      | tmul s₀ m =>
        let s : S := s₀
        let t : (extendScalars.{u, u, u + 1} φ).obj (W.obj M) := (ad.unit.app (W.obj M)).hom m
        let t' : (extendScalars.{u, u, u} φ).obj M :=
          ((extendRestrictScalarsAdj.{u, u, u} φ).unit.app M).hom m.down
        have h : (g.hom t).down = t' := congrArg ULift.down (ConcreteCategory.congr_hom hx m)
        have h₁ : s • t = (s ⊗ₜ[A] m : S ⊗[A] ULift.{u + 1} M) :=
          congrArg (fun r : S => (r ⊗ₜ[A] m : S ⊗[A] ULift.{u + 1} M)) (mul_one s)
        have h₂ : s • t' = (s ⊗ₜ[A] m.down : S ⊗[A] M) :=
          congrArg (fun r : S => (r ⊗ₜ[A] m.down : S ⊗[A] M)) (mul_one s)
        refine (congrArg (fun z => (g.hom z).down) h₁.symm).trans ?_
        refine (congrArg ULift.down (map_smul g.hom s t)).trans ?_
        exact (congrArg (s • ·) h).trans h₂
      | add x y hx hy =>
        exact (congrArg ULift.down (map_add g.hom x y)).trans
          ((congrArg₂ (· + ·) hx hy).trans (map_add e x y).symm)
    refine (ConcreteCategory.isIso_iff_bijective g).mpr ⟨fun x y h => e.injective ?_, fun y => ?_⟩
    · exact (he x).symm.trans ((congrArg ULift.down h).trans (he y))
    · exact ⟨e.symm y.down, ULift.ext ((he _).trans (e.apply_symm_apply _))⟩
  exact cast (congrArg (UniversalMap _) hx) ((UniversalMap.unit ad (W.obj M)).comp_iso (asIso g))

end Modules

section Derived

open ModuleCat Masullo.ADIV.CompletedSupplements Masullo.PartII.Chapter2
open Masullo.ADIV.PrimewiseComparisonUncompleted

variable {A S : Type u} [CommRing A] [CommRing S] (φ : A →+* S)

private theorem css_lift_paste {K₁ K₂ D₁ D₂ D₄ : Type*} [Category* K₁] [Category* K₂]
    [Category* D₁] [Category* D₂] [Category* D₄]
    (Q₁ : K₁ ⥤ D₁) (Q₂ : K₂ ⥤ D₂)
    (W : D₁ ⥤ D₂) (V : D₄ ⥤ D₂) (W' : K₁ ⥤ K₂) {P P' : K₁} (a : P ⟶ P') {X : D₁}
    (f : Q₁.obj P' ⟶ X) (f' : X ⟶ Q₁.obj P') (hf : f ≫ f' = 𝟙 _)
    (w : Q₁ ⋙ W ⟶ W' ⋙ Q₂) (w' : Q₂.obj (W'.obj P) ⟶ W.obj (Q₁.obj P))
    (hw : w' ≫ w.app P = 𝟙 _) {R : K₂} (b : W'.obj P' ⟶ R) {Y Y' : D₄} (g : Q₂.obj R ⟶ V.obj Y)
    (h : Y ⟶ Y') (r : W.obj X ⟶ V.obj Y')
    (hr : r = W.map f' ≫ w.app P' ≫ Q₂.map b ≫ g ≫ V.map h) :
    w' ≫ W.map (Q₁.map a ≫ f) ≫ r = (Q₂.map (W'.map a ≫ b) ≫ g) ≫ V.map h := by
  have n := w.naturality a
  simp only [Functor.comp_map] at n
  rw [hr, W.map_comp, Category.assoc, ← W.map_comp_assoc f f', hf, W.map_id, Category.id_comp,
    reassoc_of% n, reassoc_of% hw, Q₂.map_comp]
  simp only [Category.assoc]

private theorem css_lift_end {D₁ D₂ D₃ D₄ : Type*} [Category* D₁] [Category* D₂] [Category* D₃]
    [Category* D₄] (W : D₁ ⥤ D₂) (W' : D₃ ⥤ D₄) (V : D₃ ⥤ D₁) (V' : D₄ ⥤ D₂)
    (r : V ⋙ W ⟶ W' ⋙ V') {P K : D₁} {R Y : D₃} {Z : D₂} (v : P ⟶ V.obj R) (j : R ⟶ Y)
    (k : P ⟶ K) (x : K ⟶ V.obj Y) (w : Z ⟶ W.obj P) (z : Z ⟶ V'.obj (W'.obj R))
    (hj : v ≫ V.map j = k ≫ x) (h : w ≫ W.map v ≫ r.app R = z) :
    z ≫ V'.map (W'.map j) = (w ≫ W.map k) ≫ W.map x ≫ r.app Y := by
  have n := r.naturality j
  simp only [Functor.comp_map] at n
  rw [← h, Category.assoc, Category.assoc, Category.assoc, ← n, ← W.map_comp_assoc, hj,
    W.map_comp, Category.assoc]

/-- The universe lift of a universal map, for the restriction of scalars along a flat map. -/
theorem universalMap_raise (hφ : φ.Flat) {K : DerivedCategory (ModuleCat.{u} A)}
    {Y : DerivedCategory (ModuleCat.{u} S)}
    (x : K ⟶ (restrictScalars.{u} φ).mapDerivedCategory.obj Y)
    (hx : UniversalMap (restrictScalars.{u} φ).mapDerivedCategory x) :
    UniversalMap (restrictScalars.{u + 1} φ).mapDerivedCategory
      ((raise A).map x ≫ (restrictRaise φ).hom.app Y) := by
  obtain ⟨_, _, _⟩ := extendScalars_exact.{u, u} φ hφ
  obtain ⟨_, _, _⟩ := extendScalars_exact.{u, u + 1} φ hφ
  let V := restrictScalars.{u} φ
  let V' := restrictScalars.{u + 1} φ
  let F := extendScalars.{u, u, u} φ
  let W := uliftFunctor.{u + 1, u} A
  let W' := uliftFunctor.{u + 1, u} S
  let ad := extendRestrictScalarsAdj.{u, u, u} φ
  let P := DerivedCategory.Q.objPreimage K
  let k : DerivedCategory.Q.obj P ≅ K := DerivedCategory.Q.objObjPreimageIso K
  let a := (NatTrans.mapHomologicalComplex ad.unit (.up ℤ)).app P
  let R := (F.mapHomologicalComplex (.up ℤ)).obj P
  have h₀ : UniversalMap V.mapDerivedCategory
      (DerivedCategory.Q.map a ≫ V.mapDerivedCategoryFactors.inv.app R) :=
    universalMap_termwise ad (P := P) (R := R) a fun n => UniversalMap.unit ad (P.X n)
  obtain ⟨j, hj⟩ := h₀.iso (hx.iso_comp k)
  let b := (NatTrans.mapHomologicalComplex (liftRestrict φ).hom (.up ℤ)).app R
  have h₁ : UniversalMap V'.mapDerivedCategory
      (DerivedCategory.Q.map ((W.mapHomologicalComplex (.up ℤ)).map a ≫ b) ≫
        V'.mapDerivedCategoryFactors.inv.app ((W'.mapHomologicalComplex (.up ℤ)).obj R)) :=
    universalMap_termwise (extendRestrictScalarsAdj.{u + 1, u, u} φ)
      (P := (W.mapHomologicalComplex (.up ℤ)).obj P)
      (R := (W'.mapHomologicalComplex (.up ℤ)).obj R) _ fun n => universalMap_lift φ (P.X n)
  have hr : (restrictRaise φ).hom.app (DerivedCategory.Q.obj R) = _ :=
    Functor.mapDerivedCategorySquareIso_hom_app_Q
      (liftRestrict φ) R
  have h₂ := css_lift_paste DerivedCategory.Q DerivedCategory.Q W.mapDerivedCategory
    V'.mapDerivedCategory (W.mapHomologicalComplex (.up ℤ)) a
    (V.mapDerivedCategoryFactors.inv.app R) (V.mapDerivedCategoryFactors.hom.app R)
    (V.mapDerivedCategoryFactors.inv_hom_id_app R) W.mapDerivedCategoryFactors.hom
    (W.mapDerivedCategoryFactors.inv.app P) (W.mapDerivedCategoryFactors.inv_hom_id_app P) b
    (V'.mapDerivedCategoryFactors.inv.app ((W'.mapHomologicalComplex (.up ℤ)).obj R)) (W'.mapDerivedCategoryFactors.inv.app R) _ hr
  have h₃ := (h₁.comp_iso (W'.mapDerivedCategoryFactors.symm.app R)).comp_iso
    ((raise S).mapIso j)
  let i : DerivedCategory.Q.obj ((W.mapHomologicalComplex (.up ℤ)).obj P) ≅ (raise A).obj K :=
    W.mapDerivedCategoryFactors.symm.app P ≪≫ (raise A).mapIso k
  have h₄ := h₃.iso_comp i.symm
  refine cast (congrArg (UniversalMap _) ?_) h₄
  refine (Iso.inv_comp_eq i).mpr ?_
  exact css_lift_end (raise A) (raise S) V.mapDerivedCategory V'.mapDerivedCategory
    (restrictRaise φ).hom _ _ _ _ _ _ hj h₂

private theorem css_single_paste {K D : Type*} [Category* K] [Category* D] (Q : K ⥤ D)
    {X Y Z : K} (g : X ⟶ Y) (s : Y ⟶ Z) {T : D} (i : Q.obj Z ⟶ T) (i' : T ⟶ Q.obj Z)
    (t : Q.obj Y ⟶ T) (h : t ≫ i' = Q.map s) (h' : i' ≫ i = 𝟙 T) :
    Q.map (g ≫ s) ≫ i = Q.map g ≫ t := by
  rw [Q.map_comp, Category.assoc, ← h, Category.assoc, h', Category.comp_id]

private theorem css_single {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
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

/-- A universal map of modules is universal in degree zero of the derived category. -/
theorem universalMap_single (hφ : φ.Flat) {M : ModuleCat.{u} A} {M' : ModuleCat.{u} S}
    (g : M ⟶ (restrictScalars.{u} φ).obj M') (h : UniversalMap (restrictScalars.{u} φ) g) :
    UniversalMap (restrictScalars.{u} φ).mapDerivedCategory
      ((DerivedCategory.singleFunctor _ 0).map g ≫
        ((restrictScalars.{u} φ).mapDerivedCategorySingleFunctor 0).inv.app M') := by
  obtain ⟨_, _, _⟩ := extendScalars_exact.{u, u} φ hφ
  have h₁ := universalMap_termwise (extendRestrictScalarsAdj.{u, u, u} φ)
    ((HomologicalComplex.single _ (.up ℤ) 0).map g ≫
      (HomologicalComplex.singleMapHomologicalComplex (restrictScalars.{u} φ) (.up ℤ) 0).inv.app M')
    (css_single g h)
  refine cast (congrArg (UniversalMap _) ?_) h₁
  have h₂ := (restrictScalars.{u} φ).mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app M'
  have h₃ := (restrictScalars.{u} φ).mapDerivedCategoryFactors.hom_inv_id_app
    ((HomologicalComplex.single _ (.up ℤ) 0).obj M')
  exact css_single_paste DerivedCategory.Q _ _ _ _ _ h₂ h₃

end Derived

end Masullo.ADIV.StringCobar
