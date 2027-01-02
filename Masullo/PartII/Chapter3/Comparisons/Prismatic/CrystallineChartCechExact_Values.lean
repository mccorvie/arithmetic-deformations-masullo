module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCechExact_Resolution

/-!
# Sections of a sheaf on a simplicial object of the site

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `V` be a simplicial object of a site, written as a functor `Δ ⥤ Cᵒᵖ`, and let `P` be a presheaf
of sets with a map from the simplicial presheaf represented by `V`. Let `I` be an abelian sheaf.

* `valueAt` is the value at a point of `P` of a map from the free abelian sheaf on `P` to `I`. Such
  maps are the same as compatible families of values (`free_hom_ext`, `free_hom_exists`).
* `sectionsComplex V I` is the alternating complex of the groups `I(V₀) → I(V₁) → ⋯`.
* `sectionsAugmentation` is its augmentation by the sections of `I` on `P`. In degree zero it is the
  value at the point of `P` given by `V₀` (`sectionsAugmentation_zero`).
* If the free abelian sheaves on `V` resolve the one on `P`, then the augmented complex is exact for
  the sheaves of `ExtendsTorsionFree` (`sectionsAugmentation_quasiIso`, `sections_exact_succ`). In
  degree zero this holds for all abelian sheaves (`sections_exact_zero`).
* The augmentation is natural in all data (`sectionsAugmentation_natural`).
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.SiteCech

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open CategoryTheory.SimplicialObject.Augmented
open scoped Simplicial

universe u

variable {C : Type (u+1)} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{u+1}]

section Value

variable {P Q : Cᵒᵖ ⥤ Type (u+1)} {I I' : Sheaf J AddCommGrpCat.{u+1}}

/-- The value at the point `y` of `P` of a map from the free abelian sheaf on `P`. -/
@[expose] def valueAt (I : Sheaf J AddCommGrpCat.{u+1}) {Y : Cᵒᵖ} (y : P.obj Y) :
    ((Presheaf.freeAbelianSheaf J).obj P ⟶ I) →+ I.obj.obj Y where
  toFun a := a.hom.app Y ((toSheafify J (P ⋙ AddCommGrpCat.free)).app Y (FreeAddCommGroup.of y))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem valueAt_eq {Y : Cᵒᵖ} (y : P.obj Y) (a : (Presheaf.freeAbelianSheaf J).obj P ⟶ I) :
    valueAt I y a = ((Presheaf.freeAbelianSheafAdj J).homEquiv P I a).app Y y := by
  rfl

/-- The values are compatible with restriction. -/
theorem valueAt_restrict {Y Z : Cᵒᵖ} (k : Y ⟶ Z) (y : P.obj Y)
    (a : (Presheaf.freeAbelianSheaf J).obj P ⟶ I) :
    I.obj.map k (valueAt I y a) = valueAt I (P.map k y) a :=
  (ConcreteCategory.congr_hom (((Presheaf.freeAbelianSheafAdj J).homEquiv P I a).naturality k)
    y).symm

/-- The values after a map of presheaves of sets. -/
theorem valueAt_map (t : P ⟶ Q) {Y : Cᵒᵖ} (y : P.obj Y)
    (a : (Presheaf.freeAbelianSheaf J).obj Q ⟶ I) :
    valueAt I y ((Presheaf.freeAbelianSheaf J).map t ≫ a) = valueAt I (t.app Y y) a :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    ((Presheaf.freeAbelianSheafAdj J).homEquiv_naturality_left t a) Y) y

/-- The values are natural in the sheaf. -/
theorem valueAt_comp (b : I ⟶ I') {Y : Cᵒᵖ} (y : P.obj Y)
    (a : (Presheaf.freeAbelianSheaf J).obj P ⟶ I) :
    valueAt I' y (a ≫ b) = b.hom.app Y (valueAt I y a) := rfl

/-- A map from a free abelian sheaf is determined by its values. -/
theorem free_hom_ext {a b : (Presheaf.freeAbelianSheaf J).obj P ⟶ I}
    (h : ∀ (Y : Cᵒᵖ) (y : P.obj Y), valueAt I y a = valueAt I y b) : a = b :=
  ((Presheaf.freeAbelianSheafAdj J).homEquiv P I).injective
    (NatTrans.ext (funext fun Y => ConcreteCategory.hom_ext _ _ (h Y)))

private theorem valueAt_symm
    (t : P ⟶ (sheafToPresheaf J AddCommGrpCat.{u+1} ⋙ Presheaf.forgetAbelian).obj I)
    {Y : Cᵒᵖ} (y : P.obj Y) :
    valueAt I y (((Presheaf.freeAbelianSheafAdj J).homEquiv P I).symm t) = t.app Y y := by
  obtain ⟨a, rfl⟩ := ((Presheaf.freeAbelianSheafAdj J).homEquiv P I).surjective t
  rw [Equiv.symm_apply_apply]
  exact valueAt_eq y a

private def familyMap (s : ∀ Y : Cᵒᵖ, P.obj Y → I.obj.obj Y)
    (h : ∀ ⦃Y Z : Cᵒᵖ⦄ (k : Y ⟶ Z) (y : P.obj Y), I.obj.map k (s Y y) = s Z (P.map k y)) :
    P ⟶ (sheafToPresheaf J AddCommGrpCat.{u+1} ⋙ Presheaf.forgetAbelian).obj I where
  app Y := ↾(s Y)
  naturality _ _ k := ConcreteCategory.hom_ext (C := Type (u+1)) _ _ fun y => (h k y).symm

/-- Every compatible family of values comes from a map of the free abelian sheaf. -/
theorem free_hom_exists (s : ∀ Y : Cᵒᵖ, P.obj Y → I.obj.obj Y)
    (h : ∀ ⦃Y Z : Cᵒᵖ⦄ (k : Y ⟶ Z) (y : P.obj Y), I.obj.map k (s Y y) = s Z (P.map k y)) :
    ∃ a : (Presheaf.freeAbelianSheaf J).obj P ⟶ I, ∀ (Y : Cᵒᵖ) (y : P.obj Y),
      valueAt I y a = s Y y :=
  ⟨((Presheaf.freeAbelianSheafAdj J).homEquiv P I).symm (familyMap s h),
    fun _ y => valueAt_symm (familyMap s h) y⟩

/-- The point of a represented presheaf given by the identity. -/
@[expose] def point (X : C) : (uliftYoneda.{u+1}.obj X).obj (op X) := ULift.up (𝟙 X)

/-- Maps from the free abelian sheaf on a represented presheaf are sections. -/
theorem valueAt_point_bijective (I : Sheaf J AddCommGrpCat.{u+1}) (X : C) :
    Function.Bijective (valueAt I (point X)) := by
  have e (Y : Cᵒᵖ) (y : (uliftYoneda.{u+1}.obj X).obj Y) :
      (uliftYoneda.{u+1}.obj X).map y.down.op (point X) = y :=
    ULift.ext (Category.comp_id y.down)
  refine ⟨fun a b h => free_hom_ext fun Y y => ?_, fun s => ?_⟩
  · have h' := congrArg (I.obj.map y.down.op) h
    rw [valueAt_restrict, valueAt_restrict, e] at h'
    exact h'
  · obtain ⟨a, ha⟩ := free_hom_exists (P := uliftYoneda.{u+1}.obj X) (I := I)
      (fun Y y => I.obj.map y.down.op s) (fun _ _ k y =>
        (ConcreteCategory.congr_hom (I.obj.map_comp y.down.op k) s).symm)
    refine ⟨a, (ha _ _).trans ?_⟩
    exact ConcreteCategory.congr_hom (I.obj.map_id (op X)) s

/-- Maps from the free abelian sheaf on a represented presheaf, as the group of sections. -/
@[expose] def pointIso (I : Sheaf J AddCommGrpCat.{u+1}) (X : C) :
    (preadditiveYoneda.obj I).obj (op ((Presheaf.freeAbelianSheaf J).obj
      (uliftYoneda.{u+1}.obj X))) ≅ I.obj.obj (op X) :=
  (AddEquiv.ofBijective (valueAt I (point X)) (valueAt_point_bijective I X)).toAddCommGrpIso

/-- A map of represented presheaves induces the restriction of sections. -/
theorem pointIso_natural (I : Sheaf J AddCommGrpCat.{u+1}) {X Y : C} (k : X ⟶ Y) :
    (preadditiveYoneda.obj I).map ((Presheaf.freeAbelianSheaf J).map
      (uliftYoneda.{u+1}.map k)).op ≫ (pointIso I X).hom =
      (pointIso I Y).hom ≫ I.obj.map k.op := by
  refine ConcreteCategory.hom_ext _ _ fun a => ?_
  refine (valueAt_map (uliftYoneda.{u+1}.map k) (point X) a).trans ?_
  refine Eq.trans ?_ (valueAt_restrict k.op (point Y) a).symm
  exact congrArg (fun y : (uliftYoneda.{u+1}.obj Y).obj (op X) => valueAt I y a)
    (ULift.ext ((Category.id_comp k).trans (Category.comp_id k).symm))

end Value

section Complex

variable (V : SimplexCategory ⥤ Cᵒᵖ) (P : Cᵒᵖ ⥤ Type (u+1))
  (t : V.leftOp ⋙ uliftYoneda.{u+1} ⟶ (SimplicialObject.const _).obj P)
  (I : Sheaf J AddCommGrpCat.{u+1})

/-- The represented simplicial presheaf with its map to `P`. -/
@[expose] def augmented : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type (u+1)) where
  left := V.leftOp ⋙ uliftYoneda.{u+1}
  right := P
  hom := t

/-- The groups of sections of `I` on the simplices of `V`. -/
@[expose] def sectionsCosimplicial : CosimplicialObject AddCommGrpCat.{u+1} := V ⋙ I.obj

/-- The alternating complex of the groups of sections of `I` on the simplices of `V`. -/
@[expose] def sectionsComplex : CochainComplex AddCommGrpCat.{u+1} ℕ :=
  (alternatingCofaceMapComplex AddCommGrpCat.{u+1}).obj (sectionsCosimplicial V I)

private theorem coface_d (X : CosimplicialObject AddCommGrpCat.{u+1}) (n : ℕ) :
    ((alternatingCofaceMapComplex AddCommGrpCat.{u+1}).obj X).d n (n+1) =
      AlternatingCofaceMapComplex.objD X n := by
  simp [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj]

/-- The differential is the alternating sum of the restrictions along the faces. -/
theorem sectionsComplex_d (n : ℕ) : (sectionsComplex V I).d n (n+1) =
    ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • I.obj.map (V.map (SimplexCategory.δ i)) :=
  coface_d (sectionsCosimplicial V I) n

/-- The sections of `I` on the presheaf of sets `P`. -/
@[expose] def sectionsOn : AddCommGrpCat.{u+1} :=
  AddCommGrpCat.of ((Presheaf.freeAbelianSheaf J).obj P ⟶ I)

private theorem compare_d (n : ℕ) :
    (pointIso I (V.obj ⦋n⦌).unop).hom ≫ (sectionsComplex V I).d n (n+1) =
      ((freeAbelianSheafHomCx J (augmented V P t)).obj I).d n (n+1) ≫
        (pointIso I (V.obj ⦋n+1⦌).unop).hom := by
  rw [sectionsComplex_d, freeAbelianSheafHomCx_obj_d]
  simp only [SimplicialObject.freeAbelianSheafComplexFunctor, Functor.comp_obj,
    alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, op_sum, op_zsmul,
    Functor.map_sum, Functor.map_zsmul]
  erw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
    (pointIso_natural I (V.map (SimplexCategory.δ i)).unop).symm

/-- The maps from the free resolution to `I` are the sections on the simplices. -/
@[expose] def compareIso :
    (freeAbelianSheafHomCx J (augmented V P t)).obj I ≅ sectionsComplex V I :=
  HomologicalComplex.Hom.isoOfComponents (fun n => pointIso I (V.obj ⦋n⦌).unop) (by
    rintro i _ rfl
    exact compare_d V P t I i)

/-- The augmentation of the complex of sections on `V` by the sections on `P`. -/
@[expose] def sectionsAugmentation :
    (CochainComplex.single₀ AddCommGrpCat.{u+1}).obj (sectionsOn P I) ⟶ sectionsComplex V I :=
  freeAbelianSheafEpsNat J (augmented V P t) I ≫ (compareIso V P t I).hom

/-- The point of `P` given by the vertices `V₀`. -/
@[expose] def basePoint : P.obj (V.obj ⦋0⦌) :=
  (t.app (op ⦋0⦌)).app (V.obj ⦋0⦌) (point (V.obj ⦋0⦌).unop)

/-- In degree zero the augmentation is the value at the point given by `V₀`. -/
theorem sectionsAugmentation_zero :
    (sectionsAugmentation V P t I).f 0 = AddCommGrpCat.ofHom (valueAt I (basePoint V P t)) := by
  have h : (freeAbelianSheafEpsNat J (augmented V P t) I).f 0 =
      freeAbelianSheafEpsZero J (augmented V P t) I := by
    rw [freeAbelianSheafEpsNat, HomologicalComplex.mkHomFromSingle_f]
    exact Category.id_comp _
  refine (HomologicalComplex.comp_f _ _ _).trans ((congrArg (· ≫ _) h).trans ?_)
  exact ConcreteCategory.hom_ext _ _ fun a => valueAt_map (t.app (op ⦋0⦌)) _ a

/-- Evaluation at the base point is restriction along the augmentation of the free resolution. -/
theorem valueAt_basePoint (a : (Presheaf.freeAbelianSheaf J).obj P ⟶ I) :
    valueAt I (basePoint V P t) a =
      valueAt I (point (V.obj ⦋0⦌).unop) (freeAbelianSheafAugZero J (augmented V P t) ≫ a) :=
  (valueAt_map (t.app (op ⦋0⦌)) _ a).symm

variable {V P t I}

/-- If the free abelian sheaves on `V` resolve the free abelian sheaf on `P`, then the augmented
complex of sections is exact. -/
theorem sectionsAugmentation_quasiIso
    (h : QuasiIso (freeAbelianSheafAugmentation J (augmented V P t)))
    (hI : ExtendsTorsionFree J I) : QuasiIso (sectionsAugmentation V P t I) :=
  (quasiIso_iff_comp_right (freeAbelianSheafEpsNat J (augmented V P t) I)
    (compareIso V P t I).hom).2 (quasiIso_sections h hI)

/-- A section over `P` is determined by its value on `V₀`. This holds for every abelian sheaf. -/
theorem valueAt_basePoint_injective
    (h : QuasiIso (freeAbelianSheafAugmentation J (augmented V P t))) :
    Function.Injective (valueAt I (basePoint V P t)) := fun a b e => by
  have := augZero_epi h
  rw [valueAt_basePoint, valueAt_basePoint] at e
  exact (cancel_epi (freeAbelianSheafAugZero J (augmented V P t))).1
    ((valueAt_point_bijective I _).injective e)

/-- A section over `V₀` comes from `P` if and only if its two restrictions to `V₁` agree. This
holds for every abelian sheaf. -/
theorem sections_exact_zero (h : QuasiIso (freeAbelianSheafAugmentation J (augmented V P t))) :
    Function.Exact (valueAt I (basePoint V P t)) ((sectionsComplex V I).d 0 1).hom := by
  have comm (b : (Presheaf.freeAbelianSheaf J).obj
      ((V.leftOp ⋙ uliftYoneda.{u+1}).obj (op ⦋0⦌)) ⟶ I) :
      (sectionsComplex V I).d 0 1 (valueAt I (point (V.obj ⦋0⦌).unop) b) =
        valueAt I (point (V.obj ⦋1⦌).unop)
          (((SimplicialObject.freeAbelianSheafComplexFunctor J).obj
            (augmented V P t).left).d 1 0 ≫ b) :=
    ConcreteCategory.congr_hom (compare_d V P t I 0) b
  refine fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨b, rfl⟩ := (valueAt_point_bijective I (V.obj ⦋0⦌).unop).surjective x
    have hb := (valueAt_point_bijective I (V.obj ⦋1⦌).unop).injective
      (((comm b).symm.trans hx).trans (map_zero _).symm)
    obtain ⟨a, ha⟩ := CokernelCofork.IsColimit.desc' (augZeroIsCokernel h) b hb
    exact ⟨a, (valueAt_basePoint V P t I a).trans (congrArg (valueAt I _) ha)⟩
  · rintro ⟨a, rfl⟩
    refine (congrArg ((sectionsComplex V I).d 0 1) (valueAt_basePoint V P t I a)).trans
      ((comm _).trans ?_)
    have e : ((SimplicialObject.freeAbelianSheafComplexFunctor J).obj
        (augmented V P t).left).d 1 0 ≫ freeAbelianSheafAugZero J (augmented V P t) ≫ a = 0 :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a)
        (d_comp_freeAbelianSheafAugZero J (augmented V P t) 1)).trans zero_comp)
    exact (congrArg (valueAt I _) e).trans (map_zero _)

/-- In positive degrees every cocycle on the simplices of `V` is a coboundary. -/
theorem sections_exact_succ (h : QuasiIso (freeAbelianSheafAugmentation J (augmented V P t)))
    (hI : ExtendsTorsionFree J I) (i : ℕ) :
    Function.Exact ((sectionsComplex V I).d i (i+1)).hom
      ((sectionsComplex V I).d (i+1) (i+2)).hom := by
  have e : (sectionsComplex V I).ExactAt (i+1) :=
    (exactAt_sections h hI i).of_iso (compareIso V P t I)
  rw [HomologicalComplex.exactAt_iff' _ i (i+1) (i+2) (by simp) (by simp)] at e
  exact (ShortComplex.ab_exact_iff_function_exact _).1 e

end Complex

section Natural

/-- The free resolution is natural in the augmented simplicial presheaf. -/
theorem freeAugmentation_natural {K K' : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type (u+1))}
    (m : K ⟶ K') :
    (SimplicialObject.freeAbelianSheafComplexFunctor J).map m.left ≫
        freeAbelianSheafAugmentation J K' =
      freeAbelianSheafAugmentation J K ≫ (ChainComplex.single₀ _).map
        ((Presheaf.freeAbelianSheaf J).map m.right) :=
  AlternatingFaceMapComplex.ε.naturality
    (((SimplicialObject.Augmented.whiskering (Cᵒᵖ ⥤ Type (u+1))
      (Sheaf J AddCommGrpCat.{u+1})).obj (Presheaf.freeAbelianSheaf J)).map m)

variable {V V' : SimplexCategory ⥤ Cᵒᵖ} {P P' : Cᵒᵖ ⥤ Type (u+1)}
  {t : V.leftOp ⋙ uliftYoneda.{u+1} ⟶ (SimplicialObject.const _).obj P}
  {t' : V'.leftOp ⋙ uliftYoneda.{u+1} ⟶ (SimplicialObject.const _).obj P'}
  {I I' : Sheaf J AddCommGrpCat.{u+1}}

/-- Restriction of sections on presheaves of sets, together with a map of coefficients. -/
@[expose] def sectionsOnMap (q : P' ⟶ P) (b : I ⟶ I') : sectionsOn P I ⟶ sectionsOn P' I' :=
  AddCommGrpCat.ofHom
    { toFun := fun a => (Presheaf.freeAbelianSheaf J).map q ≫ a ≫ b
      map_zero' := by rw [zero_comp, comp_zero]
      map_add' := fun a a' => by rw [Preadditive.add_comp, Preadditive.comp_add] }

theorem sectionsOnMap_apply (q : P' ⟶ P) (b : I ⟶ I')
    (a : (Presheaf.freeAbelianSheaf J).obj P ⟶ I) :
    sectionsOnMap q b a = (Presheaf.freeAbelianSheaf J).map q ≫ a ≫ b := rfl

private theorem functor_id {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] (F : 𝒜 ⥤ ℬ) {X : 𝒜} {Y : ℬ}
    (a : F.obj X ⟶ Y) : F.map (𝟙 X) ≫ a ≫ 𝟙 Y = a := by
  rw [F.map_id, Category.id_comp, Category.comp_id]

private theorem functor_comp {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] (F : 𝒜 ⥤ ℬ)
    {X X' X'' : 𝒜} {Y Y' Y'' : ℬ} (q : X' ⟶ X) (q' : X'' ⟶ X') (a : F.obj X ⟶ Y) (b : Y ⟶ Y')
    (b' : Y' ⟶ Y'') : F.map q' ≫ (F.map q ≫ a ≫ b) ≫ b' = F.map (q' ≫ q) ≫ a ≫ b ≫ b' := by
  simp only [Functor.map_comp, Category.assoc]

theorem sectionsOnMap_id (P : Cᵒᵖ ⥤ Type (u+1)) (I : Sheaf J AddCommGrpCat.{u+1}) :
    sectionsOnMap (𝟙 P) (𝟙 I) = 𝟙 (sectionsOn P I) :=
  ConcreteCategory.hom_ext _ _ fun a => (sectionsOnMap_apply (𝟙 P) (𝟙 I) a).trans
    (functor_id (Presheaf.freeAbelianSheaf J) a)

theorem sectionsOnMap_comp {P'' : Cᵒᵖ ⥤ Type (u+1)} {I'' : Sheaf J AddCommGrpCat.{u+1}}
    (q : P' ⟶ P) (b : I ⟶ I') (q' : P'' ⟶ P') (b' : I' ⟶ I'') :
    sectionsOnMap q b ≫ sectionsOnMap q' b' = sectionsOnMap (q' ≫ q) (b ≫ b') :=
  ConcreteCategory.hom_ext _ _ fun a => functor_comp (Presheaf.freeAbelianSheaf J) q q' a b b'

/-- The values after restriction and a map of coefficients. -/
theorem valueAt_sectionsOnMap (q : P' ⟶ P) (b : I ⟶ I') {Y : Cᵒᵖ} (y : P'.obj Y)
    (a : (Presheaf.freeAbelianSheaf J).obj P ⟶ I) :
    valueAt I' y (sectionsOnMap q b a) = b.hom.app Y (valueAt I (q.app Y y) a) :=
  (valueAt_map q y (a ≫ b)).trans (valueAt_comp b _ a)

/-- The maps of groups of sections for maps of the simplicial object and of the coefficients. -/
@[expose] def sectionsCosimplicialMap (θ : V ⟶ V') (b : I ⟶ I') :
    sectionsCosimplicial V I ⟶ sectionsCosimplicial V' I' :=
  Functor.whiskerLeft V b.hom ≫ Functor.whiskerRight θ I'.obj

/-- The map of complexes of sections for maps of the simplicial object and of the coefficients. -/
@[expose] def sectionsComplexMap (θ : V ⟶ V') (b : I ⟶ I') :
    sectionsComplex V I ⟶ sectionsComplex V' I' :=
  (alternatingCofaceMapComplex AddCommGrpCat.{u+1}).map (sectionsCosimplicialMap θ b)

/-- In each degree this is restriction followed by the map of coefficients. -/
theorem sectionsComplexMap_f (θ : V ⟶ V') (b : I ⟶ I') (i : ℕ) :
    (sectionsComplexMap θ b).f i =
      b.hom.app (V.obj ⦋i⦌) ≫ I'.obj.map (θ.app ⦋i⦌) := rfl

theorem sectionsComplexMap_id (V : SimplexCategory ⥤ Cᵒᵖ) (I : Sheaf J AddCommGrpCat.{u+1}) :
    sectionsComplexMap (𝟙 V) (𝟙 I) = 𝟙 (sectionsComplex V I) :=
  HomologicalComplex.hom_ext _ _ fun i => (sectionsComplexMap_f (𝟙 V) (𝟙 I) i).trans
    ((Category.id_comp _).trans (I.obj.map_id _))

theorem sectionsComplexMap_comp {V'' : SimplexCategory ⥤ Cᵒᵖ} {I'' : Sheaf J AddCommGrpCat.{u+1}}
    (θ : V ⟶ V') (b : I ⟶ I') (θ' : V' ⟶ V'') (b' : I' ⟶ I'') :
    sectionsComplexMap θ b ≫ sectionsComplexMap θ' b' = sectionsComplexMap (θ ≫ θ') (b ≫ b') :=
  HomologicalComplex.hom_ext _ _ fun i => by
    have e : (b.hom.app (V.obj ⦋i⦌) ≫ I'.obj.map (θ.app ⦋i⦌)) ≫
        b'.hom.app (V'.obj ⦋i⦌) ≫ I''.obj.map (θ'.app ⦋i⦌) =
        (b.hom.app (V.obj ⦋i⦌) ≫ b'.hom.app (V.obj ⦋i⦌)) ≫
          I''.obj.map (θ.app ⦋i⦌ ≫ θ'.app ⦋i⦌) := by
      simp only [Functor.map_comp, Category.assoc, NatTrans.naturality_assoc]
    exact (HomologicalComplex.comp_f _ _ _).trans e

/-- The augmentation is natural in the simplicial object, its target and the coefficients. It is
enough to compare the base points. -/
theorem sectionsAugmentation_natural (θ : V ⟶ V') (q : P' ⟶ P) (b : I ⟶ I')
    (e : q.app _ (basePoint V' P' t') = P.map (θ.app ⦋0⦌) (basePoint V P t)) :
    (CochainComplex.single₀ AddCommGrpCat.{u+1}).map (sectionsOnMap q b) ≫
        sectionsAugmentation V' P' t' I' =
      sectionsAugmentation V P t I ≫ sectionsComplexMap θ b := by
  refine HomologicalComplex.from_single_hom_ext ?_
  refine (HomologicalComplex.comp_f _ _ _).trans
    (Eq.trans ?_ (HomologicalComplex.comp_f _ _ _).symm)
  rw [sectionsAugmentation_zero, sectionsAugmentation_zero, sectionsComplexMap_f,
    CochainComplex.single₀_map_f_zero]
  refine ConcreteCategory.hom_ext _ _ fun a => ?_
  refine (valueAt_sectionsOnMap q b _ a).trans ?_
  refine (congrArg (fun y => b.hom.app _ (valueAt I y a)) e).trans ?_
  refine (congrArg (b.hom.app _) (valueAt_restrict (θ.app ⦋0⦌) _ a).symm).trans ?_
  exact ConcreteCategory.congr_hom (b.hom.naturality (θ.app ⦋0⦌)) _

end Natural

end Masullo.ADIV.PrimeComparison.CrystallineTower.SiteCech
