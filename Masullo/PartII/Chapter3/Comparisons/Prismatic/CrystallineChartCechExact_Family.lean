module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCechExact_Values

/-!
# Sections on a family of simplicial objects of the site

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `c` run through a category `K`. In the application `K` is the category of diagonal charts with
their refinements. We are given simplicial objects `W c` of the site and subterminal presheaves of
sets `Q c` with maps from `W c`. We write the complexes of sections and their augmentations as
functors of `c` and of the sheaf of coefficients.

* `familySections Q I` and `familyComplex W I` are the sections of `I` on `Q c` and the alternating
  complex of its sections on `W c`.
* `familyAugmentation` is the augmentation, natural in `c`. It is natural in `I`
  (`familyAugmentation_natural`).
* Since `Q c` has at most one point over each object, the values are independent of the point. The
  exactness statements are given for an arbitrary point (`point_injective`, `point_exact`).
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.SiteCech

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open CategoryTheory.SimplicialObject.Augmented
open scoped Simplicial

universe w v u

variable {C : Type (u+1)} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{u+1}]
  {K : Type w} [Category.{v} K] (W : K ⥤ SimplexCategory ⥤ Cᵒᵖ)
  (Q : Kᵒᵖ ⥤ Cᵒᵖ ⥤ Type (u+1))

section Functors

/-- The sections of `I` on the presheaves `Q c`, as a functor of `c`. -/
@[expose] def familySections (I : Sheaf J AddCommGrpCat.{u+1}) : K ⥤ AddCommGrpCat.{u+1} where
  obj c := sectionsOn (Q.obj (op c)) I
  map r := sectionsOnMap (Q.map r.op) (𝟙 I)
  map_id c := (congrArg (sectionsOnMap · (𝟙 I)) (Q.map_id (op c))).trans (sectionsOnMap_id _ I)
  map_comp r r' := ((sectionsOnMap_comp _ _ _ _).trans (congrArg₂ sectionsOnMap
    (Q.map_comp r'.op r.op).symm (Category.id_comp (𝟙 I)))).symm

/-- The alternating complexes of the sections of `I` on `W c`, as a functor of `c`. -/
@[expose] def familyComplex (I : Sheaf J AddCommGrpCat.{u+1}) :
    K ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ where
  obj c := sectionsComplex (W.obj c) I
  map r := sectionsComplexMap (W.map r) (𝟙 I)
  map_id c := (congrArg (sectionsComplexMap · (𝟙 I)) (W.map_id c)).trans (sectionsComplexMap_id _ I)
  map_comp r r' := ((sectionsComplexMap_comp _ _ _ _).trans (congrArg₂ sectionsComplexMap
    (W.map_comp r r').symm (Category.id_comp (𝟙 I)))).symm

/-- An arrow of `K` acts by restriction in each degree. -/
theorem familyComplex_map_f (I : Sheaf J AddCommGrpCat.{u+1}) {c c' : K} (r : c ⟶ c') (a : ℕ) :
    ((familyComplex W I).map r).f a = I.obj.map ((W.map r).app ⦋a⦌) := Category.id_comp _

variable {I I' : Sheaf J AddCommGrpCat.{u+1}}

/-- The sections on `Q c` are natural in the coefficients. -/
@[expose] def familySectionsMap (b : I ⟶ I') : familySections Q I ⟶ familySections Q I' where
  app c := sectionsOnMap (𝟙 (Q.obj (op c))) b
  naturality _ _ _ := (sectionsOnMap_comp _ _ _ _).trans ((congrArg₂ sectionsOnMap
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp b).trans (Category.comp_id b).symm)).trans
      (sectionsOnMap_comp _ _ _ _).symm)

private theorem complexMap_id_f (b : I ⟶ I') (V : SimplexCategory ⥤ Cᵒᵖ) (a : ℕ) :
    (sectionsComplexMap (𝟙 V) b).f a = b.hom.app (V.obj ⦋a⦌) :=
  (congrArg (b.hom.app (V.obj ⦋a⦌) ≫ ·) (I'.obj.map_id _)).trans (Category.comp_id _)

/-- The complexes of sections on `W c` are natural in the coefficients. -/
@[expose] def familyComplexMap (b : I ⟶ I') : familyComplex W I ⟶ familyComplex W I' where
  app c := sectionsComplexMap (𝟙 (W.obj c)) b
  naturality _ _ _ := (sectionsComplexMap_comp _ _ _ _).trans ((congrArg₂ sectionsComplexMap
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.id_comp b).trans (Category.comp_id b).symm)).trans
      (sectionsComplexMap_comp _ _ _ _).symm)

/-- In each degree a map of coefficients is applied on the simplex. -/
theorem familyComplexMap_f (b : I ⟶ I') (c : K) (a : ℕ) :
    ((familyComplexMap W b).app c).f a = b.hom.app ((W.obj c).obj ⦋a⦌) :=
  complexMap_id_f b _ a

variable {W Q}

/-- The augmentations of the complexes of sections on `W c` by the sections on `Q c`. -/
@[expose] def familyAugmentation
    (t : ∀ c, (W.obj c).leftOp ⋙ uliftYoneda.{u+1} ⟶ (SimplicialObject.const _).obj (Q.obj (op c)))
    (hQ : ∀ c Y, Subsingleton ((Q.obj (op c)).obj Y)) (I : Sheaf J AddCommGrpCat.{u+1}) :
    familySections Q I ⋙ CochainComplex.single₀ AddCommGrpCat.{u+1} ⟶ familyComplex W I where
  app c := sectionsAugmentation (W.obj c) (Q.obj (op c)) (t c) I
  naturality c _ r := sectionsAugmentation_natural (W.map r) (Q.map r.op) (𝟙 I)
    ((hQ c _).elim _ _)

/-- The augmentations are natural in the coefficients. -/
theorem familyAugmentation_natural
    (t : ∀ c, (W.obj c).leftOp ⋙ uliftYoneda.{u+1} ⟶ (SimplicialObject.const _).obj (Q.obj (op c)))
    (hQ : ∀ c Y, Subsingleton ((Q.obj (op c)).obj Y)) (b : I ⟶ I') :
    Functor.whiskerRight (familySectionsMap Q b) (CochainComplex.single₀ AddCommGrpCat.{u+1}) ≫
        familyAugmentation t hQ I' = familyAugmentation t hQ I ≫ familyComplexMap W b :=
  NatTrans.ext (funext fun c => sectionsAugmentation_natural (𝟙 (W.obj c)) (𝟙 (Q.obj (op c))) b
    ((hQ c _).elim _ _))

end Functors

section Points

variable {V : SimplexCategory ⥤ Cᵒᵖ} {P P' : Cᵒᵖ ⥤ Type (u+1)}
  {t : V.leftOp ⋙ uliftYoneda.{u+1} ⟶ (SimplicialObject.const _).obj P}
  {I I' : Sheaf J AddCommGrpCat.{u+1}}

/-- On a subterminal presheaf the value depends only on the object. -/
theorem valueAt_restrict_of_subsingleton (hP : ∀ Y, Subsingleton (P.obj Y)) {Y Z : Cᵒᵖ}
    (k : Y ⟶ Z) (y : P.obj Y) (z : P.obj Z) (a : sectionsOn P I) :
    I.obj.map k (valueAt I y a) = valueAt I z a :=
  (valueAt_restrict k y a).trans (congrArg (fun x => valueAt I x a) ((hP Z).elim _ _))

/-- The values after restriction to a smaller subterminal presheaf. -/
theorem valueAt_map_of_subsingleton (hP : ∀ Y, Subsingleton (P.obj Y)) (q : P' ⟶ P) {Y : Cᵒᵖ}
    (y : P.obj Y) (y' : P'.obj Y) (a : sectionsOn P I) :
    valueAt I y' (sectionsOnMap q (𝟙 I) a) = valueAt I y a :=
  (valueAt_sectionsOnMap q (𝟙 I) y' a).trans
    (congrArg (fun x => valueAt I x a) ((hP Y).elim _ _))

/-- In degree zero the augmentation is the value at any point over `V₀`. -/
theorem augmentation_zero_point (hP : ∀ Y, Subsingleton (P.obj Y)) (y : P.obj (V.obj ⦋0⦌)) :
    (sectionsAugmentation V P t I).f 0 = AddCommGrpCat.ofHom (valueAt I y) := by
  obtain rfl := (hP _).elim y (basePoint V P t)
  exact sectionsAugmentation_zero V P t I

/-- A section on `P` is determined by its value at any point over `V₀`. -/
theorem point_injective (hP : ∀ Y, Subsingleton (P.obj Y))
    (h : QuasiIso (freeAbelianSheafAugmentation J (augmented V P t))) (y : P.obj (V.obj ⦋0⦌)) :
    Function.Injective (valueAt I y) := by
  obtain rfl := (hP _).elim y (basePoint V P t)
  exact valueAt_basePoint_injective h

/-- Exactness in degree zero, for the value at any point over `V₀`. -/
theorem point_exact (hP : ∀ Y, Subsingleton (P.obj Y))
    (h : QuasiIso (freeAbelianSheafAugmentation J (augmented V P t))) (y : P.obj (V.obj ⦋0⦌)) :
    Function.Exact (valueAt I y) ((sectionsComplex V I).d 0 1).hom := by
  obtain rfl := (hP _).elim y (basePoint V P t)
  exact sections_exact_zero h

/-- A section on a subterminal presheaf is determined by one value over each object. -/
theorem sections_ext_of_point (hP : ∀ Y, Subsingleton (P.obj Y)) {a b : sectionsOn P I}
    (h : ∀ Y, Nonempty (P.obj Y) → ∃ y : P.obj Y, valueAt I y a = valueAt I y b) : a = b :=
  free_hom_ext fun Y y => by
    obtain ⟨z, hz⟩ := h Y ⟨y⟩
    obtain rfl := (hP Y).elim y z
    exact hz

end Points

/-- In degree zero the augmentation of the family is the value at any point over `(W c)₀`. -/
theorem familyAugmentation_zero {W : K ⥤ SimplexCategory ⥤ Cᵒᵖ} {Q : Kᵒᵖ ⥤ Cᵒᵖ ⥤ Type (u+1)}
    (t : ∀ c, (W.obj c).leftOp ⋙ uliftYoneda.{u+1} ⟶ (SimplicialObject.const _).obj (Q.obj (op c)))
    (hQ : ∀ c Y, Subsingleton ((Q.obj (op c)).obj Y)) (I : Sheaf J AddCommGrpCat.{u+1}) (c : K)
    (y : (Q.obj (op c)).obj ((W.obj c).obj ⦋0⦌)) :
    ((familyAugmentation t hQ I).app c).f 0 = AddCommGrpCat.ofHom (valueAt I y) :=
  augmentation_zero_point (hQ c) y

end Masullo.ADIV.PrimeComparison.CrystallineTower.SiteCech
