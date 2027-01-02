module

public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Folds

/-!
# Flat commutative rings as coherent algebra diagrams

Paper: Complete I.1.6.3.1 and I.1.6.4.3, pp. 43–46.
Regard flat commutative algebras as K-flat commutative monoids concentrated
in degree zero, then use the strict functor. This does not require a BE lift.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.CAlgEndpoint

open CategoryTheory MonoidalCategory HomologicalComplex InjectionBar SSet
open scoped TensorProduct MonObj Simplicial
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable (R : CommRingCat.{0})
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "single₀" => HomologicalComplex.single (ModuleCat R) (ComplexShape.up ℤ) 0
local notation "K" A:max => Functor.obj (single₀) (ModuleCat.of R A)

/-- Flatness is imposed on the underlying module. -/
@[expose] def flatAlgebras : ObjectProperty (CommAlgCat.{0} R) := fun A ↦ Module.Flat R A

section Discrete
open scoped Mixed

variable {R} (A : CommAlgCat.{0} R)

private theorem kflat (hA : Module.Flat R A) : flatCochains R (K A) := by
  have h : ∀ n, Module.Flat R ((K A).X n) := by
    intro n
    by_cases hn : n = 0
    · subst n
      exact hA
    · have : Subsingleton ((K A).X n) := ModuleCat.subsingleton_of_isZero
        (isZero_single_obj_X _ _ _ _ hn)
      infer_instance
  exact CochainComplex.KFlat.kFlat_of_flat (K A) 0

private def basis (a : A) : Element (R := R) (K A) := ⟨0,a⟩

private theorem generates : Element.Generates (basis A) := by
  intro M f g h n
  by_cases hn : n = 0
  · subst n
    exact ModuleCat.hom_ext (LinearMap.ext h)
  exact (isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of R A) n hn).eq_of_src _ _

private def productPiece (p q : ℤ) (_e : p + q = 0) :
    (K A).X p ⊗ (K A).X q ⟶ ModuleCat.of R A := by
  by_cases hp : p = 0
  · subst p
    have hq : q = 0 := (zero_add q).symm.trans _e
    subst q
    exact ModuleCat.ofHom (TensorProduct.lift (LinearMap.mul R A))
  exact 0

private def productZero : (K A ⊗ K A).X 0 ⟶ ModuleCat.of R A :=
  mapBifunctorDesc (productPiece A)

private theorem tensor_d (n : ℤ) : (K A ⊗ K A).d n (n+1) = 0 := by
  refine mapBifunctor.hom_ext fun p q (e : p+q = n) ↦ ?_
  subst n
  rw [ιTensorObj_tensor_d]
  simp only [single_obj_d, MonoidalPreadditive.zero_whiskerRight,
    MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, smul_zero, add_zero, Limits.comp_zero]

private def product : K A ⊗ K A ⟶ K A :=
  mkHomToSingle (productZero A) (by
    intro n hn
    change n+1 = 0 at hn
    have H : ∀ m, n+1 = m → (K A ⊗ K A).d n m = 0 := by
      rintro _ rfl
      exact tensor_d A n
    rw [H 0 hn, Limits.zero_comp])

private theorem product_pair (a b : A) :
    ((basis A a).pair (basis A b)).map (product A) = basis A (a*b) := by
  have h : ιTensorObj (K A) (K A) 0 0 0 rfl ≫ productZero A = productPiece A 0 0 rfl :=
    ι_mapBifunctorDesc _ _ _ _
  refine congrArg (Element.mk 0) ?_
  change (product A).f 0 (ιTensorObj (K A) (K A) 0 0 0 rfl (a ⊗ₜ[R] b)) = _
  erw [product, mkHomToSingle_f, ← ModuleCat.comp_apply, ← Category.assoc, h]
  rfl

private def oneMap : 𝟙_ Ch ⟶ K A :=
  (single₀).map (ModuleCat.ofHom (Algebra.linearMap R A))

private theorem oneMap_one : (Element.one R).map (oneMap A) = basis A 1 := by
  exact congrArg (Element.mk 0) (map_one (algebraMap R A))

private theorem unit_left : (oneMap A ▷ K A) ≫ product A = (λ_ (K A)).hom := by
  apply ((Element.Generates.unit R).pair (generates A)).ext
  rintro ⟨_,a⟩
  rw [← tensorHom_id, Element.map_comp, Element.tensor, oneMap_one, Element.map_id,
    product_pair, one_mul, Element.map_left]

private theorem unit_right : (K A ◁ oneMap A) ≫ product A = (ρ_ (K A)).hom := by
  apply ((generates A).pair (Element.Generates.unit R)).ext
  rintro ⟨a,_⟩
  rw [← id_tensorHom, Element.map_comp, Element.tensor, oneMap_one, Element.map_id,
    product_pair, mul_one]
  exact (congrArg (Element.mk 0) ((DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (ι_rightUnitor_hom_f (K A) 0)) (a ⊗ₜ[R] (1 : R))).trans (one_smul R a))).symm

private theorem assoc : (product A ▷ K A) ≫ product A =
    (α_ (K A) (K A) (K A)).hom ≫ (K A ◁ product A) ≫ product A := by
  apply (((generates A).pair (generates A)).pair (generates A)).ext
  rintro ⟨⟨a,b⟩,c⟩
  rw [← tensorHom_id, ← id_tensorHom, Element.map_comp, Element.tensor, Element.map_id,
    product_pair, product_pair, Element.map_comp, Element.map_assoc, Element.map_comp,
    Element.tensor, Element.map_id, product_pair, product_pair, mul_assoc]

private theorem comm : (CochainComplex.koszulBraiding (K A) (K A)).hom ≫ product A =
    product A := by
  have h : (CochainComplex.koszulBraiding (K A) (K A)).hom = (β_ (K A) (K A)).hom := by
    ext n : 1
    apply mapBifunctor.hom_ext
    intro p q e
    rw [CochainComplex.ιTensorObj_koszulBraiding, Mixed.ι_braiding, Units.smul_def]
  rw [h]
  apply ((generates A).pair (generates A)).ext
  rintro ⟨a,b⟩
  rw [Element.map_comp, Element.map_swap, show ((basis A a).deg*(basis A b).deg).negOnePow = 1
    by exact Int.negOnePow_even _ (show Even (0 * 0 : ℤ) by simp), Element.sign_one,
    product_pair, product_pair, mul_comm]

variable {A} {B : CommAlgCat.{0} R} (f : A ⟶ B)

private def singleMap : K A ⟶ K B :=
  (single₀).map (ModuleCat.ofHom f.hom.toLinearMap)

private theorem singleMap_basis (a : A) :
    (basis A a).map (singleMap f) = basis B (f.hom a) := rfl

private theorem one_natural : oneMap A ≫ singleMap f = oneMap B := by
  apply (Element.Generates.unit R).ext
  intro _
  rw [Element.map_comp, oneMap_one, oneMap_one, singleMap_basis, map_one]

private theorem product_natural :
    product A ≫ singleMap f = (singleMap f ⊗ₘ singleMap f) ≫ product B := by
  apply ((generates A).pair (generates A)).ext
  rintro ⟨a,b⟩
  rw [Element.map_comp, product_pair, singleMap_basis, map_mul, Element.map_comp,
    Element.tensor, singleMap_basis, singleMap_basis, product_pair]

end Discrete

section Functor

local notation "Alg" => ObjectProperty.FullSubcategory (flatAlgebras R)
variable {R}

private def singleAlgebra (A : Alg) : CommMon Flat :=
  let X : Flat := ⟨K A.obj, kflat A.obj A.property⟩
  letI : MonObj X := {
    one := ObjectProperty.homMk (oneMap A.obj)
    mul := ObjectProperty.homMk (product A.obj)
    one_mul := InducedCategory.hom_ext (unit_left A.obj)
    mul_one := InducedCategory.hom_ext (unit_right A.obj)
    mul_assoc := InducedCategory.hom_ext (assoc A.obj) }
  letI : IsCommMonObj X := { mul_comm := InducedCategory.hom_ext (comm A.obj) }
  ⟨X⟩

private def singleAlgebraMap {A B : Alg} (f : A ⟶ B) : singleAlgebra A ⟶ singleAlgebra B :=
  let g : (singleAlgebra A).X ⟶ (singleAlgebra B).X := ObjectProperty.homMk (singleMap f.hom)
  have hg : IsMonHom g := {
    one_hom := InducedCategory.hom_ext (one_natural f.hom)
    mul_hom := InducedCategory.hom_ext (product_natural f.hom) }
  CommMon.homMk (Mon.Hom.mk g (isMonHom_hom := hg))

variable (R)

/-- A flat commutative algebra in degree zero, with its actual multiplication. -/
def discreteStrict : Alg ⥤ CommMon Flat where
  obj A := singleAlgebra A
  map f := singleAlgebraMap f
  map_id A := by
    apply CommMon.hom_ext
    apply InducedCategory.hom_ext
    exact (single₀).map_id (ModuleCat.of R A.obj)
  map_comp f g := by
    apply CommMon.hom_ext
    apply InducedCategory.hom_ext
    exact (single₀).map_comp (ModuleCat.ofHom f.hom.hom.toLinearMap)
      (ModuleCat.ofHom g.hom.hom.toLinearMap)

theorem discreteStrict_X (A : Alg) :
    ((discreteStrict R).obj A).X.obj = K A.obj := by rfl

theorem discreteStrict_map {A B : Alg} (f : A ⟶ B) :
    ((discreteStrict R).map f).hom.hom.hom ≫ eqToHom (discreteStrict_X R B) =
      eqToHom (discreteStrict_X R A) ≫ (single₀).map (ModuleCat.ofHom f.hom.hom.toLinearMap) := by
  rfl

/-- The element of the underlying complex determined by a ring element. -/
def scalar (A : Alg) (a : A.obj) : ((discreteStrict R).obj A).X.obj.X 0 :=
  (eqToHom (discreteStrict_X R A).symm).f 0 a

theorem scalar_one (A : Alg) :
    ((strictToBE R).obj ((discreteStrict R).obj A)).one = scalar R A 1 := by
  rw [strictToBE_one]
  exact eq_of_heq (Element.mk.inj (oneMap_one A.obj)).2

theorem scalar_mul (A : Alg) (a b : A.obj) :
    ((strictToBE R).obj ((discreteStrict R).obj A)).mul 0 0 (scalar R A a) (scalar R A b) =
      scalar R A (a * b) := by
  rw [strictToBE_mul]
  exact eq_of_heq (Element.mk.inj (product_pair A.obj a b)).2

theorem scalar_map {A B : Alg} (f : A ⟶ B) (a : A.obj) :
    ((discreteStrict R).map f).hom.hom.hom.f 0 (scalar R A a) = scalar R B (f.hom.hom a) := by
  rfl

/-- The coherent diagram on the entire category of flat algebras. -/
@[expose] def flatToCAlg (h : PreservesOperators R) (hl : LocalizesTuples R) :
    nerve (Alg) ⟶ (derivedCAlg R h hl).obj :=
  nerveMap (discreteStrict R) ≫ strictToCAlg R h hl

/-- The element attached to `a` is `a` itself, in cohomological degree zero. -/
theorem scalar_def (A : Alg) (a : A.obj) :
    scalar R A a = (eqToHom (discreteStrict_X R A).symm).f 0 a := by rfl

end Functor

section Diagrams

attribute [local instance] uliftCategory
variable {R} (F : SimplexCategory ⥤ CommAlgCat.{0} R)

/-- The indexing category of cosimplicial diagrams in the universe of the endpoint. -/
@[expose] def deltaIndex : ULift.{1} SimplexCategory ⥤ SimplexCategory :=
  CategoryTheory.ULift.downFunctor

/-- The levelwise flat diagram before passing to the operator localization. -/
@[expose] def flatDiagram (hF : ∀ n, Module.Flat R (F.obj n)) :
    ULift.{1} SimplexCategory ⥤ (flatAlgebras R).FullSubcategory :=
  deltaIndex ⋙ (flatAlgebras R).lift F hF

/-- Paper: Complete I.1.6.4.3, p. 46. The actual cosimplicial object in
the quasicategory of commutative algebras, on all simplices. -/
@[expose] def cosimplicialCAlg (hF : ∀ n, Module.Flat R (F.obj n))
    (h : PreservesOperators R) (hl : LocalizesTuples R) :
    nerve (ULift.{1} SimplexCategory) ⟶ (derivedCAlg R h hl).obj :=
  nerveMap (flatDiagram F hF) ≫ flatToCAlg R h hl

variable {F} {G : SimplexCategory ⥤ CommAlgCat.{0} R}

/-- A map of cosimplicial rings gives a coherent map of the algebra diagrams. -/
def cosimplicialCAlgMap (f : F ⟶ G) (hF : ∀ n, Module.Flat R (F.obj n))
    (hG : ∀ n, Module.Flat R (G.obj n)) (h : PreservesOperators R) (hl : LocalizesTuples R) :
    Edge ((ihomObj₀Equiv _ _).symm (cosimplicialCAlg F hF h hl))
      ((ihomObj₀Equiv _ _).symm (cosimplicialCAlg G hG h hl)) :=
  mapTransformation (flatToCAlg R h hl) (F := flatDiagram F hF) (G := flatDiagram G hG)
    { app n := ObjectProperty.homMk (f.app n.down)
      naturality _ _ g := InducedCategory.hom_ext (f.naturality g) }

end Diagrams

end Masullo.Complete.EInfinity.CAlgEndpoint
