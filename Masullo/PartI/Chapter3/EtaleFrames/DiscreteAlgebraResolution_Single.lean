module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Mix
public import TauCeti.CategoryTheory.Monoidal.Internal.Module

/-!
# Commutative algebras in degree zero, with no flatness hypothesis

Paper: Complete I.1.6.4.3, p. 46. Placing a module in cohomological degree zero
is lax symmetric monoidal. An arbitrary commutative algebra therefore gives a
strict commutative monoid in unbounded cochain complexes. The calculation
follows `BEAlgebraToDerivedCAlg_Discrete`, where the algebra was flat because
the target was the category of K-flat complexes.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.DiscreteResolution

open CategoryTheory MonoidalCategory HomologicalComplex InjectionBar
open scoped TensorProduct MonObj Mixed
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable (R : CommRingCat.{0})
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

/-- Modules in cohomological degree zero. -/
@[expose] def degreeZero : ModuleCat.{0} R ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0

variable {R}
local notation "S" => Functor.obj (degreeZero R)

section Elements
variable {L M N L' M' : ModuleCat.{0} R}

/-- The element of degree zero given by an element of the module. -/
@[expose] def basis (m : M) : Element (S M) := ⟨0, m⟩

theorem basis_generates : Element.Generates (fun m : M ↦ basis m) := by
  intro T f g h n
  by_cases hn : n = 0
  · subst n
    exact ModuleCat.hom_ext (LinearMap.ext h)
  exact (isZero_single_obj_X (ComplexShape.up ℤ) 0 M n hn).eq_of_src _ _

theorem basis_map (f : M ⟶ N) (m : M) : (basis m).map ((degreeZero R).map f) = basis (f m) := rfl

/-- Away from degree zero an element is determined by its degree. -/
theorem element_ext {x y : Element (S M)} (h : x.deg = y.deg) (h0 : x.deg ≠ 0) : x = y := by
  obtain ⟨n, v⟩ := x
  obtain ⟨m, w⟩ := y
  obtain rfl : n = m := h
  have : Subsingleton ((S M).X n) := ModuleCat.subsingleton_of_isZero
    (isZero_single_obj_X (ComplexShape.up ℤ) 0 M n h0)
  exact congrArg (Element.mk n) (Subsingleton.elim v w)

private def productPiece (M N : ModuleCat.{0} R) (p q : ℤ) (e : p + q = 0) :
    (S M).X p ⊗ (S N).X q ⟶ M ⊗ N := by
  by_cases hp : p = 0
  · subst p
    have hq : q = 0 := (zero_add q).symm.trans e
    subst q
    exact 𝟙 (M ⊗ N)
  exact 0

private def productZero (M N : ModuleCat.{0} R) : (S M ⊗ S N).X 0 ⟶ M ⊗ N :=
  mapBifunctorDesc (productPiece M N)

private theorem tensor_d (n : ℤ) : (S M ⊗ S N).d n (n+1) = 0 := by
  refine mapBifunctor.hom_ext fun p q (e : p+q = n) ↦ ?_
  subst n
  have h (K : ModuleCat.{0} R) (i j : ℤ) : (S K).d i j = 0 := single_obj_d _ _ _ _ _
  rw [ιTensorObj_tensor_d, h, h, MonoidalPreadditive.zero_whiskerRight,
    MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.zero_comp, smul_zero, add_zero]
  exact Limits.comp_zero.symm

/-- The tensor product of two modules in degree zero. -/
def singleProduct (M N : ModuleCat.{0} R) : S M ⊗ S N ⟶ S (M ⊗ N) :=
  mkHomToSingle (productZero M N) (by
    intro n hn
    change n+1 = 0 at hn
    have H : ∀ m, n+1 = m → (S M ⊗ S N).d n m = 0 := by
      rintro _ rfl
      exact tensor_d n
    rw [H 0 hn, Limits.zero_comp])

theorem singleProduct_pair (m : M) (n : N) :
    ((basis m).pair (basis n)).map (singleProduct M N) = basis (M := M ⊗ N) (m ⊗ₜ[R] n) := by
  have h : ιTensorObj (S M) (S N) 0 0 0 rfl ≫ productZero M N = productPiece M N 0 0 rfl :=
    ι_mapBifunctorDesc _ _ _ _
  refine congrArg (Element.mk 0) ?_
  change (singleProduct M N).f 0 (ιTensorObj (S M) (S N) 0 0 0 rfl (m ⊗ₜ[R] n)) = _
  erw [singleProduct, mkHomToSingle_f, ← ModuleCat.comp_apply, ← Category.assoc, h]
  rfl

theorem singleProduct_natural (f : L ⟶ L') (g : M ⟶ M') :
    ((degreeZero R).map f ⊗ₘ (degreeZero R).map g) ≫ singleProduct L' M' =
      singleProduct L M ≫ (degreeZero R).map (f ⊗ₘ g) := by
  apply (basis_generates.pair basis_generates).ext
  rintro ⟨x, y⟩
  rw [Element.map_comp, Element.tensor, basis_map, basis_map, singleProduct_pair, Element.map_comp,
    singleProduct_pair, basis_map]
  rfl

theorem singleProduct_assoc :
    (singleProduct L M ⊗ₘ 𝟙 (S N)) ≫ singleProduct (L ⊗ M) N ≫ (degreeZero R).map (α_ L M N).hom =
      (α_ (S L) (S M) (S N)).hom ≫ (𝟙 (S L) ⊗ₘ singleProduct M N) ≫ singleProduct L (M ⊗ N) := by
  apply ((basis_generates.pair basis_generates).pair basis_generates).ext
  rintro ⟨⟨x, y⟩, z⟩
  rw [Element.map_comp, Element.tensor, singleProduct_pair, Element.map_id, Element.map_comp,
    singleProduct_pair, basis_map, Element.map_comp, Element.map_assoc, Element.map_comp,
    Element.tensor, Element.map_id, singleProduct_pair, singleProduct_pair]
  rfl

variable (R) in
/-- The unit complex is the ground ring in degree zero. -/
def unitZero : 𝟙_ (CochainComplex (ModuleCat.{0} R) ℤ) ⟶ S (𝟙_ (ModuleCat.{0} R)) :=
  𝟙 (𝟙_ (CochainComplex (ModuleCat.{0} R) ℤ))

theorem unitZero_one : (Element.one R).map (unitZero R) =
    basis (M := 𝟙_ (ModuleCat.{0} R)) (1 : R) := by rfl

theorem unitZero_left : (λ_ (S M)).hom =
    (unitZero R ⊗ₘ 𝟙 (S M)) ≫ singleProduct (𝟙_ (ModuleCat.{0} R)) M ≫
      (degreeZero R).map (λ_ M).hom := by
  apply ((Element.Generates.unit R).pair basis_generates).ext
  rintro ⟨_, m⟩
  rw [Element.map_left, Element.map_comp, Element.tensor, unitZero_one, Element.map_id,
    Element.map_comp, singleProduct_pair, basis_map]
  exact congrArg basis (one_smul R m).symm

theorem unitZero_right : (ρ_ (S M)).hom =
    (𝟙 (S M) ⊗ₘ unitZero R) ≫ singleProduct M (𝟙_ (ModuleCat.{0} R)) ≫
      (degreeZero R).map (ρ_ M).hom := by
  apply (basis_generates.pair (Element.Generates.unit R)).ext
  rintro ⟨m, _⟩
  rw [Element.map_comp, Element.tensor, unitZero_one, Element.map_id,
    Element.map_comp, singleProduct_pair, basis_map]
  exact congrArg (Element.mk 0) (DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (ι_rightUnitor_hom_f (S M) 0)) (m ⊗ₜ[R] (1 : R)))

theorem singleProduct_symmetry :
    singleProduct M N ≫ (degreeZero R).map (β_ M N).hom =
      (β_ (S M) (S N)).hom ≫ singleProduct N M := by
  apply (basis_generates.pair basis_generates).ext
  rintro ⟨m, n⟩
  rw [Element.map_comp, Element.map_comp, Element.map_swap,
    show ((basis m).deg*(basis n).deg).negOnePow = 1
      by exact Int.negOnePow_even _ (show Even (0 * 0 : ℤ) by simp), Element.sign_one,
    singleProduct_pair, singleProduct_pair, basis_map]
  rfl

end Elements

variable (R)

/-- Modules in degree zero form a lax symmetric monoidal functor. -/
@[expose, instance_reducible] def degreeZeroLax : (degreeZero R).LaxBraided where
  toLaxMonoidal := Functor.LaxMonoidal.ofTensorHom (unitZero R) singleProduct
    singleProduct_natural (fun _ _ _ ↦ singleProduct_assoc) (fun _ ↦ unitZero_left)
    (fun _ ↦ unitZero_right)
  braided _ _ := singleProduct_symmetry

/-- Any commutative algebra as a strict commutative differential graded
algebra concentrated in degree zero. No flatness is used. -/
@[expose] def discrete : CommAlgCat.{0} R ⥤ CommMon Ch :=
  letI := degreeZeroLax R
  ModuleCat.CommMonModuleEquivalenceCommAlgebra.inverse ⋙ (degreeZero R).mapCommMon

variable {R} (A : CommAlgCat.{0} R)

theorem discrete_X : ((discrete R).obj A).X = S (ModuleCat.of R A) := rfl

theorem discrete_map {A B : CommAlgCat.{0} R} (f : A ⟶ B) :
    ((discrete R).map f).hom.hom = (degreeZero R).map (ModuleCat.ofHom f.hom.toLinearMap) := rfl

theorem discrete_one : (Element.one R).map η[((discrete R).obj A).X] =
    basis (M := ModuleCat.of R A) (1 : A) := by
  exact congrArg (basis (M := ModuleCat.of R A)) (map_one (algebraMap R A))

theorem discrete_mul (a b : A) :
    ((basis (M := ModuleCat.of R A) a).pair (basis (M := ModuleCat.of R A) b)).map
      μ[((discrete R).obj A).X] = basis (M := ModuleCat.of R A) (a * b) := by
  change ((basis (M := ModuleCat.of R A) a).pair (basis (M := ModuleCat.of R A) b)).map
    (singleProduct (ModuleCat.of R A) (ModuleCat.of R A) ≫ (degreeZero R).map
      (ModuleCat.ofHom (LinearMap.mul' R A))) = _
  rw [Element.map_comp, singleProduct_pair, basis_map]
  rfl

end Masullo.Complete.EInfinity.DiscreteResolution
