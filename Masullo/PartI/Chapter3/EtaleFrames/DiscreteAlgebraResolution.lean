module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraResolution_Reindex
public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraResolution_Single
public import Masullo.PartI.Chapter3.EtaleFrames.DerivedCAlgEndpoint
public import Mathlib.CategoryTheory.Monoidal.Internal.FunctorCategory
public import StacksFrontier.Cotangent.StandardResolution
import StacksFrontier.Homology.KFlat.Flat
import StacksFrontier.Cotangent.StandardResolutionIsResolution
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence

/-!
# Functorial strict resolutions of ordinary commutative algebras

Paper: Complete I.1.6.3.1, p. 43, and I.1.6.4.3, p. 46.
The proof of I.1.6.4.3 regards ordinary algebras as discrete commutative algebra
objects. For an algebra which is not flat this needs a multiplicative K-flat model.
We take the standard simplicial polynomial resolution, its normalized chains with
the shuffle product, and put chains of degree `n` in cohomological degree `-n`.

* `resolution`: the functor from all commutative `R`-algebras to strict commutative
  K-flat algebras. No flatness is assumed.
* `augmentation`: the natural map to the algebra in degree zero.
* `augmentation_quasiIso`, `augmentation_one`, `augmentation_mul`: it is a
  quasi-isomorphism and respects the unit and the product.
* `resolution_projective`, `resolution_bounded`: the terms are projective and
  vanish in positive degrees.
* `primeSquare_resolution`: the test case of the integers modulo a prime square.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.DiscreteResolution

open CategoryTheory Limits MonoidalCategory HomologicalComplex InjectionBar SimplicialShuffle
open BarrattEccles AlgebraicTopology AlgebraicTopology.DoldKan Opposite
open scoped TensorProduct MonObj Mixed Simplicial DoldKan
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable (R : CommRingCat.{0})
local notation "down" => ComplexShape.embeddingDownNat

section Construction

/-- The underlying module of a commutative algebra. -/
@[expose] def underlying : CommAlgCat.{0} R ⥤ ModuleCat.{0} R :=
  forget₂ (CommAlgCat.{0} R) (AlgCat.{0} R) ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)

/-- A simplicial commutative algebra as a commutative monoid in simplicial modules. -/
@[expose] def simplicialMonoid :
    SimplicialObject (CommAlgCat.{0} R) ⥤ CommMon (SimplicialObject (ModuleCat.{0} R)) :=
  (Functor.whiskeringRight _ _ _).obj ModuleCat.CommMonModuleEquivalenceCommAlgebra.inverse ⋙
    Monoidal.CommMonFunctorCategoryEquivalence.inverse

theorem simplicialMonoid_X (X : SimplicialObject (CommAlgCat.{0} R)) :
    ((simplicialMonoid R).obj X).X = X ⋙ underlying R := rfl

/-- Normalized chains of a simplicial commutative algebra with the shuffle
product, in nonpositive cohomological degrees. -/
@[expose] def shuffleAlgebra :
    SimplicialObject (CommAlgCat.{0} R) ⥤ CommMon (CochainComplex (ModuleCat.{0} R) ℤ) :=
  letI := reindexLax R
  simplicialMonoid R ⋙ (normalizedMooreComplex (ModuleCat.{0} R)).mapCommMon ⋙
    (reindex R).mapCommMon

theorem shuffleAlgebra_X (X : SimplicialObject (CommAlgCat.{0} R)) :
    ((shuffleAlgebra R).obj X).X =
      (reindex R).obj ((normalizedMooreComplex (ModuleCat.{0} R)).obj (X ⋙ underlying R)) := rfl

/-- Inclusion of normalized chains into the alternating face complex. -/
@[expose] def inclusion (A : SimplicialObject (ModuleCat.{0} R)) : N[A] ⟶ K[A] :=
  inclusionOfMooreComplexMap A

/-- The augmentation of normalized chains of an augmented simplicial module. -/
def chainAugmentation (M : SimplicialObject.Augmented (ModuleCat.{0} R)) :
    N[M.left] ⟶ (ChainComplex.single₀ (ModuleCat.{0} R)).obj M.right :=
  inclusion R M.left ≫ AlternatingFaceMapComplex.ε.app M

/-- A module in homological degree zero is reindexed to degree zero. -/
def singleComparison (N : ModuleCat.{0} R) :
    (reindex R).obj ((ChainComplex.single₀ (ModuleCat.{0} R)).obj N) ≅ (degreeZero R).obj N :=
  extendSingleIso down N 0 0 rfl

/-- The augmentation in cohomological degree zero. -/
def cochainAugmentation (M : SimplicialObject.Augmented (ModuleCat.{0} R)) :
    (reindex R).obj N[M.left] ⟶ (degreeZero R).obj M.right :=
  (reindex R).map (chainAugmentation R M) ≫ (singleComparison R M.right).hom

/-- Forget the multiplication on an augmented simplicial algebra. -/
@[expose] def augmentedModules : SimplicialObject.Augmented (CommAlgCat.{0} R) ⥤
    SimplicialObject.Augmented (ModuleCat.{0} R) :=
  (SimplicialObject.Augmented.whiskering _ _).obj (underlying R)

end Construction

section DegreeZero
variable {R}
variable (A B : SimplicialObject (ModuleCat.{0} R))
  (M : SimplicialObject.Augmented (ModuleCat.{0} R))

private def proj : K[A] ⟶ N[A] := PInftyToNormalizedMooreComplex A

@[reassoc]
private theorem inclusion_proj : inclusion R A ≫ proj A = 𝟙 _ := inclusion_projection A

@[reassoc]
private theorem proj_inclusion : proj A ≫ inclusion R A = PInfty :=
  PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap A

@[reassoc]
private theorem shuffle_proj :
    (proj A ⊗ₘ proj B) ≫ normShuffle A B = modShuffle A B ≫ proj (A ⊗ B) :=
  normShuffle_desc A B

theorem inclusion_zero (x : A.obj (op ⦋0⦌)) : ∃ v : N[A].X 0, (inclusion R A).f 0 v = x := by
  refine ⟨(proj A).f 0 x, ?_⟩
  have h : (proj A).f 0 ≫ (inclusion R A).f 0 = 𝟙 _ := by
    rw [← comp_f, proj_inclusion, PInfty_f_0]
  exact ConcreteCategory.congr_hom h x

private theorem shuffle_inclusion :
    normShuffle A B ≫ inclusion R (A ⊗ B) =
      (inclusion R A ⊗ₘ inclusion R B) ≫ modShuffle A B ≫ PInfty := by
  rw [← proj_inclusion (A ⊗ B), ← shuffle_proj_assoc, tensorHom_comp_tensorHom_assoc,
    inclusion_proj, inclusion_proj, id_tensorHom_id, Category.id_comp]

private theorem modShuffle_zero :
    ιTensorObj K[A] K[B] 0 0 0 rfl ≫ (modShuffle A B).f 0 =
      𝟙 (A.obj (op ⦋0⦌) ⊗ B.obj (op ⦋0⦌)) := by
  have hs : ∀ s : Path 0 0 0, s = Path.nil := fun s ↦ by cases s; rfl
  refine (ι_modShuffle A B 0 0 0 rfl).trans ?_
  rw [Fintype.sum_eq_single Path.nil (fun s h ↦ (h (hs s)).elim)]
  have h1 : (Path.nil).fst = 𝟙 _ := Subsingleton.elim _ _
  have h2 : (Path.nil).snd = 𝟙 _ := Subsingleton.elim _ _
  rw [h1, h2, op_id, A.map_id, B.map_id, id_tensorHom_id, show Path.nil.sign = 1 from rfl,
    one_smul]

variable {A B} in
/-- In degree zero the normalized shuffle is the levelwise tensor product. -/
theorem normShuffle_zero (v : N[A].X 0) (w : N[B].X 0) :
    Homogeneous.map (normShuffle A B ≫ inclusion R (A ⊗ B))
      (Homogeneous.pair ⟨0, v⟩ ⟨0, w⟩) =
      ⟨0, (inclusion R A).f 0 v ⊗ₜ[R] (inclusion R B).f 0 w⟩ := by
  rw [shuffle_inclusion, ShuffleCut.ChainTensor.map_comp, ShuffleCut.ChainTensor.map_tensor]
  refine congrArg (Homogeneous.mk 0) ?_
  have h : ιTensorObj K[A] K[B] 0 0 0 rfl ≫ (modShuffle A B ≫ PInfty).f 0 =
      𝟙 (A.obj (op ⦋0⦌) ⊗ B.obj (op ⦋0⦌)) := by
    rw [comp_f, PInfty_f_0]
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (modShuffle_zero A B)
  exact ConcreteCategory.congr_hom h ((inclusion R A).f 0 v ⊗ₜ[R] (inclusion R B).f 0 w)

theorem inclusion_natural {A B : SimplicialObject (ModuleCat.{0} R)} (f : A ⟶ B) :
    NormalizedMooreComplex.map f ≫ inclusion R B =
      inclusion R A ≫ AlternatingFaceMapComplex.map f :=
  (inclusionOfMooreComplex (ModuleCat.{0} R)).naturality f

variable (R) in
/-- The normalized unit is the scalar one in simplicial degree zero. This follows
from the left unit law, whose shuffle has a single term in degree zero. -/
theorem normUnit_zero :
    (inclusion R (𝟙_ (SimplicialObject (ModuleCat.{0} R)))).f 0
      ((SimplicialShuffle.normUnit (ModuleCat.{0} R)).f 0 (1 : R)) = (1 : R) := by
  let U := 𝟙_ (SimplicialObject (ModuleCat.{0} R))
  obtain ⟨y, hy⟩ := inclusion_zero (R := R) U (1 : R)
  have h : (λ_ N[U]).hom ≫ inclusion R U =
      (SimplicialShuffle.normUnit (ModuleCat.{0} R) ⊗ₘ 𝟙 N[U]) ≫
        (normShuffle U U ≫ inclusion R (U ⊗ U)) ≫ AlternatingFaceMapComplex.map (λ_ U).hom := by
    rw [normShuffle_left_unit, tensorHom_id, Category.assoc, Category.assoc, Category.assoc,
      inclusion_natural]
  have e := congrArg (fun f ↦ Homogeneous.map f
    (Homogeneous.pair (ShuffleCut.ChainTensor.oneH R) ⟨0, y⟩)) h
  rw [ShuffleCut.ChainTensor.map_comp, ShuffleCut.ChainTensor.map_left,
    ShuffleCut.ChainTensor.map_comp, ShuffleCut.ChainTensor.map_tensor,
    ShuffleCut.ChainTensor.map_comp] at e
  replace e := e.trans (congrArg _ (normShuffle_zero _ y))
  have e' := eq_of_heq (Homogeneous.mk.inj e).2
  rw [hy] at e'
  exact (e'.trans (mul_one (M := R) _)).symm

theorem chainAugmentation_zero : (chainAugmentation R M).f 0 =
    (inclusion R M.left).f 0 ≫ M.hom.app (op ⦋0⦌) := by
  rw [chainAugmentation, comp_f, AlternatingFaceMapComplex.ε_app_f_zero]

theorem singleComparison_zero (N : ModuleCat.{0} R) (n : N) :
    (neg (R := R) (C := (ChainComplex.single₀ (ModuleCat.{0} R)).obj N) ⟨0, n⟩).map
      (singleComparison R N).hom = basis n := by
  refine congrArg (Element.mk 0) ?_
  have h : (atNeg ((ChainComplex.single₀ (ModuleCat.{0} R)).obj N) 0).inv ≫
      (singleComparison R N).hom.f 0 = 𝟙 N := by
    rw [singleComparison, extendSingleIso_hom_f, atNeg]
    exact Iso.inv_hom_id_assoc _ _
  exact ConcreteCategory.congr_hom h n

/-- The augmentation evaluated on the summand of degree zero. -/
theorem cochainAugmentation_zero (v : N[M.left].X 0) :
    (neg (R := R) ⟨0, v⟩).map (cochainAugmentation R M) =
      basis (M.hom.app (op ⦋0⦌) ((inclusion R M.left).f 0 v)) := by
  rw [cochainAugmentation, Element.map_comp, neg_map]
  refine (singleComparison_zero M.right ((chainAugmentation R M).f 0 v)).trans ?_
  rw [chainAugmentation_zero]
  rfl

end DegreeZero

section Multiplicative
variable {R}

section
variable (X : SimplicialObject (CommAlgCat.{0} R))
local notation "P" => CommMon.X (Functor.obj (simplicialMonoid R) X)

theorem shuffleAlgebra_mul : μ[((shuffleAlgebra R).obj X).X] =
    tensorator N[P] N[P] ≫
      (reindex R).map (normShuffle P P ≫ NormalizedMooreComplex.map μ[P]) := by
  rfl

theorem shuffleAlgebra_one : η[((shuffleAlgebra R).obj X).X] =
    unitor R ≫ (reindex R).map
      (SimplicialShuffle.normUnit (ModuleCat.{0} R) ≫ NormalizedMooreComplex.map η[P]) := by
  rfl

end

variable (X : SimplicialObject.Augmented (CommAlgCat.{0} R))

/-- The augmentation on the underlying complexes, for any augmented simplicial algebra. -/
def algebraAugmentation :
    ((shuffleAlgebra R).obj X.left).X ⟶ ((discrete R).obj X.right).X :=
  cochainAugmentation R ((augmentedModules R).obj X)

local notation "Q" => CommMon.X (Functor.obj (simplicialMonoid R) (Comma.left X))

private theorem augmentation_neg (x : Homogeneous (R := R) N[Q]) :
    (neg x).map (algebraAugmentation X) =
      (neg x).map (cochainAugmentation R ((augmentedModules R).obj X)) := rfl

theorem algebraAugmentation_one :
    η[((shuffleAlgebra R).obj X.left).X] ≫ algebraAugmentation X =
      η[((discrete R).obj X.right).X] := by
  apply (Element.Generates.unit R).ext
  intro _
  let e := SimplicialShuffle.normUnit (ModuleCat.{0} R) ≫ NormalizedMooreComplex.map η[Q]
  have h : (Element.one R).map (unitor R ≫ (reindex R).map e) =
      neg (Homogeneous.map e (ShuffleCut.ChainTensor.oneH R)) := by
    rw [Element.map_comp, unitor_one, neg_map]
  rw [Element.map_comp, shuffleAlgebra_one, discrete_one]
  refine (congrArg (Element.map (algebraAugmentation X)) h).trans ?_
  refine (cochainAugmentation_zero ((augmentedModules R).obj X) (e.f 0 (1 : R))).trans ?_
  have hi : (inclusion R Q).f 0 (e.f 0 (1 : R)) = (1 : X.left.obj (op ⦋0⦌)) := by
    have hc : e ≫ inclusion R Q = SimplicialShuffle.normUnit (ModuleCat.{0} R) ≫
        inclusion R (𝟙_ (SimplicialObject (ModuleCat.{0} R))) ≫
          AlternatingFaceMapComplex.map η[Q] := by
      rw [Category.assoc, inclusion_natural]
    refine (congrArg (fun f : 𝟙_ (ChainComplex (ModuleCat.{0} R) ℕ) ⟶ K[Q] ↦ f.f 0 (1 : R))
      hc).trans ?_
    refine (congrArg (η[Q].app (op ⦋0⦌)) (normUnit_zero R)).trans ?_
    exact map_one (algebraMap R (X.left.obj (op ⦋0⦌)))
  exact congrArg basis ((congrArg (X.hom.app (op ⦋0⦌)) hi).trans
    (map_one (X.hom.app (op ⦋0⦌)).hom))

theorem algebraAugmentation_mul :
    μ[((shuffleAlgebra R).obj X.left).X] ≫ algebraAugmentation X =
      (algebraAugmentation X ⊗ₘ algebraAugmentation X) ≫ μ[((discrete R).obj X.right).X] := by
  let m := normShuffle Q Q ≫ NormalizedMooreComplex.map μ[Q]
  apply ((neg_generates (C := N[Q])).pair (neg_generates (C := N[Q]))).ext
  rintro ⟨x, y⟩
  have h : ((neg x).pair (neg y)).map (tensorator N[Q] N[Q] ≫ (reindex R).map m) =
      neg (Homogeneous.map m (Homogeneous.pair x y)) := by
    rw [Element.map_comp, neg_pair, neg_map]
  refine (congrArg (Element.map (algebraAugmentation X)) h).trans ?_
  refine Eq.trans ?_ (congrArg (Element.map μ[((discrete R).obj X.right).X])
    (Element.tensor (algebraAugmentation X) (algebraAugmentation X) (neg x) (neg y))).symm
  by_cases h : x.deg + y.deg = 0
  · obtain ⟨a, v⟩ := x
    obtain ⟨b, w⟩ := y
    obtain rfl : a = 0 := (Nat.add_eq_zero_iff.mp h).1
    obtain rfl : b = 0 := (Nat.add_eq_zero_iff.mp h).2
    let i := inclusion R Q
    let ε := X.hom.app (op ⦋0⦌)
    have hv := cochainAugmentation_zero ((augmentedModules R).obj X) v
    have hw := cochainAugmentation_zero ((augmentedModules R).obj X) w
    have hm := cochainAugmentation_zero ((augmentedModules R).obj X)
      (Homogeneous.map m (Homogeneous.pair ⟨0, v⟩ ⟨0, w⟩)).val
    refine hm.trans ?_
    refine Eq.trans ?_ (congrArg₂ (fun p q ↦ Element.map μ[((discrete R).obj X.right).X]
      (Element.pair p q)) hv hw).symm
    refine Eq.trans ?_ (discrete_mul (A := X.right) (ε (i.f 0 v)) (ε (i.f 0 w))).symm
    have hc : m ≫ i = (normShuffle Q Q ≫ inclusion R (Q ⊗ Q)) ≫
        AlternatingFaceMapComplex.map μ[Q] := by
      rw [Category.assoc, Category.assoc, inclusion_natural]
    have hp : Homogeneous.map (m ≫ i) (Homogeneous.pair ⟨0, v⟩ ⟨0, w⟩) =
        Homogeneous.map (AlternatingFaceMapComplex.map μ[Q])
          ⟨0, i.f 0 v ⊗ₜ[R] i.f 0 w⟩ := by
      rw [hc, ShuffleCut.ChainTensor.map_comp, normShuffle_zero]
    have hz := eq_of_heq (Homogeneous.mk.inj hp).2
    let v' : X.left.obj (op ⦋0⦌) := i.f 0 v
    let w' : X.left.obj (op ⦋0⦌) := i.f 0 w
    exact congrArg basis ((congrArg ε hz).trans (map_mul ε.hom v' w'))
  · refine element_ext ?_ ?_
    · change -((x.deg + y.deg : ℕ) : ℤ) = -(x.deg : ℤ) + -(y.deg : ℤ)
      omega
    · change -((x.deg + y.deg : ℕ) : ℤ) ≠ 0
      omega

/-- The augmentation as a map of strict commutative algebras. -/
def augment : (shuffleAlgebra R).obj X.left ⟶ (discrete R).obj X.right :=
  CommMon.homMk (Mon.Hom.mk (algebraAugmentation X) (isMonHom_hom :=
    { one_hom := algebraAugmentation_one X
      mul_hom := algebraAugmentation_mul X }))

theorem augment_hom : (augment X).hom.hom = algebraAugmentation X := by rfl

theorem cochainAugmentation_natural {M N : SimplicialObject.Augmented (ModuleCat.{0} R)}
    (f : M ⟶ N) :
    (reindex R).map (NormalizedMooreComplex.map f.left) ≫ cochainAugmentation R N =
      cochainAugmentation R M ≫ (degreeZero R).map f.right := by
  apply (neg_generates (C := N[M.left])).ext
  intro x
  rw [Element.map_comp, Element.map_comp, neg_map]
  by_cases h : x.deg = 0
  · obtain ⟨a, v⟩ := x
    obtain rfl : a = 0 := h
    refine (cochainAugmentation_zero N _).trans ?_
    refine Eq.trans ?_ (congrArg (Element.map ((degreeZero R).map f.right))
      (cochainAugmentation_zero M v)).symm
    refine congrArg basis ?_
    have h1 := ConcreteCategory.congr_hom
      (congrArg (fun g ↦ g.f 0) (inclusion_natural f.left)) v
    have h2 := ConcreteCategory.congr_hom (SimplicialObject.Augmented.w₀ f)
      ((inclusion R M.left).f 0 v)
    exact (congrArg (N.hom.app (op ⦋0⦌)) h1).trans h2
  · refine element_ext rfl ?_
    change -(x.deg : ℤ) ≠ 0
    omega

theorem algebraAugmentation_natural {X Y : SimplicialObject.Augmented (CommAlgCat.{0} R)}
    (f : X ⟶ Y) :
    ((shuffleAlgebra R).map f.left).hom.hom ≫ algebraAugmentation Y =
      algebraAugmentation X ≫ ((discrete R).map f.right).hom.hom :=
  cochainAugmentation_natural ((augmentedModules R).map f)

end Multiplicative

section QuasiIso
variable {R}

/-- The augmentation is a quasi-isomorphism if the simplicial module is
equivalent, as an alternating face complex, to the constant one. -/
theorem cochainAugmentation_quasiIso (M : SimplicialObject.Augmented (ModuleCat.{0} R))
    (h : QuasiIso ((alternatingFaceMapComplex (ModuleCat.{0} R)).map M.hom)) :
    QuasiIso (cochainAugmentation R M) := by
  have hi : QuasiIso (inclusion R M.left) :=
    inferInstanceAs (QuasiIso
      (homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := M.left)).hom)
  have hc : QuasiIso (AlternatingFaceMapComplex.ε.app
      (SimplicialObject.Augmented.const.obj M.right)) :=
    inferInstanceAs (QuasiIso
      (SimplicialObject.Augmented.ExtraDegeneracy.const M.right).homotopyEquiv.hom)
  let f : M ⟶ SimplicialObject.Augmented.const.obj M.right :=
    { left := M.hom, right := 𝟙 _ }
  have hn : (alternatingFaceMapComplex (ModuleCat.{0} R)).map M.hom ≫
      AlternatingFaceMapComplex.ε.app (SimplicialObject.Augmented.const.obj M.right) =
        AlternatingFaceMapComplex.ε.app M :=
    (AlternatingFaceMapComplex.ε.naturality f).trans
      ((congrArg (AlternatingFaceMapComplex.ε.app M ≫ ·)
        ((ChainComplex.single₀ (ModuleCat.{0} R)).map_id M.right)).trans (Category.comp_id _))
  have he : QuasiIso (AlternatingFaceMapComplex.ε.app M) := by
    rw [← hn]
    exact quasiIso_comp (hφ := h) (hφ' := hc) _ _
  have ha : QuasiIso (chainAugmentation R M) := quasiIso_comp _ _
  have hr : QuasiIso ((reindex R).map (chainAugmentation R M)) :=
    (quasiIso_extendMap_iff _ _).mpr ha
  exact quasiIso_comp _ _

/-- For the standard polynomial resolution the condition holds. -/
theorem standard_quasiIso (B : CommAlgCat.{0} R) :
    QuasiIso ((alternatingFaceMapComplex (ModuleCat.{0} R)).map
      ((augmentedModules R).obj (CommAlgCat.standardResolution.{0,0} R B)).hom) := by
  let X := CommAlgCat.standardResolution.{0,0} R B
  let F := forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}
  have hsurj : ∀ m : SimplexCategoryᵒᵖ, Function.Surjective (X.hom.app m).hom := by
    intro m
    have hm : m = op ⦋m.unop.len⦌ := by rw [SimplexCategory.mk_len]
    rw [hm]
    exact CommAlgCat.surjective_standardResolution_augmentation.{0,0} R B m.unop.len
  have hq : QuasiIso ((alternatingFaceMapComplex AddCommGrpCat.{0}).map
      (Functor.whiskerRight X.hom (underlying R ⋙ F))) :=
    ((CommAlgCat.isResolution_quasiIso_homotopyEquivalence_tfae R B X.left X.hom
      (CommAlgCat.standardResolution_obj_isPolynomialAlgebra.{0,0} R B) hsurj).out 1 2).mp
        (CommAlgCat.standardResolution_isResolution.{0,0} R B)
  let f := (alternatingFaceMapComplex (ModuleCat.{0} R)).map
    (Functor.whiskerRight X.hom (underlying R))
  have hf : QuasiIso f := by
    rw [← quasiIso_map_iff_of_preservesHomology f F]
    exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoOfNatIso
      (alternatingFaceMapComplexCompMapHomologicalComplexIso F)
      (Arrow.mk (Functor.whiskerRight X.hom (underlying R))))).mpr hq
  let g := (alternatingFaceMapComplex (ModuleCat.{0} R)).map
    (Functor.constComp SimplexCategoryᵒᵖ B (underlying R)).hom
  have hh : (alternatingFaceMapComplex (ModuleCat.{0} R)).map
      ((augmentedModules R).obj X).hom = f ≫ g :=
    CategoryTheory.Functor.map_comp _ _ _
  rw [hh]
  exact quasiIso_comp (hφ := hf) f g

end QuasiIso

section Flat
variable {R}

/-- The normalized chains are a direct summand of the simplicial term. -/
theorem shuffleAlgebra_projective (X : SimplicialObject (CommAlgCat.{0} R))
    (h : ∀ n, Module.Projective R (X.obj n)) (n : ℤ) :
    Module.Projective R (((shuffleAlgebra R).obj X).X.X n) := by
  by_cases hn : 0 < n
  · have : Subsingleton (((shuffleAlgebra R).obj X).X.X n) :=
      ModuleCat.subsingleton_of_isZero (isZero_extend_X _ down n fun a ha ↦ by
        change -(a : ℤ) = n at ha
        omega)
    infer_instance
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, n = -(a : ℤ) := ⟨n.natAbs, by omega⟩
  let M := X ⋙ underlying R
  have hp : Module.Projective R (M.obj (op ⦋a⦌)) := h _
  let i : N[M].X a ⟶ M.obj (op ⦋a⦌) := (inclusion R M).f a
  let r : M.obj (op ⦋a⦌) ⟶ N[M].X a := (proj M).f a
  have hr : i ≫ r = 𝟙 _ := congrArg (fun f ↦ f.f a) (inclusion_proj M)
  have hN : Module.Projective R (N[M].X a) :=
    Module.Projective.of_split i.hom r.hom (congrArg ModuleCat.Hom.hom hr)
  exact Module.Projective.of_equiv (atNeg N[M] a).toLinearEquiv.symm

theorem shuffleAlgebra_bounded (X : SimplicialObject (CommAlgCat.{0} R)) :
    CochainComplex.IsStrictlyLE ((shuffleAlgebra R).obj X).X 0 :=
  (CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi ↦
    isZero_extend_X _ down i fun a ha ↦ by
      change -(a : ℤ) = i at ha
      omega

theorem shuffleAlgebra_flat (X : SimplicialObject (CommAlgCat.{0} R))
    (h : ∀ n, Module.Projective R (X.obj n)) :
    flatCochains R ((shuffleAlgebra R).obj X).X := by
  have hf : ∀ n : ℤ, Module.Flat R (((shuffleAlgebra R).obj X).X.X n) := fun n ↦
    have := shuffleAlgebra_projective X h n
    inferInstance
  have hl := shuffleAlgebra_bounded X
  exact CochainComplex.KFlat.kFlat_of_flat ((shuffleAlgebra R).obj X).X 0

theorem standard_projective (B : CommAlgCat.{0} R) (n : SimplexCategoryᵒᵖ) :
    Module.Projective R ((CommAlgCat.standardResolution.{0,0} R B).left.obj n) := by
  obtain ⟨_, ⟨e⟩⟩ := CommAlgCat.standardResolution_obj_isPolynomialAlgebra.{0,0} R B n
  exact Module.Projective.of_equiv e.toLinearEquiv

end Flat

section Lift
variable {R}
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)

-- The full subcategory must carry the braiding used by `strictQuasiIso`.
local instance (priority := high) resolutionFlatBraided (S : Type) [CommRing S] :
    BraidedCategory (ObjectProperty.FullSubcategory (flatCochains S)) :=
  (flatCochainsSymmetry S).toBraidedCategory

theorem koszul_braiding (X Y : CochainComplex (ModuleCat.{0} R) ℤ) :
    (CochainComplex.koszulBraiding X Y).hom = (β_ X Y).hom := by
  ext n : 1
  apply mapBifunctor.hom_ext
  intro p q e
  rw [CochainComplex.ιTensorObj_koszulBraiding, Mixed.ι_braiding, Units.smul_def]

theorem koszul_mul_comm (A : CommMon (CochainComplex (ModuleCat.{0} R) ℤ)) :
    (CochainComplex.koszulBraiding A.X A.X).hom ≫ μ[A.X] = μ[A.X] := by
  rw [koszul_braiding]
  exact IsCommMonObj.mul_comm A.X

/-- A strict commutative algebra whose underlying complex is K-flat. -/
@[expose] def flatObject (A : CommMon (CochainComplex (ModuleCat.{0} R) ℤ))
    (hA : flatCochains R A.X) : CommMon Flat :=
  let X : Flat := ⟨A.X, hA⟩
  letI : MonObj X := {
    one := ObjectProperty.homMk η[A.X]
    mul := ObjectProperty.homMk μ[A.X]
    one_mul := InducedCategory.hom_ext (MonObj.one_mul A.X)
    mul_one := InducedCategory.hom_ext (MonObj.mul_one A.X)
    mul_assoc := InducedCategory.hom_ext (MonObj.mul_assoc A.X) }
  letI : IsCommMonObj X := { mul_comm := InducedCategory.hom_ext (koszul_mul_comm A) }
  ⟨X⟩

/-- Lift a functor to K-flat algebras without changing the complexes or their products. -/
@[expose] def flatLift {C : Type*} [Category* C]
    (G : C ⥤ CommMon (CochainComplex (ModuleCat.{0} R) ℤ))
    (hG : ∀ c, flatCochains R (G.obj c).X) : C ⥤ CommMon Flat where
  obj c := flatObject (G.obj c) (hG c)
  map f := CommMon.homMk (Mon.Hom.mk (ObjectProperty.homMk (G.map f).hom.hom) (isMonHom_hom :=
    { one_hom := InducedCategory.hom_ext (IsMonHom.one_hom (G.map f).hom.hom)
      mul_hom := InducedCategory.hom_ext (IsMonHom.mul_hom (G.map f).hom.hom) }))
  map_id c := by
    apply CommMon.hom_ext
    apply InducedCategory.hom_ext
    exact congrArg (fun f ↦ f.hom.hom) (G.map_id c)
  map_comp f g := by
    apply CommMon.hom_ext
    apply InducedCategory.hom_ext
    exact congrArg (fun f ↦ f.hom.hom) (G.map_comp f g)

end Lift

section Resolution
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)

attribute [local instance high] resolutionFlatBraided

/-- The normalized standard polynomial resolution with its shuffle product.
The augmentation of the simplicial algebra is kept separate. -/
@[expose] def ambientResolution :
    CommAlgCat.{0} R ⥤ CommMon (CochainComplex (ModuleCat.{0} R) ℤ) :=
  CommAlgCat.standardResolutionFunctor.{0,0} R ⋙ SimplicialObject.Augmented.drop ⋙
    shuffleAlgebra R

theorem ambientResolution_flat (B : CommAlgCat.{0} R) :
    flatCochains R ((ambientResolution R).obj B).X :=
  shuffleAlgebra_flat _ (standard_projective B)

/-- The multiplicative augmentation to the discrete algebra. -/
def ambientAugmentation : ambientResolution R ⟶ discrete R where
  app B := augment (CommAlgCat.standardResolution.{0,0} R B)
  naturality _ _ f := by
    apply CommMon.hom_ext
    exact algebraAugmentation_natural ((CommAlgCat.standardResolutionFunctor.{0,0} R).map f)

theorem ambientAugmentation_app (B : CommAlgCat.{0} R) :
    ((ambientAugmentation R).app B).hom.hom =
      algebraAugmentation (CommAlgCat.standardResolution.{0,0} R B) := by rfl

/-- Paper: Complete, Theorem I.1.6.4.3, p. 46. Every commutative algebra over
`R`, flat or not, has a functorial model by a strict commutative K-flat algebra.
This is the input needed to regard an ordinary algebra as a discrete commutative
algebra object. -/
@[expose] def resolution : CommAlgCat.{0} R ⥤ CommMon Flat :=
  flatLift (ambientResolution R) (ambientResolution_flat R)

/-- The complex underlying a K-flat algebra. -/
@[expose] def flatUnderlying : CommMon Flat ⥤ CochainComplex (ModuleCat.{0} R) ℤ where
  obj A := A.X.obj
  map f := f.hom.hom.hom

/-- Paper: Complete, Theorem I.1.6.4.3, p. 46. The natural augmentation of the
underlying complexes to the algebra, placed in cohomological degree zero. -/
def augmentation : resolution R ⋙ flatUnderlying R ⟶ underlying R ⋙ degreeZero R where
  app B := algebraAugmentation (CommAlgCat.standardResolution.{0,0} R B)
  naturality _ _ f :=
    algebraAugmentation_natural ((CommAlgCat.standardResolutionFunctor.{0,0} R).map f)

variable {R} (B : CommAlgCat.{0} R)

theorem augmentation_app : (augmentation R).app B =
    algebraAugmentation (CommAlgCat.standardResolution.{0,0} R B) := by rfl

/-- Paper: Complete, Theorem I.1.6.4.3, p. 46. The resolution computes the
algebra: its augmentation is a quasi-isomorphism for every commutative algebra. -/
theorem augmentation_quasiIso : QuasiIso ((augmentation R).app B) := by
  rw [augmentation_app]
  exact cochainAugmentation_quasiIso _ (standard_quasiIso B)

/-- The augmentation takes the unit to the unit. -/
theorem augmentation_one :
    η[((resolution R).obj B).X].hom ≫ (augmentation R).app B = η[((discrete R).obj B).X] := by
  rw [augmentation_app]
  exact algebraAugmentation_one _

/-- The augmentation takes the shuffle product to the product of the algebra. -/
theorem augmentation_mul :
    μ[((resolution R).obj B).X].hom ≫ (augmentation R).app B =
      ((augmentation R).app B ⊗ₘ (augmentation R).app B) ≫ μ[((discrete R).obj B).X] := by
  rw [augmentation_app]
  exact algebraAugmentation_mul _

/-- Each term is a direct summand of a polynomial algebra, hence projective. -/
theorem resolution_projective (n : ℤ) :
    Module.Projective R (((resolution R).obj B).X.obj.X n) :=
  shuffleAlgebra_projective _ (standard_projective B) n

/-- The resolution vanishes in positive cohomological degrees. -/
theorem resolution_bounded : ((resolution R).obj B).X.obj.IsStrictlyLE 0 :=
  shuffleAlgebra_bounded _

/-- Every element of the algebra is hit by a chain of degree zero. -/
theorem augmentation_surjective (b : B) :
    ∃ z : Element (R := R) ((resolution R).obj B).X.obj, z.deg = 0 ∧
      z.map ((augmentation R).app B) = basis (R := R) (M := ModuleCat.of R B) b := by
  let X := CommAlgCat.standardResolution.{0,0} R B
  obtain ⟨x, hx⟩ :=
    CommAlgCat.surjective_standardResolution_augmentation.{0,0} R B 0 b
  obtain ⟨v, hv⟩ := inclusion_zero (X.left ⋙ underlying R) x
  refine ⟨neg ⟨0, v⟩, rfl, ?_⟩
  rw [augmentation_app]
  refine (cochainAugmentation_zero ((augmentedModules R).obj X) v).trans ?_
  exact congrArg basis ((congrArg (X.hom.app (op ⦋0⦌)) hv).trans hx)

end Resolution

section FirstTest
attribute [local instance high] resolutionFlatBraided

/-- The integers modulo a prime square, as an algebra over the integers. -/
@[expose] def primeSquare (p : ℕ) : CommAlgCat.{0} (CommRingCat.of ℤ) :=
  CommAlgCat.of ℤ (ZMod (p ^ 2))

/-- This algebra is not flat, so the discrete algebra itself is not an admissible input. -/
theorem primeSquare_not_flat (p : ℕ) (hp : p.Prime) :
    ¬ Module.Flat ℤ (ZMod (p ^ 2)) := by
  intro h
  have hz : (p : ZMod (p ^ 2)) = 0 := by
    have hi : Function.Injective (fun x : ZMod (p ^ 2) ↦ ((p ^ 2 : ℕ) : ℤ) • x) :=
      Module.Flat.isSMulRegular_of_isRegular
        (IsRegular.of_ne_zero (by exact_mod_cast (pow_pos hp.pos 2).ne'))
    refine hi ?_
    change ((p ^ 2 : ℕ) : ℤ) • (p : ZMod (p ^ 2)) = ((p ^ 2 : ℕ) : ℤ) • 0
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, smul_zero]
  rw [ZMod.natCast_eq_zero_iff] at hz
  have := Nat.le_of_dvd hp.pos hz
  nlinarith [hp.two_le]

/-- The first test: the integers modulo a prime square are not flat, and the
functor above still gives a K-flat commutative algebra resolving them, with
augmentation compatible with unit and product. -/
theorem primeSquare_resolution (p : ℕ) (hp : p.Prime) :
    ¬ Module.Flat ℤ (primeSquare p) ∧
      flatCochains ℤ ((resolution (CommRingCat.of ℤ)).obj (primeSquare p)).X.obj ∧
      QuasiIso ((augmentation (CommRingCat.of ℤ)).app (primeSquare p)) ∧
      η[((resolution (CommRingCat.of ℤ)).obj (primeSquare p)).X].hom ≫
        (augmentation (CommRingCat.of ℤ)).app (primeSquare p) =
          η[((discrete (CommRingCat.of ℤ)).obj (primeSquare p)).X] ∧
      μ[((resolution (CommRingCat.of ℤ)).obj (primeSquare p)).X].hom ≫
        (augmentation (CommRingCat.of ℤ)).app (primeSquare p) =
          ((augmentation (CommRingCat.of ℤ)).app (primeSquare p) ⊗ₘ
            (augmentation (CommRingCat.of ℤ)).app (primeSquare p)) ≫
              μ[((discrete (CommRingCat.of ℤ)).obj (primeSquare p)).X] :=
  ⟨primeSquare_not_flat p hp, ObjectProperty.FullSubcategory.property _,
    augmentation_quasiIso _, augmentation_one _, augmentation_mul _⟩

end FirstTest

end Masullo.Complete.EInfinity.DiscreteResolution
