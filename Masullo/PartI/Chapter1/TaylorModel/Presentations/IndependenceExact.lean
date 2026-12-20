module

public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Connections.Normalized

import Masullo.PartI.Chapter1.Envelopes.PrimePowerTensor
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import StacksFrontier.Algebra.Category.CommAlgCat.CoconeOfRingCocone
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.Comparison
import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.TaylorNatural
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Localization
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.RingTheory.Flat.Basic
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Algebra.Homology.Embedding.ExtendMapQuasiIso
import StacksFrontier.AlgebraicTopology.SimplicialObject.Homotopy.Cosimplicial

/-! Complete, Theorem I.1.6.3.1, p. 43 (`1:thm:hab-independence`, TeX 3032–3039).

The comparison for the underlying objects in the derived category of Habiro modules.
A finite list is indexed by `Fin n`, so repeated values remain distinct variables in its nerve.
-/

public section
noncomputable section

namespace Masullo.ADII.Hab

open CategoryTheory Limits _root_.Masullo.ADII.Affine
open scoped Classical TensorProduct

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "ModH" => ModuleCat Habiro
local notation "D" => DerivedCategory ModH
local notation "U" => forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙ forget₂ (AlgCat Habiro) ModH
local notation "Qℕ" => ComplexShape.embeddingUpNat.extendFunctor ModH ⋙ DerivedCategory.Q
local notation "TotN" => Scholze.RelNormalization.functor Habiro ⋙ Qℕ

section PolynomialEvaluation

private theorem ind335_surjective_eval (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    Function.Surjective (MvPolynomial.aeval (R := S) fun i => (1 : S) ⊗ₜ[ℤ] V i) := by
  let ε := MvPolynomial.aeval (R := S) fun i => (1 : S) ⊗ₜ[ℤ] V i
  let L := (ε.range.restrictScalars ℤ).comap
    (Algebra.TensorProduct.includeRight : A.obj →ₐ[ℤ] S ⊗[ℤ] A.obj)
  have hL : Algebra.adjoin ℤ (Set.range V) ≤ L := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩
  rw [hV] at hL
  have hr (x : A.obj) : (1 : S) ⊗ₜ[ℤ] x ∈ ε.range := hL (Algebra.mem_top)
  intro z
  show z ∈ ε.range
  induction z using TensorProduct.inductionOn with
  | tmul p x =>
    have hx : p ⊗ₜ[ℤ] x = algebraMap S (S ⊗[ℤ] A.obj) p * (1 ⊗ₜ[ℤ] x) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, Algebra.algebraMap_self_apply]
    exact hx.symm ▸ ε.range.mul_mem (ε.range.algebraMap_mem p) (hr x)
  | add z w hz hw => exact ε.range.add_mem hz hw

end PolynomialEvaluation

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. The toric polynomial presentation of
the constant lift with one variable for every position of the generating list. -/
def listPresentation (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) : ToricPresentation n (S ⊗[ℤ] A.obj) := by
  let _ : Algebra.Smooth ℤ A.obj := A.property
  exact (ToricPresentation.exists_of_eval (inferInstance : Algebra.Smooth S _)
    (MvPolynomial.aeval (R := S) fun i => (1 : S) ⊗ₜ[ℤ] V i)
    (ind335_surjective_eval A V hV)).choose

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. The evaluation sends each list variable
to the scalar extension of its value in `A`. -/
theorem listPresentation_eval (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    (listPresentation A V hV).ε = MvPolynomial.aeval (fun i => (1 : S) ⊗ₜ[ℤ] V i) := by
  let _ : Algebra.Smooth ℤ A.obj := A.property
  exact (ToricPresentation.exists_of_eval (inferInstance : Algebra.Smooth S _)
    (MvPolynomial.aeval (R := S) fun i => (1 : S) ⊗ₜ[ℤ] V i)
    (ind335_surjective_eval A V hV)).choose_spec

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. The set of values of the list is a
finite generating subset and therefore indexes the filtered colimit. -/
def listValues (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) : generatingSets A.obj :=
  ⟨Finset.univ.image V, by simpa only [generatingSets, Set.mem_ofPred_eq, Finset.coe_image,
    Finset.coe_univ, Set.image_univ] using hV⟩

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. The colimit stage uses precisely the
values occurring in the list. -/
theorem listValues_val (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    (listValues A V hV).val = Finset.univ.image V := by rfl

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. A list position maps to the variable
indexed by its value, using the indexing of the existing subset presentation. -/
@[expose] def listValueIndex (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) (i : Fin n) : Fin (listValues A V hV).val.card :=
  (listValues A V hV).val.equivFin ⟨V i, by
    rw [listValues_val]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. The substitution from positions to
values commutes with evaluation in the same constant lift. -/
theorem listValueIndex_eval (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) (i : Fin n) :
    (AlgHom.id S (S ⊗[ℤ] A.obj)) ((listPresentation A V hV).ε (MvPolynomial.X i)) =
      (stage A (listValues A V hV)).ε (MvPolynomial.X (listValueIndex A V hV i)) := by
  simp only [AlgHom.id_apply, listPresentation_eval, MvPolynomial.aeval_X, stage_eval,
    listValueIndex, Equiv.symm_apply_apply]

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. The map of factorially completed nerves
from a generating list to its set of values is the substitution in each block. -/
@[expose] def listToValues (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    cech habiroData (listPresentation A V hV) ⟶ (stages habiroData A).obj (listValues A V hV) :=
  substitution habiroData _ _ (AlgHom.id S _) (listValueIndex A V hV) (listValueIndex_eval A V hV)

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. Each completed diagonal uses the
limit of the quotients by the printed `G_r`, via the canonical cofinal comparison
with the `H_r` system used by `habiroData`. -/
def listDiagonalFactorialEquiv (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) (b : SimplexCategory) :
    (((listPresentation A V hV).blocks b.len).fractional.GSystem.limit) ≃+*
      ((cech habiroData (listPresentation A V hV)).obj b : Type) :=
  ((listPresentation A V hV).blocks b.len).fractional.GHEquiv

/-- The comparison with the printed factorial limit is the cofinal restriction. -/
theorem listDiagonalFactorialEquiv_def (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) (b : SimplexCategory) :
    listDiagonalFactorialEquiv A V hV b =
      ((listPresentation A V hV).blocks b.len).fractional.GHEquiv := by rfl

/-- The cofinal comparison carries the class of each element of the uncompleted
primewise tensor product to the class of the same element. -/
theorem listDiagonalFactorialEquiv_of (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) (b : SimplexCategory) :
    let W := (listPresentation A V hV).blocks b.len
    ∀ x : W.toAmbient.Bf W.J,
      listDiagonalFactorialEquiv A V hV b (W.fractional.GSystem.of x) = W.toHabiroEnvelope x := by
  dsimp only
  intro x
  rw [listDiagonalFactorialEquiv_def]
  let X := ((listPresentation A V hV).blocks b.len).fractional
  exact X.GSystem.map_of X.HSystem (RingHom.id _) id monotone_id X.G_le_H x

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. The underlying `C_V(A)` is the
normalized totalization of the factorially completed diagonal nerve. -/
@[expose] def listTotal (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) : D :=
  (TotN).obj (cech habiroData (listPresentation A V hV) ⋙ (U))

/-- The inclusion of normalized cochains from the degreewise colimit into the
alternating model used by the existing Habiro completion functor. -/
@[expose] def normalizedCommonInclusion (A : SmoothZ) :
    (TotN).obj (cosimplicialModule habiroData A) ⟶ (derivedTotalFunctor habiroData).obj A :=
  (Qℕ).map (Scholze.RelNormalization.inclusion (cosimplicialModule habiroData A))

/-- The canonical inclusion identifies the completed normalized total with the
existing `C_ℋ(A)` in `D(ℋ)`. -/
theorem isIso_completedNormalizedCommonInclusion (A : SmoothZ) :
    IsIso (cyclotomicCompletionFunctor.map (normalizedCommonInclusion A)) := by
  have h : IsIso (normalizedCommonInclusion A) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
        (Scholze.RelNormalization.inclusion_quasiIso (cosimplicialModule habiroData A)))
  exact cyclotomicCompletionFunctor.map_isIso _

/-- The same identification intertwines the completion unit on normalized
cochains with the unit defining `C_ℋ(A)`. -/
theorem normalizedCommonInclusion_unit (A : SmoothZ) :
    normalizedCommonInclusion A ≫
      cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A) =
      cyclotomicCompletionUnit.app ((TotN).obj (cosimplicialModule habiroData A)) ≫
        cyclotomicCompletionFunctor.map (normalizedCommonInclusion A) :=
  cyclotomicCompletionUnit.naturality (normalizedCommonInclusion A)

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. The canonical map first passes from
the list to its set of values and the filtered colimit. After normalization it
applies the unit of derived completion for the ideals `(a_r)`. -/
@[expose] def listToHabiro (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) : listTotal A V hV ⟶ habiroCohomology.obj A :=
  (TotN).map (Functor.whiskerRight
    (listToValues A V hV ≫ colimit.ι (stages habiroData A) (listValues A V hV)) (U)) ≫
  cyclotomicCompletionUnit.app ((TotN).obj (cosimplicialModule habiroData A)) ≫
  cyclotomicCompletionFunctor.map (normalizedCommonInclusion A)

section IndependenceProof

open Pretriangulated

/- Complete I.1.6.3.1, pp. 43–45. Work with the cone of a transition of
alternating complexes. Regularity identifies the cone modulo Φₘ with
ordinary reduction for m > 1. Taylor comparison makes h invertible on
its cohomology, so it suffices to localize at primes of ℤ[q] away from h.
There, the actual fractions form a power cover of the integral chart.
Polynomial lifts give homotopies on the chart before taking the cover.
The final step compares the filtered colimit and derived completion. -/

namespace StageReduction
open HomologicalComplex
variable {R : Type} [CommRing R] {M N : ModuleCat.{0} R}

variable (r : R)

private def sub (M : ModuleCat.{0} R) : Submodule R M :=
  LinearMap.range (r • LinearMap.id : M →ₗ[R] M)

private def reduce : ModuleCat.{0} R ⥤ ModuleCat.{0} R where
  obj M := ModuleCat.of R (M ⧸ sub r M)
  map {A B} f := ModuleCat.ofHom ((sub r A).mapQ (sub r B) f.hom (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_smul f.hom r x).symm⟩))
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (sub r M) x
    rfl
  map_comp {M N P} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (sub r M) x
    rfl

private instance reduceAdditive : (reduce r).Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (sub r M) x
    rfl

private def q : 𝟭 (ModuleCat.{0} R) ⟶ reduce r where
  app M := ModuleCat.ofHom (sub r M).mkQ
  naturality _ _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

private theorem q_zero (x : M) : (q r).app M x = 0 ↔ ∃ z : M, x = r • z :=
  (Submodule.Quotient.mk_eq_zero (sub r M)).trans (exists_congr fun _ => eq_comm)

private theorem q_surj (M : ModuleCat.{0} R) : Function.Surjective ((q r).app M) :=
  Submodule.Quotient.mk_surjective (sub r M)

variable {r}
private def modSequence (r : R) (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ) :=
  ShortComplex.mk (r • 𝟙 K)
    (show K ⟶ ((reduce r).mapHomologicalComplex _).obj K from
      ((q r).mapHomologicalComplex _).app K) (by
      ext1 n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (q_zero r (r • x)).mpr ⟨x, rfl⟩)

private theorem mod_exact (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ n, IsSMulRegular (K.X n) r) : (modSequence r K).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  refine ModuleCat.shortComplex_shortExact _ ?_ (hK n) (q_surj r (K.X n))
  intro x
  exact (q_zero r (M := K.X n) x).trans (exists_congr fun _ => eq_comm)

private theorem regular_iso {M N : ModuleCat.{0} R} (e : M ≅ N)
    (hn : IsSMulRegular N r) : IsSMulRegular M r :=
  fun x y hxy => e.toLinearEquiv.injective (hn (by
    dsimp only
    rw [← map_smul, ← map_smul, show r • x = r • y from hxy]))

private theorem regular_extend (C : CochainComplex (ModuleCat.{0} R) ℕ)
    (hr : ∀ n, IsSMulRegular (C.X n) r) (i : ℤ) :
    IsSMulRegular ((C.extend ComplexShape.embeddingUpNat).X i) r := by
  by_cases hi : ∃ n, ComplexShape.embeddingUpNat.f n = i
  · obtain ⟨n, hn⟩ := hi
    exact regular_iso (C.extendXIso _ hn) (hr n)
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (C.isZero_extend_X ComplexShape.embeddingUpNat i (fun n hn => hi ⟨n, hn⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

private theorem regular_prod {M N : ModuleCat.{0} R}
    (hm : IsSMulRegular M r) (hn : IsSMulRegular N r) :
    IsSMulRegular (ModuleCat.of R (M × N)) r :=
  fun _ _ he => Prod.ext (hm (congrArg Prod.fst he)) (hn (congrArg Prod.snd he))

variable {C B : CochainComplex (ModuleCat.{0} R) ℕ}

private theorem cone_zero_iff {T : Type} [CommRing T] {g : C ⟶ B}
    (F : ModuleCat.{0} R ⥤ ModuleCat.{0} T) [F.Additive] :
    IsZero (DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj
      (CochainComplex.mappingCone (extendMap g ComplexShape.embeddingUpNat)))) ↔
      QuasiIso ((F.mapHomologicalComplex _).map g) := by
  let f := extendMap g ComplexShape.embeddingUpNat
  let G := F.mapHomologicalComplex (.up ℤ)
  exact (DerivedCategory.Q.mapIso (CochainComplex.mappingCone.mapHomologicalComplexIso f F)).isZero_iff.trans
    ((Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished
      (G.map f))).trans ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).trans
        (quasiIso_mapHomologicalComplex_map_extendMap_iff F ComplexShape.embeddingUpNat g)))

private theorem cone_regular {g : C ⟶ B} (hc : ∀ n, IsSMulRegular (C.X n) r)
    (hb : ∀ n, IsSMulRegular (B.X n) r) (n : ℤ) :
    IsSMulRegular ((CochainComplex.mappingCone (extendMap g ComplexShape.embeddingUpNat)).X n) r :=
  regular_iso (homotopyCofiber.XIsoBiprod (extendMap g ComplexShape.embeddingUpNat) n (n+1) rfl ≪≫
    ModuleCat.biprodIsoProd _ _)
    (regular_prod (regular_extend C hc _) (regular_extend B hb _))

private theorem cone_of_ordinary {g : C ⟶ B} (hc : ∀ n, IsSMulRegular (C.X n) r)
    (hb : ∀ n, IsSMulRegular (B.X n) r)
    (hg : QuasiIso (((reduce r).mapHomologicalComplex _).map g)) :
    IsIso (r • 𝟙 (DerivedCategory.Q.obj
      (CochainComplex.mappingCone (extendMap g ComplexShape.embeddingUpNat)))) := by
  let f := extendMap g ComplexShape.embeddingUpNat
  let K := CochainComplex.mappingCone f
  have hz := (cone_zero_iff (g := g) (reduce r)).mpr hg
  have hK := cone_regular (g := g) hc hb
  have hi : IsIso (DerivedCategory.Q.map (r • 𝟙 K)) :=
    (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.triangleOfSES_distinguished
      (mod_exact K hK))).mp hz
  rwa [Functor.map_smul, DerivedCategory.Q.map_id] at hi

end StageReduction

section CyclotomicTerms
open scoped Pointwise
open ToricPresentation
local notation "pol[" e "]" => MvPolynomial (Fin e) S
local notation "cyc[" m "]" => Polynomial.cyclotomic m ℤ
local notation "sc[" m "]" => algebraMap S Habiro (cyc[m])

variable {e k : ℕ} {T : Type} [CommRing T] [Algebra S T] (P : ToricPresentation e T)

private def fracScalar (t : S) : P.toAmbient.Bf P.J :=
  algebraMap pol[e] _ (algebraMap S pol[e] t)

private theorem frac_regular {m : ℕ} (hm : 1 < m) :
    Function.Injective (fracScalar P (cyc[m]) * ·) := by
  let f := P.toAmbient.multiplication P.J
  have hu : IsUnit (f (fracScalar P (cyc[m]))) := by
    rw [fracScalar, f.commutes]
    exact IsLocalization.map_units (Localization (adamsDenoms pol[e]))
      ⟨_, cyclotomic_mem_adamsDenoms pol[e] hm⟩
  intro x y hxy
  apply P.toAmbient.multiplication_injective P.J
  have he := congrArg f hxy
  dsimp only at he
  rw [map_mul, map_mul] at he
  exact hu.mul_left_cancel he

private theorem cycl_dvd_later {m : ℕ} (hm : 1 < m) (r : ℕ) :
    ∃ j, r ≤ j ∧ d r * cyc[m] ∣ d (j + 1) := by
  let k := m * (r + 1)
  have hk : r + 1 ≤ k := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hrj : r ≤ j := by omega
  have hjm : m ∣ j + 1 := hj ▸ dvd_mul_right m (r + 1)
  have hq : cyc[m] ∣ qInt (j + 1) := by
    rw [qInt_eq_sum]
    exact Polynomial.cyclotomic_dvd_geom_sum_of_dvd ℤ hjm (by omega)
  have hdj : d r ∣ d j := by
    simpa only [d_eq_prod] using
      Finset.prod_dvd_prod_of_subset _ _ (fun i => qInt (i + 1)) (Finset.range_mono hrj)
  refine ⟨j, hrj, ?_⟩
  rw [d_eq_prod (j+1), Finset.prod_range_succ, ← d_eq_prod]
  exact mul_dvd_mul hdj hq

private theorem frac_shrinks {m : ℕ} (hm : 1 < m) :
    P.fractional.HSystem.Shrinks (fracScalar P (cyc[m])) := by
  let X := P.fractional
  let f := (algebraMap pol[e] (P.toAmbient.Bf P.J)).comp (algebraMap S pol[e])
  intro r
  obtain ⟨j, hj, c, hc⟩ := cycl_dvd_later hm (r+1)
  refine ⟨3*(j+1), by omega, fun x hx => ?_⟩
  have hx' : x ∈ f (d (j+1)) • X.F (j+1) := X.H_three_le_G (j+1) hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx'
  have hy' : f c * y ∈ X.F (r+1) := (X.F (r+1)).mul_mem_left _ (OrderRing.F_antitone' X
    (hj.trans (Nat.le_succ j)) hy)
  have hz : f (d (r+1)) * (f c * y) ∈ f (d (r+1)) • X.F (r+1) :=
    (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, hy', rfl⟩
  refine ⟨_, X.H_antitone (Nat.le_succ r) (X.G_le_H (r+1) hz), ?_⟩
  change f (cyc[m]) * (f (d (r+1)) * (f c * y)) = f (d (j+1)) * y
  rw [hc, map_mul, map_mul]
  ac_rfl

private theorem term_regular {m : ℕ} (hm : 1 < m) :
    IsSMulRegular (P.habiroEnvelope : Type) (sc[m]) := by
  intro x y he
  have he' : (sc[m]) • x = (sc[m]) • y := he
  rw [Algebra.smul_def, Algebra.smul_def, ← P.toHabiroEnvelope_algebraMap] at he'
  exact P.fractional.HSystem.regular _ (frac_regular P hm) (frac_shrinks P hm) he'

private theorem term_bijective {m : ℕ} (hm : 1 < m) :
    Function.Bijective (P.fractional.HSystem.reduce (fracScalar P (cyc[m]))) :=
  ⟨P.fractional.HSystem.reduce_injective _ (frac_shrinks P hm),
   P.fractional.HSystem.reduce_surjective _ (frac_regular P hm) (frac_shrinks P hm)⟩

private theorem term_natural {V : ToricPresentation k T}
    (g : PresentationMap P.toAmbient P.J V.toAmbient V.J) (x : P.toAmbient.Bf P.J) :
    habiroEnvelopeMap g (P.toHabiroEnvelope x) = V.toHabiroEnvelope (g.tensorMap x) := by
  have he : fractionalMap g = g.tensorMap :=
    g.exists_tensorMap.unique (fractionalMap_includeFraction g) g.tensorMap_includeFraction
  rw [habiroEnvelopeMap_apply, he]

end CyclotomicTerms

-- A surviving homology class has annihilator disjoint from the powers
-- of h. Localize at a prime containing that annihilator.

section Detection
namespace StageReduction
open HomologicalComplex
local notation "H₀" => (algebraMap S Habiro h)
local notation "Res" => ModuleCat.restrictScalars (algebraMap S Habiro)
local notation "L[" M "]" => (Res ⋙ ModuleCat.localizedModuleFunctor (Ideal.primeCompl M))

private theorem local_zero (X : ModuleCat.{0} S)
    (hx : IsSMulRegular X h)
    (hz : ∀ (M : Ideal S) [M.IsPrime], h ∉ M →
      IsZero ((ModuleCat.localizedModuleFunctor M.primeCompl).obj X)) :
    Subsingleton X := by
  refine (subsingleton_iff_forall_eq 0).mpr fun x => ?_
  by_contra hne
  let I := (Submodule.span S ({x} : Set X)).annihilator
  have hd : Disjoint (I : Set S) (Submonoid.powers h : Set S) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hy ⟨n,rfl⟩
    have hmul := (Submodule.mem_annihilator_span_singleton x _).mp hy
    exact hne (hx.pow n (hmul.trans (smul_zero _).symm))
  obtain ⟨M,hM,hle,hdis⟩ := I.exists_le_prime_disjoint _ hd
  have hm := hz M (fun hh => Set.disjoint_left.mp hdis hh (Submonoid.mem_powers _))
  have : Subsingleton (X.localizedModule M.primeCompl) := ModuleCat.isZero_iff_subsingleton.mp hm
  obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_zero_iff M.primeCompl
    (X.localizedModuleMkLinearMap M.primeCompl) (m := x)).mp (Subsingleton.elim _ _)
  exact s.property (hle ((Submodule.mem_annihilator_span_singleton x s.val).mpr hs))

private theorem homology_zero {R : Type} [CommRing R]
    (Y : CochainComplex (ModuleCat.{0} R) ℤ) :
    IsZero (DerivedCategory.Q.obj Y) ↔ ∀ n, IsZero (Y.homology n) := by
  have he : IsZero (DerivedCategory.Q.obj Y) ↔ QuasiIso (0 : Y ⟶ Y) := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.map_zero,
      isIsoZero_iff_source_target_isZero, and_self]
  rw [he, quasiIso_iff]
  refine forall_congr' fun n => ?_
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let F := homologyFunctor (ModuleCat.{0} R) (.up ℤ) n
  change IsIso (F.map (0 : Y ⟶ Y)) ↔ IsZero (F.obj Y)
  rw [F.map_zero, isIsoZero_iff_source_target_isZero, and_self]

private theorem away_zero (Y : CochainComplex (ModuleCat.{0} Habiro) ℤ)
    (hy : IsIso (DerivedCategory.Q.map (H₀ • 𝟙 Y)))
    (hz : ∀ (M : Ideal S) [M.IsPrime], h ∉ M →
      IsZero (DerivedCategory.Q.obj (((L[M]).mapHomologicalComplex _).obj Y))) :
    IsZero (DerivedCategory.Q.obj Y) := by
  apply (homology_zero Y).mpr
  intro n
  have hq := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hy
  have hi := (quasiIsoAt_iff_isIso_homologyMap (H₀ • 𝟙 Y) n).mp ((quasiIso_iff _).mp hq n)
  have he : (shortComplexFunctor ModH (.up ℤ) n).map (H₀ • 𝟙 Y) = H₀ • 𝟙 (Y.sc n) := by
    ext <;> rfl
  rw [homologyMap, he, ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id] at hi
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine local_zero ((Res).obj (Y.homology n))
    (ConcreteCategory.bijective_of_isIso (H₀ • 𝟙 (Y.sc n).homology)).injective ?_
  intro M hM hh
  have h' := (homology_zero _).mp (hz M hh) n
  exact h'.of_iso ((Y.sc n).mapHomologyIso (L[M])).symm

private theorem mod_scalar {r : Habiro} (K : CochainComplex (ModuleCat.{0} Habiro) ℤ)
    (hr : ∀ n, IsSMulRegular (K.X n) r)
    (hi : IsIso (H₀ • 𝟙 (DerivedCategory.Q.obj K))) :
    IsIso (DerivedCategory.Q.map (H₀ • 𝟙 (((reduce r).mapHomologicalComplex _).obj K))) := by
  have hq : IsIso (DerivedCategory.Q.map (H₀ • 𝟙 K)) := by
    rw [Functor.map_smul, DerivedCategory.Q.map_id]
    exact hi
  let he := mod_exact K hr
  have hd := DerivedCategory.triangleOfSES_distinguished he
  exact isIso₃_of_isIso₁₂ (DerivedCategory.triangleOfSES.map he he
    (H₀ • 𝟙 (modSequence r K))) hd hd hq hq

private theorem ordinary_of_local {C B : CochainComplex (ModuleCat.{0} Habiro) ℕ} {g : C ⟶ B}
    {r : Habiro} (hc : ∀ n, IsSMulRegular (C.X n) r) (hb : ∀ n, IsSMulRegular (B.X n) r)
    (ht : IsIso ((derivedReduction H₀).map
      (DerivedCategory.Q.map (extendMap g ComplexShape.embeddingUpNat))))
    (hg : ∀ (M : Ideal S) [M.IsPrime], h ∉ M →
      QuasiIso (((reduce r ⋙ L[M]).mapHomologicalComplex _).map g)) :
    QuasiIso (((reduce r).mapHomologicalComplex _).map g) := by
  let f := extendMap g ComplexShape.embeddingUpNat
  let K := CochainComplex.mappingCone f
  let G := (reduce r).mapHomologicalComplex (.up ℤ)
  have hK := cone_regular (g := g) hc hb
  have hi : IsIso (H₀ • 𝟙 (DerivedCategory.Q.obj K)) :=
    (isIso_derivedReduction_map_iff (DerivedCategory.mappingCone_triangle_distinguished f)
      (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left).mp ht
  apply (cone_zero_iff (g := g) (reduce r)).mp
  apply away_zero (G.obj K) (mod_scalar K hK hi)
  intro M hM hh
  exact (cone_zero_iff (g := g) (reduce r ⋙ L[M])).mpr (hg M hh)

end StageReduction
end Detection

-- Each vertex can use an independent lift of the generators. Switching
-- between a composite lift and the identity gives a simplicial homotopy.

section ChartHomotopy
namespace IndependenceCharts

open CategoryTheory AlgebraicTopology MvPolynomial Opposite SSet
open _root_.Masullo.ADII.Affine PowerDescent
open scoped TensorProduct Simplicial
local notation "P[" r "," k "]" => MvPolynomial (Fin r) k
local notation "pos(" p "," i ")" => finProdFinEquiv (p,i)
variable {A : SmoothZ} {I J L : generatingSets A.obj}
variable {n l r s : ℕ}
variable {V K : Type} [CommRing V] [Field K] [Algebra V K]

private def label (W : generatingSets A.obj) (i : Fin W.val.card) : A.obj :=
  (W.val.equivFin.symm i).val

private def ev (W : generatingSets A.obj) (n : ℕ) :
    P[(n+1)*W.val.card,ℤ] →ₐ[ℤ] A.obj :=
  aeval (fun j => label W (finProdFinEquiv.symm j).2)

-- Contract the equality blocks_J by specializing q to zero. The integral
-- evaluation commutes with the inclusion of the right tensor factor.
private theorem mem_rel (W : generatingSets A.obj) (n : ℕ)
    (x : P[(n+1)*W.val.card,ℤ]) : x ∈ relations A W n ↔ ev W n x = 0 := by
  let B := (stage A W).blocks n
  let ι := (Algebra.TensorProduct.includeRight : A.obj →ₐ[ℤ] S ⊗[ℤ] A.obj)
  let f := MvPolynomial.map (σ := Fin ((n+1)*W.val.card)) (algebraMap ℤ S)
  have he : B.ε (f x) = ι (ev W n x) := by
    have h : B.ε.toRingHom.comp f = (ι.comp (ev W n)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · exact fun z => RingHom.congr_fun (Subsingleton.elim
          ((B.ε.toRingHom.comp f).comp C) ((ι.comp (ev W n)).toRingHom.comp C)) z
      · intro j
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          AlgHom.comp_apply, f, map_X, ev, aeval_X, B, ToricPresentation.blocks_eval,
          ToricPresentation.blockEval, stage_eval]
        rfl
    exact RingHom.congr_fun h x
  have hJ : B.J = Ideal.map f (relations A W n) := by
    rw [← Ideal.span_eq (relations A W n), Ideal.map_span]
    exact blocks_J A W n
  constructor
  · intro hx
    have hz : f x ∈ B.J := hJ.symm ▸ Ideal.mem_map_of_mem f hx
    have : Algebra.Smooth ℤ A.obj := A.property
    have hi : Function.Injective ι :=
      Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective ℤ S)
    exact hi (he.symm.trans ((RingHom.mem_ker.mp hz).trans (map_zero ι).symm))
  · intro hx
    have hz : f x ∈ B.J := RingHom.mem_ker.mpr (he.trans (hx ▸ map_zero ι))
    let g := MvPolynomial.map (σ := Fin ((n+1)*W.val.card)) (Polynomial.evalRingHom (0 : ℤ))
    have hg : g.comp f = RingHom.id _ := by
      apply RingHom.ext
      intro y
      dsimp only [f, g, RingHom.comp_apply]
      rw [map_map, Subsingleton.elim
        ((Polynomial.evalRingHom (0 : ℤ)).comp (algebraMap ℤ S)) (RingHom.id ℤ),
        MvPolynomial.map_id, RingHom.id_apply]
    have hh := Ideal.mem_map_of_mem g hz
    rwa [hJ, Ideal.map_map, hg, Ideal.map_id, ← RingHom.comp_apply, hg,
      RingHom.id_apply] at hh

private structure Lift (I J : generatingSets A.obj) where
  var : Fin I.val.card → P[J.val.card,ℤ]
  eval : ∀ i, aeval (label J) (var i) = label I i

private theorem existsLift (I J : generatingSets A.obj) : Nonempty (Lift I J) := by
  have hs : Function.Surjective (aeval (R := ℤ) (label J)) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
    apply top_unique
    rw [← J.property]
    apply Algebra.adjoin_mono
    intro x hx
    refine ⟨J.val.equivFin ⟨x, hx⟩, ?_⟩
    rw [label, Equiv.symm_apply_apply]
  choose u hu using fun i => hs (label I i)
  exact ⟨u, hu⟩

private def identity (I : generatingSets A.obj) : Lift I I :=
  ⟨X, aeval_X _⟩

private def composite (u : Lift I J) (v : Lift J L) : Lift I L where
  var i := aeval v.var (u.var i)
  eval i := by
    rw [comp_aeval_apply, funext v.eval, u.eval]

private def ins {k : Type} [CommRing k] (p : Fin (n+1)) : P[r,k] →ₐ[k] P[(n+1)*r,k] :=
  rename fun i => pos(p,i)

-- Allow a different polynomial expression for a generator in each block.
private def family (u : Fin (n+1) → Lift I J) (x : Fin ((n+1)*I.val.card)) :
    P[(n+1)*J.val.card,ℤ] :=
  let y := finProdFinEquiv.symm x
  ins y.1 ((u y.1).var y.2)

private theorem family_rel (u : Fin (n+1) → Lift I J)
    {x : P[(n+1)*I.val.card,ℤ]} (hx : x ∈ relations A I n) :
    aeval (family u) x ∈ relations A J n := by
  have he : (ev J n).comp (aeval (family u)) = ev I n := by
    apply MvPolynomial.algHom_ext
    intro y
    obtain ⟨⟨p,i⟩, rfl⟩ := finProdFinEquiv.surjective y
    have hi : (ev J n).comp (ins p) = aeval (label J) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, ev, ins, rename_X, aeval_X, Equiv.symm_apply_apply]
    rw [AlgHom.comp_apply, aeval_X, family, Equiv.symm_apply_apply]
    exact (AlgHom.congr_fun hi _).trans ((u p).eval i |>.trans (by
      simp only [ev, aeval_X, Equiv.symm_apply_apply]))
  exact (mem_rel J n _).mpr ((AlgHom.congr_fun he x).trans ((mem_rel I n _).mp hx))

private def poly (K : Type) [Field K] (u : Fin (n+1) → Lift I J) :
    P[(n+1)*I.val.card,K] →ₐ[K] P[(n+1)*J.val.card,K] :=
  aeval (fun x => MvPolynomial.map (algebraMap ℤ K) (family u x))

private theorem poly_map (u : Fin (n+1) → Lift I J) (x : P[(n+1)*I.val.card,ℤ]) :
    poly K u (MvPolynomial.map (algebraMap ℤ K) x) =
      MvPolynomial.map (algebraMap ℤ K) (aeval (family u) x) :=
  (map_aeval_eq_aeval_map (algebraMap ℤ K) (MvPolynomial.map (algebraMap ℤ K))
    (Subsingleton.elim _ _) x (family u)).symm

private theorem poly_X (u : Fin (n+1) → Lift I J) (p : Fin (n+1)) (i : Fin I.val.card) :
    poly K u (X pos(p,i)) = ins p (MvPolynomial.map (algebraMap ℤ K) ((u p).var i)) := by
  simp only [poly, aeval_X, family, Equiv.symm_apply_apply, ins, map_rename]

private theorem intMem {D₀ : Subalgebra V P[r,K]} (hx : ∀ i, X i ∈ D₀) (x : P[r,ℤ]) :
    MvPolynomial.map (algebraMap ℤ K) x ∈ D₀ := by
  induction x using MvPolynomial.induction_on with
  | C z =>
    rw [map_C, algebraMap_int_eq, eq_intCast, map_intCast]
    exact intCast_mem _ _
  | add _ _ h k => rw [map_add]; exact D₀.add_mem h k
  | mul_X _ _ h => rw [map_mul, map_X]; exact D₀.mul_mem h (hx _)

private theorem poly_mem (V : Type) [CommRing V] [Algebra V K] (t : K)
    (u : Fin (n+1) → Lift I J) (x : (chart V A I t).ring n) :
    poly K u x.val ∈ (chart V A J t).ring n := by
  let F := (poly K u).restrictScalars V
  have h : (chart V A I t).ring n ≤ ((chart V A J t).ring n).comap F := by
    apply Algebra.adjoin_le
    rintro _ (⟨i, rfl⟩ | ⟨y, hy, rfl⟩)
    · change poly K u (X i) ∈ (chart V A J t).ring n
      rw [poly, aeval_X]
      exact intMem ((chart V A J t).hasX n) _
    · change poly K u (divided t y) ∈ (chart V A J t).ring n
      refine Algebra.subset_adjoin (Or.inr ⟨_, family_rel u hy, ?_⟩)
      rw [divided, divided, map_mul, poly_map]
      exact congrArg (· * _) ((poly K u).commutes t⁻¹).symm
  exact h x.property

private theorem poly_comp (u : Fin (n+1) → Lift I J) (v : Fin (n+1) → Lift J L) :
    (poly K v).comp (poly K u) = poly K (fun p => composite (u p) (v p)) := by
  apply MvPolynomial.algHom_ext
  intro y
  obtain ⟨⟨p,i⟩, rfl⟩ := finProdFinEquiv.surjective y
  have hi : (aeval (family v)).comp (ins p) = (ins p).comp (aeval (v p).var) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, ins, rename_X, aeval_X, family, Equiv.symm_apply_apply]
  rw [AlgHom.comp_apply, poly_X, poly_X]
  simp only [ins, ← map_rename, poly_map]
  exact congrArg (MvPolynomial.map (algebraMap ℤ K)) (AlgHom.congr_fun hi ((u p).var i))

open ToricPresentation (blockIndex)

private theorem poly_natural (f : Fin (n+1) → Fin (l+1)) (u : Fin (l+1) → Lift I J) :
    (poly K u).comp (rename (blockIndex f)) =
      (rename (blockIndex f)).comp (poly K (u ∘ f)) := by
  apply MvPolynomial.algHom_ext
  intro y
  obtain ⟨⟨p,i⟩, rfl⟩ := finProdFinEquiv.surjective y
  have hi : (rename (blockIndex f)).comp (ins (r := J.val.card) (k := K) p) =
      ins (f p) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, ins, rename_X, blockIndex, Equiv.symm_apply_apply]
  have hp : blockIndex f pos(p,i) = pos(f p,i) := by
    simp only [blockIndex, Equiv.symm_apply_apply]
  rw [AlgHom.comp_apply, rename_X, hp, poly_X, AlgHom.comp_apply, poly_X]
  exact (AlgHom.congr_fun hi _).symm

variable (V) (t : K)

private def act (u : Fin (n+1) → Lift I J) :
    ModuleCat.of V ((chart V A I t).ring n) ⟶ ModuleCat.of V ((chart V A J t).ring n) :=
  ModuleCat.ofHom ((((poly K u).restrictScalars V).comp
    ((chart V A I t).ring n).val).codRestrict _ (poly_mem V t u)).toLinearMap

private theorem act_natural {a b : SimplexCategory} (f : a ⟶ b)
    (u : Fin (b.len+1) → Lift I J) :
    (chart V A I t).modules.map f ≫ act V t u =
      act V t (u ∘ f.toOrderHom) ≫ (chart V A J t).modules.map f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let y := (act V t (u ∘ f.toOrderHom)).hom x
  apply Subtype.ext
  refine (congrArg (poly K u) ((chart V A I t).subst_val f.toOrderHom x)).trans ?_
  exact (AlgHom.congr_fun (poly_natural (K := K) f.toOrderHom u) x.val).trans
    ((chart V A J t).subst_val f.toOrderHom y).symm

private def onChart (u : Lift I J) : (chart V A I t).modules ⟶ (chart V A J t).modules where
  app a := act V t (fun _ : Fin (a.len+1) => u)
  naturality {_ _} g := act_natural V t g (fun _ => u)

private theorem onChart_comp (u : Lift I J) (v : Lift J L) (a : SimplexCategory) :
    (onChart V t (composite u v)).app a = (onChart V t u ≫ onChart V t v).app a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext (AlgHom.congr_fun (poly_comp (K := K) (n := a.len)
    (fun _ => u) (fun _ => v)) x.val).symm

private theorem onChart_id (I : generatingSets A.obj) (a : SimplexCategory) :
    (onChart V t (identity I)).app a = 𝟙 _ := by
  have h : poly K (fun _ : Fin (a.len+1) => identity I) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro y
    obtain ⟨⟨p,i⟩, rfl⟩ := finProdFinEquiv.surjective y
    rw [poly_X]
    simp only [identity, map_X, ins, rename_X, AlgHom.id_apply]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext (AlgHom.congr_fun h x.val)

local notation "Cplx[" V "]" => (alternatingCofaceMapComplex (ModuleCat V))

private theorem homotopy (u : Lift I J) (v : Lift J I) :
    Nonempty (Homotopy (Cplx[V].map (onChart V t u) ≫ Cplx[V].map (onChart V t v)) (𝟙 _)) := by
  let w := composite u v
  rw [← Functor.map_comp, ← Cplx[V].map_id]
  apply homotopic_alternatingCofaceMapComplex_map
  refine Relation.EqvGen.rel _ _ ⟨fun a z => act V t (fun p : Fin (a.len+1) =>
    if (stdSimplex.objEquiv z).toOrderHom p = 0 then w else identity I), ?_, ?_, ?_⟩
  · intro a b f z
    exact act_natural V t f (fun p : Fin (b.len+1) =>
      if (stdSimplex.objEquiv z).toOrderHom p = 0 then w else identity I)
  · intro a
    refine Eq.trans ?_ (onChart_comp V t u v a)
    change act V t (fun _ : Fin (a.len+1) =>
      if (0 : Fin 2) = 0 then w else identity I) = _
    rfl
  · intro a
    refine Eq.trans ?_ (onChart_id V t I a)
    change act V t (fun _ : Fin (a.len+1) =>
      if (1 : Fin 2) = 0 then w else identity I) = _
    simp only [ite_eq_right (one_ne_zero : (1 : Fin 2) ≠ 0)]
    rfl

private def equiv (u : Lift I J) :
    HomotopyEquiv (Cplx[V].obj (chart V A I t).modules) (Cplx[V].obj (chart V A J t).modules) :=
  let v := (existsLift J I).some
  ⟨Cplx[V].map (onChart V t u), Cplx[V].map (onChart V t v),
    (homotopy V t u v).some, (homotopy V t v u).some⟩

variable {V t}

private def relabel (v : Fin I.val.card → Fin J.val.card)
    (hv : ∀ i, label J (v i) = label I i) : Lift I J :=
  ⟨fun i => X (v i), fun i => (aeval_X _ _).trans (hv i)⟩

private def indices (v : Fin r → Fin s) (n : ℕ) (j : Fin ((n+1)*r)) : Fin ((n+1)*s) :=
  let y := finProdFinEquiv.symm j
  pos(y.1,v y.2)

private theorem relabel_val (v : Fin I.val.card → Fin J.val.card)
    (hv : ∀ i, label J (v i) = label I i)
    (x : (chart V A I t).ring n) :
    ((onChart V t (relabel v hv)).app ⦋n⦌ x).val = rename (indices v n) x.val := by
  have h : poly K (fun _ : Fin (n+1) => relabel v hv) = rename (indices v n) := by
    apply MvPolynomial.algHom_ext
    intro y
    obtain ⟨⟨p,i⟩, rfl⟩ := finProdFinEquiv.surjective y
    rw [poly_X]
    simp only [relabel, map_X, ins, indices, rename_X, Equiv.symm_apply_apply]
  exact AlgHom.congr_fun h x.val

private theorem descent_val {e : ℕ} [NeZero e] (D₀ : PolynomialNerve V K r)
    (x : D₀.ring n) :
    (((D₀.descent e).hom.f n).hom x).val = expand e x.val :=
  (congrArg Subtype.val (D₀.descent_hom e n x)).trans (power_val _ _ _)

-- It suffices to recognize the substitution in the ambient polynomial ring.
-- The inverse polynomial lift is used only on the charts before taking roots.
private theorem chart_transition {e : ℕ} [NeZero e]
    (v : Fin I.val.card → Fin J.val.card) (hv : ∀ i, label J (v i) = label I i)
    (g : ((chart V A I t).upstairs e).modules ⟶ ((chart V A J t).upstairs e).modules)
    (hg : ∀ n (x : ((chart V A I t).upstairs e).ring n),
      (g.app ⦋n⦌ x).val = rename (indices v n) x.val)
    {R : Type} [CommRing R] (F : ModuleCat.{0} V ⥤ ModuleCat.{0} R) [F.Additive] :
    QuasiIso ((F.mapHomologicalComplex _).map (Cplx[V].map g)) := by
  let a := (chart V A I t).descent e
  let b := (chart V A J t).descent e
  let c := equiv V t (relabel v hv)
  have he : a.hom ≫ Cplx[V].map g = c.hom ≫ b.hom := by
    ext1 n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    refine (hg n ((a.hom.f n).hom x)).trans ?_
    refine Eq.trans ?_ (descent_val (e := e) (chart V A J t) (n := n)
      ((onChart V t (relabel v hv)).app ⦋n⦌ x)).symm
    refine (congrArg (rename (indices v n))
      (descent_val (e := e) (chart V A I t) (n := n) x)).trans ?_
    rw [rename_expand]
    exact congrArg (expand e) (relabel_val (V := V) (t := t) (n := n) v hv x).symm
  let G := F.mapHomologicalComplex (ComplexShape.up ℕ)
  have ha : QuasiIso (G.map a.hom) := (F.mapHomotopyEquiv a).quasiIso_hom
  have hb : QuasiIso (G.map b.hom) := (F.mapHomotopyEquiv b).quasiIso_hom
  have hc : QuasiIso (G.map c.hom) := (F.mapHomotopyEquiv c).quasiIso_hom
  apply (quasiIso_iff_comp_left (G.map a.hom) (G.map (Cplx[V].map g))).mp
  rw [← G.map_comp, he, G.map_comp]
  exact quasiIso_comp _ _

private def coverMap (V : Type) [CommRing V] [Algebra V K] (t : K) (e : ℕ)
    (v : Fin I.val.card → Fin J.val.card) (hv : ∀ i, label J (v i) = label I i) (n : ℕ) :
    ((chart V A I t).upstairs e).ring n →ₐ[V] ((chart V A J t).upstairs e).ring n := by
  let D₀ := (chart V A I t).upstairs e
  let E := (chart V A J t).upstairs e
  let f := (rename (indices v n) (R := K)).restrictScalars V
  have h : D₀.ring n ≤ (E.ring n).comap f := by
    apply Algebra.adjoin_le
    rintro _ (⟨y, hy, rfl⟩ | ⟨i, rfl⟩)
    · change rename (indices v n) (expand e y) ∈ E.ring n
      rw [rename_expand]
      let z := (onChart V t (relabel v hv)).app ⦋n⦌ ⟨y,hy⟩
      exact Algebra.subset_adjoin (Or.inl ⟨z.val,z.property,
        congrArg (expand e) (relabel_val (V := V) (t := t) (n := n) v hv ⟨y,hy⟩)⟩)
    · change rename (indices v n) (X i) ∈ E.ring n
      rw [rename_X]
      exact E.hasX _ _
  exact (f.comp (D₀.ring n).val).codRestrict _ (fun x => h x.property)

private def upstairsMap (V : Type) [CommRing V] [Algebra V K] (t : K) (e : ℕ)
    (v : Fin I.val.card → Fin J.val.card) (hv : ∀ i, label J (v i) = label I i) :
    ((chart V A I t).upstairs e).modules ⟶ ((chart V A J t).upstairs e).modules where
  app a := ModuleCat.ofHom (coverMap V t e v hv a.len).toLinearMap
  naturality {a b} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have he : indices v b.len ∘ blockIndex f.toOrderHom =
        blockIndex f.toOrderHom ∘ indices v a.len := by
      funext i
      simp only [Function.comp_apply, indices, blockIndex, Equiv.symm_apply_apply]
    let y := coverMap V t e v hv a.len x
    refine (congrArg (rename (indices v b.len))
      (((chart V A I t).upstairs e).subst_val f.toOrderHom x)).trans ?_
    refine Eq.trans ?_ (((chart V A J t).upstairs e).subst_val f.toOrderHom y).symm
    change _ = rename (blockIndex f.toOrderHom) (rename (indices v a.len) x.val)
    rw [rename_rename, rename_rename, he]

end IndependenceCharts
end ChartHomotopy

section LocalCharts
namespace IndependenceCharts
open CategoryTheory MvPolynomial PowerDescent TauCeti
open _root_.Masullo.ADII.Affine
local notation "K" => FractionRing (Polynomial ℤ)
local notation "V[" M "]" => Localization.AtPrime M
local notation "P[" r "]" => MvPolynomial (Fin r) S
local notation "T[" r "]" => MvPolynomial (Fin r) K
local notation "Q[" r "]" => Localization (commonDenominators r)
local notation "B[" A "," W "," n "]" => (ToricPresentation.blocks (stage A W) n)
local notation "Ch[" M "," A "," W "," e "]" =>
  (PolynomialNerve.upstairs (chart V[M] A W (algebraMap S K (cycl e))) e)

-- Off h, at most one prime-power cyclotomic can belong to a given prime.
-- In the empty case use exponent one and divide by the unit h.
private structure Branch (M : Ideal S) (e : ℕ) : Prop where
  away : h ∉ M
  order : IsPrimePow e ∨ e = 1
  unique : ∀ p : Nat.Primes, ∀ j : ℕ, cycl (p.val ^ (j+1)) ∈ M →
    p.val ^ (j+1) = e ∧ (p.val : S) ∉ M

private theorem independencePrimeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

attribute [local instance] independencePrimeFact

private theorem unique_power {A : Type*} [CommRing A] [IsDomain A] (f : S →+* A)
    (p : Nat.Primes) (hf : f h ≠ 0) (j : ℕ)
    (hj : f (Polynomial.cyclotomic (p.val ^ (j + 1)) ℤ) = 0) :
    (p.val : A) ≠ 0 ∧ ∀ k : ℕ, k ≠ j → f (Polynomial.cyclotomic (p.val ^ (k + 1)) ℤ) ≠ 0 := by
  have root (i : ℕ) (hi : f (Polynomial.cyclotomic (p.val ^ (i + 1)) ℤ) = 0) :
      f Polynomial.X ^ (p.val ^ (i + 1)) = 1 := by
    have eq := congrArg f (Polynomial.cyclotomic_prime_pow_mul_X_pow_sub_one ℤ p.val i)
    rw [map_mul, hi, zero_mul, map_sub, map_pow, map_one] at eq
    exact sub_eq_zero.mp eq.symm
  have hp : (p.val : A) ≠ 0 := by
    intro he
    let : CharP A p.val := (CharP.charP_iff_prime_eq_zero p.property).mpr he
    apply hf
    apply eq_zero_of_pow_eq_zero (n := p.val ^ (j + 1))
    rw [h, map_sub, map_one, sub_pow_char_pow, root j hj, one_pow, sub_self]
  have sep (i k : ℕ) (hik : i < k) (hi : f (Polynomial.cyclotomic (p.val ^ (i + 1)) ℤ) = 0)
      (hk : f (Polynomial.cyclotomic (p.val ^ (k + 1)) ℤ) = 0) : False := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hik
    have he : f Polynomial.X ^ p.val ^ (i.succ + n) = 1 := by
      rw [pow_add, pow_mul, root i hi, one_pow]
    rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum p.property, map_sum] at hk
    simp only [map_pow, he, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at hk
    exact hp hk
  refine ⟨hp, fun k hne hk => ?_⟩
  exact (lt_or_gt_of_ne hne).elim (fun h => sep k j h hk hj) (fun h => sep j k h hj hk)

variable (M : Ideal S) [M.IsPrime]

private theorem branch_exists (hh : h ∉ M) : ∃ e : ℕ, NeZero e ∧ Branch M e := by
  by_cases hm : ∃ (p : Nat.Primes) (j : ℕ), cycl (p.val ^ (j+1)) ∈ M
  · obtain ⟨p,j,hp⟩ := hm
    have he := p.property.isPrimePow.pow (Nat.succ_ne_zero j)
    refine ⟨_, ⟨(Nat.zero_lt_of_lt he.one_lt).ne'⟩, hh, Or.inl he, ?_⟩
    intro l k hk
    by_cases hpl : p = l
    · subst l
      obtain ⟨hu, hn⟩ := unique_power (Ideal.Quotient.mk M) p
        (mt Ideal.Quotient.eq_zero_iff_mem.mp hh) j (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
      have hk' : k = j := by
        by_contra hne
        exact hn k hne (Ideal.Quotient.eq_zero_iff_mem.mpr hk)
      refine ⟨by rw [hk'], fun hx => hu ?_⟩
      rw [← map_natCast (Ideal.Quotient.mk M)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    obtain ⟨a,b,hab⟩ := isCoprime_cyclotomic_primePow p l hpl
      (Nat.succ_pos j) (Nat.succ_pos k)
    exact False.elim ((Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one M).mpr
      (by rw [← hab]; exact M.add_mem (M.mul_mem_left a hp) (M.mul_mem_left b hk)) : M = ⊤))
  · exact ⟨1, inferInstance, hh, Or.inr rfl, fun p j hp => (hm ⟨p,j,hp⟩).elim⟩

-- As in PowerDescent.Orbit, convert delta to Frobenius whenever p is
-- invertible. We need the argument separately for each prime, since
-- the localized base can still have a positive-characteristic residue field.
private theorem delta_iterates {A B : Type} [CommRing A] [CommRing B]
    (p : ℕ) [Fact p.Prime] [DeltaRing p A] (f : A →+* B) (E : Subring B)
    (hdiv : ∀ z, (p : B) * z ∈ E → z ∈ E) (x : A)
    (horbit : ∀ i : ℕ, f ((DeltaRing.frobenius p A)^[i] x) ∈ E) (n : ℕ) :
    f ((DeltaRing.delta p)^[n] x) ∈ E := by
  let F := DeltaRing.frobenius p A
  have he (z : A) (i : ℕ) :
      F^[i+1] z = (F^[i] z)^p + p * F^[i] (DeltaRing.delta p z) := by
    induction i with
    | zero => exact DeltaRing.frobenius_apply z
    | succ i ih =>
      rw [Function.iterate_succ_apply' F (i+1)]
      conv_lhs => rw [ih, map_add, map_pow, map_mul, map_natCast]
      rw [Function.iterate_succ_apply' F i z, Function.iterate_succ_apply' F i]
  suffices ∀ i : ℕ, f (F^[i] ((DeltaRing.delta p)^[n] x)) ∈ E from this 0
  induction n with
  | zero => exact horbit
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply']
    apply hdiv
    have h := ih (i+1)
    rw [he, map_add, map_mul, map_natCast, map_pow] at h
    have hd := E.sub_mem h (E.pow_mem (ih i) p)
    rwa [add_sub_cancel_left] at hd

private theorem orbit_mk {P : Type} [CommRing P] [Algebra S P] (L : Ambient P)
    (p : Nat.Primes) [Fact p.val.Prime] (x : P) (j : ℕ) :
    letI := L.localizationDelta p
    (DeltaRing.frobenius p.val (Localization (L.denoms p)))^[j] (L.fraction p x) =
      Localization.mk ((L.lambda.adams p.val)^[j+1] x)
        ⟨(L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val)),
          (le_sup_right : Submonoid.closure _ ≤ L.denoms p)
            (Submonoid.subset_closure ⟨j, rfl⟩)⟩ := by
  let := L.deltaRing p
  let := L.localizationDelta p
  have hf (a : P) : DeltaRing.frobenius p.val P a = L.lambda.adams p.val a :=
    (RingHom.congr_fun (DeltaRing.frobenius_ofFrobeniusLift (L.prime_regular p)
      (L.special.adamsRingHom p.property.ne_zero) _) a).trans
      (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) a)
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    refine (L.frobenius_localizationDelta_mk p _ _).trans ?_
    congr 1
    · exact (hf _).trans (Function.iterate_succ_apply' _ _ _).symm
    · exact Subtype.ext ((hf _).trans (Function.iterate_succ_apply' _ _ _).symm)
variable {r : ℕ} {R : Type} [CommRing R] [Algebra S R] (P₀ : ToricPresentation r R)

private theorem factor_orbit (p : Nat.Primes) [Fact p.val.Prime] (x : P[r]) (j : ℕ) :
    letI := P₀.toAmbient.localizationDelta p
    P₀.factorToCommon p ((DeltaRing.frobenius p.val _)^[j] (P₀.toAmbient.fraction p x)) =
      frac (P₀.toAmbient.lambda.adams (p.val ^ (j+1)) x)
        (Nat.one_lt_pow (Nat.succ_ne_zero j) p.property.one_lt) := by
  let := P₀.toAmbient.localizationDelta p
  let L := P₀.toAmbient
  have hn : (L.lambda.adams p.val)^[j+1] x = L.lambda.adams (p.val ^ (j+1)) x := by
    induction j with
    | zero => rw [zero_add, pow_one, Function.iterate_one]
    | succ j ih => rw [Function.iterate_succ_apply', ih, L.special.adams_adams, ← pow_succ']
  have hmk (a : P[r]) (s : L.denoms p) :
      P₀.factorToCommon p (Localization.mk a s) =
        Localization.mk a ⟨s, P₀.denoms_le_common p s.property⟩ := by
    rw [Localization.mk_eq_mk'_apply, Localization.mk_eq_mk'_apply]
    exact IsLocalization.map_mk' (M := L.denoms p) (T := commonDenominators r)
      («S» := Localization (L.denoms p)) (Q := Q[r]) (g := RingHom.id P[r])
      (fun {_} hx => P₀.denoms_le_common p hx) a s
  erw [orbit_mk, hmk, frac]
  exact congrArg₂ Localization.mk hn (Subtype.ext (L.adams_iterate_qInt p j))
section
variable {P : Type} [CommRing P] [Algebra S P]

private def orbitDenoms (L : Ambient P) (p : Nat.Primes) : Submonoid P :=
  Submonoid.closure (Set.range fun j : ℕ =>
    (L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val)))

private theorem adams_mem_orbitDenoms (L : Ambient P) (p : Nat.Primes) {s : P}
    (hs : s ∈ orbitDenoms L p) : L.lambda.adams p.val s ∈ orbitDenoms L p := by
  let φ := L.special.adamsRingHom (n := p.val) p.property.ne_zero
  have hφ : ⇑φ = L.lambda.adams p.val := L.special.coe_adamsRingHom p.property.ne_zero
  have hle : orbitDenoms L p ≤ (orbitDenoms L p).comap φ.toMonoidHom := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    refine Submonoid.subset_closure ⟨j + 1, ?_⟩
    change (L.lambda.adams p.val)^[j + 1] (algebraMap S P (qInt p.val)) =
      φ ((L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val)))
    rw [Function.iterate_succ_apply', hφ]
  have := hle hs
  rw [Submonoid.mem_comap] at this
  exact hφ ▸ this

private theorem goodFrac_delta (L : Ambient P) (p : Nat.Primes)
    (y : Localization (L.denoms p)) {a s : P} (hs : s ∈ orbitDenoms L p)
    (hy : y * algebraMap P (Localization (L.denoms p)) s =
      algebraMap P (Localization (L.denoms p)) a) :
    letI := L.deltaRing p
    letI := L.localizationDelta p
    ∃ a' s' : P, s' ∈ orbitDenoms L p ∧
      DeltaRing.delta p.val y * algebraMap P (Localization (L.denoms p)) s' =
        algebraMap P (Localization (L.denoms p)) a' := by
  let := L.deltaRing p
  let := L.localizationDelta p
  let ι := algebraMap P (Localization (L.denoms p))
  have hδ : ∀ x : P, ι (DeltaRing.delta p.val x) = DeltaRing.delta p.val (ι x) :=
    (L.localizationCoeff_isDeltaMap p).map_delta
  have hmul := DeltaRing.delta_mul (p := p.val) y (ι s)
  rw [hy] at hmul
  have hap : ι a ^ p.val = y ^ p.val * (ι s) ^ p.val := by rw [← hy, mul_pow]
  have hφs : ι (DeltaRing.frobenius p.val P s) = (ι s) ^ p.val + p.val * DeltaRing.delta p.val (ι s) := by
    rw [DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast, hδ]
  refine ⟨DeltaRing.delta p.val a * s ^ p.val - a ^ p.val * DeltaRing.delta p.val s,
    DeltaRing.frobenius p.val P s * s ^ p.val, ?_, ?_⟩
  · rw [L.frobenius_deltaRing p s]
    exact Submonoid.mul_mem _ (adams_mem_orbitDenoms L p hs) (Submonoid.pow_mem _ hs _)
  · rw [map_mul, hφs, map_sub, map_mul, map_mul, map_pow, map_pow, hδ, hδ]
    linear_combination (-(ι s) ^ p.val) * hmul + DeltaRing.delta p.val (ι s) * hap

private theorem goodFrac_iterate (L : Ambient P) (p : Nat.Primes) (x : P) (j : ℕ) :
    ∃ a t : P, t ∈ orbitDenoms L p ∧
      L.fractionIterate p x j * algebraMap P (Localization (L.denoms p)) t =
        algebraMap P (Localization (L.denoms p)) a := by
  induction j with
  | zero =>
    refine ⟨L.lambda.adams p.val x, algebraMap S P (qInt p.val),
      Submonoid.subset_closure ⟨0, rfl⟩, ?_⟩
    rw [Ambient.fractionIterate, Function.iterate_zero_apply, mul_comm, Ambient.fraction,
      Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec' (M := L.denoms p) (Localization (L.denoms p)) _ _
  | succ j ih =>
    obtain ⟨a, t, ht, h⟩ := ih
    obtain ⟨a', s', hs', h'⟩ := goodFrac_delta L p _ ht h
    exact ⟨a', s', hs', by rw [Ambient.fractionIterate, Function.iterate_succ_apply']; exact h'⟩

end

private theorem polynomial_mem (B : Subalgebra V[M] T[r]) (hX : ∀ i, X i ∈ B) (x : P[r]) :
    MvPolynomial.map (algebraMap S K) x ∈ B := by
  induction x using MvPolynomial.induction_on with
  | C c =>
    rw [map_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply S V[M] T[r]]
    exact B.algebraMap_mem _
  | add x y hx hy => rw [map_add]; exact B.add_mem hx hy
  | mul_X x i hx => rw [map_mul, map_X]; exact B.mul_mem hx (hX i)

private theorem cancel_unit (B : Subalgebra V[M] T[r]) {x : S} (hx : x ∉ M)
    (z : T[r]) (hz : C (algebraMap S K x) * z ∈ B) : z ∈ B := by
  have hu : IsUnit (algebraMap S V[M] x) := IsLocalization.map_units V[M]
    (⟨x,hx⟩ : M.primeCompl)
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv'.mp hu
  have h : C (algebraMap S K x) = algebraMap V[M] T[r] (algebraMap S V[M] x) := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S K T[r],
      MvPolynomial.algebraMap_eq]
  have he := B.mul_mem (B.algebraMap_mem y) hz
  rwa [h, ← mul_assoc, ← map_mul, hy, map_one, one_mul] at he

-- A noninvertible rational prime has its entire orbit of denominators
-- invertible. Clear those denominators by the delta quotient rule.
private theorem orbit_clear (p : Nat.Primes)
    (hn : ∀ j : ℕ, cycl (p.val ^ (j+1)) ∉ M)
    (B : Subalgebra V[M] T[r]) (hX : ∀ i, X i ∈ B)
    (x : P[r]) (j : ℕ) :
    realize r (P₀.factorToCommon p (P₀.toAmbient.fractionIterate p x j)) ∈ B := by
  let f := (realize r).comp (P₀.factorToCommon p)
  have he (a : P[r]) : f (algebraMap P[r] _ a) = MvPolynomial.map (algebraMap S K) a := by
    rw [RingHom.comp_apply, ToricPresentation.factorToCommon, IsLocalization.map_eq,
      RingHom.id_apply, realize_poly]
  obtain ⟨a,t,ht,heq⟩ := goodFrac_iterate P₀.toAmbient p x j
  have hclear : ∀ z : T[r], z * f (algebraMap P[r] _ t) ∈ B → z ∈ B := by
    clear heq
    induction ht using Submonoid.closure_induction with
    | mem t ht =>
      obtain ⟨k,rfl⟩ := ht
      intro z hz
      beta_reduce at hz
      rw [he, P₀.toAmbient.adams_iterate_qInt, MvPolynomial.algebraMap_eq, map_C, mul_comm] at hz
      exact cancel_unit M B (hn k) z hz
    | one => simp only [map_one, mul_one, imp_self, implies_true]
    | mul u v _ _ hu hv =>
      intro z hz
      rw [map_mul, map_mul, ← mul_assoc] at hz
      exact hu _ (hv _ hz)
  apply hclear (f (P₀.toAmbient.fractionIterate p x j))
  rw [← map_mul, heq, he]
  exact polynomial_mem M B hX a

private theorem factor_mem (E : Subring Q[r])
    (hP : ∀ x : P[r], algebraMap P[r] Q[r] x ∈ E)
    (hclear : ∀ (p : Nat.Primes), (p.val : S) ∈ M → ∀ x j,
      P₀.factorToCommon p (P₀.toAmbient.fractionIterate p x j) ∈ E)
    (hdiv : ∀ (p : Nat.Primes), (p.val : S) ∉ M → ∀ z, (p.val : Q[r]) * z ∈ E → z ∈ E)
    (hψ : ∀ (x : P[r]), x ∈ P₀.J → ∀ j, ∀ hj : IsPrimePow j,
      frac (P₀.toAmbient.lambda.adams j x) hj.one_lt ∈ E)
    (p : Nat.Primes) (x : P₀.toAmbient.Ef P₀.J p) :
    P₀.factorToCommon p x ∈ E := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let := P₀.toAmbient.localizationDelta p
  let f := P₀.factorToCommon p
  refine Algebra.adjoin_induction (p := fun z _ => f z ∈ E) ?_ ?_ ?_ ?_ x.property
  · rintro _ ⟨y, hy, j, rfl⟩
    by_cases hp : (p.val : S) ∈ M
    · exact hclear p hp y j
    refine delta_iterates p.val f E (hdiv p hp) _ ?_ j
    intro k
    rw [show f = P₀.factorToCommon p from rfl, factor_orbit]
    exact hψ y hy _ (p.property.isPrimePow.pow (Nat.succ_ne_zero k))
  · intro a
    have he : f (algebraMap P[r] _ a) = algebraMap P[r] Q[r] a :=
      IsLocalization.map_eq (M := P₀.toAmbient.denoms p) (T := commonDenominators r)
        («S» := Localization (P₀.toAmbient.denoms p)) (Q := Q[r]) (g := RingHom.id P[r])
        (fun {_} hx => P₀.denoms_le_common p hx) a
    rw [he]
    exact hP a
  · intro a b _ _ ha hb
    rw [map_add]
    exact E.add_mem ha hb
  · intro a b _ _ ha hb
    rw [map_mul]
    exact E.mul_mem ha hb

private theorem all_mem (E : Subring Q[r])
    (hP : ∀ x : P[r], algebraMap P[r] Q[r] x ∈ E)
    (hclear : ∀ (p : Nat.Primes), (p.val : S) ∈ M → ∀ x j,
      P₀.factorToCommon p (P₀.toAmbient.fractionIterate p x j) ∈ E)
    (hdiv : ∀ (p : Nat.Primes), (p.val : S) ∉ M → ∀ z, (p.val : Q[r]) * z ∈ E → z ∈ E)
    (hψ : ∀ (x : P[r]), x ∈ P₀.J → ∀ j, ∀ hj : IsPrimePow j,
      frac (P₀.toAmbient.lambda.adams j x) hj.one_lt ∈ E)
    (b : P₀.toAmbient.Bf P₀.J) : P₀.toCommon b ∈ E := by
  let L := P₀.toAmbient
  let J := P₀.J
  let D₀ : Subalgebra P[r] (L.Bf J) :=
    { (E.comap P₀.toCommon.toRingHom).toSubsemiring with
      algebraMap_mem' := fun x => by
        change P₀.toCommon (algebraMap P[r] _ x) ∈ E
        rw [P₀.toCommon.commutes]
        exact hP x }
  have hD (p : Nat.Primes) (x : L.Ef J p) : L.includeFraction J p x ∈ D₀ := by
    change P₀.toCommon _ ∈ E
    rw [P₀.toCommon_includeFraction]
    exact factor_mem M P₀ E hP hclear hdiv hψ p x
  let ψ := fun p : Nat.Primes => (L.includeFraction J p).codRestrict D₀ (hD p)
  let Φ : L.Bf J ⟶ CommAlgCat.of P[r] D₀ := Limits.Sigma.desc fun p => CommAlgCat.ofHom (ψ p)
  have he : ∀ p, Limits.Sigma.ι (fun l : Nat.Primes => CommAlgCat.of P[r] (L.Ef J l)) p ≫ Φ =
      CommAlgCat.ofHom (ψ p) := fun p => Limits.Sigma.ι_comp_desc _ p
  have hid : Φ ≫ CommAlgCat.ofHom D₀.val = 𝟙 (L.Bf J) :=
    Limits.Sigma.hom_ext _ _ fun p => CommAlgCat.hom_ext (AlgHom.ext fun x =>
      congrArg D₀.val (congrArg (fun f => f.hom x) (he p)))
  have hb : D₀.val (Φ.hom b) = b := congrArg (fun f => f.hom b) hid
  rw [← hb]
  exact (Φ.hom b).property

variable {M} {e : ℕ} [NeZero e]

private theorem selected_mem (A : SmoothZ) (W : generatingSets A.obj) (n : ℕ)
    (he : 1 < e) (x : P[(n+1)*W.val.card]) (hx : x ∈ B[A,W,n].J) :
    realize _ (frac (B[A,W,n].toAmbient.lambda.adams e x) he) ∈
      Ch[M,A,W,e].ring n := by
  let P₀ := B[A,W,n]
  let D₀ := Ch[M,A,W,e]
  rw [blocks_J] at hx
  let F := (MvPolynomial.map (algebraMap S K)).comp (P₀.toAmbient.special.adamsRingHom (NeZero.ne e))
  have hf (y : P[(n+1)*W.val.card]) :
      realize _ (frac (P₀.toAmbient.lambda.adams e y) he) =
        C (algebraMap S K (cycl e))⁻¹ * F y := by
    rw [realize_frac, RingHom.comp_apply, P₀.toAmbient.special.coe_adamsRingHom]
  rw [hf]
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z,hz,rfl⟩ := hy
    rw [← hf, integral_frac P₀ he (NeZero.ne e), upstairs_ring]
    exact Algebra.subset_adjoin (Or.inr ⟨z,hz,rfl⟩)
  | zero => rw [map_zero, mul_zero]; exact (D₀.ring n).zero_mem
  | add a b _ _ ha hb => rw [map_add, mul_add]; exact (D₀.ring n).add_mem ha hb
  | smul c y _ hy =>
    rw [smul_eq_mul, map_mul, mul_left_comm]
    exact (D₀.ring n).mul_mem (polynomial_mem M _ (D₀.hasX n) _) hy

private theorem image_mem (hM : Branch M e) (A : SmoothZ) (W : generatingSets A.obj) (n : ℕ)
    (b : B[A,W,n].toAmbient.Bf B[A,W,n].J) :
    realize _ (B[A,W,n].toCommon b) ∈ Ch[M,A,W,e].ring n := by
  let D₀ := Ch[M,A,W,e]
  let E := D₀.ring n
  apply all_mem M B[A,W,n] (E.toSubring.comap (realize _)) _ _ _ _ b
  · intro x
    change realize _ (algebraMap _ _ x) ∈ E
    rw [realize_poly]
    exact polynomial_mem M E (D₀.hasX n) x
  · intro p hp
    exact orbit_clear M B[A,W,n] p (fun j hj => (hM.unique p j hj).2 hp) E (D₀.hasX n)
  · intro p hp z hz
    refine cancel_unit M E hp (realize _ z) ?_
    change realize _ (_ * z) ∈ E at hz
    rw [map_mul, map_natCast] at hz
    rw [map_natCast, map_natCast]
    exact hz
  · intro x hx j hj
    by_cases h : cycl j ∈ M
    · have he : j = e := by
        obtain ⟨p, k, hp, hk, hpk⟩ := hj
        subst hpk
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        exact (hM.unique ⟨p,hp.nat_prime⟩ k h).1
      subst j
      exact selected_mem (M := M) A W n hj.one_lt x hx
    apply cancel_unit M E h
    have hu : algebraMap S K (cycl j) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S K)).mpr (Polynomial.cyclotomic_ne_zero j ℤ)
    rw [realize_frac, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul]
    exact polynomial_mem M E (D₀.hasX n) _

private def embed : P₀.toAmbient.Bf P₀.J →+* T[r] :=
  (realize r).comp P₀.toCommon.toRingHom

private theorem embed_poly (x : P[r]) :
    embed P₀ (algebraMap P[r] _ x) = MvPolynomial.map (algebraMap S K) x :=
  (congrArg (realize r) (P₀.toCommon.commutes x)).trans (realize_poly x)

private theorem embed_scalar (a : S) :
    embed P₀ (algebraMap P[r] _ (algebraMap S P[r] a)) = algebraMap S T[r] a := by
  rw [embed_poly, MvPolynomial.algebraMap_eq, map_C, IsScalarTower.algebraMap_apply S K T[r],
    MvPolynomial.algebraMap_eq]

-- The common localization gives a single denominator for b. Clearing
-- it reduces naturality to the polynomial case even for repeated labels.
private theorem embed_natural {l : ℕ} (W : ToricPresentation l R)
    (g : PresentationMap P₀.toAmbient P₀.J W.toAmbient W.J)
    {v : Fin r → Fin l} (hg : g.toRingHom = (rename v (R := S)).toRingHom)
    (b : P₀.toAmbient.Bf P₀.J) :
    embed W (g.tensorMap b) = rename v (embed P₀ b) := by
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalization.surj (commonDenominators r) (P₀.toCommon b)
  have he : b * algebraMap P[r] _ s.val = algebraMap P[r] _ a := by
    apply P₀.toCommon_injective
    rw [map_mul, P₀.toCommon.commutes, P₀.toCommon.commutes]
    exact hs
  have hu : IsUnit (embed P₀ (algebraMap P[r] _ s.val)) := by
    change IsUnit (realize _ (P₀.toCommon _))
    rw [P₀.toCommon.commutes]
    exact (IsLocalization.map_units Q[r] s).map _
  have hp (x : P[r]) : embed W (g.tensorMap (algebraMap P[r] _ x)) =
      rename v (embed P₀ (algebraMap P[r] _ x)) := by
    rw [PresentationMap.tensorMap_algebraMap, hg, embed_poly, embed_poly]
    exact map_rename _ _ _
  apply (hu.map (rename v)).mul_right_cancel
  rw [← hp, ← map_mul, ← map_mul, he, hp, hp, ← map_mul, ← map_mul, he]

-- Conversely, every chart generator comes from a fraction after
-- multiplying by a unit of the local base.
private theorem clear_chart (hM : Branch M e) (A : SmoothZ) (W : generatingSets A.obj) (n : ℕ)
    (z : Ch[M,A,W,e].ring n) :
    ∃ s : M.primeCompl, ∃ b, s.val • z.val = embed B[A,W,n] b := by
  let P₀ := B[A,W,n]
  let f := embed P₀
  let c := fun a : S => algebraMap P[(n+1)*W.val.card] (P₀.toAmbient.Bf P₀.J)
    (algebraMap S _ a)
  have hc (a : S) : f (c a) = algebraMap S _ a := embed_scalar P₀ a
  obtain ⟨z,hz⟩ := z
  rw [upstairs_ring] at hz
  refine Algebra.adjoin_induction (p := fun x _ => ∃ s : M.primeCompl, ∃ b,
    s.val • x = f b) ?_ ?_ ?_ ?_ hz
  · rintro _ (⟨i,rfl⟩ | ⟨x,hx,rfl⟩)
    · exact ⟨1,algebraMap _ _ (X i : P[(n+1)*W.val.card]), by
        rw [Submonoid.coe_one, one_smul, show f = embed P₀ from rfl, embed_poly, map_X]⟩
    rcases hM.order with he | he
    · have hj : MvPolynomial.map (algebraMap ℤ S) x ∈ P₀.J := by
        rw [blocks_J]
        exact Ideal.subset_span ⟨x,hx,rfl⟩
      obtain ⟨b,hb⟩ := P₀.adams_frac_mem_range hj he
      refine ⟨1,b,?_⟩
      rw [Submonoid.coe_one, one_smul]
      exact ((congrArg (realize _) hb).trans (integral_frac P₀ he.one_lt (NeZero.ne e) x)).symm
    subst e
    have hn : cycl 1 ∉ M := by rw [cycl, Polynomial.cyclotomic_one]; exact hM.away
    refine ⟨⟨cycl 1, hn⟩,algebraMap _ _ (MvPolynomial.map (algebraMap ℤ S) x),?_⟩
    have hu : algebraMap S K (cycl 1) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S K)).mpr (Polynomial.cyclotomic_ne_zero 1 ℤ)
    rw [Function.comp_apply, expand_one_apply, Algebra.smul_def, IsScalarTower.algebraMap_apply S K,
      MvPolynomial.algebraMap_eq, divided, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one,
      one_mul, show f = embed P₀ from rfl, embed_poly, MvPolynomial.map_map]
    exact congrArg (fun g : ℤ →+* K => MvPolynomial.map g x) (Subsingleton.elim _ _)
  · intro a
    obtain ⟨⟨x,s⟩,hs⟩ := IsLocalization.surj M.primeCompl a
    refine ⟨s,c x,?_⟩
    rw [hc, Algebra.smul_def, IsScalarTower.algebraMap_apply S V[M] T[(n+1)*W.val.card],
      IsScalarTower.algebraMap_apply S V[M] T[(n+1)*W.val.card], ← map_mul, mul_comm _ a]
    exact congrArg _ hs
  · rintro x y _ _ ⟨s,b,hb⟩ ⟨t,d,hd⟩
    refine ⟨s*t,c t * b + c s * d,?_⟩
    rw [Submonoid.coe_mul, smul_add, mul_comm s.val t.val, mul_smul, hb, mul_comm t.val s.val, mul_smul, hd,
      map_add, map_mul, map_mul, hc, hc, Algebra.smul_def, Algebra.smul_def]
  · rintro x y _ _ ⟨s,b,hb⟩ ⟨t,d,hd⟩
    exact ⟨s*t,b*d,by rw [Submonoid.coe_mul, ← smul_mul_smul_comm, hb, hd, map_mul]⟩

open StageReduction
local notation "qH[" t "]" => (algebraMap S Habiro t)
local notation "qV[" M "," t "]" => (algebraMap S V[M] t)
local notation "resH" => ModuleCat.restrictScalars (algebraMap S Habiro)
local notation "Loc[" M "]" => ModuleCat.localizedModuleFunctor (Ideal.primeCompl M)
local notation "redH[" t "]" => (reduce qH[t] ⋙ resH)
local notation "baseH[" M "," t "]" => (redH[t] ⋙ Loc[M])

-- Compare two quotient maps on representatives. A kernel relation after
-- localization can be cleared by one scalar outside the prime.
private theorem quotient_local (M : Ideal S) [M.IsPrime]
    {B : Type} [AddCommGroup B] [Module S B] {X : ModuleCat.{0} S}
    {Y : ModuleCat.{0} V[M]} [Module S Y] [IsScalarTower S V[M] Y]
    (f : B →ₗ[S] X) (g : B →ₗ[S] Y) (hf : Function.Surjective f)
    (hker : LinearMap.ker f ≤ LinearMap.ker g)
    (hs : ∀ y : Y, ∃ s : M.primeCompl, ∃ b, s.val • y = g b)
    (hz : ∀ b, g b = 0 → ∃ s : M.primeCompl, f (s.val • b) = 0) :
    ∃ i : (Loc[M]).obj X ≅ Y, ∀ b, i.hom (X.localizedModuleMkLinearMap M.primeCompl (f b)) =
      g b := by
  let d := LinearMap.liftOfSurjective hf ⟨g,hker⟩
  have hd (b : B) : d (f b) = g b := LinearMap.equivOfSurjective_apply hf hker
  have hid := isLocalizedModule_id M.primeCompl Y V[M]
  have hl : IsLocalizedModule M.primeCompl d := by
    refine ⟨hid.map_units, ?_, ?_⟩
    · intro y
      obtain ⟨s,b,hb⟩ := hs y
      exact ⟨(f b,s),hb.trans (hd b).symm⟩
    · intro x y hxy
      obtain ⟨b,hb⟩ := hf (x-y)
      obtain ⟨s,hs⟩ := hz b (by rw [← hd, hb, map_sub, hxy, sub_self])
      rw [map_smul, hb, smul_sub, sub_eq_zero] at hs
      exact ⟨s,hs⟩
  let l := X.localizedModuleMkLinearMap M.primeCompl
  let i := (IsLocalizedModule.linearEquiv M.primeCompl l d).extendScalarsOfIsLocalization
    M.primeCompl V[M]
  exact ⟨i.toModuleIso, fun b => (IsLocalizedModule.linearEquiv_apply M.primeCompl l d
    (f b)).trans (hd b)⟩

local notation "ModE[" W "]" => ModuleCat.of Habiro (ToricPresentation.habiroEnvelope W)
local notation "Bf[" W "]" =>
  (Ambient.Bf (Presentation.toAmbient (ToricPresentation.toPresentation W))
    (Presentation.J (ToricPresentation.toPresentation W)))
local notation "rep[" W "," t "]" =>
  (fun b => NatTrans.app (q qH[t]) ModE[W] (ToricPresentation.toHabiroEnvelope W b))

private theorem mul_scalar (s : S) (w : P₀.habiroEnvelope) :
    P₀.toHabiroEnvelope (fracScalar P₀ s) * w = qH[s] • w := by
  rw [fracScalar, P₀.toHabiroEnvelope_algebraMap, Algebra.smul_def]

private theorem rep_surj {m : ℕ} (hm : 1 < m) :
    Function.Surjective rep[P₀,cycl m] := by
  intro y
  obtain ⟨x,rfl⟩ := q_surj qH[cycl m] ModE[P₀] y
  obtain ⟨z,hz⟩ := (term_bijective P₀ hm).surjective
    (Ideal.Quotient.mk _ (show P₀.fractional.HSystem.limit from x))
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨b, sub_eq_zero.mp ?_⟩
  rw [← map_sub, q_zero]
  rw [Masullo.System.reduce, Ideal.quotientMap_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hz
  obtain ⟨w,hw⟩ := hz
  refine ⟨w,?_⟩
  exact hw.trans (mul_scalar P₀ (cycl m) w)

private theorem rep_ker {m : ℕ} (hm : 1 < m) (b : Bf[P₀]) :
    rep[P₀,cycl m] b = 0 ↔ ∃ w, b = fracScalar P₀ (cycl m) * w := by
  rw [q_zero]
  have he := (term_bijective P₀ hm).injective.eq_iff (a := Ideal.Quotient.mk _ b) (b := 0)
  rw [map_zero, Masullo.System.reduce, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at he
  refine Iff.trans ?_ he
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, hw.trans (mul_scalar P₀ (cycl m) w).symm⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, hw.trans (mul_scalar P₀ (cycl m) w)⟩

private def toChart (hM : Branch M e) (A : SmoothZ) (W : generatingSets A.obj) (n : ℕ) :
    Bf[B[A,W,n]] →+* Ch[M,A,W,e].ring n :=
  (embed B[A,W,n]).codRestrict _ (image_mem hM A W n)

private theorem toChart_inj (hM : Branch M e) (A : SmoothZ) (W : generatingSets A.obj) (n : ℕ) :
    Function.Injective (toChart hM A W n) := fun _ _ he =>
  B[A,W,n].toCommon_injective (realize_injective _ (congrArg Subtype.val he))

private theorem toChart_scalar (hM : Branch M e) (A : SmoothZ) (W : generatingSets A.obj)
    (n : ℕ) (s : S) :
    toChart hM A W n (fracScalar B[A,W,n] s) = algebraMap V[M] _ qV[M,s] := by
  apply Subtype.ext
  exact (embed_scalar B[A,W,n] s).trans (IsScalarTower.algebraMap_apply S V[M] _ s)

private theorem toChart_surj (hM : Branch M e) (A : SmoothZ) (W : generatingSets A.obj) (n : ℕ)
    (x : Ch[M,A,W,e].ring n) :
    ∃ s : M.primeCompl, ∃ b, qV[M,s.val] • x = toChart hM A W n b := by
  obtain ⟨s,b,hb⟩ := clear_chart hM A W n x
  refine ⟨s,b,Subtype.ext ?_⟩
  exact (IsScalarTower.algebraMap_smul V[M] s.val x.val).trans hb

-- Localizing commutes with a principal quotient. The two legs below
-- describe the maps out of the same, uncompleted algebra.
private theorem compare_term (M : Ideal S) [M.IsPrime] {m : ℕ} (hm : 1 < m)
    {Y : Type} [CommRing Y] [Algebra V[M] Y]
    (g : Bf[P₀] →+* Y) (hg : Function.Injective g)
    (hc : ∀ s, g (fracScalar P₀ s) = algebraMap V[M] Y qV[M,s])
    (hs : ∀ y, ∃ s : M.primeCompl, ∃ b, qV[M,s.val] • y = g b) :
    ∃ i : (baseH[M,cycl m]).obj ModE[P₀] ≅ (reduce qV[M,cycl m]).obj (ModuleCat.of V[M] Y),
      ∀ b, i.hom (((redH[cycl m]).obj ModE[P₀]).localizedModuleMkLinearMap M.primeCompl
        (rep[P₀,cycl m] b)) = (q qV[M,cycl m]).app (ModuleCat.of V[M] Y) (g b) := by
  let c := (algebraMap P[r] Bf[P₀]).comp (algebraMap S P[r])
  let := c.toAlgebra
  let X := (redH[cycl m]).obj ModE[P₀]
  let Z := (reduce qV[M,cycl m]).obj (ModuleCat.of V[M] Y)
  let : Module S Z := Module.compHom Z (algebraMap S V[M])
  have : IsScalarTower S V[M] Z := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let π := (q qV[M,cycl m]).app (ModuleCat.of V[M] Y)
  let f : Bf[P₀] →ₗ[S] X :=
    { toFun := rep[P₀,cycl m]
      map_add' := fun a b => by rw [map_add, map_add]; rfl
      map_smul' := fun a b => by
        change (q _).app ModE[P₀] (P₀.toHabiroEnvelope (fracScalar P₀ a * b)) =
          qH[a] • (rep[P₀,cycl m] b)
        rw [map_mul, fracScalar, P₀.toHabiroEnvelope_algebraMap, ← Algebra.smul_def, map_smul] }
  let k : Bf[P₀] →ₗ[S] Z :=
    { toFun := fun b => π (g b)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun a b => by
        change π (g (fracScalar P₀ a * b)) = qV[M,a] • π (g b)
        rw [map_mul, hc, ← Algebra.smul_def, map_smul] }
  refine quotient_local M f k (rep_surj P₀ hm) ?_ ?_ ?_
  · intro b hb
    obtain ⟨w,rfl⟩ := (rep_ker P₀ hm b).mp hb
    exact (q_zero _ _).mpr ⟨g w, by rw [map_mul, hc, Algebra.smul_def]⟩
  · intro z
    obtain ⟨y,rfl⟩ := q_surj _ _ z
    obtain ⟨s,b,hb⟩ := hs y
    exact ⟨s,b,(map_smul π.hom qV[M,s.val] y).symm.trans (congrArg π hb)⟩
  · intro b hb
    obtain ⟨y,hy⟩ := (q_zero qV[M,cycl m] (M := ModuleCat.of V[M] Y) (g b)).mp hb
    obtain ⟨s,w,hw⟩ := hs y
    refine ⟨s,(rep_ker P₀ hm _).mpr ⟨w,hg ?_⟩⟩
    change g (fracScalar P₀ s.val * b) = _
    rw [map_mul, map_mul, hc, hc, ← Algebra.smul_def, ← Algebra.smul_def, hy,
      smul_comm, hw]

local notation "CV[" M "," A "," W "," e "," n "]" =>
  ModuleCat.of V[M] (PolynomialNerve.ring Ch[M,A,W,e] n)

private def termIso (hM : Branch M e) {m : ℕ} (hm : 1 < m)
    (A : SmoothZ) (W : generatingSets A.obj) (n : ℕ) :
    (baseH[M,cycl m]).obj ModE[B[A,W,n]] ≅ (reduce qV[M,cycl m]).obj CV[M,A,W,e,n] :=
  (compare_term _ M hm (toChart hM A W n) (toChart_inj hM A W n)
    (toChart_scalar hM A W n) (toChart_surj hM A W n)).choose

private def gen (M : Ideal S) [M.IsPrime] (t : S) (b : Bf[P₀]) :
    (baseH[M,t]).obj ModE[P₀] :=
  ((redH[t]).obj ModE[P₀]).localizedModuleMkLinearMap M.primeCompl (rep[P₀,t] b)

private theorem termIso_gen (hM : Branch M e) {m : ℕ} (hm : 1 < m)
    (A : SmoothZ) (W : generatingSets A.obj) (n : ℕ) (b : Bf[B[A,W,n]]) :
    (termIso hM hm A W n).hom (gen B[A,W,n] M (cycl m) b) =
      (q qV[M,cycl m]).app CV[M,A,W,e,n] (toChart hM A W n b) :=
  (compare_term _ M hm (toChart hM A W n) (toChart_inj hM A W n)
    (toChart_scalar hM A W n) (toChart_surj hM A W n)).choose_spec b

private theorem gen_ext (M : Ideal S) [M.IsPrime] {m : ℕ} (hm : 1 < m)
    {Y : ModuleCat.{0} V[M]} {f g : (baseH[M,cycl m]).obj ModE[P₀] ⟶ Y}
    (he : ∀ b, f (gen P₀ M (cycl m) b) = g (gen P₀ M (cycl m) b)) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let X := (redH[cycl m]).obj ModE[P₀]
  obtain ⟨⟨x,s⟩,hx⟩ := IsLocalizedModule.surj M.primeCompl
    (X.localizedModuleMkLinearMap M.primeCompl) z
  obtain ⟨b,hb⟩ := rep_surj P₀ hm x
  have hz : qV[M,s.val] • z = gen P₀ M (cycl m) b :=
    (IsScalarTower.algebraMap_smul V[M] s.val
      (show X.localizedModule M.primeCompl from z)).trans
        (hx.trans (congrArg (X.localizedModuleMkLinearMap M.primeCompl) hb.symm))
  apply (IsLocalization.map_units V[M] s).smul_left_cancel.mp
  rw [← map_smul, ← map_smul, hz]
  exact he b

private theorem loc_map (M : Ideal S) [M.IsPrime] {X Y : ModuleCat.{0} S}
    (f : X ⟶ Y) (x : X) :
    (Loc[M]).map f (X.localizedModuleMkLinearMap M.primeCompl x) =
      Y.localizedModuleMkLinearMap M.primeCompl (f x) :=
  IsLocalizedModule.map_apply M.primeCompl (X.localizedModuleMkLinearMap M.primeCompl)
    (Y.localizedModuleMkLinearMap M.primeCompl) f.hom x

private theorem gen_map (M : Ideal S) [M.IsPrime] (t : S) {l : ℕ}
    (W : ToricPresentation l R) (g : PresentationMap P₀.toAmbient P₀.J W.toAmbient W.J)
    (hg : ∀ x ∈ P₀.J, g.toRingHom x ∈ W.J) (b : Bf[P₀]) :
    (baseH[M,t]).map ((forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
      forget₂ (AlgCat Habiro) ModH).map (habiroData.map g hg)) (gen P₀ M t b) =
        gen W M t (g.tensorMap b) := by
  refine (loc_map M ((redH[t]).map ((forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
    forget₂ (AlgCat Habiro) ModH).map (habiroData.map g hg))) (rep[P₀,t] b)).trans ?_
  exact congrArg (fun z => ((redH[t]).obj ModE[W]).localizedModuleMkLinearMap M.primeCompl
    ((q qH[t]).app ModE[W] z)) (term_natural P₀ g b)

private theorem term_square {A : SmoothZ} {I J : generatingSets A.obj} {n l : ℕ}
    (hM : Branch M e) {m : ℕ} (hm : 1 < m)
    (v : Fin ((n+1)*I.val.card) → Fin ((l+1)*J.val.card))
    (g : PresentationMap B[A,I,n].toAmbient B[A,I,n].J B[A,J,l].toAmbient B[A,J,l].J)
    (hg : ∀ x ∈ B[A,I,n].J, g.toRingHom x ∈ B[A,J,l].J)
    (hv : g.toRingHom = (rename v (R := S)).toRingHom)
    (u : CV[M,A,I,e,n] ⟶ CV[M,A,J,e,l])
    (hu : ∀ x : Ch[M,A,I,e].ring n, (u x).val = rename v x.val) :
    (baseH[M,cycl m]).map ((forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
      forget₂ (AlgCat Habiro) ModH).map (habiroData.map g hg)) ≫ (termIso hM hm A J l).hom =
      (termIso hM hm A I n).hom ≫ (reduce qV[M,cycl m]).map u := by
  apply gen_ext B[A,I,n] M hm
  intro b
  refine (congrArg (termIso hM hm A J l).hom (gen_map B[A,I,n] M (cycl m) B[A,J,l] g hg b)).trans ?_
  refine (termIso_gen hM hm A J l (g.tensorMap b)).trans ?_
  refine Eq.trans ?_ (congrArg ((reduce qV[M,cycl m]).map u) (termIso_gen hM hm A I n b).symm)
  refine congrArg ((q qV[M,cycl m]).app CV[M,A,J,e,l])
    (show toChart hM A J l (g.tensorMap b) = u (toChart hM A I n b) from ?_)
  apply Subtype.ext
  exact (embed_natural B[A,I,n] B[A,J,l] g hv b).trans (hu (toChart hM A I n b)).symm

open AlgebraicTopology
open scoped Simplicial TensorProduct
local notation "AltC[" R "]" => (alternatingCofaceMapComplex (ModuleCat R))
local notation "ForgetH" => (forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
  forget₂ (AlgCat Habiro) ModH)

private def cochainIso {R T V : Type} [CommRing R] [CommRing T] [CommRing V]
    (F : ModuleCat.{0} R ⥤ ModuleCat.{0} V) [F.Additive]
    (G : ModuleCat.{0} T ⥤ ModuleCat.{0} V) [G.Additive]
    (X : CosimplicialObject (ModuleCat.{0} R)) (Y : CosimplicialObject (ModuleCat.{0} T))
    (i : ∀ a, F.obj (X.obj a) ≅ G.obj (Y.obj a))
    (hi : ∀ ⦃a b⦄ (f : a ⟶ b), F.map (X.map f) ≫ (i b).hom = (i a).hom ≫ G.map (Y.map f)) :
    (F.mapHomologicalComplex _).obj (AltC[R].obj X) ≅
      (G.mapHomologicalComplex _).obj (AltC[T].obj Y) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => i ⦋n⦌) (by
    intro n l hnl
    obtain rfl : n+1 = l := hnl
    change (i ⦋n⦌).hom ≫ G.map ((AltC[T].obj Y).d n (n+1)) =
      F.map ((AltC[R].obj X).d n (n+1)) ≫ (i ⦋n+1⦌).hom
    simp only [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj,
      CochainComplex.of_d, AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul,
      Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (_ • ·) (hi (SimplexCategory.δ j)).symm)

private def stageIso (hM : Branch M e) {m : ℕ} (hm : 1 < m) (A : SmoothZ)
    (I : generatingSets A.obj) :
    ((baseH[M,cycl m]).mapHomologicalComplex _).obj
        (AltC[Habiro].obj (cech habiroData (stage A I) ⋙ ForgetH)) ≅
      ((reduce qV[M,cycl m]).mapHomologicalComplex _).obj
        (AltC[V[M]].obj Ch[M,A,I,e].modules) :=
  cochainIso _ _ _ _ (fun a => termIso hM hm A I a.len) (fun {a b} f =>
    term_square (A := A) (I := I) (J := I) (n := a.len) (l := b.len) hM hm
      (ToricPresentation.blockIndex f.toOrderHom) _ (blockPresentationMap_J (stage A I) _)
      (blockPresentationMap_toRingHom (stage A I) _) _
      (Ch[M,A,I,e].subst_val f.toOrderHom))

private theorem stage_square (hM : Branch M e) {m : ℕ} (hm : 1 < m) (A : SmoothZ)
    (I J : generatingSets A.obj) (v : Fin I.val.card → Fin J.val.card)
    (hv : ∀ i, label J (v i) = label I i)
    (φ : (S ⊗[ℤ] A.obj) →ₐ[S] (S ⊗[ℤ] A.obj))
    (hφ : ∀ i, φ ((stage A I).ε (X i)) = (stage A J).ε (X (v i))) :
    ((baseH[M,cycl m]).mapHomologicalComplex _).map
      (AltC[Habiro].map (Functor.whiskerRight
        (substitution habiroData (stage A I) (stage A J) φ v hφ) ForgetH)) ≫
      (stageIso hM hm A J).hom =
    (stageIso hM hm A I).hom ≫ ((reduce qV[M,cycl m]).mapHomologicalComplex _).map
      (AltC[V[M]].map (upstairsMap V[M] (algebraMap S K (cycl e)) e v hv)) := by
  ext1 n
  obtain ⟨g,hg,he,hf⟩ := substitution_app habiroData (stage A I) (stage A J) φ v hφ ⦋n⦌
  let u := (upstairsMap V[M] (algebraMap S K (cycl e)) e v hv).app ⦋n⦌
  change (baseH[M,cycl m]).map ((ForgetH).map
    ((substitution habiroData (stage A I) (stage A J) φ v hφ).app ⦋n⦌)) ≫
    (termIso hM hm A J n).hom =
    (termIso hM hm A I n).hom ≫ (reduce qV[M,cycl m]).map u
  rw [hf]
  exact term_square (A := A) (I := I) (J := J) (n := n) (l := n) hM hm
    (indices v n) g hg he u (fun _ => rfl)

-- Compare the actual substitution via the two compatible term
-- isomorphisms. The exponent e depends on the prime M, independently
-- of the cyclotomic index m of the reduction.
private theorem stage_local (M : Ideal S) [M.IsPrime] (hh : h ∉ M)
    {m : ℕ} (hm : 1 < m) (A : SmoothZ) {I J : generatingSets A.obj} (u : I ⟶ J) :
    QuasiIso (((baseH[M,cycl m]).mapHomologicalComplex _).map
      (AltC[Habiro].map (Functor.whiskerRight ((stages habiroData A).map u) ForgetH))) := by
  obtain ⟨e,he,hM⟩ := branch_exists M hh
  let hw : ∀ x ∈ I.val, (𝟙 A : A ⟶ A).hom.hom x ∈ J.val := fun _ hx => leOfHom u hx
  let v := labelMap (𝟙 A) I J hw
  have hv (i) : label J (v i) = label I i :=
    congrArg Subtype.val (J.val.equivFin.symm_apply_apply
      ⟨_,hw _ (I.val.equivFin.symm i).property⟩)
  let g := upstairsMap V[M] (algebraMap S K (cycl e)) e v hv
  have hq := chart_transition v hv g (fun _ _ => rfl) (reduce qV[M,cycl m])
  have hs := stage_square hM hm A I J v hv _ (stage_eval_labelMap (𝟙 A) I J hw)
  have hcomp := quasiIso_comp (stageIso hM hm A I).hom _ (hφ' := hq)
  dsimp only [g] at hcomp
  rw [← hs] at hcomp
  exact (quasiIso_iff_comp_right _ (stageIso hM hm A J).hom).mp hcomp

end IndependenceCharts
end LocalCharts

-- Solve the product recurrence level by level in the factorial tower.
section FactorialRecurrence

private theorem finite_recurrence {R : Type} [CommRing R] (r : ℕ) (w : ℕ → R)
    (hw : ∀ n ≥ r, w n = 0) (y : ℕ → R) :
    ∃! x : ℕ → R, ∀ n, x n - w n * x (n+1) = y n := by
  induction r generalizing w y with
  | zero =>
    simp only [fun n => hw n (Nat.zero_le n), zero_mul, sub_zero]
    exact ⟨y, fun _ => rfl, fun _ h => funext h⟩
  | succ r ih =>
    obtain ⟨z, hz, hu⟩ := ih (fun n => w (n+1)) (fun n hn => hw _ (Nat.succ_le_succ hn))
      (fun n => y (n+1))
    let x : ℕ → R := fun n => Nat.casesOn n (y 0 + w 0 * z 0) z
    refine ⟨x, ?_, ?_⟩
    · rintro (_ | n)
      · exact add_sub_cancel_right _ _
      · exact hz n
    · intro b hb
      have he : (fun n => b (n+1)) = z := hu _ (fun n => hb (n+1))
      funext n
      cases n with
      | zero =>
        have h := sub_eq_iff_eq_add.mp (hb 0)
        rw [congrFun he 0] at h
        exact h
      | succ n => exact congrFun he n

private theorem limit_recurrence {R : Type} [CommRing R] (F : Masullo.System R)
    (w : ℕ → F.limit) (hw : ∀ r n, r ≤ n → (w n).val r = 0) :
    Function.Bijective (fun x : ℕ → F.limit => fun n => x n - w n * x (n+1)) := by
  apply (Function.bijective_iff_existsUnique _).mpr
  intro y
  have hsol := fun r => finite_recurrence r (fun n => (w n).val r) (hw r)
    (fun n => (y n).val r)
  let x := fun r => Classical.choose (hsol r)
  have hx := fun r => (Classical.choose_spec (hsol r)).1
  have hu := fun r => (Classical.choose_spec (hsol r)).2
  have hstep (r : ℕ) (z : F.limit) : F.step r (z.val (r+1)) = z.val r :=
    F.compat z (Nat.le_succ r)
  have hc (n : ℕ) : (fun r => x r n) ∈ F.limit := by
    rw [Masullo.System.limit, TauCeti.mem_ringTowerLimit]
    intro r
    refine congrFun (hu r (fun j => F.step r (x (r+1) j)) ?_) n
    intro j
    have h := congrArg (F.step r) (hx (r+1) j)
    rw [map_sub, map_mul, hstep, hstep] at h
    exact h
  refine ⟨fun n => ⟨_, hc n⟩, funext fun n => Subtype.ext (funext fun r => hx r n), ?_⟩
  intro z hz
  funext n
  refine Subtype.ext (funext fun r => congrFun (hu r (fun j => (z j).val r) ?_) n)
  intro j
  exact congrArg (fun t : F.limit => t.val r) (congrFun hz j)

local notation "wt" => fun n => algebraMap S Habiro (a n)

private theorem envelope_recurrence {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (P : ToricPresentation e R) :
    Function.Bijective (fun x : ℕ → P.habiroEnvelope => fun n => x n - (wt) n • x (n+1)) := by
  simp only [Algebra.smul_def, ← P.toHabiroEnvelope_algebraMap]
  apply limit_recurrence P.fractional.HSystem
    (fun n => P.toHabiroEnvelope (algebraMap (MvPolynomial (Fin e) S) _
      (algebraMap S (MvPolynomial (Fin e) S) (a n))))
  intro r n hr
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (P.fractional.H_antitone hr (a_mem_H P.fractional n))

private def factorialShift {C : Type*} [Category C] [Preadditive C] [Linear Habiro C]
    [HasProductsOfShape ℕ C] (X : C) : (∏ᶜ fun _ : ℕ => X) ⟶ ∏ᶜ fun _ : ℕ => X :=
  Pi.lift fun n => Pi.π (fun _ : ℕ => X) n - (wt) n • Pi.π (fun _ : ℕ => X) (n+1)

private theorem factorialShift_π {C : Type*} [Category C] [Preadditive C] [Linear Habiro C]
    [HasProductsOfShape ℕ C] (X : C) (n : ℕ) :
    factorialShift X ≫ Pi.π (fun _ : ℕ => X) n =
      Pi.π (fun _ : ℕ => X) n - (wt) n • Pi.π (fun _ : ℕ => X) (n+1) :=
  Pi.lift_comp_π _ _

private theorem factorialShift_map {C E : Type*} [Category C] [Category E]
    [Preadditive C] [Preadditive E] [Linear Habiro C] [Linear Habiro E]
    [HasProductsOfShape ℕ C] [HasProductsOfShape ℕ E] (F : C ⥤ E) [F.Additive]
    [F.Linear Habiro] [PreservesLimitsOfShape (Discrete ℕ) F] (X : C) :
    IsIso (F.map (factorialShift X)) ↔ IsIso (factorialShift (F.obj X)) := by
  let p := piComparison F (fun _ : ℕ => X)
  have hc : F.map (factorialShift X) ≫ p = p ≫ factorialShift (F.obj X) := by
    apply Pi.hom_ext
    intro n
    dsimp only [p]
    rw [Category.assoc, piComparison_comp_π, ← F.map_comp, factorialShift_π,
      Functor.map_sub, Functor.map_smul, Category.assoc, factorialShift_π,
      Preadditive.comp_sub, Linear.comp_smul, piComparison_comp_π, piComparison_comp_π]
  rw [← isIso_comp_right_iff _ p, hc, isIso_comp_left_iff]

private theorem factorialShift_iso {X Y : ModH} (e : X ≅ Y) :
    IsIso (factorialShift X) ↔ IsIso (factorialShift Y) := by
  let p := Limits.Pi.map (fun _ : ℕ => e.hom)
  have : IsIso p := by dsimp only [p]; infer_instance
  have he : factorialShift X ≫ p = p ≫ factorialShift Y := by
    apply Pi.hom_ext
    intro n
    dsimp only [p]
    rw [Category.assoc, Pi.map_π, ← Category.assoc, factorialShift_π, Preadditive.sub_comp,
      Linear.smul_comp, Category.assoc, factorialShift_π, Preadditive.comp_sub,
      Linear.comp_smul, Pi.map_π, Pi.map_π]
  rw [← isIso_comp_right_iff _ p, he, isIso_comp_left_iff]

private theorem factorialShift_module (M : ModH)
    (hM : Function.Bijective (fun x : ℕ → M => fun n => x n - (wt) n • x (n+1))) :
    IsIso (factorialShift M) := by
  let E := ModuleCat.piIsoPi (fun _ : ℕ => M)
  let d : ModuleCat.of Habiro (ℕ → M) ⟶ ModuleCat.of Habiro (ℕ → M) :=
    ModuleCat.ofHom (LinearMap.pi fun n => LinearMap.proj n - (wt) n • LinearMap.proj (n+1))
  have he : E.inv ≫ factorialShift M = d ≫ E.inv := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, factorialShift_π, Preadditive.comp_sub, Linear.comp_smul,
      Category.assoc, ModuleCat.piIsoPi_inv_kernel_ι, ModuleCat.piIsoPi_inv_kernel_ι]
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  rw [← isIso_comp_left_iff E.inv, he, isIso_comp_right_iff, ConcreteCategory.isIso_iff_bijective]
  exact hM

private theorem complete_of_shift (Y : D) [IsIso (factorialShift Y)] :
    IsCyclotomicallyComplete Y := by
  intro W hw f
  let v : ℕ → (W ⟶ Y) := Nat.rec f fun n g => inv ((wt) n • 𝟙 W) ≫ g
  have hv (n : ℕ) : (wt) n • v (n+1) = v n := by
    rw [← Category.id_comp (v (n+1)), ← Linear.smul_comp]
    exact IsIso.hom_inv_id_assoc ((wt) n • 𝟙 W) (v n)
  have hz : Pi.lift v = 0 := by
    rw [← cancel_mono (factorialShift Y), zero_comp]
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, factorialShift_π, Preadditive.comp_sub, Linear.comp_smul,
      Pi.lift_comp_π, Pi.lift_comp_π, hv, sub_self, zero_comp]
  have h0 := Pi.lift_comp_π v 0
  rw [hz, zero_comp] at h0
  exact h0.symm

private theorem complete_of_recurrence (C : CochainComplex (ModuleCat.{0} Habiro) ℕ)
    (hC : ∀ j, Function.Bijective (fun x : ℕ → C.X j => fun n => x n - (wt) n • x (n+1))) :
    IsCyclotomicallyComplete ((Qℕ).obj C) := by
  let K := C.extend ComplexShape.embeddingUpNat
  have := Stacks.DerivedProducts.preservesLimitsOfShape_Q (I := ℕ) (A := ModuleCat.{0} Habiro)
  have hK (j : ℤ) : IsIso ((factorialShift K).f j) := by
    let E := HomologicalComplex.eval (ModuleCat.{0} Habiro) (.up ℤ) j
    have : E.Linear Habiro := ⟨fun {_ _} _ _ => rfl⟩
    apply (factorialShift_map E K).mpr
    by_cases hj : ∃ n, ComplexShape.embeddingUpNat.f n = j
    · obtain ⟨n, hn⟩ := hj
      exact (factorialShift_iso (C.extendXIso ComplexShape.embeddingUpNat hn)).mpr
        (factorialShift_module _ (hC n))
    · have : Subsingleton (K.X j) := ModuleCat.isZero_iff_subsingleton.mp
        (C.isZero_extend_X ComplexShape.embeddingUpNat j (fun n hn => hj ⟨n, hn⟩))
      exact factorialShift_module (K.X j)
        ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨a, Subsingleton.elim _ _⟩⟩
  have : IsIso (factorialShift K) := HomologicalComplex.Hom.isIso_of_components _
  have : IsIso (factorialShift (DerivedCategory.Q.obj K)) :=
    (factorialShift_map DerivedCategory.Q K).mp (DerivedCategory.Q.map_isIso _)
  exact complete_of_shift (DerivedCategory.Q.obj K)

private theorem complete_listTotal (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) : IsCyclotomicallyComplete (listTotal A V hV) := by
  let P := listPresentation A V hV
  let Y := cech habiroData P ⋙ (U)
  let C := (AlgebraicTopology.alternatingCofaceMapComplex ModH).obj Y
  have hc : IsCyclotomicallyComplete ((Qℕ).obj C) :=
    complete_of_recurrence C (fun j => envelope_recurrence (P.blocks j))
  let u : listTotal A V hV ⟶ (Qℕ).obj C := (Qℕ).map (Scholze.RelNormalization.inclusion Y)
  have : IsIso u := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
      (Scholze.RelNormalization.inclusion_quasiIso Y))
  intro W hw f
  rw [← cancel_mono u, zero_comp]
  exact hc W hw _

end FactorialRecurrence

-- Test equivalence between complete objects on the factorial reductions.
private theorem iso_of_reductions {X Y : D} (g : X ⟶ Y)
    (hX : IsCyclotomicallyComplete X) (hY : IsCyclotomicallyComplete Y)
    (hf : ∀ r : ℕ, IsIso ((derivedReduction (algebraMap S Habiro (a r))).map g)) :
    IsIso g := by
  obtain ⟨k, hk⟩ := (bijective_precomp_of_cyclotomic_reduction (η := g) hf hX).surjective
    (𝟙 _)
  change g ≫ k = 𝟙 _ at hk
  refine ⟨k, hk, (bijective_precomp_of_cyclotomic_reduction (η := g) hf hY).injective ?_⟩
  rw [← Category.assoc, hk, Category.id_comp, Category.comp_id]

private theorem map_three_iso {C E : Type*} [Category* C] [Category* E]
    (F : C ⥤ E) {W X Y Z : C} (u : W ⟶ X) (v : X ⟶ Y) (w : Y ⟶ Z)
    [IsIso (F.map u)] [IsIso (F.map v)] [IsIso (F.map w)] :
    IsIso (F.map (u ≫ v ≫ w)) := by
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

private theorem completion_reduction (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤)
    (hcomplete : IsCyclotomicallyComplete (listTotal A V hV))
    (hred : ∀ r : ℕ, IsIso ((derivedReduction (algebraMap S Habiro (a r))).map
      ((TotN).map (Functor.whiskerRight
        (listToValues A V hV ≫ colimit.ι (stages habiroData A) (listValues A V hV)) (U))))) :
    IsIso (listToHabiro A V hV) := by
  let K := (TotN).obj (cosimplicialModule habiroData A)
  let g : listTotal A V hV ⟶ K := (TotN).map (Functor.whiskerRight
    (listToValues A V hV ≫ colimit.ι (stages habiroData A) (listValues A V hV)) (U))
  let f : listTotal A V hV ⟶ habiroCohomology.obj A := g ≫ cyclotomicCompletionUnit.app K ≫
    cyclotomicCompletionFunctor.map (normalizedCommonInclusion A)
  have hf (r : ℕ) : IsIso ((derivedReduction (algebraMap S Habiro (a r))).map f) := by
    have h₁ : IsIso ((derivedReduction (algebraMap S Habiro (a r))).map g) := hred r
    have := isIso_cyclotomicCompletionUnit_reduction_a r
    have h₂ : IsIso ((derivedReduction (algebraMap S Habiro (a r))).map
      (cyclotomicCompletionUnit.app K)) :=
      NatIso.isIso_app_of_isIso (Functor.whiskerRight cyclotomicCompletionUnit
        (derivedReduction (algebraMap S Habiro (a r)))) K
    have h₃ := isIso_completedNormalizedCommonInclusion A
    exact map_three_iso (derivedReduction (algebraMap S Habiro (a r)))
      g (cyclotomicCompletionUnit.app K)
      (cyclotomicCompletionFunctor.map (normalizedCommonInclusion A))
  have htarget : IsCyclotomicallyComplete (habiroCohomology.obj A) :=
    (habiroCohomology_isCyclotomicCompletion A).complete
  exact iso_of_reductions f hcomplete htarget hf

-- Factor each 1 − qʲ into cyclotomics, keeping multiplicities.
private theorem invertible_factorial (W : D)
    (hw : ∀ {t : S}, IsTaylorOrCyclotomic t →
      IsIso (algebraMap S Habiro t • 𝟙 W)) (n : ℕ) :
    IsIso (algebraMap S Habiro (a n) • 𝟙 W) := by
  let P : S → Prop := fun x => IsIso (algebraMap S Habiro x • 𝟙 W)
  have mul (x y : S) (hx : P x) (hy : P y) : P (x * y) := by
    have e : algebraMap S Habiro (x * y) • 𝟙 W =
        (algebraMap S Habiro x • 𝟙 W) ≫ (algebraMap S Habiro y • 𝟙 W) := by
      rw [map_mul, mul_smul, Linear.smul_comp, Category.id_comp]
    dsimp only [P] at *
    rw [e]
    infer_instance
  have one : P 1 := by
    dsimp only [P]
    rw [map_one, one_smul]
    infer_instance
  have minus : P (-1) := by
    dsimp only [P]
    rw [map_neg, map_one, neg_smul, one_smul]
    exact ⟨-𝟙 W, by simp only [Preadditive.neg_comp, Preadditive.comp_neg,
      Category.id_comp, neg_neg], by simp only [Preadditive.neg_comp, Preadditive.comp_neg,
      Category.id_comp, neg_neg]⟩
  refine Finset.prod_induction _ P mul one fun j _ => ?_
  rw [← neg_sub, ← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (Nat.succ_pos j) ℤ,
    ← neg_one_mul]
  refine mul _ _ minus (Finset.prod_induction _ P mul one fun m hm => ?_)
  have hm' : 1 ≤ m := Nat.pos_of_mem_divisors hm
  apply hw
  rcases hm'.eq_or_lt with h1 | h1
  · subst m
    exact Or.inl (Polynomial.cyclotomic_one ℤ)
  · exact Or.inr ⟨_, h1, rfl⟩

section FiniteComparison
open scoped Simplicial
local notation "Alt" => AlgebraicTopology.alternatingCofaceMapComplex ModH

private def altAlg : (SimplexCategory ⥤ CommAlgCat.{0} Habiro) ⥤
    CochainComplex (ModuleCat.{0} Habiro) ℕ :=
  (Functor.whiskeringRight SimplexCategory _ _).obj (U) ⋙ Alt

private def altColimit {J : Type} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ (SimplexCategory ⥤ CommAlgCat.{0} Habiro)) :
    IsColimit (altAlg.mapCocone (colimit.cocone F)) := by
  apply HomologicalComplex.isColimitOfEval
  intro n
  apply isColimitOfReflects (forget (ModuleCat.{0} Habiro))
  exact isColimitOfPreserves (forget (CommAlgCat.{0} Habiro))
    (isColimitOfPreserves ((evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj ⦋n⦌)
      (colimit.isColimit F))

private theorem filtered_alt {J : Type} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ (SimplexCategory ⥤ CommAlgCat.{0} Habiro))
    (hF : ∀ ⦃i j : J⦄ (u : i ⟶ j), QuasiIso (altAlg.map (F.map u))) (j : J) :
    QuasiIso (altAlg.map (colimit.ι F j)) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} Habiro) (ComplexShape.up ℕ) n
  have : PreservesColimitsOfShape J H := inferInstanceAs (PreservesColimitsOfShape J
    (HomologicalComplex.shortComplexFunctor _ _ n ⋙ ShortComplex.homologyFunctor _))
  have hc := isColimitOfPreserves H (altColimit F)
  have hev : ((F ⋙ altAlg) ⋙ H).IsEventuallyConstantFrom j := fun k u =>
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp (hF u) n)
  exact hev.isIso_ι_of_isColimit hc

private theorem normalized_of_alt {X Y : SimplexCategory ⥤ CommAlgCat.{0} Habiro}
    (g : X ⟶ Y) (hg : QuasiIso (altAlg.map g)) :
    IsIso ((TotN).map (Functor.whiskerRight g (U))) := by
  let u := Functor.whiskerRight g (U)
  have hi := Scholze.RelNormalization.inclusion_quasiIso (X ⋙ (U))
  have hj := Scholze.RelNormalization.inclusion_quasiIso (Y ⋙ (U))
  have ht : QuasiIso ((Alt).map u) := hg
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
  apply (HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
  apply (quasiIso_iff_comp_right (Scholze.RelNormalization.map u)
    (Scholze.RelNormalization.inclusion (Y ⋙ (U)))).mp
  rw [Scholze.RelNormalization.map_inclusion]
  infer_instance

private theorem complete_finite {n : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (P : ToricPresentation n R) :
    IsCyclotomicallyComplete ((Qℕ).obj (altAlg.obj (cech habiroData P))) :=
  complete_of_recurrence _ (fun j => envelope_recurrence (P.blocks j))

private theorem finite_iso {X Y : D} (g : X ⟶ Y)
    (hX : IsCyclotomicallyComplete X) (hY : IsCyclotomicallyComplete Y)
    (hred : ∀ {t : S}, IsTaylorOrCyclotomic t →
      IsIso ((derivedReduction (algebraMap S Habiro t)).map g)) : IsIso g := by
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle g
  have hf (r : ℕ) : IsIso ((derivedReduction (algebraMap S Habiro (a r))).map g) :=
    (isIso_derivedReduction_map_iff hd (a_isRegular r).left).mpr
      (invertible_factorial W (fun {t} ht =>
        (isIso_derivedReduction_map_iff hd (isRegular_of_isTaylorOrCyclotomic ht).left).mp
          (hred ht)) r)
  exact iso_of_reductions g hX hY hf

private theorem finite_alt {n m : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (P : ToricPresentation n R) (T : ToricPresentation m R)
    (g : cech habiroData P ⟶ cech habiroData T)
    (hred : ∀ {t : S}, IsTaylorOrCyclotomic t →
      IsIso ((derivedReduction (algebraMap S Habiro t)).map ((Qℕ).map (altAlg.map g)))) :
    QuasiIso (altAlg.map g) := by
  have hi := finite_iso ((Qℕ).map (altAlg.map g)) (complete_finite P) (complete_finite T) hred
  exact (HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mp
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hi)

private theorem finite_reduction (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤)
    (hl : QuasiIso (altAlg.map (listToValues A V hV)))
    (hs : ∀ ⦃i j : generatingSets A.obj⦄ (u : i ⟶ j) {t : S}, IsTaylorOrCyclotomic t →
      IsIso ((derivedReduction (algebraMap S Habiro t)).map
        ((Qℕ).map (altAlg.map ((stages habiroData A).map u))))) :
    IsIso (listToHabiro A V hV) := by
  let := generatingSets_filtered A
  let F := stages habiroData A
  let i := listValues A V hV
  have h₂ : QuasiIso (altAlg.map (colimit.ι F i)) := filtered_alt F (fun {j k} u =>
    finite_alt (stage A j) (stage A k) (F.map u) (hs u)) i
  have h₃ : QuasiIso (altAlg.map (listToValues A V hV ≫ colimit.ι F i)) := by
    rw [Functor.map_comp]
    exact quasiIso_comp (hφ := hl) (hφ' := h₂) _ _
  have h₄ := normalized_of_alt _ h₃
  apply completion_reduction A V hV (complete_listTotal A V hV)
  intro r
  exact (derivedReduction _).map_isIso _

open TaylorNatural
local notation "H" => algebraMap S Habiro h
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "W₁" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) Taylor.restricted
local notation "red(" R ")" => (R ⧸ Ideal.span {algebraMap S R h})

private theorem taylor_finite_iso {n : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (P : ToricPresentation n R) :
    IsIso (((Alt) ⋙ (Qℕ) ⋙ derivedReduction H).map (finiteTaylor P)) := by
  let g := (Alt).map (finiteTaylor P)
  have hd := DerivedCategory.mappingCone_triangle_distinguished
    (HomologicalComplex.extendMap g ComplexShape.embeddingUpNat)
  exact (isIso_derivedReduction_map_iff hd
    (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left).mpr
      (Reduction.cone (g := g) (fun j => Taylor.reduction (P.blocks j)))

private theorem taylor_restricted_iso {X Y : SimplexCategory ⥤ CommAlgCat.{0} Sh}
    (u : X ⟶ Y) (hu : QuasiIso (normalizeMap u)) :
    IsIso (((Alt) ⋙ (Qℕ) ⋙ derivedReduction H).map ((W₁).map u)) := by
  have hq := HomologicalComplex.quasiIso_map_of_preservesHomology (normalizeMap u)
    (ModuleCat.restrictScalars taylor)
  have hi := quasiIso_normalizedInclusion X
  have hj := quasiIso_normalizedInclusion Y
  have hk : QuasiIso ((Alt).map ((W₁).map u)) := by
    apply (quasiIso_iff_comp_left (normalizedInclusion.app X) _).mp
    exact (normalizedInclusion.naturality u) ▸ (quasiIso_comp (hφ := hq) (hφ' := hj) _ _)
  have : IsIso ((Qℕ).map ((Alt).map ((W₁).map u))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr hk)
  exact (derivedReduction H).map_isIso ((Qℕ).map ((Alt).map ((W₁).map u)))

private theorem taylor_square {C E : Type*} [Category* C] [Category* E] (F : C ⥤ E)
    {X Y Z T : C} (u : X ⟶ Y) (v : Y ⟶ T) (w : X ⟶ Z) (z : Z ⟶ T)
    (he : u ≫ v = w ≫ z) (hv : IsIso (F.map v)) (hw : IsIso (F.map w))
    (hz : IsIso (F.map z)) : IsIso (F.map u) := by
  rw [← isIso_comp_right_iff _ (F.map v), ← F.map_comp, he, F.map_comp]
  infer_instance

private theorem taylor_pres_ext {n m : ℕ} {R : Type} [CommRing R] [Algebra S R]
    {P : ToricPresentation n R} {T : ToricPresentation m R}
    {g g' : PresentationMap P.toAmbient P.J T.toAmbient T.J}
    (he : g.toRingHom = g'.toRingHom) : g = g' := by
  cases g with
  | mk g _ _ =>
    cases g' with
    | mk g' _ _ =>
      have hh : g = g' := TauCeti.PreLambdaHom.ext (RingHom.congr_fun he)
      subst g'
      rfl

private theorem taylor_substitution_iso {n m : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (P : ToricPresentation n R) (T : ToricPresentation m R) (φ : R →ₐ[S] R)
    (v : Fin n → Fin m)
    (hv : ∀ i, φ (P.ε (MvPolynomial.X i)) = T.ε (MvPolynomial.X (v i)))
    (f : red(R) →+* red(R)) (hf : Function.Bijective f)
    (hv' : ∀ i, f (Ideal.Quotient.mk _ (P.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (T.ε (MvPolynomial.X (v i)))) :
    IsIso ((derivedReduction H).map ((Qℕ).map
      (altAlg.map (substitution habiroData P T φ v hv)))) := by
  let u := substitution habiroData P T φ v hv
  let z := Affine.substitution P T f v hv'
  refine taylor_square ((Alt) ⋙ (Qℕ) ⋙ derivedReduction H)
    (Functor.whiskerRight u Taylor.underlying) (finiteTaylor T) (finiteTaylor P)
    ((W₁).map z) ?_ (taylor_finite_iso T) (taylor_finite_iso P)
    (taylor_restricted_iso z (quasiIso_substitution P T f hf v hv'))
  apply NatTrans.ext
  funext a
  obtain ⟨g, _, hg, eg⟩ := substitution_app habiroData P T φ v hv a
  obtain ⟨g', hg', eg'⟩ := Affine.substitution_spec P T f v hv' a
  have e : g' = g := taylor_pres_ext (hg'.trans hg.symm)
  subst g'
  change Taylor.underlying.map ((substitution habiroData P T φ v hv).app a) ≫ _ =
    _ ≫ Taylor.restricted.map (z.app a)
  rw [eg]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (Taylor.natural _ _ g x).trans (RingHom.congr_fun eg' _).symm

private theorem stage_taylor (A : SmoothZ) {I J : generatingSets A.obj} (u : I ⟶ J) :
    IsIso ((derivedReduction H).map ((Qℕ).map (altAlg.map ((stages habiroData A).map u)))) := by
  let hw : ∀ x ∈ I.val, (𝟙 A : A ⟶ A).hom.hom x ∈ J.val := fun _ hx => leOfHom u hx
  exact taylor_substitution_iso (stage A I) (stage A J) _ (labelMap (𝟙 A) I J hw)
    (stage_eval_labelMap (𝟙 A) I J hw) _
    ((fiberEquiv A).symm.bijective.comp (fiberEquiv A).bijective)
    (labelMap_eval (𝟙 A) I J hw)

-- For the map from a list to its values we can choose one occurrence
-- of each value. Here the inverse lifts are themselves relabellings.
section RepeatedLabels

open Opposite SSet AlgebraicTopology
variable {r s l : ℕ} {R : Type} [CommRing R] [Algebra S R]
  {P : ToricPresentation r R} {T : ToricPresentation s R} {L : ToricPresentation l R}

private def Relabel (P : ToricPresentation r R) (T : ToricPresentation s R)
    (v : Fin r → Fin s) (f : habiroData.obj P ⟶ habiroData.obj T) : Prop :=
  ∃ (g : PresentationMap P.toAmbient P.J T.toAmbient T.J)
    (hg : ∀ x ∈ P.J, g.toRingHom x ∈ T.J),
    g.toRingHom = (MvPolynomial.rename v (R := S)).toRingHom ∧ f = habiroData.map g hg

private theorem relabel_exists (P : ToricPresentation r R) (T : ToricPresentation s R)
    (v : Fin r → Fin s) (hv : ∀ i, T.ε (MvPolynomial.X (v i)) = P.ε (MvPolynomial.X i)) :
    ∃ f, Relabel P T v f := by
  obtain ⟨g, hg⟩ := P.exists_rename T v hv
  have he : T.ε.comp (MvPolynomial.rename v) = P.ε := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.rename_X, hv]
  have hj (x) (hx : x ∈ P.J) : g.toRingHom x ∈ T.J := by
    rw [hg]
    exact RingHom.mem_ker.mpr ((DFunLike.congr_fun he x).trans (RingHom.mem_ker.mp hx))
  exact ⟨_, g, hj, hg, rfl⟩

private theorem relabel_comp {v : Fin r → Fin s} {w : Fin s → Fin l}
    {f : habiroData.obj P ⟶ habiroData.obj T} {g : habiroData.obj T ⟶ habiroData.obj L}
    (hf : Relabel P T v f) (hg : Relabel T L w g) :
    Relabel P L (w ∘ v) (f ≫ g) := by
  obtain ⟨a, ha, ea, rfl⟩ := hf
  obtain ⟨b, hb, eb, rfl⟩ := hg
  have hc (x) : (b.comp a).toRingHom x = b.toRingHom (a.toRingHom x) := by
    change (b.toPreLambdaHom.comp a.toPreLambdaHom).toRingHom x = _
    simp only [TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.comp_apply]
  have hj (x) (hx : x ∈ P.J) : (b.comp a).toRingHom x ∈ L.J := by
    rw [hc]
    exact hb _ (ha _ hx)
  refine ⟨b.comp a, hj, ?_, (habiroData.map_comp a b ha hb hj).symm⟩
  apply RingHom.ext
  intro x
  rw [hc, ea, eb]
  exact MvPolynomial.rename_rename _ _ _

private theorem relabel_ext {v w : Fin r → Fin s}
    {f g : habiroData.obj P ⟶ habiroData.obj T}
    (hf : Relabel P T v f) (hg : Relabel P T w g) (he : v = w) : f = g := by
  subst w
  obtain ⟨a, ha, ea, rfl⟩ := hf
  obtain ⟨b, hb, eb, rfl⟩ := hg
  have h : a = b := taylor_pres_ext (ea.trans eb.symm)
  subst b
  rfl

private theorem relabel_id (P : ToricPresentation r R) : Relabel P P id (𝟙 _) := by
  refine ⟨PresentationMap.id _ _, id_mem_J P, ?_, (habiroData.map_id P).symm⟩
  apply RingHom.ext
  intro x
  rw [MvPolynomial.rename_id]
  change TauCeti.PreLambdaHom.id _ x = x
  rw [TauCeti.PreLambdaHom.coe_id, id_eq]

private theorem relabel_block (P : ToricPresentation r R) {a b : SimplexCategory} (α : a ⟶ b) :
    Relabel (P.blocks a.len) (P.blocks b.len) (ToricPresentation.blockIndex α.toOrderHom)
      ((cech habiroData P).map α) :=
  ⟨_, blockPresentationMap_J P _, blockPresentationMap_toRingHom P _, rfl⟩

private def mixedLabel (u : Fin r → Fin r) (a : SimplexCategory)
    (z : (Δ[1] : SSet.{0}).obj (op a)) (t : Fin ((a.len+1)*r)) : Fin ((a.len+1)*r) :=
  let p := finProdFinEquiv.symm t
  finProdFinEquiv (p.1, if (stdSimplex.objEquiv z).toOrderHom p.1 = 0 then u p.2 else p.2)

private theorem mixed_exists (P : ToricPresentation r R) (u : Fin r → Fin r)
    (hu : ∀ i, P.ε (MvPolynomial.X (u i)) = P.ε (MvPolynomial.X i))
    (a : SimplexCategory) (z : (Δ[1] : SSet.{0}).obj (op a)) :
    ∃ f, Relabel (P.blocks a.len) (P.blocks a.len) (mixedLabel u a z) f := by
  apply relabel_exists
  intro t
  simp only [ToricPresentation.blocks_eval, ToricPresentation.blockEval, MvPolynomial.aeval_X,
    mixedLabel, Equiv.symm_apply_apply]
  split
  · exact hu _
  · rfl

private theorem relabel_homotopy (P : ToricPresentation r R) (T : ToricPresentation s R)
    (v : Fin r → Fin s) (w : Fin s → Fin r)
    (hv : ∀ i, (AlgHom.id S R) (P.ε (MvPolynomial.X i)) = T.ε (MvPolynomial.X (v i)))
    (hw : ∀ i, (AlgHom.id S R) (T.ε (MvPolynomial.X i)) = P.ε (MvPolynomial.X (w i))) :
    Nonempty (Homotopy
      (altAlg.map (substitution habiroData P T (AlgHom.id S R) v hv) ≫
       altAlg.map (substitution habiroData T P (AlgHom.id S R) w hw)) (𝟙 _)) := by
  let f := substitution habiroData P T (AlgHom.id S R) v hv
  let g := substitution habiroData T P (AlgHom.id S R) w hw
  let u := w ∘ v
  have hu (i) : P.ε (MvPolynomial.X (u i)) = P.ε (MvPolynomial.X i) :=
    (hw (v i)).symm.trans (hv i).symm
  choose Hm hHm using mixed_exists P u hu
  change Nonempty (Homotopy ((Alt).map (Functor.whiskerRight f (U)) ≫
    (Alt).map (Functor.whiskerRight g (U))) (𝟙 _))
  rw [← Functor.map_comp, ← (Alt).map_id]
  apply homotopic_alternatingCofaceMapComplex_map
  refine Relation.EqvGen.rel _ _ ⟨fun a z => (U).map (Hm a z), ?_, ?_, ?_⟩
  · intro a b α z
    have h := relabel_ext (relabel_comp (relabel_block P α) (hHm b z))
      (relabel_comp (hHm a ((Δ[1] : SSet.{0}).map α.op z)) (relabel_block P α)) (by
        funext i
        simp only [Function.comp_apply, mixedLabel, ToricPresentation.blockIndex,
          Equiv.symm_apply_apply]
        rfl)
    exact ((U).map_comp _ _).symm.trans ((congrArg (U).map h).trans ((U).map_comp _ _))
  · intro a
    have h := relabel_ext (hHm a (stdSimplex.const 1 0 (op a)))
      (relabel_comp (P := P.blocks a.len) (T := T.blocks a.len) (L := P.blocks a.len)
        (f := f.app a) (g := g.app a) (substitution_app habiroData P T _ v hv a)
        (substitution_app habiroData T P _ w hw a)) (by
          funext t
          simp only [Function.comp_apply, mixedLabel, Equiv.symm_apply_apply]
          rw [ite_eq_left (by rfl)]
          rfl)
    exact (congrArg (U).map h).trans ((U).map_comp _ _)
  · intro a
    have h := relabel_ext (hHm a (stdSimplex.const 1 1 (op a))) (relabel_id _) (by
      funext t
      dsimp only [mixedLabel]
      split
      · next he => exact False.elim ((one_ne_zero : (1 : Fin 2) ≠ 0) he)
      · rw [ Prod.mk.eta, Equiv.apply_symm_apply, id_eq])
    exact (congrArg (U).map h).trans ((U).map_id _)

private theorem quasiIso_listToValues (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) : QuasiIso (altAlg.map (listToValues A V hV)) := by
  classical
  let W := listValues A V hV
  let v := listValueIndex A V hV
  have val (i : Fin n) : (W.val.equivFin.symm (v i)).val = V i :=
    congrArg Subtype.val (W.val.equivFin.symm_apply_apply _)
  have hv : Function.Surjective v := by
    intro j
    have hj : (W.val.equivFin.symm j).val ∈ Finset.univ.image V := by
      rw [← listValues_val A V hV]
      exact (W.val.equivFin.symm j).property
    obtain ⟨i, -, he⟩ := Finset.mem_image.mp hj
    exact ⟨i, W.val.equivFin.symm.injective (Subtype.ext ((val i).trans he))⟩
  choose w hw using hv
  let B := listPresentation A V hV
  let C := stage A W
  have h := listValueIndex_eval A V hV
  have k (j) : (AlgHom.id S _) (C.ε (MvPolynomial.X j)) = B.ε (MvPolynomial.X (w j)) :=
    (congrArg (fun i => C.ε (MvPolynomial.X i)) (hw j).symm).trans (h (w j)).symm
  let E : HomotopyEquiv (altAlg.obj (cech habiroData B)) (altAlg.obj (cech habiroData C)) :=
    ⟨altAlg.map (listToValues A V hV), altAlg.map (substitution habiroData C B (AlgHom.id S _) w k),
      (relabel_homotopy B C v w h k).some, (relabel_homotopy C B w v k h).some⟩
  exact E.quasiIso_hom

end RepeatedLabels

local notation "sc[" m "]" => algebraMap S Habiro (Polynomial.cyclotomic m ℤ)

-- The remaining comparison on each nontrivial divisor is an ordinary
-- quasi-isomorphism, since all terms are regular for its equation.
private theorem stage_ordinary_reduction (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤)
    (hs : ∀ ⦃i j : generatingSets A.obj⦄ (u : i ⟶ j) (m : ℕ), 1 < m →
      QuasiIso (((StageReduction.reduce (sc[m])).mapHomologicalComplex _).map
        (altAlg.map ((stages habiroData A).map u)))) :
    IsIso (listToHabiro A V hV) := by
  apply finite_reduction A V hV (quasiIso_listToValues A V hV)
  intro i j u t ht
  rcases ht with rfl | ⟨m, hm, rfl⟩
  · exact stage_taylor A u
  let g := altAlg.map ((stages habiroData A).map u)
  have hd := DerivedCategory.mappingCone_triangle_distinguished
    (HomologicalComplex.extendMap g ComplexShape.embeddingUpNat)
  exact (isIso_derivedReduction_map_iff hd
    (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨m, hm, rfl⟩)).left).mpr
      (StageReduction.cone_of_ordinary (g := g) (r := sc[m])
        (fun n => term_regular ((stage A i).blocks n) hm)
        (fun n => term_regular ((stage A j).blocks n) hm) (hs u m hm))

-- The order of q may drop under specialization. At every prime away
-- from h, stage_local chooses the appropriate cover for that prime.
private theorem stage_ordinary (A : SmoothZ) {I J : generatingSets A.obj} (u : I ⟶ J)
    (m : ℕ) (hm : 1 < m) :
    QuasiIso (((StageReduction.reduce (sc[m])).mapHomologicalComplex _).map
      (altAlg.map ((stages habiroData A).map u))) := by
  apply StageReduction.ordinary_of_local
    (g := altAlg.map ((stages habiroData A).map u))
    (fun n => term_regular ((stage A I).blocks n) hm)
    (fun n => term_regular ((stage A J).blocks n) hm)
  · exact stage_taylor A u
  · intro M hM hh
    exact IndependenceCharts.stage_local M hh hm A u

end FiniteComparison

end IndependenceProof

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. Clause c2. For every finite generating
list, the canonical map from its totalization to the derived `(a_r)`-completion of
the totalization of the degreewise filtered colimit is an equivalence in `D(ℋ)`. -/
theorem isIso_listToHabiro (A : SmoothZ) {n : ℕ} (V : Fin n → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) : IsIso (listToHabiro A V hV) := by
  apply stage_ordinary_reduction A V hV
  exact fun {_ _} u => stage_ordinary A u

/-- Paper: Complete Theorem I.1.6.3.1, p. 43. On the integral affine line the
generating list `(X, X, 0)` gives three variables. The substitution to its set of
values identifies the first two positions and keeps the constant label distinct. -/
theorem listToHabiro_line_witness :
    ∃ (A : SmoothZ) (e : A.obj ≃+* Polynomial ℤ) (V : Fin 3 → A.obj)
      (hV : Algebra.adjoin ℤ (Set.range V) = ⊤),
      e (V 0) = Polynomial.X ∧ e (V 1) = Polynomial.X ∧ e (V 2) = 0 ∧
        listValueIndex A V hV 0 = listValueIndex A V hV 1 ∧
        listValueIndex A V hV 0 ≠ listValueIndex A V hV 2 := by
  let A : SmoothZ := ⟨CommRingCat.of S, show Algebra.Smooth ℤ S from
    Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv ℤ (PUnit : Type))⟩
  let V : Fin 3 → A.obj := fun i => if i = 2 then 0 else Polynomial.X
  have h0 : V 0 = Polynomial.X := ite_eq_right (by decide)
  have h1 : V 1 = Polynomial.X := ite_eq_right (by decide)
  have h2 : V 2 = 0 := ite_eq_left rfl
  have hV : Algebra.adjoin ℤ (Set.range V) = ⊤ := by
    have hsub : ({Polynomial.X} : Set A.obj) ⊆ Set.range V := by
      intro x hx
      exact ⟨0, h0.trans (Set.mem_singleton_iff.mp hx).symm⟩
    have hg : Algebra.adjoin ℤ ({Polynomial.X} : Set A.obj) = ⊤ := Polynomial.adjoin_X
    exact top_unique (hg.ge.trans (Algebra.adjoin_mono hsub))
  refine ⟨A, RingEquiv.refl S, V, hV, h0, h1, h2, ?_, ?_⟩
  · exact congrArg (listValues A V hV).val.equivFin (Subtype.ext (h0.trans h1.symm))
  · intro he
    have h := congrArg (fun j => ((listValues A V hV).val.equivFin.symm j).val) he
    simp only [listValueIndex, Equiv.symm_apply_apply] at h
    exact Polynomial.X_ne_zero (h0.symm.trans (h.trans h2))

-- TODO(later): Clause c3 of Complete Theorem I.1.6.3.1 needs the Habiro E∞ totalizations.

end Masullo.ADII.Hab
