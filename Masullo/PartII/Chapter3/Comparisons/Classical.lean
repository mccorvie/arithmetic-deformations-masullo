module

public import Masullo.PartII.Chapter3.PrimewiseComparison
public import Masullo.PartII.Chapter3.Completed.DeRhamComparison
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import StacksFrontier.RingTheory.DeRham.Complex
public import StacksFrontier.AlgebraicGeometry.Crystalline.FiniteLevelSite
public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.ModuleCohomology
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExtensionByZeroUnitULift
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleAbelianSheaves
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Masullo.PartII.Chapter3.Comparisons.Classical_Imports

/-! Complete, Part II, Chapter 3.

ADIV §§5.2–5.5. Integral coefficient lines and the specializations of the
completed Adams diagonal. All scalar extensions of complexes below are derived. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open AlgebraicGeometry CategoryTheory TauCeti
open scoped TensorProduct Simplicial
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory MvPolynomial.gradedAlgebra HasExt.standard

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A}
local notation "A₀" => A ⧸ G.I

/-- Paper: Complete §II.3.8.1. Integral tensor powers of a line, using its dual for
negative weights and the coefficient ring itself in weight zero. -/
@[expose] def linePower {T : Type u} [CommRing T] (L : ModuleCat.{u} T) : ℤ → ModuleCat.{u} T
  | .ofNat 0 => ModuleCat.of T T
  | .ofNat (n+1) => ModuleCat.of T (TensorPower T (n+1) L)
  | .negSucc n => ModuleCat.of T (TensorPower T (n+1) (Module.Dual T L))

section

private noncomputable def tensorPowerBaseChange {R S M : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] (n : ℕ) :
    S ⊗[R] TensorPower R n M ≃ₗ[S] TensorPower S n (S ⊗[R] M) := by
  induction n with
  | zero =>
    exact (PiTensorProduct.isEmptyEquiv (Fin 0)).baseChange R S _ _ ≪≫ₗ
      TensorProduct.AlgebraTensorModule.rid R S S ≪≫ₗ
      (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
  | succ n ih =>
    let e : TensorPower R n M ⊗[R] M ≃ₗ[R] TensorPower R (n + 1) M :=
      TensorProduct.congr (LinearEquiv.refl R _) (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ => M) (0 : Fin 1)).symm
        ≪≫ₗ TensorPower.mulEquiv
    exact e.symm.baseChange R S _ _ ≪≫ₗ
      TensorProduct.AlgebraTensorModule.distribBaseChange R S _ _ ≪≫ₗ
      TensorProduct.congr ih (PiTensorProduct.subsingletonEquiv (R := S) (s := fun _ => S ⊗[R] M)
        (0 : Fin 1)).symm ≪≫ₗ
      TensorPower.mulEquiv

private noncomputable def idealMulEquiv {R : Type*} [CommRing R] (I K : Ideal R)
    [Module.Flat R I] : I ⊗[R] K ≃ₗ[R] ↥(I * K) := by
  let f := (Submodule.mulMap' I K : I ⊗[R] K →ₗ[R] ↥(I * K))
  have he : I.mulMap K =
      I.subtype.comp ((TensorProduct.rid R I).toLinearMap.comp (K.subtype.lTensor I)) := by
    apply TensorProduct.ext'
    intro x y
    exact mul_comm _ _
  refine LinearEquiv.ofBijective f ⟨?_, Submodule.mulMap'_surjective I K⟩
  have hi : Function.Injective (I.mulMap K) := by
    rw [he]
    exact I.injective_subtype.comp ((TensorProduct.rid R I).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap K.subtype K.injective_subtype))
  exact fun x y h => hi (congrArg Subtype.val h)

private noncomputable def tensorPowerIdealEquiv {R : Type*} [CommRing R] (I : Ideal R)
    [Module.Invertible R I] (n : ℕ) : TensorPower R n I ≃ₗ[R] ↥(I ^ n) := by
  induction n with
  | zero =>
    exact PiTensorProduct.isEmptyEquiv (Fin 0) ≪≫ₗ
      (Submodule.topEquiv : (⊤ : Ideal R) ≃ₗ[R] R).symm ≪≫ₗ
      LinearEquiv.ofEq _ _ (by rw [pow_zero, Ideal.one_eq_top])
  | succ n ih =>
    exact TensorPower.mulEquiv.symm ≪≫ₗ
      TensorProduct.congr ih (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) ≪≫ₗ
      TensorProduct.comm R _ _ ≪≫ₗ idealMulEquiv I (I ^ n) ≪≫ₗ
      LinearEquiv.ofEq _ _ (pow_succ' I n).symm

end

/-- Paper: Complete §II.3.8.1. Pulling the Cartier twist to a chart uses the module
of the ideal even when the chart kills its equation. On the closed fibre
this gives tensor powers of the conormal. -/
theorem cartierTwist_reduction (hI : Module.Invertible A G.I) (n : ℤ) :
    Nonempty ((ModuleCat.extendScalars (Ideal.Quotient.mk G.I)).obj
      (linePower (ModuleCat.of A G.I) n) ≅ linePower (ModuleCat.of A₀ G.I.Cotangent) n) ∧
      ∀ k : ℕ, n = k →
        let P := G.I ^ k
        let next := Submodule.comap P.subtype (G.I ^ (k+1))
        Nonempty ((ModuleCat.restrictScalars (Ideal.Quotient.mk G.I)).obj
          (linePower (ModuleCat.of A₀ G.I.Cotangent) n) ≅ ModuleCat.of A (P ⧸ next)) := by
  let : Module.Invertible A G.I := hI
  let e : A₀ ⊗[A] G.I ≃ₗ[A₀] G.I.Cotangent :=
    (TensorProduct.quotTensorEquivQuotSMul G.I G.I).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective
  let d : A₀ ⊗[A] Module.Dual A G.I ≃ₗ[A₀] Module.Dual A₀ G.I.Cotangent :=
    Module.Invertible.linearEquivDual
      ((TensorProduct.congr (LinearEquiv.refl A₀ _) e.symm) ≪≫ₗ
        (TensorProduct.AlgebraTensorModule.distribBaseChange A A₀ _ _).symm ≪≫ₗ
        (Module.Invertible.linearEquiv A G.I).baseChange A A₀ _ _ ≪≫ₗ
        TensorProduct.AlgebraTensorModule.rid A A₀ A₀)
  constructor
  · cases n with
    | ofNat n =>
      cases n with
      | zero => exact ⟨(TensorProduct.AlgebraTensorModule.rid A A₀ A₀).toModuleIso⟩
      | succ n =>
        exact ⟨((tensorPowerBaseChange (n+1)) ≪≫ₗ
          PiTensorProduct.congr (fun _ : Fin (n+1) => e)).toModuleIso⟩
    | negSucc n =>
      exact ⟨((tensorPowerBaseChange (n+1)) ≪≫ₗ
        PiTensorProduct.congr (fun _ : Fin (n+1) => d)).toModuleIso⟩
  · intro k hk
    subst n
    let P := G.I ^ k
    have hnext : (G.I • (⊤ : Submodule A P)) =
        Submodule.comap P.subtype (G.I ^ (k+1)) := by
      apply Submodule.map_injective_of_injective P.injective_subtype
      have hle : G.I ^ (k+1) ≤ P := Ideal.pow_le_pow_right (Nat.le_succ k)
      rw [Submodule.map_smul'', Submodule.map_subtype_top, smul_eq_mul,
        Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right hle]
      exact (pow_succ' G.I k).symm
    let ep := (TensorProduct.quotTensorEquivQuotSMul P G.I) ≪≫ₗ
      Submodule.Quotient.equiv _ _ (LinearEquiv.refl A P) (by
        rw [LinearEquiv.refl_toLinearMap, Submodule.map_id, hnext])
    let en : A₀ ⊗[A] TensorPower A k G.I ≃ₗ[A₀] TensorPower A₀ k G.I.Cotangent :=
      tensorPowerBaseChange k ≪≫ₗ PiTensorProduct.congr (fun _ : Fin k => e)
    let ez : linePower (ModuleCat.of A₀ G.I.Cotangent) (k : ℤ) ≃ₗ[A₀]
        TensorPower A₀ k G.I.Cotangent := by
      cases k with
      | zero => exact (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
      | succ k => exact LinearEquiv.refl _ _
    let eu := ez ≪≫ₗ en.symm ≪≫ₗ (tensorPowerIdealEquiv G.I k).baseChange A A₀ _ _
    let esc := (ModuleCat.restrictScalars (Ideal.Quotient.mk G.I)).mapIso eu.toModuleIso
    exact ⟨esc ≪≫ ep.toModuleIso⟩

variable (p : Nat.Primes)
local notation "B" => CompletedBase G p
/-- Paper: Complete §II.3.8.1. The coefficient homomorphism to the completed base B. -/
@[expose] def toCompletedBase (G : GlobalPrism A) (p : Nat.Primes) : A →+* CompletedBase G p :=
  @algebraMap A (CompletedBase G p) _ _ (instCompletedBaseAlgebra G p)

local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "J" => Ideal.map (toCompletedBase G p) (G.J p)
local notation "C" => B ⧸ J
local notation "S" => B ⧸ IB
local notation "π" => Ideal.Quotient.mk J
local notation "pIdeal" T => Ideal.span {(p.val : T)}
local instance instPrimeSec5b : Fact p.val.Prime := ⟨p.property⟩

section

private theorem conormalBaseChange_existsUnique {R T : Type*} [CommRing R] [CommRing T]
    (I : Ideal R) (K : Ideal T) (f : R →+* T) (σ : R ⧸ I →+* T ⧸ K)
    (hf : I.map f ≤ K) (hσ : ∀ a, σ (Ideal.Quotient.mk I a) = Ideal.Quotient.mk K (f a)) :
    letI := σ.toAlgebra
    ∃! g : (T ⧸ K) ⊗[R ⧸ I] I.Cotangent →ₗ[T ⧸ K] K.Cotangent,
      ∀ x : I, g (1 ⊗ₜ[R ⧸ I] I.toCotangent x) =
        K.toCotangent ⟨f x, hf (Ideal.mem_map_of_mem f x.property)⟩ := by
  let := σ.toAlgebra
  let y (x : I) : K := ⟨f x, hf (Ideal.mem_map_of_mem f x.property)⟩
  let : Module (R ⧸ I) K.Cotangent := Module.compHom _ σ
  let : Module R K.Cotangent := Module.compHom _ (σ.comp (Ideal.Quotient.mk I))
  let : IsScalarTower (R ⧸ I) (T ⧸ K) K.Cotangent := ⟨fun a b w => by
    change (σ a * b) • w = σ a • (b • w)
    exact mul_smul _ _ _⟩
  let : IsScalarTower R (R ⧸ I) K.Cotangent := ⟨fun a z w => by
    change σ (Ideal.Quotient.mk I a * z) • w =
      σ (Ideal.Quotient.mk I a) • (σ z • w)
    rw [map_mul, mul_smul]⟩
  let m : I →ₗ[R] K.Cotangent :=
    { toFun := fun x => K.toCotangent (y x)
      map_add' := fun x x' => by
        have h : y (x + x') = y x + y x' := Subtype.ext (map_add f (x : R) (x' : R))
        rw [h, map_add]
      map_smul' := fun a x => by
        have h : y (a • x) = f a • y x := Subtype.ext (map_mul f a (x : R))
        rw [h, map_smul, ← IsScalarTower.algebraMap_smul (T ⧸ K) (f a),
          Ideal.Quotient.algebraMap_eq]
        exact congrArg (fun r : T ⧸ K => r • K.toCotangent (y x)) (hσ a).symm }
  let m₀ : I.Cotangent →ₗ[R ⧸ I] K.Cotangent :=
    (Ideal.Cotangent.lift m (fun x x' => by
      have h : y (x * x') = y x * y x' := Subtype.ext (map_mul f (x : R) (x' : R))
      show K.toCotangent (y (x * x')) = 0
      rw [h, Ideal.toCotangent_eq_zero, pow_two]
      exact Ideal.mul_mem_mul (y x).property (y x').property)).extendScalarsOfSurjective
        Ideal.Quotient.mk_surjective
  let g := m₀.liftBaseChange (T ⧸ K)
  have hg (x : I) : g (1 ⊗ₜ[R ⧸ I] I.toCotangent x) = K.toCotangent (y x) := by
    rw [LinearMap.liftBaseChange_one_tmul]
    rfl
  refine ⟨g, hg, fun g' hg' => ?_⟩
  apply (LinearMap.liftBaseChangeEquiv (T ⧸ K)).symm.injective
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := I.toCotangent_surjective z
  rw [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.liftBaseChangeEquiv_symm_apply, hg', hg]

end

/-- Paper: Complete Equation (II.3.8.1.1), p. 206. The scalar extension uses the Adams
residue σₚ. Values on the generators of the conormal specify the map. -/
theorem adamsConormal_existsUnique :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∃! g : C ⊗[A₀] G.I.Cotangent →ₗ[C] (Ideal.Cotangent J),
      ∀ (x : G.I), ∃ y : J, y.val = toCompletedBase G p (G.phi p x) ∧
        g (1 ⊗ₜ[A₀] G.I.toCotangent x) = Ideal.toCotangent J y := by
  let f := (toCompletedBase G p).comp (G.phi p)
  have hf : G.I.map f ≤ J := by
    simp only [f, ← Ideal.map_map]
    exact Ideal.map_mono (G.map_I_le p)
  obtain ⟨g, hg, hu⟩ := conormalBaseChange_existsUnique G.I J f (completedResidue G p) hf
    (completedResidue_mk G p)
  refine ⟨g, fun x => ⟨⟨f x, hf (Ideal.mem_map_of_mem f x.property)⟩, rfl, hg x⟩, ?_⟩
  intro g' hg'
  apply hu g'
  intro x
  obtain ⟨y, hy, hval⟩ := hg' x
  exact hval.trans (congrArg (Ideal.toCotangent J) (Subtype.ext hy))

/-- Paper: Complete §II.3.8.1. The projective line used by the unit is Proj of
the polynomial ring in two variables with its total-degree grading. -/
@[expose] def projectiveLineMap (T : Type u) [CommRing T] :
    Proj (MvPolynomial.homogeneousSubmodule (Fin 2) T) ⟶ Spec (CommRingCat.of T) :=
  let gr := MvPolynomial.homogeneousSubmodule (Fin 2) T
  Proj.toSpecZero gr ≫ Spec.map (CommRingCat.ofHom (algebraMap T (gr 0)))

/-- Paper: Complete Definition II.3.8.1.1, p. 206. The projective line is smooth over the
special fibre, so its global site and its unit are defined. -/
theorem projectiveLine_smooth (T : Type u) [CommRing T] : Smooth (projectiveLineMap T) := by
  let gr := Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading T 1
  have he : (GradedRing.projZeroRingHom' gr).comp (algebraMap T (MvPolynomial (Fin (1 + 1)) T)) =
      algebraMap T (gr 0) := by
    ext t
    rw [RingHom.comp_apply, ← SetLike.GradeZero.coe_algebraMap gr t,
      GradedRing.projZeroRingHom'_apply_coe]
  have hs := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff T 1
  rw [Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff, he] at hs
  exact hs

/-- Paper: Complete Definition II.3.8.1.1, p. 206. The inverse Tate complex is the cofiber
of the global unit of the projective line, shifted cohomologically by two. -/
@[expose] def inverseTate (N : Normalization G) : DerivedCategory (ModuleCat.{u} A) :=
  letI := projectiveLine_smooth A₀
  let η := (PrismaticOpen.unitCocycle_exists (projectiveLineMap A₀) N).exists.choose
  (DerivedCategory.Q.obj (CochainComplex.mappingCone η))⟦(2 : ℤ)⟧

/-- Paper: Complete Theorem II.3.8.1.2, p. 207. The shifted cofiber is concentrated in
degree zero and its zeroth cohomology is an invertible A-module. -/
theorem inverseTate_discrete (N : Normalization G) (_hc : G.IsICrystalline) :
    let H := (DerivedCategory.homologyFunctor _ 0).obj (inverseTate N)
    Module.Invertible A H ∧
      Nonempty (inverseTate N ≅ (DerivedCategory.singleFunctor _ 0).obj H) := by sorry

/-- Paper: Complete Definition II.3.8.1.1, p. 206. A{1} is the dual of the inverse Tate
line. Its signed tensor powers give the integral coefficients A{n}. -/
@[expose] def tateLine (N : Normalization G) (n : ℤ) : ModuleCat.{u} A :=
  let H := (DerivedCategory.homologyFunctor _ 0).obj (inverseTate N)
  linePower (ModuleCat.of A (Module.Dual A H)) n

section

private theorem tensorPowerInvertible {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Invertible R M] (k : ℕ) : Module.Invertible R (TensorPower R k M) := by
  induction k with
  | zero => exact .congr (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
  | succ k ih =>
    let _ := ih
    exact .congr ((TensorProduct.congr (LinearEquiv.refl R (TensorPower R k M))
      (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ => M) (0 : Fin 1)).symm)
      ≪≫ₗ TensorPower.mulEquiv)

private theorem linePowerInvertible {R : Type*} [CommRing R] (M : ModuleCat R)
    [Module.Invertible R M] (n : ℤ) : Module.Invertible R (linePower M n) := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => exact (inferInstance : Module.Invertible R R)
    | succ k => exact tensorPowerInvertible (M := M) (k+1)
  | negSucc k => exact tensorPowerInvertible (M := Module.Dual R M) (k+1)

private def mappedInjectiveResolution {E F : Type*} [Category* E] [Category* F]
    [Abelian E] [Abelian F] (T : E ⥤ F) [T.IsEquivalence] [T.Additive]
    {M : E} (I : InjectiveResolution M) : InjectiveResolution (T.obj M) where
  cocomplex := (T.mapHomologicalComplex _).obj I.cocomplex
  injective n := (T.asEquivalence.map_injective_iff _).mpr (I.injective n)
  ι := (HomologicalComplex.singleMapHomologicalComplex T (.up ℕ) 0).inv.app M ≫
    (T.mapHomologicalComplex _).map I.ι

end

/-- Paper: Complete §II.3.8.1 and Definition II.3.8.1.1, p. 206. The two integral twists of
the structure sheaf tensor each coefficient module by the indicated line.
The projection formula identifies their derived sections with the same
tensor on the global complex. -/
theorem twisted_sections {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    [Smooth f] (N : Normalization G) (n : ℤ) :
    let F := PrismaticOpen.completedDiagram f N
    ∀ L : ModuleCat.{u} A, ((G.IsICrystalline ∧ L = tateLine N n) ∨ (Module.Invertible A G.I ∧ L = linePower (ModuleCat.of A G.I) n)) →
      let tensor := MonoidalCategory.tensorRight L
      ∃ (I : InjectiveResolution F) (It : InjectiveResolution (F ⋙ tensor)),
        let sections := CategoryTheory.Limits.lim («J» := DiagonalChart f × SimplexCategory) («C» := ModuleCat.{u} A)
        let K := (sections.mapHomologicalComplex _).obj (I.cocomplex.extend ComplexShape.embeddingUpNat)
        Nonempty (PrismaticOpen.RGamma f N ≅ DerivedCategory.Q.obj K) ∧
          Nonempty (DerivedCategory.Q.obj ((tensor.mapHomologicalComplex _).obj K) ≅
            DerivedCategory.Q.obj ((sections.mapHomologicalComplex _).obj
              (It.cocomplex.extend ComplexShape.embeddingUpNat))) := by
  intro F L hL tensor
  have hInv : Module.Invertible A L := by
    rcases hL with ⟨hc, rfl⟩ | ⟨hI, rfl⟩
    · let H := (DerivedCategory.homologyFunctor _ 0).obj (inverseTate N)
      let : Module.Invertible A H := (inverseTate_discrete N hc).1
      exact linePowerInvertible (ModuleCat.of A (Module.Dual A H)) n
    · let : Module.Invertible A G.I := hI
      exact linePowerInvertible (ModuleCat.of A G.I) n
  let : Module.Invertible A L := hInv
  let dual := ModuleCat.of A (Module.Dual A L)
  let pairing := Module.Invertible.linearEquiv A L
  let inverse : MonoidalCategory.HasInverse L :=
    { inv := dual
      isoLeft := (TensorProduct.comm A L (Module.Dual A L) ≪≫ₗ pairing).toModuleIso
      isoRight := pairing.toModuleIso }
  let : tensor.IsEquivalence := inferInstanceAs inverse.tensorRightEquivalence.functor.IsEquivalence
  let : tensor.Additive := inferInstanceAs (MonoidalCategory.tensorRight L).Additive
  let J₀ := DiagonalChart f × SimplexCategory
  let whisker := (Functor.whiskeringRight J₀ (ModuleCat.{u} A) (ModuleCat.{u} A)).obj tensor
  let : whisker.IsEquivalence := inferInstanceAs
    ((Functor.whiskeringRight J₀ (ModuleCat.{u} A) (ModuleCat.{u} A)).obj tensor).IsEquivalence
  let : whisker.Additive := inferInstanceAs
    ((Functor.whiskeringRight J₀ (ModuleCat.{u} A) (ModuleCat.{u} A)).obj tensor).Additive
  obtain ⟨I, hI⟩ := PrismaticOpen.site_sections f N
  let It := mappedInjectiveResolution whisker I
  refine ⟨I, It, hI, ⟨DerivedCategory.Q.mapIso ?_⟩⟩
  let sections := Limits.lim («J» := J₀) («C» := ModuleCat.{u} A)
  let e := ComplexShape.embeddingUpNat
  let comparison : sections ⋙ tensor ≅ whisker ⋙ sections :=
    preservesLimitNatIso («J» := J₀) tensor
  let K := I.cocomplex.extend e
  let a := (Functor.mapHomologicalComplexCompIso (Iso.refl (sections ⋙ tensor)) (.up ℤ)).app K
  let b := (NatIso.mapHomologicalComplex comparison (.up ℤ)).app K
  let c := (Functor.mapHomologicalComplexCompIso (Iso.refl (whisker ⋙ sections)) (.up ℤ)).app K
  let d := Stacks.DerivedIndexing.mapExtendIsoSymm whisker e I.cocomplex
  exact a ≪≫ b ≪≫ c.symm ≪≫ (sections.mapHomologicalComplex _).mapIso d

/-- Paper: Complete Theorem II.3.8.1.2, p. 207. Reduction at the Cartier divisor of the
chosen prime identifies the integral twist with the signed conormal power. -/
theorem tateLine_conormal (N : Normalization G) (_hc : G.IsICrystalline) (n : ℤ) :
    Nonempty ((ModuleCat.extendScalars ((Ideal.Quotient.mk J).comp (toCompletedBase G p))).obj (tateLine N n) ≅
      linePower (ModuleCat.of C (Ideal.Cotangent J)) n) := by sorry

/-- Paper: Complete Theorem II.3.8.1.2, p. 207. The Breuil–Kisin inverse line in its
prismatic projective bundle model. On the two standard disks the parameters
restrict to t and t⁻¹ on their intersection. The cokernel of the two H¹
restrictions computes H² of the formal projective line. Dualizing and taking
tensor powers gives the primewise coefficient line in every weight. -/
theorem tateLine_projectiveBundle (N : Normalization G) (_hc : G.IsICrystalline)
    (n : ℤ) :
    let R₁ := Polynomial A₀
    let R₁₂ := LaurentPolynomial A₀
    let subst := fun i : Bool => Polynomial.aeval (R := A₀)
      (LaurentPolynomial.T (if i then 1 else -1) : R₁₂)
    ∃ (V₁ : Chart G R₁) (V₁₂ : Chart G R₁₂)
      (F : MarkedDiagram N V₁ p) (D : MarkedDiagram N V₁₂ p),
      V₁.generators = {Polynomial.X} ∧ F.IsCechAlexander ∧ D.IsCechAlexander ∧
      ∃ (α : Bool → (F.algebras ⟶ D.algebras)),
        (∀ i, ∃ (h : ∀ x ∈ V₁.generators, subst i x ∈ V₁₂.generators)
          (r : adamsPullback G R₁ p →ₐ[B ⧸ Ideal.map (algebraMap A B) (G.J p)] adamsPullback G R₁₂ p),
          (∀ x, r (pullbackCoordinate G R₁ p x) = pullbackCoordinate G R₁₂ p (subst i x)) ∧
          Restricts (subst i) h r F D (α i)) ∧
        let U := forget₂ (CommAlgCat.{u} B) (AlgCat.{u} B) ⋙ forget₂ (AlgCat.{u} B) (ModuleCat.{u} B)
        let total := AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{u} B)
        let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} B) (.up ℕ) 1
        let res := fun i => H.map (total.map (Functor.whiskerRight (α i) U))
        let overlap := H.obj (total.obj (D.algebras ⋙ U))
        let L := overlap ⧸ (LinearMap.range (res true).hom ⊔ LinearMap.range (res false).hom)
        Nonempty ((ModuleCat.extendScalars (toCompletedBase G p)).obj (tateLine N n) ≅
          linePower (ModuleCat.of B (Module.Dual B L)) n) := by sorry

/-- Paper: Complete §II.3.8.2. The endomorphism of B in the coefficient Frobenius
pullback is the δ-Frobenius extending the integral Adams operation. -/
@[expose] def completedFrobenius (N : Normalization G) : B →+* B :=
  let e := completedBaseEquiv G p
  letI := G.completedDeltaRing p (N.bounded p)
  e.symm.toRingHom.comp ((DeltaRing.frobenius p.val _).comp e.toRingHom)

section

private theorem idealBaseChangeEquiv {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (I : Ideal R) [Module.Invertible R I] [Module.Invertible T (I.map f)] :
    ∃ e : (ModuleCat.extendScalars f).obj (ModuleCat.of R I) ≃ₗ[T] I.map f,
      ∀ x : I, (e ((ModuleCat.extendRestrictScalarsAdj f).unit.app (ModuleCat.of R I) x) : T) =
        f x := by
  let := f.toAlgebra
  let m := (Algebra.idealMap T I).liftBaseChange T
  let e := LinearEquiv.ofBijective m (Ideal.liftBaseChange_idealMap_bijective_of_invertible T I)
  refine ⟨e, fun x => ?_⟩
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply]
  exact congrArg Subtype.val (LinearMap.liftBaseChange_one_tmul T (Algebra.idealMap T I) x)

end

/-- Paper: Complete §II.3.8.1. Under the product-ideal condition, multiplication
identifies the Frobenius pullback of IB with IB ⊗ J. The isomorphism takes
the pullback of a section to a tensor whose product is its Frobenius. -/
theorem cartier_frobenius_product (N : Normalization G) (_hI : Module.Invertible B IB)
    (_hprod : Ideal.map (completedFrobenius p N) IB = IB * J) :
    let φ := completedFrobenius p N
    let P := (ModuleCat.extendScalars φ).obj (ModuleCat.of B IB)
    let incl := (ModuleCat.extendRestrictScalarsAdj φ).unit.app (ModuleCat.of B IB)
    ∃ g : P ≃ₗ[B] (IB ⊗[B] J),
      ∀ x : IB, (LinearMap.mul' B B) ((TensorProduct.map (Submodule.subtype IB) (Submodule.subtype J))
        (g (incl x))) = φ x := by
  intro φ P incl
  let : Module.Invertible B IB := _hI
  let : IsNoetherianRing A := N.noetherian
  let : Module.Flat A B := Module.Flat.of_linearEquiv (completedBaseEquiv G p).toLinearEquiv
  let : Module.Invertible A (G.J p) := G.cartier p
  let eJ : B ⊗[A] G.J p ≃ₗ[B] J :=
    LinearEquiv.ofBijective ((Algebra.idealMap B (G.J p)).liftBaseChange B)
      (Ideal.liftBaseChange_idealMap_bijective B (G.J p))
  let : Module.Invertible B J := .congr eJ
  let m := idealMulEquiv IB J
  let c : ↥(Ideal.map φ IB) ≃ₗ[B] ↥(IB * J) := LinearEquiv.ofEq _ _ _hprod
  let : Module.Invertible B (Ideal.map φ IB) := .congr (m ≪≫ₗ c.symm)
  obtain ⟨e, he⟩ := idealBaseChangeEquiv φ IB
  refine ⟨e ≪≫ₗ c ≪≫ₗ m.symm, fun x => ?_⟩
  have hmul : (LinearMap.mul' B B).comp (TensorProduct.map (Submodule.subtype IB) (Submodule.subtype J)) =
      Submodule.mulMap IB J := (Submodule.mulMap_eq_mul'_comp_mapIncl IB J).symm
  rw [← LinearMap.comp_apply, hmul]
  calc
    Submodule.mulMap IB J ((e ≪≫ₗ c ≪≫ₗ m.symm) (incl x)) =
        (m (m.symm (c (e (incl x)))) : B) := rfl
    _ = (c (e (incl x)) : B) := congrArg Subtype.val (m.apply_symm_apply _)
    _ = φ x := he x

/-- Paper: Complete Equation (II.3.8.2.3), p. 208. After passage to k, the Adams residue
is ordinary reduction followed by absolute Frobenius. -/
theorem crystalline_square (N : Normalization G) :
    let k := S ⧸ pIdeal S
    let reduce := (Ideal.Quotient.mk (pIdeal S)).comp (Ideal.Quotient.mk IB)
    ∃! g : C →+* k, g.comp π = reduce ∧ ∀ a : A,
      g (completedResidue G p (Ideal.Quotient.mk G.I a)) =
        reduce (algebraMap A B a) ^ p.val := by
  intro k reduce
  let ρ : A₀ →+* S := Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
  have hd : Ideal.Quotient.mk IB (toCompletedBase G p (N.d p)) = (p.val : S) := by
    calc
      _ = ρ (Ideal.Quotient.mk G.I (N.d p)) := Ideal.quotientMap_mk.symm
      _ = _ := by rw [N.residue, map_natCast]
  have hp : reduce (p.val : B) = 0 := by
    change Ideal.Quotient.mk (pIdeal S) (Ideal.Quotient.mk IB (p.val : B)) = 0
    rw [map_natCast, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hJ : J ≤ RingHom.ker reduce := by
    rw [← N.generates p, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem,
      RingHom.mem_ker]
    change Ideal.Quotient.mk (pIdeal S) (Ideal.Quotient.mk IB (toCompletedBase G p (N.d p))) = 0
    rw [hd, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  let g := Ideal.Quotient.lift J reduce fun _ h => RingHom.mem_ker.mp (hJ h)
  have hg : g.comp π = reduce := Ideal.Quotient.lift_comp_mk J reduce _
  refine ⟨g, ⟨hg, ?_⟩, fun g' hg' => ?_⟩
  · intro a
    rw [completedResidue_mk]
    change (g.comp π) (toCompletedBase G p (G.phi p a)) =
      reduce (toCompletedBase G p a) ^ p.val
    rw [hg]
    let f := reduce.comp (toCompletedBase G p)
    change f (G.phi p a) = (f a) ^ p.val
    have hfp : f (p.val : A) = 0 :=
      (congrArg reduce (map_natCast (toCompletedBase G p) p.val)).trans hp
    rw [GlobalPrism.phi, G.special.coe_adamsRingHom p.property.ne_zero,
      adams_eq_pow_add_delta G.lambda G.special p, map_add, map_pow, map_mul, hfp, zero_mul, add_zero]
  · apply RingHom.ext
    intro b
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact (RingHom.congr_fun hg'.1 b).trans (RingHom.congr_fun hg b).symm

/-- Paper: Complete Equation (II.3.8.2.5), p. 208. The Frobenius map out of a divided
power quotient is x mod H ↦ xᵖ mod p. This coefficient calculation only
uses the divided powers and the inclusion of p in H. -/
theorem dividedPowerResidue_existsUnique {D : Type u} [CommRing D] (H : Ideal D)
    (_γ : DividedPowers H) (_hp : (p.val : D) ∈ H) :
    ∃! ψ : D ⧸ H →+* D ⧸ pIdeal D, ∀ x : D,
      ψ (Ideal.Quotient.mk H x) = Ideal.Quotient.mk _ (x ^ p.val) := by
  let q := Ideal.Quotient.mk (pIdeal D)
  have hp : (p.val : D ⧸ pIdeal D) = 0 := by
    rw [← map_natCast q, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  let φ : (D ⧸ pIdeal D) →+* (D ⧸ pIdeal D) :=
    { toFun := fun x => x ^ p.val
      map_one' := one_pow _
      map_mul' := fun x y => mul_pow x y _
      map_zero' := zero_pow p.property.ne_zero
      map_add' := fun x y => by
        obtain ⟨r, hr⟩ := exists_add_pow_prime_eq p.property x y
        simpa only [hp, zero_mul, add_zero] using hr }
  have hkill (x : D) (hx : x ∈ H) : (φ.comp q) x = 0 := by
    change q x ^ p.val = 0
    rw [← map_pow, ← _γ.factorial_mul_dpow_eq_pow hx, map_mul, map_natCast]
    obtain ⟨m, hm⟩ := Nat.dvd_factorial p.property.pos (le_refl p.val)
    simp only [hm, Nat.cast_mul, hp, zero_mul]
  let ψ := Ideal.Quotient.lift H (φ.comp q) hkill
  have hψ (x : D) : ψ (Ideal.Quotient.mk H x) = q (x ^ p.val) :=
    (Ideal.Quotient.lift_mk _ _ _).trans (map_pow q x p.val).symm
  refine ⟨ψ, hψ, fun ψ' hψ' => ?_⟩
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (hψ' x).trans (hψ x).symm

/-- Paper: Complete Equation (II.3.8.2.3), p. 208. Scalar change of complexes along the
specified ring map is the total left derived extension of scalars. -/
@[expose] def scalarExtension {T U : Type u} [CommRing T] [CommRing U] (g : T →+* U) :
    DerivedCategory (ModuleCat.{u} T) ⥤ DerivedCategory (ModuleCat.{u} U) :=
  (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0} g).functor

local notation "pComp" T => completionFunctor (pIdeal T) (Submodule.fg_span_singleton _)

section CrystallineSite
open Crystalline Crystalline.GlobalCrystallineSituation.SmallSite

variable {D : Type u} [CommRing D] {H : Ideal D} (γ : DividedPowers H)
variable {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (D ⧸ H)))

/-- Paper: Complete §II.3.8.2. A scheme over the PD quotient in residue
characteristic p has p nilpotent in all its local rings. -/
theorem fibre_nilpotent (_g : Y ⟶ Spec (CommRingCat.of (D ⧸ H))) (hp : (p.val : D) ∈ H) (y : Y) :
    IsNilpotent (p.val : Y.presheaf.stalk y) := by
  let r : (D ⧸ H) →+* Y.presheaf.stalk y :=
    ((Scheme.ΓSpecIso (CommRingCat.of (D ⧸ H))).inv ≫ _g.appTop ≫ Y.presheaf.Γgerm y).hom
  have h : (p.val : D ⧸ H) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk H), Ideal.Quotient.eq_zero_iff_mem]
    exact hp
  have hstalk : (p.val : Y.presheaf.stalk y) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg r h
  rw [hstalk]
  exact IsNilpotent.zero

/-- Paper: Complete Equations (II.3.8.2.3) and (II.3.8.2.5), p. 208. Derived global sections
of the structure crystal of Y over the specified PD base. The small
crystalline site uses thickenings on which p is locally nilpotent, so its
sections compute the limit of the finite-precision crystalline sections. -/
@[expose] def crystallineSections [Algebra (DividedPowers.IntegersAtPrime p.val) D]
    (hp : (p.val : D) ∈ H) : DerivedCategory (ModuleCat.{u+1} D) :=
  let PD := DividedPowerRing.of D H γ
  let base := specSituation H γ p.val Y (g ≫ (DividedPowerScheme.specClosedFiberIso PD).inv)
    (fibre_nilpotent p g hp)
  let F := _root_.SheafOfModules.unit (structureSheaf base)
  let lift := Stacks.SheafOfModules.moduleULift.{u+1,u} (structureSheaf base)
  let K := (DerivedCategory.Plus.ι («C» := ModuleCat.{u+1} Γ(base.S.scheme, ⊤))).obj
    ((derivedModuleGlobalSections base).obj (lift.obj F))
  let ρ : D →+* Γ(base.S.scheme, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of D)).inv.hom
  (ModuleCat.restrictScalars ρ).mapDerivedCategory.obj K

end CrystallineSite

section RelativeCharts

variable (p : Nat.Primes) [Fact p.val.Prime]
variable {T : Type u} [CommRing T] [δT : DeltaRing p.val T]
variable {H : Ideal T} (R : CommAlgCat.{u} (T ⧸ H))

/-- Paper: Complete Equation (II.3.8.2.4), p. 208. An object of the affine relative
prismatic site over (T,H) consists of a bounded prism with extended ideal,
a δ-map from T, and a residue point over T/H. -/
structure RelativeMark (Q : CommAlgCat.{u} T) where
  delta : DeltaRing p.val Q
  prism : @Prism p.val _ Q _ delta
  bounded : prism.IsBounded
  ideal_eq : prism.ideal = H.map (algebraMap T Q)
  delta_base (t : T) : delta.delta (algebraMap T Q t) = algebraMap T Q (δT.delta t)
  mark : R →+* (Q ⧸ H.map (algebraMap T Q))
  over_base (t : T) : mark (algebraMap (T ⧸ H) R (Ideal.Quotient.mk _ t)) =
    Ideal.Quotient.mk _ (algebraMap T Q t)

/-- Paper: Complete Equation (II.3.8.2.4), p. 208. The affine Čech–Alexander diagram
over a bounded prism. In degree a it represents the choice of a+1
lifts of each generator, with the indicated residue point. -/
structure RelativeCech where
  generators : Finset R
  generates : Algebra.adjoin (T ⧸ H) (generators : Set R) = ⊤
  rings : CosimplicialObject (CommAlgCat.{u} T)
  point (a : SimplexCategory) : RelativeMark p R (rings.obj a)
  lifts (a : SimplexCategory) : Fin (a.len + 1) × generators → rings.obj a
  residue (a : SimplexCategory) (i : Fin (a.len + 1) × generators) :
    Ideal.Quotient.mk _ (lifts a i) = (point a).mark i.2.val
  substitution {a b : SimplexCategory} (θ : a ⟶ b) (i : Fin (a.len+1) × generators) :
    (rings.map θ).hom (lifts a i) = lifts b (θ.toOrderHom i.1, i.2)
  natural_delta {a b : SimplexCategory} (θ : a ⟶ b) (x : rings.obj a) :
    (rings.map θ).hom ((point a).delta.delta x) = (point b).delta.delta ((rings.map θ).hom x)
  universal (a : SimplexCategory) (Q : CommAlgCat.{u} T) (Z : RelativeMark p R Q)
      (v : Fin (a.len+1) × generators → Q)
      (hv : ∀ i, Ideal.Quotient.mk _ (v i) = Z.mark i.2.val) :
    ∃! g : rings.obj a ⟶ Q, (∀ x, g.hom ((point a).delta.delta x) = Z.delta.delta (g.hom x)) ∧
      (∀ i, g.hom (lifts a i) = v i) ∧ ∀ (x : R) (y : rings.obj a),
        (point a).mark x = Ideal.Quotient.mk _ y → Z.mark x = Ideal.Quotient.mk _ (g.hom y)

end RelativeCharts

section Affine
variable {R : Type u} [rRing : CommRing R] [rAlgebra : Algebra (A ⧸ G.I) R] {N : Normalization G} {V : Chart G R}

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. On an affine take the alternating coface
complex of the actual marked diagram of commutative B-algebras. -/
@[expose] def affineComplex {T : Type u} [CommRing T] (D : CosimplicialObject (CommAlgCat.{u} T)) :
    DerivedCategory (ModuleCat.{u} T) :=
  let U := forget₂ (CommAlgCat.{u} T) (AlgCat.{u} T) ⋙ forget₂ (AlgCat.{u} T) (ModuleCat.{u} T)
  let K := (AlgebraicTopology.alternatingCofaceMapComplex _).obj (D ⋙ U)
  DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)

end Affine

section Perfect

variable (N : Normalization G) (B' : CommAlgCat.{u} (CompletedBase G p))

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. A map from B to a bounded perfect prism
with chosen generator e. The δ-Frobenius commutes with the map on B. -/
structure PerfectTarget where
  delta : DeltaRing p.val B'
  prism : @Prism p.val _ B' _ delta
  bounded : prism.IsBounded
  perfect : Function.Bijective (@DeltaRing.frobenius p.val B' _ _ delta)
  e : B'
  generated : prism.ideal = Ideal.span {e}
  extended : Ideal.map (algebraMap B B') J = prism.ideal
  over (x : B) : (@DeltaRing.frobenius p.val B' _ _ delta) (algebraMap B B' x) =
    algebraMap B B' (completedFrobenius p N x)

variable {B' N p}
variable (T : PerfectTarget p N B')

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The coefficient change C → C' is the
quotient of the given prism morphism. -/
@[expose] def PerfectTarget.residue :
    (CompletedBase G p ⧸ Ideal.map (toCompletedBase G p) (G.J p)) →+* B' ⧸ (@Prism.ideal p.val _ B' _ T.delta T.prism) :=
  Ideal.quotientMap _ (algebraMap (CompletedBase G p) B')
    (Ideal.map_le_iff_le_comap.mp T.extended.le)

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. A bounded prism over the perfect
target has the extended ideal (e) and the specified action on coefficients. -/
structure PerfectTarget.Stage (Q : CommAlgCat.{u} B') where
  delta : DeltaRing p.val Q
  prism : @Prism p.val _ Q _ delta
  bounded : prism.IsBounded
  ideal_eq : prism.ideal = Ideal.span {algebraMap B' Q T.e}
  over (b : B') : delta.delta (algebraMap B' Q b) = algebraMap B' Q (T.delta.delta b)

variable {R : Type u} [rRing : CommRing R] [rAlgebra : Algebra (A ⧸ G.I) R] {V : Chart G R}
variable (D : MarkedDiagram N V p)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. In each Čech degree, base change is the
coproduct in bounded prisms over the perfect target. The Laurent rings
invert e and its Frobenius iterates. After derived reduction the latter
are already units wherever e is a unit, since φ(e) ≡ eᵖ modulo p. -/
structure LaurentChart where
  charts : CosimplicialObject (CommAlgCat.{u} B')
  stage (a : SimplexCategory) : T.Stage (charts.obj a)
  fromChart (a : SimplexCategory) : D.algebras.obj a →+* charts.obj a
  base (a : SimplexCategory) (b : CompletedBase G p) :
    fromChart a (algebraMap _ _ b) = algebraMap B' _ (algebraMap _ B' b)
  delta (a : SimplexCategory) (x : D.algebras.obj a) :
    fromChart a ((D.point a).delta.delta x) = (stage a).delta.delta (fromChart a x)
  substitutes {a b : SimplexCategory} (θ : a ⟶ b) (x : D.algebras.obj a) :
    (charts.map θ).hom (fromChart a x) = fromChart b ((D.algebras.map θ).hom x)
  universal (a : SimplexCategory) (Q : CommAlgCat.{u} B') (W : T.Stage Q)
      (g : D.algebras.obj a →+* Q)
      (hb : ∀ b : CompletedBase G p, g (algebraMap _ _ b) = algebraMap B' Q (algebraMap _ B' b))
      (hd : ∀ x, g ((D.point a).delta.delta x) = W.delta.delta (g x)) :
    ∃! k : charts.obj a ⟶ Q, k.hom.toRingHom.comp (fromChart a) = g ∧
      ∀ x, k.hom ((stage a).delta.delta x) = W.delta.delta (k.hom x)
  laurent : CosimplicialObject CommRingCat.{u}
  loc (a : SimplexCategory) : charts.obj a →+* laurent.obj a
  localizes (a : SimplexCategory) :
    letI := (loc a).toAlgebra
    let φ := @DeltaRing.frobenius p.val B' _ _ T.delta
    IsLocalization (Submonoid.closure (Set.range (fun n : ℕ =>
      algebraMap B' (charts.obj a) (φ^[n] T.e)))) (laurent.obj a)
  loc_natural {a b : SimplexCategory} (θ : a ⟶ b) (x : charts.obj a) :
    (laurent.map θ).hom (loc a x) = loc b ((charts.map θ).hom x)
  frob : laurent ⟶ laurent
  frob_loc (a : SimplexCategory) (x : charts.obj a) :
    (frob.app a).hom (loc a x) = loc a (@DeltaRing.frobenius p.val _ _ _ (stage a).delta x)

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The two-term free resolution of ℤ/m
makes derived reduction a cone. The second cone, shifted by −1, takes
derived Frobenius fixed points. -/
@[expose] def finiteFixedPoints (K : CochainComplex AddCommGrpCat.{u} ℤ) (φ : K ⟶ K) (m : ℕ) :
    CochainComplex AddCommGrpCat.{u} ℤ :=
  let t := m • 𝟙 K
  let f := CochainComplex.mappingCone.map t t φ φ (by simp [t])
  (CochainComplex.mappingCone (𝟙 _ - f))⟦(-1 : ℤ)⟧

end Perfect

end Masullo.ADIV.PrimeComparison
