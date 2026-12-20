module

public import Masullo.PartI.Chapter3.QDeRham.CompletedCrisComparison
public import Masullo.AppendixA.SingularComparison.EllipticCurve
public import Masullo.AppendixA.SingularComparison.FreeDeRhamCriterion
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.RingTheory.HahnSeries.Map
import Masullo.PartI.Chapter3.Periods.BettiLatticesExact_Imports

/-!
# Comparison isomorphisms and their lattices

Paper: Complete Proposition I.3.5.3.3, pp. 104–105.

Throughout `B = ℤ[1/N]` with `N ≥ 1`, `D = B⟦h⟧`, `L = D[1/h]`, and `g : Y → Spec B` is smooth and proper.
For a `B`-algebra `R` the ring `K_R = R⟦h⟧[1/h]` is `loopRing N R`. The complex `C = RΓ(Cris_q(Y), Ô_{q,Y})`
is `CrystallineSite.completedSiteCohomology`, and `Hⁱ(Y(ℂ), ℤ)` is `Scholze.bettiCoh g i`.

* `comparisons_isTorsorUnder`: part (1), the torsor `R ↦ Isom_{K_R}(Q_{Y,R}, V_{Y,R})` under
  `R ↦ Aut_{K_R}(V_{Y,R})`.
* `comparisons_trivialized`: part (1), its trivialization by any comparison over `L`.
* `freeComparisons_isTorsorUnder`: part (2), the torsor of comparisons `Q^f_R ≃ E ⊗_B K_R` under the loop
  group `R ↦ GL_b(K_R)`.
* `LambdaQ`, `LambdaQ_isCanonicalLattice`: part (2), the canonical `D`-lattice `Λ_q ⊂ Q^f`.
* `elliptic_nondegenerate`: an instance with `b = 2`.

Three theorems are inputs from the text before the proposition: `existsUnique_dModule` and
`finite_cohomologyD` (proof of Theorem I.3.5.3.2, p. 103) and `exists_comparison` (Theorem I.3.5.3.2).

-- TODO(later): part (2), last sentence. The fpqc quotient of the torsor by changes of integral frame of
`Λ_q` is the affine Grassmannian `Gr_{GL(E),B}`. The library has no affine Grassmannian and no fpqc
sheaf quotient of functors on `B`-algebras.

-- TODO(later): part (3), compatible comparisons for a small diagram. The library has no pullback maps
`f_q^*` on `Hⁱ(C)` and `f_B^*` on `Hⁱ(Y(ℂ), ℤ)` for a morphism `f : X → Y`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

universe u

local notation "B(" N ")" => Localization.Away (N : ℤ)
local notation "D(" N ")" => PowerSeries (Localization.Away (N : ℤ))
local notation "L(" N ")" => LaurentSeries (Localization.Away (N : ℤ))

section ScalarExtension

variable {L K K' K'' A₁ A₂ A₃ : Type*} [CommRing L] [CommRing K] [CommRing K'] [CommRing K'']
  [Algebra L K] [Algebra L K'] [Algebra L K''] [CommRing A₁] [CommRing A₂] [CommRing A₃]
  [Algebra A₁ L] [Algebra A₁ K] [Algebra A₁ K'] [Algebra A₁ K'']
  [IsScalarTower A₁ L K] [IsScalarTower A₁ L K'] [IsScalarTower A₁ L K'']
  [Algebra A₂ L] [Algebra A₂ K] [Algebra A₂ K'] [Algebra A₂ K'']
  [IsScalarTower A₂ L K] [IsScalarTower A₂ L K'] [IsScalarTower A₂ L K'']
  [Algebra A₃ L] [Algebra A₃ K] [Algebra A₃ K'] [Algebra A₃ K'']
  [IsScalarTower A₃ L K] [IsScalarTower A₃ L K'] [IsScalarTower A₃ L K'']
  {Q V W : Type*} [AddCommGroup Q] [Module A₁ Q] [AddCommGroup V] [Module A₂ V]
  [AddCommGroup W] [Module A₃ W]

/-- The map `K ⊗ V → K' ⊗ V`, `k ⊗ v ↦ f(k) ⊗ v`, of a map `f : K → K'` of `L`-algebras. -/
@[expose] def scalarMap (A₂ : Type*) [CommRing A₂] [Algebra A₂ L] [Algebra A₂ K] [Algebra A₂ K']
    [IsScalarTower A₂ L K] [IsScalarTower A₂ L K'] (V : Type*) [AddCommGroup V] [Module A₂ V]
    (f : K →ₐ[L] K') : K ⊗[A₂] V →ₗ[A₂] K' ⊗[A₂] V :=
  LinearMap.rTensor V (f.restrictScalars A₂).toLinearMap

/-- `k ⊗ v ↦ f(k) ⊗ v`. -/
theorem scalarMap_tmul (f : K →ₐ[L] K') (k : K) (v : V) :
    scalarMap A₂ V f (k ⊗ₜ v) = f k ⊗ₜ v := by rfl

/-- `scalarMap` is semilinear along `f`. -/
theorem scalarMap_smul (f : K →ₐ[L] K') (k : K) (x : K ⊗[A₂] V) :
    scalarMap A₂ V f (k • x) = f k • scalarMap A₂ V f x := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    rw [TensorProduct.smul_tmul', scalarMap_tmul, scalarMap_tmul, TensorProduct.smul_tmul',
      smul_eq_mul, smul_eq_mul, map_mul]
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

/-- Extension of scalars along `f : K → K'` of an isomorphism `g : K ⊗ Q ≃ K ⊗ V` of `K`-modules:
the base change `K' ⊗_K g`, under the identifications `K' ⊗_K (K ⊗ Q) = K' ⊗ Q` and
`K' ⊗_K (K ⊗ V) = K' ⊗ V`. -/
@[expose] def extendEquiv (f : K →ₐ[L] K') (g : (K ⊗[A₁] Q) ≃ₗ[K] (K ⊗[A₂] V)) :
    (K' ⊗[A₁] Q) ≃ₗ[K'] (K' ⊗[A₂] V) :=
  letI : Algebra K K' := f.toRingHom.toAlgebra
  haveI : IsScalarTower A₁ K K' := .of_algebraMap_eq' (f.restrictScalars A₁).comp_algebraMap.symm
  haveI : IsScalarTower A₂ K K' := .of_algebraMap_eq' (f.restrictScalars A₂).comp_algebraMap.symm
  (TensorProduct.AlgebraTensorModule.cancelBaseChange A₁ K K' K' Q).symm ≪≫ₗ
    g.baseChange K K' _ _ ≪≫ₗ TensorProduct.AlgebraTensorModule.cancelBaseChange A₂ K K' K' V

private theorem sw327_41_extendEquiv_one_tmul (f : K →ₐ[L] K')
    (g : (K ⊗[A₁] Q) ≃ₗ[K] (K ⊗[A₂] V)) (q : Q) :
    extendEquiv f g (1 ⊗ₜ q) = scalarMap A₂ V f (g (1 ⊗ₜ q)) := by
  let _ : Algebra K K' := f.toRingHom.toAlgebra
  have _ : IsScalarTower A₁ K K' := .of_algebraMap_eq' (f.restrictScalars A₁).comp_algebraMap.symm
  have _ : IsScalarTower A₂ K K' := .of_algebraMap_eq' (f.restrictScalars A₂).comp_algebraMap.symm
  have h : ∀ y : K ⊗[A₂] V, TensorProduct.AlgebraTensorModule.cancelBaseChange A₂ K K' K' V
      ((1 : K') ⊗ₜ[K] y) = scalarMap A₂ V f y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul k v =>
      rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, scalarMap_tmul,
        Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  exact h _

/-- The extension of `g` along `f : K → K'` is characterized by the square formed by `g`, its
extension and the two maps `k ⊗ x ↦ f(k) ⊗ x`. -/
theorem extendEquiv_scalarMap (f : K →ₐ[L] K') (g : (K ⊗[A₁] Q) ≃ₗ[K] (K ⊗[A₂] V))
    (x : K ⊗[A₁] Q) :
    extendEquiv f g (scalarMap A₁ Q f x) = scalarMap A₂ V f (g x) := by
  induction x using TensorProduct.inductionOn with
  | tmul k q =>
    have h1 : k ⊗ₜ[A₁] q = k • ((1 : K) ⊗ₜ[A₁] q) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, scalarMap_smul, map_smul, map_smul, scalarMap_smul, scalarMap_tmul, map_one,
      sw327_41_extendEquiv_one_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Two isomorphisms out of `K' ⊗ Q` which agree on the image of `K ⊗ Q` are equal. -/
theorem equiv_ext_scalarMap (f : K →ₐ[L] K') {M : Type*} [AddCommGroup M] [Module K' M]
    {g g' : (K' ⊗[A₁] Q) ≃ₗ[K'] M}
    (h : ∀ x : K ⊗[A₁] Q, g (scalarMap A₁ Q f x) = g' (scalarMap A₁ Q f x)) : g = g' := by
  refine LinearEquiv.ext fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul k q =>
    have h1 : k ⊗ₜ[A₁] q = k • scalarMap A₁ Q f ((1 : K) ⊗ₜ[A₁] q) := by
      rw [scalarMap_tmul, map_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- `scalarMap` of the identity is the identity. -/
theorem scalarMap_id (x : K ⊗[A₂] V) : scalarMap A₂ V (AlgHom.id L K) x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul k v => rw [scalarMap_tmul, AlgHom.id_apply]
  | add x y hx hy => rw [map_add, hx, hy]

/-- `scalarMap` of a composite is the composite. -/
theorem scalarMap_comp (f : K →ₐ[L] K') (f' : K' →ₐ[L] K'') (x : K ⊗[A₂] V) :
    scalarMap A₂ V (f'.comp f) x = scalarMap A₂ V f' (scalarMap A₂ V f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul k v => rw [scalarMap_tmul, scalarMap_tmul, scalarMap_tmul, AlgHom.comp_apply]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Extension of scalars along the identity does nothing. -/
theorem extendEquiv_id (g : (K ⊗[A₁] Q) ≃ₗ[K] (K ⊗[A₂] V)) :
    extendEquiv (AlgHom.id L K) g = g :=
  equiv_ext_scalarMap (AlgHom.id L K) fun x => by
    rw [extendEquiv_scalarMap, scalarMap_id, scalarMap_id]

/-- Extension of scalars is transitive. -/
theorem extendEquiv_comp (f : K →ₐ[L] K') (f' : K' →ₐ[L] K'')
    (g : (K ⊗[A₁] Q) ≃ₗ[K] (K ⊗[A₂] V)) :
    extendEquiv (f'.comp f) g = extendEquiv f' (extendEquiv f g) :=
  equiv_ext_scalarMap (f'.comp f) fun x => by
    rw [extendEquiv_scalarMap, scalarMap_comp, scalarMap_comp, extendEquiv_scalarMap,
      extendEquiv_scalarMap]

/-- Extension of scalars is compatible with composition. -/
theorem extendEquiv_trans (f : K →ₐ[L] K') (g : (K ⊗[A₁] Q) ≃ₗ[K] (K ⊗[A₂] V))
    (g' : (K ⊗[A₂] V) ≃ₗ[K] (K ⊗[A₃] W)) :
    extendEquiv f (g ≪≫ₗ g') = extendEquiv f g ≪≫ₗ extendEquiv f g' := by
  refine equiv_ext_scalarMap f fun x => ?_
  rw [LinearEquiv.trans_apply, extendEquiv_scalarMap, extendEquiv_scalarMap,
    extendEquiv_scalarMap, LinearEquiv.trans_apply]

end ScalarExtension

/-! ### The rings `K_R` -/

section Coefficients

variable (N : ℕ+)

/-- Paper: Complete §I.3.5.3, p. 104. For a `B`-algebra `R`, `B = ℤ[1/N]`, the ring
`K_R = O_R[1/h]` with `O_R = R⟦h⟧`, i.e. the Laurent series over `R` in `h`. -/
@[expose] def loopRing (R : CommAlgCat.{u} B(N)) : Type u := LaurentSeries R

variable (R : CommAlgCat.{u} B(N))

instance instCommRingLoopRing : CommRing (loopRing N R) := inferInstanceAs (CommRing (LaurentSeries R))

/-- `K_R` is an algebra over `O_R = R⟦h⟧`. -/
instance instAlgebraPowerSeriesLoopRing : Algebra (PowerSeries R) (loopRing N R) :=
  inferInstanceAs (Algebra (PowerSeries R) (LaurentSeries R))

/-- `K_R` is a `B`-algebra through the constant series. -/
instance instAlgebraBaseLoopRing : Algebra B(N) (loopRing N R) :=
  inferInstanceAs (Algebra B(N) (LaurentSeries R))

/-- `K_R` is an algebra over `L = B⸨h⸩ = D[1/h]`, by applying `B → R` to the coefficients. -/
instance instAlgebraLaurentLoopRing : Algebra L(N) (loopRing N R) :=
  (HahnSeries.mapRingHom (Γ := ℤ) (algebraMap B(N) R)).toAlgebra

/-- Paper: Complete §I.3.5.3, p. 104. "`K_R = O_R[1/h]`": `K_R` is the localization of
`O_R = R⟦h⟧` at `h`. -/
theorem loopRing_isLocalization :
    IsLocalization.Away (PowerSeries.X : PowerSeries R) (loopRing N R) :=
  LaurentSeries.of_powerSeries_localization (R := R)

variable {N R} in
/-- The coefficient of `hⁿ` of an element of `K_R`. -/
@[expose] def loopCoeff (x : loopRing N R) (n : ℤ) : R := HahnSeries.coeff (Γ := ℤ) (R := R) x n

variable {N R} in
/-- An element of `K_R` is determined by its coefficients. -/
theorem loopRing_ext {x y : loopRing N R} (h : ∀ n, loopCoeff x n = loopCoeff y n) : x = y :=
  HahnSeries.ext (Γ := ℤ) (R := R) (funext h)

/-- The map `L → K_R` applies `B → R` to every coefficient. -/
theorem loopCoeff_algebraMap (x : L(N)) (n : ℤ) :
    loopCoeff (algebraMap L(N) (loopRing N R) x) n = algebraMap B(N) R (x.coeff n) :=
  HahnSeries.coeff_mapRingHom (algebraMap B(N) R) x n

private theorem sw327_41_coeff_algebraMap {B : Type*} [CommRing B] (T : Type*) [CommRing T]
    [Algebra B T] (b : B) (n : ℤ) :
    (algebraMap B (LaurentSeries T) b).coeff n = if n = 0 then algebraMap B T b else 0 := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> rfl

/-- The map `B → K_R` gives the constant series. -/
theorem loopCoeff_algebraMap_base (b : B(N)) (n : ℤ) :
    loopCoeff (algebraMap B(N) (loopRing N R) b) n = if n = 0 then algebraMap B(N) R b else 0 :=
  sw327_41_coeff_algebraMap R b n

/-- The actions of `B` on `K_R` directly and through `L` agree. -/
instance instIsScalarTowerLoopRing :
    @IsScalarTower B(N) L(N) (loopRing N R) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  .of_algebraMap_eq fun b => loopRing_ext fun n => by
    rw [loopCoeff_algebraMap, loopCoeff_algebraMap_base, sw327_41_coeff_algebraMap, apply_ite
      (algebraMap B(N) R), map_zero]
    rfl

variable {N R}
variable {R' R'' : CommAlgCat.{u} B(N)}

/-- Paper: Complete §I.3.5.3, p. 104. The map `K_R → K_{R'}` of `L`-algebras induced by a map
`φ : R → R'` of `B`-algebras: `φ` is applied to every coefficient. -/
@[expose] def loopMap (φ : R ⟶ R') : loopRing N R →ₐ[L(N)] loopRing N R' where
  toRingHom := HahnSeries.mapRingHom (Γ := ℤ) φ.hom.toRingHom
  commutes' x := loopRing_ext fun n => by
    refine (HahnSeries.coeff_mapRingHom φ.hom.toRingHom _ n).trans ?_
    refine Eq.trans ?_ (loopCoeff_algebraMap N R' x n).symm
    exact (congrArg φ.hom (loopCoeff_algebraMap N R x n)).trans (φ.hom.commutes (x.coeff n))

/-- `loopMap φ` applies `φ` to every coefficient. -/
theorem loopCoeff_loopMap (φ : R ⟶ R') (x : loopRing N R) (n : ℤ) :
    loopCoeff (loopMap φ x) n = φ.hom (loopCoeff x n) :=
  HahnSeries.coeff_mapRingHom φ.hom.toRingHom x n

/-- `loopMap` of the identity is the identity. -/
theorem loopMap_id : loopMap (𝟙 R) = AlgHom.id L(N) (loopRing N R) :=
  AlgHom.ext fun x => loopRing_ext fun n => loopCoeff_loopMap (𝟙 R) x n

/-- `loopMap` of a composite is the composite. -/
theorem loopMap_comp (φ : R ⟶ R') (ψ : R' ⟶ R'') :
    loopMap (φ ≫ ψ) = (loopMap ψ).comp (loopMap φ) :=
  AlgHom.ext fun x => loopRing_ext fun n => by
    rw [loopCoeff_loopMap, AlgHom.comp_apply, loopCoeff_loopMap, loopCoeff_loopMap]
    rfl

end Coefficients

/-! ### The functors of comparisons, automorphisms and loops -/

section Functors

variable (N : ℕ+)
variable (A₁ A₂ : Type) [CommRing A₁] [CommRing A₂] [Algebra A₁ L(N)] [Algebra A₂ L(N)]
  [∀ R : CommAlgCat.{u} B(N), Algebra A₁ (loopRing N R)]
  [∀ R : CommAlgCat.{u} B(N), Algebra A₂ (loopRing N R)]
  [∀ R : CommAlgCat.{u} B(N), IsScalarTower A₁ L(N) (loopRing N R)]
  [∀ R : CommAlgCat.{u} B(N), IsScalarTower A₂ L(N) (loopRing N R)]
  (Q V : Type) [AddCommGroup Q] [Module A₁ Q] [AddCommGroup V] [Module A₂ V]

variable {N A₁ A₂ Q V} in
/-- Extension along `K_R → K_R` induced by the identity of `R`. -/
theorem extendEquiv_loopMap_id {R : CommAlgCat.{u} B(N)}
    (g : (loopRing N R ⊗[A₁] Q) ≃ₗ[loopRing N R] (loopRing N R ⊗[A₂] V)) :
    extendEquiv (loopMap (𝟙 R)) g = g := by
  rw [loopMap_id]
  exact extendEquiv_id g

variable {N A₁ A₂ Q V} in
/-- Extension along the maps induced by `R → R' → R''`. -/
theorem extendEquiv_loopMap_comp {R R' R'' : CommAlgCat.{u} B(N)} (φ : R ⟶ R') (ψ : R' ⟶ R'')
    (g : (loopRing N R ⊗[A₁] Q) ≃ₗ[loopRing N R] (loopRing N R ⊗[A₂] V)) :
    extendEquiv (loopMap (φ ≫ ψ)) g = extendEquiv (loopMap ψ) (extendEquiv (loopMap φ) g) := by
  rw [loopMap_comp]
  exact extendEquiv_comp (loopMap φ) (loopMap ψ) g

/-- Paper: Complete Proposition I.3.5.3.3(1), p. 104. The functor
`R ↦ Isom_{K_R}(K_R ⊗ Q, K_R ⊗ V)` on `B`-algebras, with `Q` a module over `A₁` and `V` a module over
`A₂`, where `A₁` and `A₂` are `L` or `B`. A map `φ : R → R'` acts by extension of scalars along
`K_R → K_{R'}`. -/
@[expose] def isomFunctor : CommAlgCat.{u} B(N) ⥤ Type u where
  obj R := (loopRing N R ⊗[A₁] Q) ≃ₗ[loopRing N R] (loopRing N R ⊗[A₂] V)
  map φ := TypeCat.ofHom fun g => extendEquiv (loopMap φ) g
  map_id _ := ConcreteCategory.hom_ext _ _ fun g => extendEquiv_loopMap_id g
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun g => extendEquiv_loopMap_comp φ ψ g

/-- The transition map of `isomFunctor` along `φ` is extension of scalars along `K_R → K_{R'}`. By
`extendEquiv_scalarMap` the image of `g` is determined by its square with `g` and the two maps
`k ⊗ x ↦ φ(k) ⊗ x`. -/
theorem isomFunctor_map_apply {R R' : CommAlgCat.{u} B(N)} (φ : R ⟶ R')
    (g : (isomFunctor N A₁ A₂ Q V).obj R) :
    (isomFunctor N A₁ A₂ Q V).map φ g = extendEquiv (loopMap φ) g := by rfl

/-- Paper: Complete Proposition I.3.5.3.3(1), p. 104. The group functor
`R ↦ Aut_{K_R}(K_R ⊗ V)` on `B`-algebras, with the same transition maps as `isomFunctor`. The product
`a * b` is the composite `a ∘ b`. -/
@[expose] def autFunctor : CommAlgCat.{u} B(N) ⥤ GrpCat.{u} where
  obj R := GrpCat.of ((loopRing N R ⊗[A₂] V) ≃ₗ[loopRing N R] (loopRing N R ⊗[A₂] V))
  map φ := GrpCat.ofHom (MonoidHom.mk' (fun a => extendEquiv (loopMap φ) a)
    fun a b => extendEquiv_trans (loopMap φ) b a)
  map_id _ := ConcreteCategory.hom_ext _ _ fun g => extendEquiv_loopMap_id g
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun g => extendEquiv_loopMap_comp φ ψ g

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. The loop group `R ↦ GL_b(K_R)` on
`B`-algebras. A map `φ : R → R'` is applied to the coefficients of the matrix entries. -/
@[expose] def loopGroup (b : ℕ) : CommAlgCat.{u} B(N) ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Matrix.GeneralLinearGroup (Fin b) (loopRing N R))
  map φ := GrpCat.ofHom (Matrix.GeneralLinearGroup.map (loopMap φ).toRingHom)
  map_id _ := ConcreteCategory.hom_ext _ _ fun M => Units.ext (Matrix.ext fun i j =>
    AlgHom.congr_fun loopMap_id (M.1 i j))
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun M => Units.ext (Matrix.ext fun i j =>
    AlgHom.congr_fun (loopMap_comp φ ψ) (M.1 i j))

end Functors

/-! ### Torsors -/

section Torsors

variable {N : ℕ+}

/-- Paper: Complete Proposition I.3.5.3.3, pp. 104–105. The set-valued functor `X` on `B`-algebras is a
torsor under the group functor `G`, for the action `act`: the maps `act R` are actions of the groups
`G(R)` on the sets `X(R)`, natural in `R`; for `x, y ∈ X(R)` there is exactly one `a ∈ G(R)` with
`a · x = y`; and `X(R)` is nonempty for every `R`. The last condition says that `X` has points already
over `B`, with no need to pass to a covering of `Spec R`. -/
structure IsTorsorUnder (G : CommAlgCat.{u} B(N) ⥤ GrpCat.{u}) (X : CommAlgCat.{u} B(N) ⥤ Type u)
    (act : ∀ R, G.obj R → X.obj R → X.obj R) : Prop where
  one_act : ∀ (R) (x : X.obj R), act R 1 x = x
  mul_act : ∀ (R) (a b : G.obj R) (x : X.obj R), act R (a * b) x = act R a (act R b x)
  map_act : ∀ {R R'} (φ : R ⟶ R') (a : G.obj R) (x : X.obj R),
    X.map φ (act R a x) = act R' (G.map φ a) (X.map φ x)
  existsUnique_act_eq : ∀ (R) (x y : X.obj R), ∃! a : G.obj R, act R a x = y
  nonempty : ∀ R, Nonempty (X.obj R)

variable {A : Type*} [CommRing A] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. A basis `e` of a module `V` over `A` identifies
`GL_b(K)` with the group of automorphisms of `K ⊗ V`, for every `A`-algebra `K`: the matrix `M` goes to
the automorphism `1 ⊗ e_j ↦ ∑_i M_ij ⊗ e_i` (`frameAut_tmul`). -/
@[expose] def frameAut {V : Type*} [AddCommGroup V] [Module A V] (e : Module.Basis ι A V)
    (K : Type*) [CommRing K] [Algebra A K] :
    Matrix.GeneralLinearGroup ι K ≃* ((K ⊗[A] V) ≃ₗ[K] (K ⊗[A] V)) :=
  (Units.mapEquiv (Matrix.toLinAlgEquiv (e.baseChange K)).toMulEquiv).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (K ⊗[A] V))

/-- The automorphism of `K ⊗ V` with matrix `M` sends `1 ⊗ e_j` to `∑_i M_ij ⊗ e_i`. -/
theorem frameAut_tmul {V : Type*} [AddCommGroup V] [Module A V] (e : Module.Basis ι A V)
    (K : Type*) [CommRing K] [Algebra A K] (M : Matrix.GeneralLinearGroup ι K) (j : ι) :
    frameAut e K M (1 ⊗ₜ e j) = ∑ i, M.1 i j ⊗ₜ e i := by
  have h : frameAut e K M (1 ⊗ₜ e j) = Matrix.toLinAlgEquiv (e.baseChange K) M.1 (1 ⊗ₜ e j) := by rfl
  rw [h, ← Module.Basis.baseChange_apply K e j, Matrix.toLinAlgEquiv_self]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end Torsors

section TorsorProofs

variable {L K K' A A₁ : Type*} [CommRing L] [CommRing K] [CommRing K'] [Algebra L K] [Algebra L K']
  [CommRing A] [Algebra A L] [Algebra A K] [Algebra A K'] [IsScalarTower A L K]
  [IsScalarTower A L K'] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module A V]

/-- Two automorphisms of `K ⊗ V` which agree on the vectors `1 ⊗ e_j` are equal. -/
private theorem sw327_41_ext_basis (e : Module.Basis ι A V) {M : Type*} [AddCommGroup M] [Module K M]
    {g g' : (K ⊗[A] V) ≃ₗ[K] M} (h : ∀ j, g (1 ⊗ₜ e j) = g' (1 ⊗ₜ e j)) : g = g' :=
  (e.baseChange K).ext' fun j => by
    rw [Module.Basis.baseChange_apply]
    exact h j

/-- Extension of scalars of the automorphism with matrix `M` is the automorphism whose matrix is the
image of `M`. -/
theorem extendEquiv_frameAut (e : Module.Basis ι A V) (f : K →ₐ[L] K')
    (M : Matrix.GeneralLinearGroup ι K) :
    extendEquiv f (frameAut e K M) =
      frameAut e K' (Matrix.GeneralLinearGroup.map f.toRingHom M) := by
  refine sw327_41_ext_basis e fun j => ?_
  rw [sw327_41_extendEquiv_one_tmul, frameAut_tmul, frameAut_tmul, map_sum]
  exact Finset.sum_congr rfl fun i _ => scalarMap_tmul f (M.1 i j) (e i)

/-- The inverse of the automorphism with matrix `M` extends to the inverse of the automorphism with
the image matrix. -/
private theorem sw327_41_extendEquiv_frameAut_symm (e : Module.Basis ι A V) (f : K →ₐ[L] K')
    (M : Matrix.GeneralLinearGroup ι K) :
    extendEquiv f (frameAut e K M).symm =
      (frameAut e K' (Matrix.GeneralLinearGroup.map f.toRingHom M)).symm := by
  have h1 : (frameAut e K M).symm = frameAut e K M⁻¹ := (map_inv (frameAut e K) M).symm
  have h2 : (frameAut e K' (Matrix.GeneralLinearGroup.map f.toRingHom M)).symm =
      frameAut e K' (Matrix.GeneralLinearGroup.map f.toRingHom M)⁻¹ :=
    (map_inv (frameAut e K') _).symm
  rw [h1, h2, extendEquiv_frameAut, map_inv]

variable {G M₁ M₂ : Type*} [Group G] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]

private theorem sw327_41_left_one (E : G ≃* (M₂ ≃ₗ[K] M₂)) (g : M₁ ≃ₗ[K] M₂) : g ≪≫ₗ E 1 = g := by
  rw [map_one]; rfl

private theorem sw327_41_left_mul (E : G ≃* (M₂ ≃ₗ[K] M₂)) (a b : G) (g : M₁ ≃ₗ[K] M₂) :
    g ≪≫ₗ E (a * b) = (g ≪≫ₗ E b) ≪≫ₗ E a := by
  rw [map_mul]; rfl

private theorem sw327_41_left_unique (E : G ≃* (M₂ ≃ₗ[K] M₂)) (g g' : M₁ ≃ₗ[K] M₂) :
    ∃! a : G, g ≪≫ₗ E a = g' := by
  refine ⟨E.symm (g.symm ≪≫ₗ g'), ?_, fun a ha => ?_⟩
  · refine LinearEquiv.ext fun x => ?_
    rw [MulEquiv.apply_symm_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply]
  · refine (MulEquiv.eq_symm_apply E).mpr (LinearEquiv.ext fun x => ?_)
    rw [← ha, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

private theorem sw327_41_right_one (E : G ≃* (M₁ ≃ₗ[K] M₁)) (g : M₁ ≃ₗ[K] M₂) :
    (E 1).symm ≪≫ₗ g = g := by
  rw [map_one]; rfl

private theorem sw327_41_right_mul (E : G ≃* (M₁ ≃ₗ[K] M₁)) (a b : G) (g : M₁ ≃ₗ[K] M₂) :
    (E (a * b)).symm ≪≫ₗ g = (E a).symm ≪≫ₗ ((E b).symm ≪≫ₗ g) := by
  rw [map_mul]; rfl

private theorem sw327_41_right_unique (E : G ≃* (M₁ ≃ₗ[K] M₁)) (g g' : M₁ ≃ₗ[K] M₂) :
    ∃! a : G, (E a).symm ≪≫ₗ g = g' := by
  refine ⟨E.symm (g ≪≫ₗ g'.symm), ?_, fun a ha => ?_⟩
  · refine LinearEquiv.ext fun x => ?_
    rw [MulEquiv.apply_symm_apply, LinearEquiv.trans_apply, LinearEquiv.trans_symm,
      LinearEquiv.trans_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
  · refine (MulEquiv.eq_symm_apply E).mpr (LinearEquiv.ext fun x => ?_)
    rw [← ha, LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
      LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply]

end TorsorProofs

section TorsorTheorems

variable (N : ℕ+)
variable (A₁ A₂ : Type) [CommRing A₁] [CommRing A₂] [Algebra A₁ L(N)] [Algebra A₂ L(N)]
  [∀ R : CommAlgCat.{u} B(N), Algebra A₁ (loopRing N R)]
  [∀ R : CommAlgCat.{u} B(N), Algebra A₂ (loopRing N R)]
  [∀ R : CommAlgCat.{u} B(N), IsScalarTower A₁ L(N) (loopRing N R)]
  [∀ R : CommAlgCat.{u} B(N), IsScalarTower A₂ L(N) (loopRing N R)]
  (Q V : Type) [AddCommGroup Q] [Module A₁ Q] [AddCommGroup V] [Module A₂ V]

/-- If comparisons exist over every `K_R`, they form a torsor under the automorphisms of the target. -/
private theorem sw327_41_isTorsor_aut
    (hne : ∀ R : CommAlgCat.{u} B(N), Nonempty ((isomFunctor N A₁ A₂ Q V).obj R)) :
    IsTorsorUnder (autFunctor.{u} N A₂ V) (isomFunctor.{u} N A₁ A₂ Q V) fun _ a g => g ≪≫ₗ a where
  one_act _ _ := LinearEquiv.ext fun _ => rfl
  mul_act _ _ _ _ := LinearEquiv.ext fun _ => rfl
  map_act φ a g := extendEquiv_trans (loopMap φ) g a
  existsUnique_act_eq _ g g' := sw327_41_left_unique (MulEquiv.refl _) g g'
  nonempty := hne

/-- The same torsor under the loop group, through a frame of the target. -/
private theorem sw327_41_isTorsor_left {b : ℕ} (e : Module.Basis (Fin b) A₂ V)
    (hne : ∀ R : CommAlgCat.{u} B(N), Nonempty ((isomFunctor N A₁ A₂ Q V).obj R)) :
    IsTorsorUnder (loopGroup.{u} N b) (isomFunctor.{u} N A₁ A₂ Q V)
      fun R M g => g ≪≫ₗ frameAut e (loopRing N R) M where
  one_act R g := sw327_41_left_one (frameAut e (loopRing N R)) g
  mul_act R a b g := sw327_41_left_mul (frameAut e (loopRing N R)) a b g
  map_act φ a g := (extendEquiv_trans (loopMap φ) g (frameAut e _ a)).trans
    (congrArg (fun z => extendEquiv (loopMap φ) g ≪≫ₗ z) (extendEquiv_frameAut e (loopMap φ) a))
  existsUnique_act_eq R g g' := sw327_41_left_unique (frameAut e (loopRing N R)) g g'
  nonempty := hne

/-- The same torsor under the loop group, through a frame of the source: the matrix `M` acts by
precomposition with the inverse of the corresponding automorphism. -/
private theorem sw327_41_isTorsor_right {b : ℕ} (e : Module.Basis (Fin b) A₁ Q)
    (hne : ∀ R : CommAlgCat.{u} B(N), Nonempty ((isomFunctor N A₁ A₂ Q V).obj R)) :
    IsTorsorUnder (loopGroup.{u} N b) (isomFunctor.{u} N A₁ A₂ Q V)
      fun R M g => (frameAut e (loopRing N R) M).symm ≪≫ₗ g where
  one_act R g := sw327_41_right_one (frameAut e (loopRing N R)) g
  mul_act R a b g := sw327_41_right_mul (frameAut e (loopRing N R)) a b g
  map_act φ a g := (extendEquiv_trans (loopMap φ) (frameAut e _ a).symm g).trans
    (congrArg (fun z => z ≪≫ₗ extendEquiv (loopMap φ) g)
      (sw327_41_extendEquiv_frameAut_symm e (loopMap φ) a))
  existsUnique_act_eq R g g' := sw327_41_right_unique (frameAut e (loopRing N R)) g g'
  nonempty := hne

end TorsorTheorems


section Trivialization

variable {N : ℕ+} {Q V : Type} [AddCommGroup Q] [Module L(N) Q] [AddCommGroup V] [Module L(N) V]

/-- The extension to `K_{R'}` of the extension to `K_R` of an isomorphism over `L`. -/
private theorem sw327_41_extendEquiv_baseChange {R R' : CommAlgCat.{u} B(N)} (φ : R ⟶ R')
    (β₀ : Q ≃ₗ[L(N)] V) :
    extendEquiv (loopMap φ) (β₀.baseChange L(N) (loopRing N R) Q V) =
      β₀.baseChange L(N) (loopRing N R') Q V := by
  refine equiv_ext_scalarMap (loopMap φ) fun x => ?_
  rw [extendEquiv_scalarMap]
  induction x using TensorProduct.inductionOn with
  | tmul k q => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable (N) in
/-- Paper: Complete Proposition I.3.5.3.3(1), p. 104. The map of functors
`Aut_{K_R}(K_R ⊗ V) → Isom_{K_R}(K_R ⊗ Q, K_R ⊗ V)`, `a ↦ a ∘ (β₀)_R`, given by an isomorphism `β₀ : Q ≃ V`
over `L`, with `(β₀)_R` its extension to `K_R`. -/
@[expose] def trivialization (β₀ : Q ≃ₗ[L(N)] V) :
    autFunctor.{u} N L(N) V ⋙ forget GrpCat ⟶ isomFunctor.{u} N L(N) L(N) Q V where
  app R := TypeCat.ofHom fun a => β₀.baseChange L(N) (loopRing N R) Q V ≪≫ₗ a
  naturality R R' φ := ConcreteCategory.hom_ext _ _ fun a => by
    refine Eq.trans ?_ (extendEquiv_trans (loopMap φ) (β₀.baseChange L(N) (loopRing N R) Q V) a).symm
    rw [sw327_41_extendEquiv_baseChange]
    rfl

variable (N) in
/-- The component at `R` of the trivialization given by `β₀` is `a ↦ a ∘ (β₀)_R`. -/
theorem trivialization_app (β₀ : Q ≃ₗ[L(N)] V) (R : CommAlgCat.{u} B(N))
    (a : (loopRing N R ⊗[L(N)] V) ≃ₗ[loopRing N R] (loopRing N R ⊗[L(N)] V)) :
    (trivialization.{u} N β₀).app R a = β₀.baseChange L(N) (loopRing N R) Q V ≪≫ₗ a := by rfl

variable (N) in
/-- The trivialization given by an isomorphism over `L` is an isomorphism of functors. -/
theorem isIso_trivialization (β₀ : Q ≃ₗ[L(N)] V) : IsIso (trivialization.{u} N β₀) := by
  have h : ∀ R, IsIso ((trivialization.{u} N β₀).app R) := fun R =>
    (isIso_iff_bijective _).mpr ((Function.bijective_iff_existsUnique _).mpr fun β =>
      sw327_41_left_unique (MulEquiv.refl _) (β₀.baseChange L(N) (loopRing N R) Q V) β)
  exact NatIso.isIso_of_isIso_app _

end Trivialization

/-! ### The cohomology `Hⁱ(C)` of the completed structure sheaf -/

section Cohomology

open Masullo.ADII Masullo.ADII.Hab Masullo.Complete.CrystallineSite
open Masullo.ADI.Scholze (shToBettiD shToBettiD_spec bettiCoh)

attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete §I.3.5.3, p. 102. The coefficient map `ℋ → Ŝ = ℤ⟦h⟧ → D = B⟦h⟧`, `B = ℤ[1/N]`:
Taylor expansion at `q = 1`, followed by the inclusion of coefficients `ℤ → B`. -/
@[expose] def habiroToD (N : ℕ+) : Habiro →+* D(N) := (shToBettiD N).comp taylor

/-- The map `ℋ → D` sends `q` to `1 + h`. -/
theorem habiroToD_q (N : ℕ+) :
    habiroToD N (algebraMap (Polynomial ℤ) Habiro Polynomial.X) = 1 + PowerSeries.X := by
  rw [habiroToD, RingHom.comp_apply, taylor_algebraMap]
  exact (shToBettiD_spec N).1

variable {N : ℕ+} {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g)

include hg in
/-- A smooth scheme over `B = ℤ[1/N]` is smooth over `ℤ`. -/
theorem smoothSchemes_of_smooth : Descent.smoothSchemes Y := by
  have h : specZIsTerminal.from Y = g ≫ Spec.map (CommRingCat.ofHom (algebraMap ℤ B(N))) :=
    specZIsTerminal.hom_ext _ _
  have _ : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℤ B(N)))) := inferInstance
  change Smooth (specZIsTerminal.from Y)
  rw [h]
  exact MorphismProperty.comp_mem _ _ _ hg inferInstance

/-- Paper: Complete §I.3.5.3, p. 102. The scheme `Y`, smooth over `B`, as an object of the category of
smooth `ℤ`-schemes over which the `q`-crystalline sites are defined. -/
@[expose] def smoothScheme : Descent.smoothSchemes.FullSubcategory :=
  ⟨Y, smoothSchemes_of_smooth g hg⟩

variable (i : ℤ)

/-- Paper: Complete §I.3.5.3, equation (I.3.5.3.3), p. 102. The `ℋ`-module `Hⁱ(C)`, where
`C = RΓ(Cris_q(Y), Ô_{q,Y})` is the cohomology of the completed structure sheaf on the
`q`-crystalline site of `Y`. -/
@[expose] def cohomologyHabiro : ModuleCat.{0} Habiro :=
  (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} Habiro) i).obj
    (completedSiteCohomology (smoothScheme g hg))

section Invertibility
open Limits Masullo.Foundations Masullo.Complete.Crystals Masullo.ADII.Site.ChartLabels
open Preadditive
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

private theorem ble337_map {C E : Type*} [Category* C] [Category* E] [Preadditive C]
    [Preadditive E] (F : C ⥤ E) [F.Additive] {n : ℕ} {A : C} (ha : IsIso (n • 𝟙 A)) :
    IsIso (n • 𝟙 (F.obj A)) := by
  rw [← F.map_id, ← F.map_nsmul]
  infer_instance

private theorem ble337_iso {C : Type*} [Category* C] [Preadditive C] {n : ℕ}
    {A Z : C} (e : A ≅ Z) (ha : IsIso (n • 𝟙 A)) : IsIso (n • 𝟙 Z) := by
  have he : n • 𝟙 Z = e.inv ≫ (n • 𝟙 A) ≫ e.hom := by
    rw [nsmul_comp, Category.id_comp, comp_nsmul, e.inv_hom_id]
  rw [he]
  infer_instance

private theorem ble337_coker (R : Type) [CommRing R] [Algebra Habiro R]
    (n : ℕ) (r : Habiro) (hc : IsCoprime (n : R) (algebraMap Habiro R r)) :
    IsIso (n • 𝟙 (cokernel (r • 𝟙 (ModuleCat.of Habiro R)))) := by
  obtain ⟨a, b, hab⟩ := hc
  let A := ModuleCat.of Habiro R
  let m (x : R) : A ⟶ A := ModuleCat.ofHom (LinearMap.mulLeft R x |>.restrictScalars Habiro)
  let f := r • 𝟙 A
  have comm (x : R) : f ≫ m x = m x ≫ f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    change x * (r • (y : R)) = r • (x * (y : R))
    rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]
  let p := cokernel.π f
  let k := cokernel.desc f (m a ≫ p) (by
    rw [← Category.assoc, comm, Category.assoc, cokernel.condition, comp_zero])
  have he : n • m a + m b ≫ f = 𝟙 A := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    change n • (a * (y : R)) + r • (b * (y : R)) = (y : R)
    rw [nsmul_eq_mul, Algebra.smul_def, ← mul_assoc, ← mul_assoc, mul_comm _ a,
      mul_comm _ b, ← add_mul, hab, one_mul]
  have hk : n • k = 𝟙 (cokernel f) := by
    apply (cancel_epi p).mp
    rw [comp_nsmul, cokernel.π_desc, ← nsmul_comp, Category.comp_id]
    have h1 := congrArg (· ≫ p) he
    rw [add_comp, Category.assoc, cokernel.condition, comp_zero, add_zero, Category.id_comp] at h1
    exact h1
  exact ⟨k, by rw [nsmul_comp, Category.id_comp]; exact hk,
    by rw [comp_nsmul, Category.comp_id]; exact hk⟩

/-- Lift the inverse of `N` on the affine étale chart. A power of the error
`1 - N b` belongs to `(h)` by the augmentation kernel bound. -/
private theorem ble337_chart {X : Descent.smoothSchemes.FullSubcategory}
    (u : X.obj ⟶ Spec (CommRingCat.of B(N))) (W : CrisQ X) (s : ℕ) :
    IsCoprime (N.val : (structureAlgebras X).obj (Opposite.op W))
      (algebraMap Habiro _ (H ^ s)) := by
  let j := W.idx
  have hu : IsUnit (N.val : B(N)) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := B(N)) (N : ℤ)
  have hv := hu.map (Spec.preimage (toX j ≫ u)).hom
  rw [map_natCast] at hv
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hv
  obtain ⟨b, rfl⟩ := j.augmentation_surjective v
  have hd := augmentation_ker_pow j (1 - N.val * b) (by
    rw [map_sub, map_mul, map_one, map_natCast, sub_eq_zero]; exact hv.symm)
  have hc : IsCoprime (N.val : j.ring) (1 - N.val * b) :=
    ⟨b, 1, by rw [one_mul, mul_comm b, add_sub_cancel]⟩
  have ht : IsCoprime (N.val : j.ring) (j.scalarS h) :=
    hc.pow_right.of_isCoprime_of_dvd_right (Ideal.mem_span_singleton.mp hd)
  let φ : j.ring →+* (structureAlgebras X).obj (Opposite.op W) := (Spec.preimage W.W.hom).hom
  have hw := ht.map φ
  rw [map_natCast] at hw
  rw [map_pow, structureAlgebras_algebraMap]
  rw [← j.scalar_ofS h] at hw
  exact hw.pow_right

/-- Sheafification preserves the presheaf cokernel on which Bézout gives an inverse. -/
private theorem ble337_quotient {X : Descent.smoothSchemes.FullSubcategory}
    (u : X.obj ⟶ Spec (CommRingCat.of B(N))) (s : ℕ) :
    IsIso (N.val • 𝟙 (quotientSheaf X s)) := by
  let F := presheafToSheaf (topology X) (ModuleCat.{0} Habiro)
  let f := hPowMul X s (structureSheaf X)
  let e := asIso ((sheafificationAdjunction (topology X) (ModuleCat.{0} Habiro)).counit.app
    (structureSheaf X))
  refine ble337_iso ((PreservesCokernel.iso F f.hom) ≪≫
    cokernel.mapIso _ f e e ((sheafificationAdjunction _ _).counit.naturality f)) ?_
  apply ble337_map F
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro W
  let E := (evaluation (CrisQ X)ᵒᵖ (ModuleCat.{0} Habiro)).obj W
  let a := (structureSheafIso X).app W
  rw [NatTrans.app_nsmul, NatTrans.id_app]
  refine ble337_iso ((cokernel.mapIso _ (E.map f.hom) a a ?_) ≪≫
    (PreservesCokernel.iso E f.hom).symm)
    (ble337_coker ((structureAlgebras X).obj W) N.val (H ^ s) (ble337_chart u W.unop s))
  exact ModuleCat.hom_ext (LinearMap.ext fun y => map_smul a.hom.hom (H ^ s) y)

private theorem ble337_lim (J C : Type*) [Category* J] [Category* C] [Preadditive C]
    [HasLimitsOfShape J C] : (lim : (J ⥤ C) ⥤ C).Additive where
  map_add {F G s t} := by
    refine limit.hom_ext fun j => ?_
    simp only [lim_map, limMap_π, add_comp, comp_add, NatTrans.app_add]

/-- Pass invertibility through the limit defining the completed sheaf,
then through derived global sections and cohomology by additivity. -/
private theorem ble337_invert :
    Function.Bijective (fun x : cohomologyHabiro g hg i => N.val • x) := by
  let X := smoothScheme g hg
  have hT : IsIso (N.val • 𝟙 (quotientTower X)) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun s => by
      rw [NatTrans.app_nsmul, NatTrans.id_app]
      exact ble337_quotient (X := X) g s.unop
  have := ble337_lim ℕᵒᵖ (Sheaf (topology X) (ModuleCat.{0} Habiro))
  have hm : IsIso (N.val • 𝟙 (completedSheaf X)) := ble337_map lim hT
  have h0 := ble337_map (DerivedCategory.Plus.singleFunctor
    (Sheaf (topology X) (ModuleCat.{0} Habiro)) 0) hm
  have hΓ := ble337_map (ChartSite.globalSections Habiro (topology X)).rightDerivedFunctorPlus h0
  have hi : IsIso (N.val • 𝟙 (cohomologyHabiro g hg i)) :=
    ble337_map (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} Habiro) i) hΓ
  exact ConcreteCategory.bijective_of_isIso (N.val • 𝟙 (cohomologyHabiro g hg i))

end Invertibility

section PowerSeriesAction
open PowerSeries
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

variable {M : Type} [AddCommGroup M] [Module Habiro M]

/-- Two additive maps commuting with the parameter agree if they agree on
a set of representatives modulo the parameter. -/
private theorem ble337_dense {R : Type} [CommRing R] (t : R)
    (hc : Function.Injective (fun a : ℕ → M => fun n => a n - H • a (n + 1)))
    (f k : R →+ M) (hf : ∀ x, f (t * x) = H • f x)
    (hk : ∀ x, k (t * x) = H • k x)
    (hd : ∀ x, ∃ y, f (x - t * y) = k (x - t * y)) : f = k := by
  choose u hu using hd
  refine AddMonoidHom.ext fun x => ?_
  let a (n : ℕ) := u^[n] x
  have e : (fun n => f (a n)) = fun n => k (a n) := by
    apply hc
    funext n
    have h1 := hu (a n)
    rw [map_sub, map_sub, hf, hk] at h1
    have h2 : a (n + 1) = u (a n) := Function.iterate_succ_apply' u n x
    rw [← h2] at h1
    exact h1
  exact congrFun e 0

/-- Agreement at one gives agreement on constant series by clearing denominators. -/
private theorem ble337_ext (N : ℕ+)
    (hc : Function.Injective (fun a : ℕ → M => fun n => a n - H • a (n + 1)))
    (hn : Function.Bijective (fun x : M => N.val • x))
    (f k : D(N) →+ M) (hf : ∀ x, f (PowerSeries.X * x) = H • f x)
    (hk : ∀ x, k (PowerSeries.X * x) = H • k x) (h1 : f 1 = k 1) : f = k := by
  refine ble337_dense PowerSeries.X hc f k hf hk fun x => ?_
  refine ⟨PowerSeries.mk fun p => coeff (p + 1) x, ?_⟩
  have hx := sub_eq_iff_eq_add'.mpr (eq_X_mul_shift_add_const x)
  rw [hx]
  obtain ⟨n, z, hz⟩ := IsLocalization.Away.surj (N : ℤ) (constantCoeff x)
  have hd : ((N.val ^ n : ℕ) • C (constantCoeff x) : D(N)) = z • (1 : D(N)) := by
    rw [map_natCast (algebraMap ℤ B(N)), eq_intCast (algebraMap ℤ B(N)) z] at hz
    have h := congrArg (C (R := B(N))) hz
    rw [map_mul, map_pow, map_natCast, map_intCast] at h
    rw [nsmul_eq_mul, Nat.cast_pow, mul_comm, h, zsmul_eq_mul, mul_one]
  have hin : Function.Injective (fun y : M => (N.val ^ n) • y) := by
    clear hd hz
    induction n with
    | zero => simp only [pow_zero, one_smul]; exact fun _ _ h => h
    | succ n ih =>
      simp only [pow_succ, mul_smul]
      exact ih.comp hn.1
  apply hin
  dsimp only
  rw [← map_nsmul f, ← map_nsmul k, hd, map_zsmul f, map_zsmul k, h1]

private theorem ble337_base (N : ℕ+) (hn : Function.Bijective (fun x : M => N.val • x)) :
    Nonempty (Module B(N) M) := by
  let S := Submonoid.powers (N : ℤ)
  have hu : IsUnit (algebraMap ℤ (Module.End ℤ M) (N : ℤ)) := by
    rw [Module.End.isUnit_iff]
    change Function.Bijective (fun x : M => (N : ℤ) • x)
    simp only [natCast_zsmul]
    exact hn
  have hi : IsLocalizedModule S (LinearMap.id : M →ₗ[ℤ] M) := by
    refine ⟨?_, fun y => ⟨(y, 1), one_smul _ _⟩, fun {x y} he => ⟨1, congrArg (fun z : M => (1 : S) • z) he⟩⟩
    rintro ⟨_, n, rfl⟩
    change IsUnit (algebraMap ℤ (Module.End ℤ M) ((N : ℤ) ^ n))
    rw [map_pow]
    exact hu.pow n
  exact ⟨IsLocalizedModule.module S (LinearMap.id : M →ₗ[ℤ] M)⟩

/-- Evaluate a series on `c` by taking `a₀` in the unique solution of
`aₙ - h • aₙ₊₁ = coeff n x • c`. This works without assuming classical separatedness. -/
private theorem ble337_eval (N : ℕ+) [Module B(N) M]
    (hc : Function.Bijective (fun a : ℕ → M => fun n => a n - H • a (n + 1))) (c : M) :
    ∃ f : D(N) →+ M, (∀ x, f (PowerSeries.X * x) = H • f x) ∧ f 1 = c := by
  let recu : (ℕ → M) →ₗ[Habiro] (ℕ → M) := LinearMap.id - H • LinearMap.funLeft Habiro M Nat.succ
  let e := LinearEquiv.ofBijective recu hc
  let v (x : D(N)) : ℕ → M := fun n => coeff n x • c
  let a (x : D(N)) := e.symm (v x)
  let f : D(N) →+ M := AddMonoidHom.mk' (fun x => a x 0) (by
    intro x y
    have hv : v (x + y) = v x + v y := funext fun n =>
      (congrArg (· • c) (map_add (coeff n) x y)).trans (add_smul _ _ _)
    simp only [a, hv, map_add, Pi.add_apply])
  have ha (x : D(N)) (n : ℕ) : a x n - H • a x (n+1) = coeff n x • c :=
    congrFun (e.apply_symm_apply (v x)) n
  refine ⟨f, fun x => ?_, ?_⟩
  · have ht : (fun n => a (PowerSeries.X * x) (n + 1)) = a x := by
      apply hc.1
      funext n
      dsimp only
      rw [ha, ha, coeff_succ_X_mul]
    have h0 := ha (PowerSeries.X * x) 0
    rw [coeff_zero_X_mul, zero_smul, sub_eq_zero] at h0
    exact h0.trans (congrArg (H • ·) (congrFun ht 0))
  · have ht : a 1 = fun n => if n = 0 then c else 0 := by
      apply hc.1
      funext n
      dsimp only
      rw [ha, coeff_one]
      simp only [Nat.succ_ne_zero, ite_false, smul_zero, sub_zero]
      split <;> simp only [one_smul, zero_smul]
    exact congrFun ht 0

/-- Uniqueness of evaluation gives the module laws, including associativity
by comparing evaluation on `y • c` with evaluation after multiplication by `y`. -/
private theorem ble337_power (N : ℕ+)
    (hc : Function.Bijective (fun a : ℕ → M => fun n => a n - H • a (n + 1)))
    (hn : Function.Bijective (fun x : M => N.val • x)) :
    ∃! m : Module D(N) M, ∀ c, m.smul PowerSeries.X c = H • c := by
  obtain ⟨_⟩ := ble337_base N hn
  choose f hf h1 using ble337_eval (M := M) N hc
  let m : Module D(N) M := {
    smul := fun x c => f c x
    one_smul := h1
    zero_smul := fun c => map_zero (f c)
    add_smul := fun x y c => map_add (f c) x y
    smul_zero := fun x => DFunLike.congr_fun (ble337_ext N hc.1 hn (f 0) 0 (hf 0)
      (fun y => (smul_zero H).symm) (h1 0)) x
    smul_add := fun x c d => DFunLike.congr_fun (ble337_ext N hc.1 hn (f (c+d)) (f c + f d)
      (hf _) (fun y => by simp only [AddMonoidHom.add_apply, hf, smul_add])
      (by rw [AddMonoidHom.add_apply, h1, h1, h1])) x
    mul_smul := fun x y c => by
      let k := (f c).comp (AddMonoidHom.mulRight y)
      have hk (z) : k (PowerSeries.X * z) = H • k z := by
        change f c (PowerSeries.X * z * y) = H • f c (z * y)
        rw [mul_assoc, hf]
      have hk1 : k 1 = f (f c y) 1 := by
        change f c (1 * y) = _
        rw [one_mul, h1]
      exact DFunLike.congr_fun (ble337_ext N hc.1 hn k _ hk (hf _) hk1) x }
  refine ⟨m, fun c => ?_, fun m' hm' => ?_⟩
  · exact (congrArg (f c) (mul_one PowerSeries.X).symm).trans ((hf c 1).trans (congrArg (H • ·) (h1 c)))
  · let _ := m'
    refine Module.ext (funext fun x => funext fun c => ?_)
    let k := (smulAddHom D(N) M).flip c
    have hk (z) : k (PowerSeries.X * z) = H • k z := (mul_smul PowerSeries.X z c).trans (hm' _)
    exact DFunLike.congr_fun (ble337_ext N hc.1 hn k (f c) hk (hf c)
      ((one_smul D(N) c).trans (h1 c).symm)) x

private theorem ble337_h (N : ℕ+) : habiroToD N H = PowerSeries.X := by
  rw [h, map_sub, map_one, map_sub, map_one, habiroToD_q, add_sub_cancel_left]

private theorem ble337_approx (x : Habiro) : ∃ y : Habiro, ∃ z : ℤ, x - H * y = z := by
  obtain ⟨w, hw⟩ := (quotient_bijective isTaylorOrCyclotomic_h (s := 1) le_rfl).surjective
    (Ideal.Quotient.mk _ x)
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [Ideal.quotientMap_mk] at hw
  have hd := Ideal.Quotient.eq.mp hw.symm
  rw [pow_one, Ideal.mem_span_singleton] at hd
  obtain ⟨a, ha⟩ := hd
  obtain ⟨b, hb⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := p)
  rw [Polynomial.C_1, eq_intCast Polynomial.C] at hb
  have he := congrArg (algebraMap (Polynomial ℤ) Habiro) hb
  rw [map_sub, map_intCast, map_mul, ← h] at he
  refine ⟨a + algebraMap _ _ b, Polynomial.eval 1 p, sub_eq_iff_eq_add'.mpr ?_⟩
  rw [mul_add, add_assoc, ← he, sub_add_cancel, ← ha, sub_add_cancel]

/-- Apply the same uniqueness argument on the Habiro ring using integral
representatives modulo `h`. -/
private theorem ble337_extend (N : ℕ+)
    (hc : Function.Bijective (fun a : ℕ → M => fun n => a n - H • a (n + 1)))
    (hn : Function.Bijective (fun x : M => N.val • x)) :
    ∃! m : Module D(N) M, ∀ (x : Habiro) (c : M), m.smul (habiroToD N x) c = x • c := by
  obtain ⟨m, hm, hu⟩ := ble337_power N hc hn
  refine ⟨m, fun x c => ?_, fun m' hm' => hu m' fun c => by rw [← ble337_h N]; exact hm' H c⟩
  let _ := m
  let f := ((smulAddHom D(N) M).flip c).comp (habiroToD N).toAddMonoidHom
  let k := (smulAddHom Habiro M).flip c
  have hf (y) : f (H * y) = H • f y := by
    change habiroToD N (H * y) • c = H • (habiroToD N y • c)
    rw [map_mul, ble337_h, mul_smul]
    exact hm _
  refine DFunLike.congr_fun (ble337_dense H hc.1 f k hf (fun y => mul_smul H y c) ?_) x
  intro a
  obtain ⟨b, z, hz⟩ := ble337_approx a
  refine ⟨b, ?_⟩
  rw [hz]
  change habiroToD N z • c = (z : Habiro) • c
  rw [map_intCast, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]

private theorem ble337_complete :
    Function.Bijective (fun a : ℕ → cohomologyHabiro g hg i => fun n => a n - H • a (n + 1)) := by
  let K := DerivedCategory.Plus.ι.obj (completedSiteCohomology (smoothScheme g hg))
  have : IsIso (oneSubSmulShift K H) :=
    (completedSiteCohomology_isCompletion (smoothScheme g hg)).1
  exact (isIso_oneSubSmulShift_moduleCat_iff _ H).mp
    ((isIso_homology_map_oneSubSmulShift_iff Habiro K H i).mp inferInstance)

end PowerSeriesAction

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. "Multiplication by `N` is invertible [modulo `h`],
hence also modulo every `h^s` by induction. This gives `C` its `D`-action on passing to the derived
limit": on `Hⁱ(C)` there is exactly one structure of module over `D = B⟦h⟧` which extends the action of
`ℋ`, i.e. for which `x ∈ ℋ` acts as its image in `D`.

The uniqueness holds because `D / B[h]` is divisible by `h` whereas `Hⁱ(C)` is derived `h`-complete; the
existence because `D / B[h]` is moreover `h`-torsion-free and `N` acts invertibly on `Hⁱ(C)`. -/
theorem existsUnique_dModule :
    ∃! m : Module D(N) (cohomologyHabiro g hg i),
      ∀ (x : Habiro) (c : cohomologyHabiro g hg i), m.smul (habiroToD N x) c = x • c :=
  ble337_extend N (ble337_complete g hg i) (ble337_invert g hg i)

/-- Paper: Complete §I.3.5.3, p. 104. The group `Hⁱ(C)`, as a module over `D = B⟦h⟧`. -/
@[expose] def cohomologyD : Type := cohomologyHabiro g hg i

instance instAddCommGroupCohomologyD : AddCommGroup (cohomologyD g hg i) :=
  inferInstanceAs (AddCommGroup (cohomologyHabiro g hg i))

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. The `D`-action on `Hⁱ(C)`. -/
instance instModuleCohomologyD : Module D(N) (cohomologyD g hg i) :=
  (existsUnique_dModule g hg i).exists.choose

/-- The `D`-action on `Hⁱ(C)` extends the action of `ℋ`. -/
theorem habiroToD_smul (x : Habiro) (c : cohomologyHabiro g hg i) :
    (habiroToD N x • (show cohomologyD g hg i from c) : cohomologyD g hg i) = x • c :=
  (existsUnique_dModule g hg i).exists.choose_spec x c

end Cohomology

/-! ### Finiteness of the de Rham fibre

Apply GB Corollary 6.2.4 over the base where properness is given. The comparison with
the integral crystalline site uses the regular connection and invariance of differentials
under the étale change of base. -/

section
attribute [local instance] HasDerivedCategory.standard

-- The association for the unit crystal is private in GeneralBases.Sec6.
-- Here we use its construction at the first step of the divided power filtration.
section
open Limits Opposite Crystalline Masullo.GlobalCris
open scoped AlgebraicGeometry Pointwise
variable {H : Situation.{0}}

private def ble347_unitValue (T : Object H) :
    ((coefficients H).obj (GlobalCris.structureCrystal H)).obj (op T) ≃ₗ[(rings H).obj (op T)]
      (rings H).obj (op T) :=
  ((PresheafOfModules.evaluation (rings H) (op T)).mapIso (eqToIso (coefficients_structureCrystal H))).toLinearEquiv

private theorem ble347_unitValue_map {T T' : Object H} (f : T ⟶ T')
    (m : ((coefficients H).obj (GlobalCris.structureCrystal H)).obj (op T')) :
    ble347_unitValue T (((coefficients H).obj (GlobalCris.structureCrystal H)).map f.op m) =
      f.ring (ble347_unitValue T' m) :=
  PresheafOfModules.naturality_apply (eqToHom (coefficients_structureCrystal H)) f.op m

private def ble347_unitAtChart (c : Chart H) [Algebra.FiniteType c.A c.base.R] (T : Cris c.base) :
    (fixedCrystal (GlobalCris.structureCrystal H) c).value T ≃ₗ[T.B] T.B := ble347_unitValue (Object.mk c T)

/-- The two first-order restrictions of the unit coincide. The Leibniz
rule then computes the crystalline connection on every scalar multiple. -/
private theorem ble347_unitConnection (c : Chart H) [Algebra.FiniteType c.A c.base.R] (T : Cris c.base)
    (m : (fixedCrystal (GlobalCris.structureCrystal H) c).value T) :
    let v := ble347_unitAtChart c T
    let F := fixedCrystal (GlobalCris.structureCrystal H) c
    F.connection T m = v.symm 1 ⊗ₜ[T.B] T.d (v m) := by
  intro v F
  let one := v.symm 1
  have key : F.connection T one = 0 := by
    obtain ⟨p, _, h⟩ := T.firstOrder_sections
    obtain ⟨l, hl, _⟩ := h .left
    obtain ⟨r, hr, _⟩ := h .right
    obtain ⟨ι, hi, _, hc⟩ := (F.existsUnique_connection T).exists.choose_spec l r hl hr
    apply hi
    rw [map_zero]
    apply (hc one).trans
    apply sub_eq_zero.mpr
    apply (ble347_unitValue (Object.mk c T.firstOrder)).injective
    have lval := ble347_unitValue_map (c.fixed.map l.op) one
    have rval := ble347_unitValue_map (c.fixed.map r.op) one
    have eqOne : l.hom (v (v.symm 1)) = r.hom (v (v.symm 1)) := by
      rw [v.apply_symm_apply]
      exact l.hom.map_one.trans r.hom.map_one.symm
    exact lval.trans (eqOne.trans rval.symm)
  have hm : v m • one = m := by
    apply v.injective
    rw [v.map_smul, v.apply_symm_apply, smul_eq_mul, mul_one]
  calc
    _ = F.connection T (v m • one) := congrArg _ hm.symm
    _ = one ⊗ₜ[T.B] T.d (v m) := by rw [(F.connection T).leibniz, key, smul_zero, zero_add]

section
private theorem ble347_fiberOneIdeal {A : DividedPowerRing.{0}} {S : CrisBase A}
    [Algebra.FiniteType A S.R] (P : CrystalPresentation S) :
    (P.fiber 0).B.ideal = ⊥ := by
  let I := P.envelope.object.ideal
  have h : P.filtration.level 1 = I := by
    change ((1 : ℕ).factorial : P.envelope.object) • P.envelope.object.dividedPowers.pdFiltration 1 = I
    rw [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one]
  change I.map (Ideal.Quotient.mk (P.filtration.level 1)) = ⊥
  rw [Ideal.map_eq_bot_iff_le_ker, h]
  exact fun _ hmem ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hmem

private def ble347_regularValue [Smooth H.f] (c : EmbeddedChart (selfEmbedding H)) :
    ((coefficients H).obj (GlobalCris.structureCrystal H)).obj (op (c.level 0)) ≃+ Γ(H.X, c.U.1) :=
  (ble347_unitValue (c.level 0)).toAddEquiv.trans
    (AlgEquiv.ofBijective (c.P.fiber 0).augmentation
      ⟨(RingHom.injective_iff_ker_eq_bot _).mpr ((c.P.fiber 0).ker_eq.trans (ble347_fiberOneIdeal c.P)),
        (c.P.fiber 0).surjective⟩).toAddEquiv

private theorem ble347_regularFormMap {A : DividedPowerRing.{0}} {S : CrisBase A} [Algebra.FiniteType A S.R]
    (P : CrystalPresentation S) :
    ∃ g : (P.fiber 0).Omega →+ KaehlerDifferential A S.R,
      (∀ b, g ((P.fiber 0).d b) = KaehlerDifferential.D A S.R ((P.fiber 0).augmentation b)) ∧
      ∀ b x, g (b • x) = (P.fiber 0).augmentation b • g x := by
  let T := P.fiber 0
  let Ω := KaehlerDifferential A S.R
  let : Module T.B Ω := Module.compHom Ω T.augmentation.toRingHom
  let d : DividedPowerDerivation A T.B (algebraMap A T.B) Ω := {
    toFun := fun b ↦ KaehlerDifferential.D A S.R (T.augmentation b)
    map_add' := fun x y ↦ by rw [map_add, map_add]
    map_smul' := fun n x ↦ by rw [map_zsmul, map_zsmul]; rfl
    map_one_eq_zero' := by
      change KaehlerDifferential.D A S.R (T.augmentation 1) = 0
      rw [map_one, Derivation.map_one_eq_zero]
    leibniz' := fun x y ↦ by
      change KaehlerDifferential.D A S.R (T.augmentation (x*y)) = _
      rw [map_mul, Derivation.leibniz]; rfl
    map_ringHom' := fun a ↦ by
      change KaehlerDifferential.D A S.R (T.augmentation (algebraMap A T.B a)) = 0
      rw [T.augmentation.commutes, Derivation.map_algebraMap]
    map_dpow' := fun n hn x hx ↦ by
      have hx0 : x = 0 := Ideal.mem_bot.mp (ble347_fiberOneIdeal P ▸ hx)
      rw [hx0, T.B.dividedPowers.dpow_eval_zero hn.ne']
      change KaehlerDifferential.D A S.R (T.augmentation 0) = _ • KaehlerDifferential.D A S.R (T.augmentation 0)
      rw [map_zero, map_zero, smul_zero] }
  obtain ⟨g, hg, _⟩ := T.d_universal d
  exact ⟨g.toAddMonoidHom, hg, fun b x ↦ g.map_smul b x⟩
end
section

/-- Augmentation at precision one identifies the structure crystal and its
connection with the structure sheaf and the ordinary differential. -/
private theorem ble347_regularAssociation [Smooth H.f]
    (conn : ZariskiConnection (H := H) (SheafOfModules.unit H.X.ringCatSheaf))
    (hd : ∀ (c : Chart H) (m : c.base.R), conn.nabla c m =
      (1 : c.base.R) ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R m) :
    Nonempty (Association (GlobalCris.structureCrystal H) (SheafOfModules.unit H.X.ringCatSheaf) conn) := by
  let F := GlobalCris.structureCrystal H
  let M := SheafOfModules.unit H.X.ringCatSheaf
  refine ⟨{ value := ble347_regularValue, laws := ⟨?_, ?_, ?_⟩ }⟩
  · intro c b m
    let T := c.P.fiber 0
    let v := ble347_unitAtChart c.toChart T
    let n : (fixedCrystal F c.toChart).value T := m
    exact (congrArg T.augmentation (v.map_smul b n)).trans (map_mul T.augmentation b (v n))
  · intro c c' f m
    exact (congrArg (c.P.fiber 0).augmentation (ble347_unitValue_map f m)).trans (f.aug_comm _)
  · intro c
    let T := c.P.fiber 0
    let v := ble347_unitAtChart c.toChart T
    let M' := (fixedCrystal F c.toChart).value T
    obtain ⟨g, hgd, hgs⟩ := ble347_regularFormMap c.P
    let incl : KaehlerDifferential c.A c.base.R →+ c.sections M ⊗[c.base.R] KaehlerDifferential c.A c.base.R :=
      (TensorProduct.mk c.base.R (c.sections M) _ (1 : c.base.R)).toAddMonoidHom
    let e := incl.comp (g.comp ((TensorProduct.lid T.B T.Omega).toLinearMap.comp
      (v.toLinearMap.rTensor T.Omega)).toAddMonoidHom)
    have hgen (m : M') (b : T.B) : e (m ⊗ₜ[T.B] T.d b) =
        (show c.sections M from ble347_regularValue c m) ⊗ₜ[c.base.R]
          KaehlerDifferential.D c.A c.base.R (T.augmentation b) := by
      change incl (g ((TensorProduct.lid T.B T.Omega) ((v.toLinearMap.rTensor T.Omega) (m ⊗ₜ[T.B] T.d b)))) = _
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hgs, hgd]
      change (1 : c.base.R) ⊗ₜ[c.base.R] (T.augmentation (v m) • _) = (T.augmentation (v m)) ⊗ₜ[c.base.R] _
      rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    refine ⟨e, hgen, fun m ↦ ?_⟩
    refine Eq.trans ?_ (hd c.toChart (ble347_regularValue c m)).symm
    rw [ble347_unitConnection c.toChart T m, hgen]
    have hone : ble347_regularValue c (v.symm 1) = (1 : c.base.R) := by
      change T.augmentation (v (v.symm 1)) = 1
      rw [v.apply_symm_apply, map_one]
    exact congrArg (fun t : c.base.R ↦ t ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R (T.augmentation (v m))) hone
end

/-- The transitivity sequence has zero left term since the base is étale over ℤ. -/
private def ble347_diff (A R : Type) [CommRing A] [CommRing R] [Algebra A R]
    [Algebra.Etale ℤ A] : KaehlerDifferential ℤ R ≃ₗ[R] KaehlerDifferential A R :=
  LinearEquiv.ofBijective (KaehlerDifferential.map ℤ A R R)
    ⟨LinearMap.ker_eq_bot.mp (by
      rw [← KaehlerDifferential.range_mapBaseChange]
      exact LinearMap.range_eq_bot.mpr (Subsingleton.elim _ _)),
      KaehlerDifferential.map_surjective ℤ A R⟩

private def ble347_equiv {A A' R : Type} [CommRing A] [CommRing A'] [CommRing R]
    [Algebra A R] [Algebra A' R] [Algebra.Etale ℤ A] [Algebra.Etale ℤ A'] :
    KaehlerDifferential A R ≃ₗ[R] KaehlerDifferential A' R :=
  (ble347_diff A R).symm.trans (ble347_diff A' R)

private theorem ble347_equiv_D {A A' R : Type} [CommRing A] [CommRing A'] [CommRing R]
    [Algebra A R] [Algebra A' R] [Algebra.Etale ℤ A] [Algebra.Etale ℤ A'] (r : R) :
    ble347_equiv (A' := A') (KaehlerDifferential.D A R r) = KaehlerDifferential.D A' R r := by
  have hd (B : Type) [CommRing B] [Algebra B R] [Algebra.Etale ℤ B] :
      ble347_diff B R (KaehlerDifferential.D ℤ R r) = KaehlerDifferential.D B R r :=
    KaehlerDifferential.map_D ℤ B R R r
  rw [← hd A, ble347_equiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hd]

private def ble347_wedge {R M P : Type} [CommRing R] [AddCommGroup M] [AddCommGroup P]
    [Module R M] [Module R P] (k : ℕ) (e : M ≃ₗ[R] P) :
    (⋀[R]^k M) ≃ₗ[R] (⋀[R]^k P) :=
  LinearEquiv.ofBijective (exteriorPower.map k e.toLinearMap)
    ⟨exteriorPower.map_injective e.symm.toLinearMap e.symm_comp,
      exteriorPower.map_surjective e.surjective⟩

private theorem ble347_etale {S : Scheme.{0}} (h : Etale (specZIsTerminal.from S))
    (V : S.affineOpens) : Algebra.Etale ℤ Γ(S, V.1) := by
  have : IsOpenImmersion V.2.fromSpec := V.2.isOpenImmersion_fromSpec
  have h' : Etale (V.2.fromSpec ≫ specZIsTerminal.from S) := inferInstance
  rw [specZIsTerminal.hom_ext (V.2.fromSpec ≫ specZIsTerminal.from S)
    (Spec.map (CommRingCat.ofHom (algebraMap ℤ Γ(S, V.1)))),
    HasRingHomProperty.Spec_iff (P := @Etale)] at h'
  exact RingHom.etale_algebraMap.mp h'
end

section
open Limits Opposite Masullo.GlobalCris Masullo.Complete.UncompletedCrystalline
open scoped AlgebraicGeometry
variable (H : Situation.{0}) [IsAffine H.S.scheme]
local notation "Z" => integralSituation H.X
local notation "OU" => SheafOfModules.unit H.X.ringCatSheaf

/-- Keep the same open in the source and use the whole affine base. -/
private def ble347_chart (c : Chart Z) : Chart H :=
  ⟨⟨⊤, isAffineOpen_top _⟩, c.U, fun _ _ => trivial⟩

private theorem ble347_zEtale : Etale (specZIsTerminal.from (Spec (CommRingCat.of ℤ))) := by
  rw [specZIsTerminal.hom_ext (specZIsTerminal.from (Spec (CommRingCat.of ℤ)))
    (𝟙 (Spec (CommRingCat.of ℤ)))]
  infer_instance

private def ble347_one (he : Etale (specZIsTerminal.from H.S.scheme)) (c : Chart Z) :
    letI : Algebra (ble347_chart H c).A c.base.R := (ble347_chart H c).base.alg
    KaehlerDifferential (ble347_chart H c).A c.base.R ≃ₗ[c.base.R] KaehlerDifferential c.A c.base.R :=
  letI : Algebra (ble347_chart H c).A c.base.R := (ble347_chart H c).base.alg
  haveI : Algebra.Etale ℤ (ble347_chart H c).A := ble347_etale he (ble347_chart H c).V
  haveI : Algebra.Etale ℤ c.A := ble347_etale ble347_zEtale c.V
  ble347_equiv

private theorem ble347_D (he : Etale (specZIsTerminal.from H.S.scheme)) (c : Chart Z) (x : c.base.R) :
    ble347_one H he c (KaehlerDifferential.D (ble347_chart H c).A (ble347_chart H c).base.R x) =
      KaehlerDifferential.D c.A c.base.R x := by
  let : Algebra (ble347_chart H c).A c.base.R := (ble347_chart H c).base.alg
  have : Algebra.Etale ℤ (ble347_chart H c).A := ble347_etale he (ble347_chart H c).V
  have : Algebra.Etale ℤ c.A := ble347_etale ble347_zEtale c.V
  exact ble347_equiv_D (A := (ble347_chart H c).A) (A' := c.A) x

private def ble347_many (he : Etale (specZIsTerminal.from H.S.scheme)) (c : Chart Z) (k : ℕ) :
    (ble347_chart H c).forms OU k ≃+ c.forms OU k :=
  letI : Algebra (ble347_chart H c).A c.base.R := (ble347_chart H c).base.alg
  ((ble347_wedge k (ble347_one H he c)).lTensor (c.sections OU)).toAddEquiv

private theorem ble347_mono (he : Etale (specZIsTerminal.from H.S.scheme)) (c : Chart Z)
    (k : ℕ) (m : c.sections OU) (t : Fin k → c.base.R) :
    ble347_many H he c k ((ble347_chart H c).monomial OU m t) = c.monomial OU m t := by
  let : Algebra (ble347_chart H c).A c.base.R := (ble347_chart H c).base.alg
  let e := ble347_one H he c
  refine Eq.trans (TensorProduct.congr_tmul (LinearEquiv.refl c.base.R (c.sections OU))
    (ble347_wedge k e) m (exteriorPower.ιMulti c.base.R k
      (fun j => KaehlerDifferential.D (ble347_chart H c).A c.base.R (t j)))) ?_
  refine congrArg (fun w : ⋀[c.base.R]^k (KaehlerDifferential c.A c.base.R) => m ⊗ₜ[c.base.R] w) ?_
  refine (exteriorPower.map_apply_ιMulti (n := k) e.toLinearMap
    (fun j => KaehlerDifferential.D (ble347_chart H c).A c.base.R (t j))).trans ?_
  exact congrArg (exteriorPower.ιMulti c.base.R k) (funext fun i => ble347_D H he c (t i))

/-- The same sheaf complex computes both de Rham complexes. On monomials the
change of coefficients carries restrictions and the two regular connections to each other. -/
private theorem ble347_twist (he : Etale (specZIsTerminal.from H.S.scheme))
    {a : ZariskiConnection (H := H) OU} {b : ZariskiConnection (H := Z) OU}
    (ha : ∀ (c : Chart H) (m : c.base.R),
      a.nabla c m = (1 : c.base.R) ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R m)
    (hb : ∀ (c : Chart Z) (m : c.base.R),
      b.nabla c m = (1 : c.base.R) ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R m)
    (K : TwistedDeRham a) : ∃ L : TwistedDeRham b, L.complex = K.complex := by
  let T : TwistedDeRham.Data (H := Z) OU := ⟨K.complex,
    fun c k => (K.sections (ble347_chart H c) k).trans (ble347_many H he c k)⟩
  have hm (c : Chart Z) (k : ℕ) (m : c.sections OU) (t : Fin k → c.base.R) :
      (T.sections c k).symm (c.monomial OU m t) =
      (K.sections (ble347_chart H c) k).symm ((ble347_chart H c).monomial OU m t) :=
    congrArg (K.sections (ble347_chart H c) k).symm
      ((ble347_many H he c k).symm_apply_eq.mpr (ble347_mono H he c k m t).symm)
  refine ⟨⟨T, ⟨?_, ?_⟩⟩, rfl⟩
  · intro c d h _ k m t
    rw [hm]
    exact (congrArg (ble347_many H he c k)
      (K.laws.restrict (a := ble347_chart H c) (b := ble347_chart H d) h le_rfl k m t)).trans
        (ble347_mono H he c k _ _)
  · intro c k t
    let d := ble347_chart H c
    let : Algebra d.A c.base.R := d.base.alg
    obtain ⟨w, hw, hw'⟩ := K.laws.differential d k t
    let v := ((ble347_one H he c).lTensor (c.sections OU)).toAddEquiv
    let f := (ble347_many H he c (k+1)).toAddMonoidHom.comp (w.comp v.symm.toAddMonoidHom)
    have hf (m : c.sections OU) (x : c.base.R) :
        f (m ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R x) =
          c.monomial OU m (Fin.cons x t) := by
      have h : v.symm (m ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R x) =
          m ⊗ₜ[c.base.R] KaehlerDifferential.D d.A c.base.R x :=
        v.symm_apply_eq.mpr (congrArg (fun z => m ⊗ₜ[c.base.R] z) (ble347_D H he c x).symm)
      exact (congrArg (fun z => ble347_many H he c (k+1) (w z)) h).trans
        ((congrArg (ble347_many H he c (k+1)) (hw m x)).trans (ble347_mono H he c _ _ _))
    refine ⟨f, hf, fun m => ?_⟩
    rw [hm, hb c m]
    refine Eq.trans ?_ (hf (1 : c.base.R) m).symm
    have h := (hw' m).trans ((congrArg w (ha d m)).trans (hw (1 : d.base.R) m))
    exact (congrArg (ble347_many H he c (k+1)) h).trans
      (ble347_mono H he c (k+1) (1 : c.base.R) (Fin.cons m t))

end

section
open Limits Opposite Masullo.GlobalCris Masullo.Complete.UncompletedCrystalline
open scoped AlgebraicGeometry

/-- Use the common de Rham complex to transport finiteness to integral crystalline cohomology.
Only the morphism to the affine base has to be proper. -/
private theorem ble347_compare (H : Situation.{0}) [IsAffine H.S.scheme] [Smooth H.f]
    [IsProper H.f] [IsNoetherianRing Γ(H.S.scheme, ⊤)]
    (he : Etale (specZIsTerminal.from H.S.scheme))
    (hz : Smooth (integralSituation H.X).f) (j : ℤ) :
    ∃ _ : Module Γ(H.S.scheme, ⊤) ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{1} j).obj
      ((crystallineSections (integralSituation H.X)).obj
        (GlobalCris.structureCrystal (integralSituation H.X)))),
      Module.Finite Γ(H.S.scheme, ⊤) ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{1} j).obj
        ((crystallineSections (integralSituation H.X)).obj
          (GlobalCris.structureCrystal (integralSituation H.X)))) := by
  let M := SheafOfModules.unit H.X.ringCatSheaf
  have hM : M.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isQuasicoherent_unit
  obtain ⟨a, hi, hq, ha⟩ := regularConnection_exists H
  obtain ⟨K⟩ := twistedDeRham_exists (H := H) M hM a hi
  obtain ⟨F, ⟨e⟩⟩ := associatedCrystal_exists (H := H) M hM a hq hi
  obtain ⟨b, hi', hq', hb⟩ := regularConnection_exists (integralSituation H.X)
  obtain ⟨e'⟩ := ble347_regularAssociation b hb
  obtain ⟨L, hl⟩ := ble347_twist H he (a := a) (b := b) ha hb K
  obtain ⟨u⟩ := globalaffbase (H := H) M hM a hq hi F e K
  obtain ⟨v⟩ := globalaffbase (H := integralSituation H.X) M hM b hq' hi' _ e' L
  obtain ⟨act, -, hf⟩ := globalaffbase_finite (H := H) M hM
    (fun U => inferInstanceAs (Module.Finite Γ(H.X, U.1) Γ(H.X, U.1))) a hq hi F e j
  let i := (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{1} j).mapIso
    (v ≪≫ (zariskiSections H.X).mapIso (eqToIso hl) ≪≫ u.symm)
  let l := i.addCommGroupIsoToAddEquiv
  let : Module Γ(H.S.scheme, ⊤) ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{1} j).obj
      ((crystallineSections H).obj F)) := act
  have : Module.Finite Γ(H.S.scheme, ⊤) ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{1} j).obj
      ((crystallineSections H).obj F)) := hf
  let m := l.module Γ(H.S.scheme, ⊤)
  exact ⟨m, Module.Finite.equiv (l.linearEquiv Γ(H.S.scheme, ⊤)).symm⟩
end

section
open Masullo.GlobalCris Masullo.Complete.UncompletedCrystalline
open StacksDraft.DerivedCategoryHomology

private theorem ble347_transport {A B : Type} [CommRing A] [CommRing B]
    {M : Type} {P : Type 1} [AddCommGroup M] [AddCommGroup P]
    (r : A ≃+* B) (e : M ≃+ P) [Module A P] [Module.Finite A P] :
    ∃ _ : Module B M, Module.Finite B M := by
  let : Module B P := Module.compHom P r.symm.toRingHom
  let f : P →ₛₗ[r.toRingHom] P :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => congrArg (fun a : A => a • x) (r.symm_apply_apply a).symm }
  have : Module.Finite B P := Module.Finite.of_surjective f Function.surjective_id
  let m := e.module B
  exact ⟨m, Module.Finite.equiv (e.linearEquiv B).symm⟩

private theorem ble347_forget (Y : Scheme.{0}) (K : DerivedCategory (ModuleCat.{0} ℤ)) (i : ℤ)
    (e : lift.obj K ≅ DerivedCategory.Plus.ι.obj (crystallineModules Y)) :
    Nonempty (((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) i).obj K) ≃+
      ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{1} i).obj
        ((crystallineSections (integralSituation Y)).obj
          (GlobalCris.structureCrystal (integralSituation Y))))) := by
  let U := forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1}
  obtain ⟨v⟩ := crystallineModules_forget Y
  let u := (mapDerivedCategoryHomologyIso liftModules i).symm.app K ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{1} ℤ) i).mapIso e
  let l := U.mapIso u ≪≫
    (Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso U i).symm.app (crystallineModules Y) ≪≫
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{1} i).mapIso v
  exact ⟨AddEquiv.ulift.symm.trans l.addCommGroupIsoToAddEquiv⟩

private def ble347_situation {N : ℕ+} {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N))) :
    Situation.{0} where
  S := Crystalline.trivialDividedPowerScheme (Spec (CommRingCat.of B(N)))
  X := Y
  f := g
  extends_pd _ _ _ := extends_of_eq_bot _ (SheafOfModules.Submodule.bot_obj _ _) _

private theorem ble347_forms {N : ℕ+} {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N)))
    (hg : Smooth g) (hp : IsProper g) (i : ℤ)
    (K : DerivedCategory (ModuleCat.{0} ℤ))
    (e : lift.obj K ≅ DerivedCategory.Plus.ι.obj (crystallineModules Y)) :
    ∃ _ : Module B(N) ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) i).obj K),
      Module.Finite B(N) ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) i).obj K) := by
  let H := ble347_situation g
  let r : Γ(H.S.scheme, ⊤) ≃+* B(N) := (Scheme.ΓSpecIso (CommRingCat.of B(N))).commRingCatIsoToRingEquiv
  have : IsAffine H.S.scheme := inferInstanceAs (IsAffine (Spec (CommRingCat.of B(N))))
  have : Smooth H.f := hg
  have : IsProper H.f := hp
  have : IsNoetherianRing Γ(H.S.scheme, ⊤) := isNoetherianRing_of_ringEquiv B(N) r.symm
  have he : Etale (specZIsTerminal.from (Spec (CommRingCat.of B(N)))) := by
    rw [specZIsTerminal.hom_ext (specZIsTerminal.from (Spec (CommRingCat.of B(N))))
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ B(N))))]
    infer_instance
  obtain ⟨u⟩ := ble347_forget Y K i e
  obtain ⟨act, hf⟩ := ble347_compare H he (smoothSchemes_of_smooth g hg) i
  exact @ble347_transport _ _ _ _ _ _ _ _ r u act hf
end
end

/-! ### Lifting generators through the derived completion -/

section
open Masullo.ADII Masullo.ADII.Hab
open Masullo.Complete.CrystallineSite Masullo.Complete.UncompletedCrystalline
open Masullo.Complete.Globalisation Masullo.ADII.Scholze.Projectivity
open StacksDraft.DerivedCategoryHomology
attribute [local instance] HasDerivedCategory.standard
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

section
open PowerSeries

/-- Iterating the generation relation modulo X produces formal power series coefficients.
Uniqueness of solutions of the completion recurrence gives the equality in the module. -/
private theorem ble347_lift {R M : Type} [CommRing R] [AddCommGroup M] [Module R⟦X⟧ M]
    (hc : Function.Injective (fun a : ℕ → M => fun n => a n - (X : R⟦X⟧) • a (n+1)))
    {d : ℕ} (v : Fin d → M)
    (hd : ∀ x : M, ∃ (b : Fin d → R) (y : M), x - (X : R⟦X⟧) • y = ∑ j, C (b j) • v j) :
    Module.Finite R⟦X⟧ M := by
  choose b y hy using hd
  apply Module.finite_def.mpr
  refine Submodule.fg_iff_exists_fin_generating_family.mpr ⟨d, v, Submodule.eq_top_iff'.mpr ?_⟩
  intro x
  let a (n : ℕ) := y^[n] x
  let c (n : ℕ) (j : Fin d) := PowerSeries.mk fun k => b (a (n+k)) j
  have hcoeff (n : ℕ) (j : Fin d) : c n j - PowerSeries.X * c (n+1) j = C (b (a n) j) := by
    ext k
    cases k with
    | zero => simp only [c, map_sub, coeff_zero_X_mul, sub_zero, coeff_mk, Nat.add_zero, coeff_zero_C]
    | succ k =>
      simp only [c, map_sub, coeff_succ_X_mul, coeff_mk, Nat.succ_add, Nat.add_succ,
        sub_self, coeff_succ_C]
  have he : a = fun n => ∑ j, c n j • v j := by
    apply hc
    funext n
    dsimp only
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    simp only [← mul_smul, ← sub_smul, hcoeff]
    dsimp only [a]
    rw [Function.iterate_succ_apply']
    exact hy _
  exact (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨c 0, (congrFun he 0).symm⟩

/-- An additive map between ℤ[1/N]-modules is automatically linear. Lift a finite generating
family of its image when its kernel is contained in X times the source. -/
private theorem ble347_finite (N : ℕ+) {M P : Type} [AddCommGroup M] [Module D(N) M]
    [AddCommGroup P] [Module B(N) P] [Module.Finite B(N) P]
    (hc : Function.Injective (fun a : ℕ → M => fun n => a n - (X : D(N)) • a (n+1)))
    (f : M →+ P) (hk : ∀ x, f x = 0 → ∃ y, (X : D(N)) • y = x) :
    Module.Finite D(N) M := by
  let : Module B(N) M := Module.compHom M (C (R := B(N)))
  let q : M →ₗ[B(N)] P := {
    __ := f
    map_smul' := by
      intro r x
      obtain ⟨n, z, hz⟩ := IsLocalization.Away.surj (N : ℤ) r
      let a := algebraMap ℤ B(N) (N : ℤ) ^ n
      have hu : IsUnit a := (IsLocalization.Away.algebraMap_isUnit (S := B(N)) (N : ℤ)).pow n
      have ha (y : M) : f (a • y) = a • f y := by
        dsimp only [a]
        rw [← map_pow, eq_intCast, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
      have hz' : r * a = algebraMap ℤ B(N) z := hz
      refine hu.smul_left_cancel.mp ?_
      change a • f (r • x) = a • (r • f x)
      rw [← ha, ← mul_smul, ← mul_smul, mul_comm a r, hz', eq_intCast,
        Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul] }
  obtain ⟨d, w, hw⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (LinearMap.range q))
  choose v hv using fun j => (LinearMap.mem_range.mp (hw ▸
    (Submodule.subset_span (Set.mem_range_self (f := w) j) : w j ∈ Submodule.span B(N) (Set.range w)) :
    w j ∈ LinearMap.range q))
  refine ble347_lift hc v fun x => ?_
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun B(N)).mp
    (hw.symm ▸ (LinearMap.mem_range_self q x) : q x ∈ Submodule.span B(N) (Set.range w))
  have hz : q (x - ∑ j, b j • v j) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero]
    simp only [map_smul, hv, hb]
  obtain ⟨y, hy⟩ := hk (x - ∑ j, b j • v j) hz
  exact ⟨b, y, by rw [hy, sub_sub_cancel]; rfl⟩
end

section
variable {N : ℕ+} {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ)

private theorem ble347_h_action (x : cohomologyD g hg i) :
    (PowerSeries.X : D(N)) • x = (let y : cohomologyHabiro g hg i := x; H • y) := by
  have hx := habiroToD_smul g hg i H x
  have ht : habiroToD N H = PowerSeries.X := by
    rw [h, map_sub, map_one, map_sub, map_one, habiroToD_q, add_sub_cancel_left]
  rw [ht] at hx
  exact hx

private theorem ble347_special (K : DerivedCategory (ModuleCat.{0} Habiro)) :
    Nonempty (precision H K i 0 ≅ (ModuleCat.restrictScalars TaylorNerve.aug).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) i).obj (fibreAtOne.obj K))) := by
  let F := ModuleCat.restrictScalars.{0} TaylorNerve.aug
  obtain ⟨e⟩ := fibreAtOne_cone
  rw [precision, PrincipalTorsionTower.principalDerivedTensorSystem_obj, pow_one]
  exact ⟨(DerivedCategory.homologyFunctor (ModuleCat.{0} Habiro) i).mapIso
    ((e.app (DerivedCategory.Q.objPreimage K)).symm ≪≫
      F.mapDerivedCategory.mapIso (fibreAtOne.mapIso (DerivedCategory.Q.objObjPreimageIso K))) ≪≫
    (mapDerivedCategoryHomologyIso F i).app _⟩

/-- The exact sequence for the fibre gives a map to de Rham cohomology with kernel hHⁱ.
Derived completeness supplies injectivity of the recurrence used to lift generators. -/
private theorem ble347_finite_of_forms
    (R : IntegralModel (zariski (smoothScheme g hg)) (zariskiForms (smoothScheme g hg)))
    (hR : ∃ _ : Module B(N) ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) i).obj R.sections),
      Module.Finite B(N) ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) i).obj R.sections)) :
    Module.Finite D(N) (cohomologyD g hg i) := by
  let Z := smoothScheme g hg
  let K := DerivedCategory.Plus.ι.obj (completedSiteCohomology Z)
  obtain ⟨T⟩ := exists_threeValues Z
  obtain ⟨a⟩ := cohomology_iso_affineRule Z T.site
  obtain ⟨b, -⟩ := etale_deRham T.et R
  have hc := completedSiteCohomology_isCompletion Z
  let e := (@asIso _ _ _ _ _ (isIso_fibreAtOne_map _ hc.2)).symm ≪≫
    fibreAtOne.mapIso a ≪≫ fibreSiteEtale T ≪≫ b
  obtain ⟨p⟩ := ble347_special i K
  let u := p ≪≫ (ModuleCat.restrictScalars TaylorNerve.aug).mapIso
    ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) i).mapIso e)
  obtain ⟨m, hm⟩ := hR
  refine ble347_finite N (P := ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) i).obj R.sections))
    ?_ (toPrecision H K i 0 ≫ u.hom).hom.toAddMonoidHom ?_
  · intro a b hab
    apply recurrence_injective H K hc.1 i
    funext n
    have hn := congrFun hab n
    dsimp only at hn
    rw [ble347_h_action, ble347_h_action] at hn
    exact hn
  · intro x hx
    have hz : toPrecision H K i 0 x = 0 :=
      u.toLinearEquiv.injective (hx.trans (map_zero u.hom.hom).symm)
    obtain ⟨y, hy⟩ := (toPrecision_eq_zero_iff H K i 0 x).mp hz
    rw [pow_one] at hy
    exact ⟨y, (ble347_h_action g hg i y).trans hy⟩
end
end

section Cohomology

open Masullo.ADII Masullo.ADII.Hab Masullo.Complete.CrystallineSite
open Masullo.ADI.Scholze (shToBettiD shToBettiD_spec bettiCoh)

attribute [local instance] HasDerivedCategory.standard

variable {N : ℕ+} {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ)

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. For `Y` smooth and proper over `B` the complex
`C` is perfect over `D`, so each `Hⁱ(C)` is a finite module over the noetherian ring `D`. -/
theorem finite_cohomologyD (hp : IsProper g) : Module.Finite D(N) (cohomologyD g hg i) := by
  let Z := smoothScheme g hg
  obtain ⟨R⟩ := UncompletedCrystalline.exists_zariskiForms_model Z
  obtain ⟨T⟩ := Globalisation.exists_threeValues Z
  obtain ⟨e⟩ := (UncompletedCrystalline.crystallineComparison_values T R).2.2
  exact ble347_finite_of_forms g hg i R (ble347_forms g hg hp i R.sections e)

/-! ### The modules `Q_Y`, `V_Y`, `Q^f`, `E` -/

/-- Paper: Complete Theorem I.3.5.3.2 and §I.3.5.3, pp. 103–104. The `L`-module
`Q_Y = Hⁱ(C)[1/h]`, `L = D[1/h]`. -/
@[expose] def QY : Type := L(N) ⊗[D(N)] cohomologyD g hg i

instance instAddCommGroupQY : AddCommGroup (QY g hg i) :=
  inferInstanceAs (AddCommGroup (L(N) ⊗[D(N)] cohomologyD g hg i))

instance instModuleQY : Module L(N) (QY g hg i) :=
  inferInstanceAs (Module L(N) (L(N) ⊗[D(N)] cohomologyD g hg i))

instance instModuleDQY : Module D(N) (QY g hg i) :=
  inferInstanceAs (Module D(N) (L(N) ⊗[D(N)] cohomologyD g hg i))

instance instIsScalarTowerQY : IsScalarTower D(N) L(N) (QY g hg i) :=
  inferInstanceAs (IsScalarTower D(N) L(N) (L(N) ⊗[D(N)] cohomologyD g hg i))

/-- The map `Hⁱ(C) → Q_Y = Hⁱ(C)[1/h]`. -/
@[expose] def toQY : cohomologyD g hg i →ₗ[D(N)] QY g hg i :=
  TensorProduct.mk D(N) L(N) (cohomologyD g hg i) 1

/-- For every module `H` over `D`, the map `H → L ⊗_D H` is the localization at the powers of `h`. -/
private theorem sw327_41_isLocalizedModule_mk (N : ℕ+) (H : Type) [AddCommGroup H] [Module D(N) H] :
    IsLocalizedModule (Submonoid.powers (PowerSeries.X : D(N))) (TensorProduct.mk D(N) L(N) H 1) :=
  (isLocalizedModule_iff_isBaseChange (Submonoid.powers (PowerSeries.X : D(N))) L(N) _).mpr
    (TensorProduct.isBaseChange D(N) H L(N))

/-- Paper: Complete §I.3.5.3, p. 104. "`Q_Y = Hⁱ(C)[1/h]`": the map `Hⁱ(C) → Q_Y` is the
localization at the powers of `h`. -/
theorem isLocalizedModule_toQY :
    IsLocalizedModule (Submonoid.powers (PowerSeries.X : D(N))) (toQY g hg i) :=
  sw327_41_isLocalizedModule_mk N (cohomologyD g hg i)

/-- Paper: Complete Theorem I.3.5.3.2 and §I.3.5.3, pp. 103–104. The `L`-module
`V_Y = Hⁱ(Y(ℂ), ℤ) ⊗_ℤ L`, with `Hⁱ(Y(ℂ), ℤ)` the integral singular cohomology of the space of complex
points. -/
@[expose] def VY : Type := L(N) ⊗[ℤ] bettiCoh g i

instance instAddCommGroupVY : AddCommGroup (VY g i) :=
  inferInstanceAs (AddCommGroup (L(N) ⊗[ℤ] bettiCoh g i))

instance instModuleVY : Module L(N) (VY g i) :=
  inferInstanceAs (Module L(N) (L(N) ⊗[ℤ] bettiCoh g i))

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. `Q^f = Q_Y / (Q_Y)_tors`. -/
@[expose] def QYfree : Type := QY g hg i ⧸ Submodule.torsion L(N) (QY g hg i)

instance instAddCommGroupQYfree : AddCommGroup (QYfree g hg i) :=
  inferInstanceAs (AddCommGroup (QY g hg i ⧸ Submodule.torsion L(N) (QY g hg i)))

instance instModuleQYfree : Module L(N) (QYfree g hg i) :=
  inferInstanceAs (Module L(N) (QY g hg i ⧸ Submodule.torsion L(N) (QY g hg i)))

instance instModuleDQYfree : Module D(N) (QYfree g hg i) :=
  inferInstanceAs (Module D(N) (QY g hg i ⧸ Submodule.torsion L(N) (QY g hg i)))

instance instIsScalarTowerQYfree : IsScalarTower D(N) L(N) (QYfree g hg i) :=
  inferInstanceAs (IsScalarTower D(N) L(N) (QY g hg i ⧸ Submodule.torsion L(N) (QY g hg i)))

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. `E = Hⁱ(Y(ℂ), ℤ) ⊗ B` modulo its `B`-torsion. -/
@[expose] def bettiFree : Type :=
  (B(N) ⊗[ℤ] bettiCoh g i) ⧸ Submodule.torsion B(N) (B(N) ⊗[ℤ] bettiCoh g i)

instance instAddCommGroupBettiFree : AddCommGroup (bettiFree g i) :=
  inferInstanceAs (AddCommGroup
    ((B(N) ⊗[ℤ] bettiCoh g i) ⧸ Submodule.torsion B(N) (B(N) ⊗[ℤ] bettiCoh g i)))

instance instModuleBettiFree : Module B(N) (bettiFree g i) :=
  inferInstanceAs (Module B(N)
    ((B(N) ⊗[ℤ] bettiCoh g i) ⧸ Submodule.torsion B(N) (B(N) ⊗[ℤ] bettiCoh g i)))

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. `b = rank_B E`. -/
@[expose] def bettiRank : ℕ := Module.finrank B(N) (bettiFree g i)

/-! ### The lattice `Λ_q` -/

/-- The composite `Hⁱ(C) → Q_Y → Q^f`. -/
@[expose] def toQYfree : cohomologyD g hg i →ₗ[D(N)] QYfree g hg i :=
  (Submodule.mkQ (Submodule.torsion L(N) (QY g hg i))).restrictScalars D(N) ∘ₗ toQY g hg i

/-- Paper: Complete proof of Proposition I.3.5.3.3, p. 105. The image `M` of `Hⁱ(C)` in `Q^f`. -/
@[expose] def latticeImage : Submodule D(N) (QYfree g hg i) := LinearMap.range (toQYfree g hg i)

section LatticeHelpers

open PowerSeries

/-- A map out of the double dual of `M ⊆ Qf` extending the inclusion of `M` is unique, if one such map
is a localization at the powers of `X` and every element of `Qf` is carried into `M` by a power
of `X`. -/
private theorem sw327_41_dual_unique {B : Type} [CommRing B] {Qf : Type} [AddCommGroup Qf]
    [Module B⟦X⟧ Qf] (M : Submodule B⟦X⟧ Qf) [Module.Free B⟦X⟧ (Module.Dual B⟦X⟧ (Module.Dual B⟦X⟧ M))]
    (hM : ∀ q : Qf, ∃ k : ℕ, (X : B⟦X⟧) ^ k • q ∈ M)
    (j j' : Module.Dual B⟦X⟧ (Module.Dual B⟦X⟧ M) →ₗ[B⟦X⟧] Qf)
    (hloc : IsLocalizedModule (Submonoid.powers (X : B⟦X⟧)) j)
    (hj : ∀ m : M, j (Module.Dual.eval B⟦X⟧ M m) = m)
    (hj' : ∀ m : M, j' (Module.Dual.eval B⟦X⟧ M m) = m) : j' = j := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨k, hk⟩ := hM (j a)
  have h1 : j ((X : B⟦X⟧) ^ k • a) = j (Module.Dual.eval B⟦X⟧ M ⟨_, hk⟩) := by rw [hj, map_smul]
  obtain ⟨⟨_, l, rfl⟩, hl⟩ := hloc.exists_of_eq h1
  have h2 : (X : B⟦X⟧) ^ (l + k) • a = (X : B⟦X⟧) ^ l • Module.Dual.eval B⟦X⟧ M ⟨_, hk⟩ := by
    rw [pow_add, mul_smul]
    exact hl
  have h3 : (X : B⟦X⟧) ^ (l + k) • j' a = (X : B⟦X⟧) ^ (l + k) • j a := by
    rw [← map_smul, ← map_smul, h2, map_smul, map_smul, hj, hj']
  exact ((Module.End.isUnit_iff _).mp (hloc.map_units ⟨(X : B⟦X⟧) ^ (l + k), l + k, rfl⟩)).1 h3

/-- A localization at the powers of `X` is injective on a free module. -/
private theorem sw327_41_localization_injective {B : Type} [CommRing B] [IsDomain B] {F Qf : Type}
    [AddCommGroup F] [Module B⟦X⟧ F] [AddCommGroup Qf] [Module B⟦X⟧ Qf] (j : F →ₗ[B⟦X⟧] Qf)
    (hF : Module.Free B⟦X⟧ F) (hloc : IsLocalizedModule (Submonoid.powers (X : B⟦X⟧)) j) :
    Function.Injective j := fun a b hab => by
  obtain ⟨⟨_, l, rfl⟩, hl⟩ := hloc.exists_of_eq hab
  exact smul_right_injective F (pow_ne_zero l (X_ne_zero (R := B))) hl

/-- The inclusion of `M` into a finite free module `Λ` extends to the double dual of `M`. -/
private theorem sw327_41_dual_factor {R : Type} [CommRing R] {Qf : Type} [AddCommGroup Qf]
    [Module R Qf] (M Λ : Submodule R Qf) (_hfree : Module.Free R Λ) (_hfin : Module.Finite R Λ)
    (hle : M ≤ Λ) : ∃ k : Module.Dual R (Module.Dual R M) →ₗ[R] Λ,
      ∀ m : M, k (Module.Dual.eval R M m) = Submodule.inclusion hle m :=
  ⟨(Module.evalEquiv R Λ).symm.toLinearMap ∘ₗ (Submodule.inclusion hle).dualMap.dualMap, fun _ =>
    (Module.evalEquiv R Λ).symm_apply_eq.mpr rfl⟩

end LatticeHelpers

include hg in
/-- The hypotheses of `canonical_lattice` for `Hⁱ(C)`. -/
private theorem sw327_41_lattice (hp : IsProper g) :
    Module.Free D(N) (Module.Dual D(N) (Module.Dual D(N) (latticeImage g hg i))) ∧
      Module.Finite D(N) (Module.Dual D(N) (Module.Dual D(N) (latticeImage g hg i))) ∧
      Module.finrank D(N) (Module.Dual D(N) (Module.Dual D(N) (latticeImage g hg i))) =
        Module.finrank L(N) (QYfree g hg i) ∧
      ∃ j : Module.Dual D(N) (Module.Dual D(N) (latticeImage g hg i)) →ₗ[D(N)] QYfree g hg i,
        IsLocalizedModule (Submonoid.powers (PowerSeries.X : D(N))) j ∧
        ∀ m : latticeImage g hg i, j (Module.Dual.eval D(N) (latticeImage g hg i) m) = m :=
  haveI := finite_cohomologyD g hg i hp
  Masullo.ADII.Scholze.canonical_lattice N (cohomologyD g hg i) (QY g hg i) (toQY g hg i)
    (isLocalizedModule_toQY g hg i)

/-- Every element of `Q^f` is carried into the image `M` of `Hⁱ(C)` by a power of `h`. -/
theorem exists_pow_smul_mem_latticeImage (x : QYfree g hg i) :
    ∃ k : ℕ, (PowerSeries.X : D(N)) ^ k • x ∈ latticeImage g hg i := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (Submodule.torsion L(N) (QY g hg i)) x
  have := isLocalizedModule_toQY g hg i
  obtain ⟨⟨c, ⟨_, k, rfl⟩⟩, hc⟩ :=
    IsLocalizedModule.surj (Submonoid.powers (PowerSeries.X : D(N))) (toQY g hg i) y
  exact ⟨k, c, congrArg (Submodule.mkQ (Submodule.torsion L(N) (QY g hg i))) hc.symm⟩

/-- Paper: Complete proof of Proposition I.3.5.3.3, p. 105. "`Λ_q[1/h] = Q^f`, so `Λ_q` embeds as a
lattice in `Q^f`": there is exactly one `D`-linear map `M^∨∨ → Q^f`, duals over `D`, which restricts to
the inclusion on the image `M` of `Hⁱ(C)`. -/
theorem existsUnique_dualEmbedding (hp : IsProper g) :
    ∃! j : Module.Dual D(N) (Module.Dual D(N) (latticeImage g hg i)) →ₗ[D(N)] QYfree g hg i,
      ∀ m : latticeImage g hg i, j (Module.Dual.eval D(N) (latticeImage g hg i) m) = m := by
  obtain ⟨_, _, _, j, hloc, hj⟩ := sw327_41_lattice g hg i hp
  exact ⟨j, hj, fun j' hj' => sw327_41_dual_unique (latticeImage g hg i)
    (exists_pow_smul_mem_latticeImage g hg i) j j' hloc hj hj'⟩

/-- Paper: Complete proof of Proposition I.3.5.3.3, p. 105. The canonical map `M^∨∨ → Q^f`. -/
@[expose] def dualEmbedding (hp : IsProper g) :
    Module.Dual D(N) (Module.Dual D(N) (latticeImage g hg i)) →ₗ[D(N)] QYfree g hg i :=
  (existsUnique_dualEmbedding g hg i hp).exists.choose

/-- The canonical map `M^∨∨ → Q^f` restricts to the inclusion on `M`. -/
theorem dualEmbedding_eval (hp : IsProper g) (m : latticeImage g hg i) :
    dualEmbedding g hg i hp (Module.Dual.eval D(N) (latticeImage g hg i) m) = m :=
  (existsUnique_dualEmbedding g hg i hp).exists.choose_spec m

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. The canonical `D`-lattice `Λ_q ⊂ Q^f`: the double
dual `M^∨∨` over `D` of the image `M` of `Hⁱ(C)` in `Q^f`, embedded in `Q^f` by the unique map which
restricts to the inclusion on `M`. -/
@[expose] def LambdaQ (hp : IsProper g) : Submodule D(N) (QYfree g hg i) :=
  LinearMap.range (dualEmbedding g hg i hp)

/-! ### The Betti comparison and the ranks -/

section BettiComparison

open Masullo.Foundations in
private theorem comparison_negative (n : ℕ) :
    Nonempty (QY g hg (.negSucc n) ≃ₗ[L(N)] VY g (.negSucc n)) := by
  let Z := smoothScheme g hg
  have hz : Limits.IsZero (cohomologyHabiro g hg (.negSucc n)) :=
    (ChartSite.globalSections Habiro (topology Z)).isZero_rightDerivedPlus_of_neg
      (completedSheaf Z) (.negSucc n) (Int.negSucc_lt_zero n)
  have : Subsingleton (cohomologyD g hg (.negSucc n)) := ModuleCat.subsingleton_of_isZero hz
  have : Subsingleton (QY g hg (.negSucc n)) := inferInstanceAs
    (Subsingleton (L(N) ⊗[D(N)] cohomologyD g hg (.negSucc n)))
  have : Subsingleton (bettiCoh g (.negSucc n)) := inferInstanceAs (Subsingleton PUnit)
  have : Subsingleton (VY g (.negSucc n)) := inferInstanceAs
    (Subsingleton (L(N) ⊗[ℤ] bettiCoh g (.negSucc n)))
  exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. At a single prime away from
`N`, identify the localized crystalline cohomology after extension to `A_inf[1/μ]`
with integral étale cohomology over `ℂ_p` extended to the same ring. This is the
consequence of (I.3.5.3.5), BMS Theorem 14.3(iv) and Huber Theorem 3.7.2
before changing algebraically closed fields. -/
private theorem crystalline_etale_periods (hp : IsProper g) (n : ℕ)
    (p : Nat.Primes) [Fact p.val.Prime] (hpN : ¬ p.val ∣ N.val) :
    HasEtalePeriods g n (QY g hg n) p hpN := by
  sorry

include hg in
/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. The inverse limit over finite
coefficients identifies the étale group over `ℂ_p` with integral Betti cohomology
tensored with `ℤ_p`. This step uses proper base change, Artin comparison and the
finite cellular cochain calculation. -/
private theorem etale_betti_comparison (hp : IsProper g) (n : ℕ)
    (p : Nat.Primes) [Fact p.val.Prime] (_hpN : ¬ p.val ∣ N.val) :
    Nonempty (etaleCohomology p g n ≃ₗ[ℤ_[p.val]] (ℤ_[p.val] ⊗[ℤ] bettiCoh g n)) := by
  sorry

end BettiComparison

/-- Paper: Complete Theorem I.3.5.3.2, equation (I.3.5.3.4), p. 103. For `Y` smooth and proper over
`B = ℤ[1/N]` there is for each `i` an isomorphism of `L`-modules
`Hⁱ(C)[1/h] ≃ Hⁱ(Y(ℂ), ℤ) ⊗_ℤ L`. Here `C = RΓ(Cris_q(Y), Ô_{q,Y})` and the two sides are `QY` and
`VY`. It provides the points of the torsors of Proposition I.3.5.3.3. -/
theorem exists_comparison (hp : IsProper g) : Nonempty (QY g hg i ≃ₗ[L(N)] VY g i) := by
  cases i with
  | negSucc n => exact comparison_negative g hg n
  | ofNat n =>
    have := finite_cohomologyD g hg n hp
    have : Module.Finite L(N) (QY g hg n) :=
      inferInstanceAs (Module.Finite L(N) (L(N) ⊗[D(N)] cohomologyD g hg n))
    exact comparison_of_etale g n (QY g hg n) (crystalline_etale_periods g hg hp n)
      (etale_betti_comparison g hg hp n)

/-- The exact sequence `tors → M → M/tors` of `B`-modules shows that `L ⊗_B M` and `L ⊗_B (M/tors)`
have the same rank over `L`, when `B ⊆ L` are domains. -/
private theorem sw327_41_finrank_tensor {B L : Type} [CommRing B] [IsDomain B] [CommRing L]
    [IsDomain L] [Algebra B L] (hinj : Function.Injective (algebraMap B L)) (M : Type)
    [AddCommGroup M] [Module B M] [Module.Free B (M ⧸ Submodule.torsion B M)] :
    Module.finrank L (L ⊗[B] M) = Module.finrank B (M ⧸ Submodule.torsion B M) := by
  let p : L ⊗[B] M →ₗ[L] L ⊗[B] (M ⧸ Submodule.torsion B M) :=
    (Submodule.torsion B M).mkQ.baseChange L
  have hp : Function.Surjective p := by
    have := LinearMap.lTensor_surjective L (Submodule.mkQ_surjective (Submodule.torsion B M))
    exact this
  have hker : LinearMap.ker p ≤ Submodule.torsion L (L ⊗[B] M) := by
    intro x hx
    have hex := lTensor_exact L (LinearMap.exact_subtype_mkQ (Submodule.torsion B M))
      (Submodule.mkQ_surjective (Submodule.torsion B M))
    obtain ⟨y, rfl⟩ := (hex x).mp hx
    clear hx
    induction y using TensorProduct.inductionOn with
    | tmul l t =>
      obtain ⟨⟨b, hb⟩, hbt⟩ := t.2
      refine ⟨⟨algebraMap B L b, mem_nonZeroDivisors_of_ne_zero fun h0 =>
        nonZeroDivisors.ne_zero hb (hinj (h0.trans (map_zero _).symm))⟩, ?_⟩
      change algebraMap B L b • (l ⊗ₜ[B] (t : M)) = 0
      rw [algebraMap_smul, ← TensorProduct.tmul_smul]
      exact (congrArg (fun z => l ⊗ₜ[B] z) hbt).trans (TensorProduct.tmul_zero _ _)
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  rw [← Module.finrank_baseChange (R := L) (S := B), ← finrank_quotient_eq_of_le_torsion hker]
  exact (p.quotKerEquivOfSurjective hp).finrank_eq

/-- If `B` is a direct factor of `L` as a `B`-module and `L ⊗_B M` is finite over `L`, then `M` is
finite over `B`. -/
private theorem sw327_41_finite_descent {B L : Type} [CommRing B] [CommRing L] [Algebra B L]
    (r : L →ₗ[B] B) (hr : r 1 = 1) (M : Type) [AddCommGroup M] [Module B M]
    (hfin : Module.Finite L (L ⊗[B] M)) : Module.Finite B M := by
  have hspan : Submodule.span L (Set.range fun m : M => (1 : L) ⊗ₜ[B] m) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul l m =>
      have : l ⊗ₜ[B] m = l • ((1 : L) ⊗ₜ[B] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  have hfg : (Submodule.span L (Set.range fun m : M => (1 : L) ⊗ₜ[B] m)).FG := by
    rw [hspan]; exact hfin.fg_top
  obtain ⟨s, hs, hst⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  choose f hf using fun x : s => hs x.2
  let ρ : L ⊗[B] M →ₗ[B] M := TensorProduct.lift ((LinearMap.lsmul B M).comp r)
  have hρ : ∀ (l : L) (m : M), ρ (l ⊗ₜ[B] m) = r l • m := fun l m => rfl
  have key : ∀ z ∈ Submodule.span L (s : Set (L ⊗[B] M)), ∀ l : L,
      ρ (l • z) ∈ Submodule.span B (Set.range f) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      intro l
      have h1 : l • z = l ⊗ₜ[B] f ⟨z, hz⟩ := by
        have h2 : (1 : L) ⊗ₜ[B] f ⟨z, hz⟩ = z := hf ⟨z, hz⟩
        refine (congrArg (fun w => l • w) h2.symm).trans ?_
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h1, hρ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    | zero => intro l; rw [smul_zero, map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      intro l; rw [smul_add, map_add]; exact Submodule.add_mem _ (hx l) (hy l)
    | smul a x _ hx => intro l; rw [smul_smul]; exact hx (l * a)
  refine ⟨⟨(Set.finite_range f).toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset, Submodule.eq_top_iff']
  intro m
  have hm : (1 : L) ⊗ₜ[B] m ∈ Submodule.span L (s : Set (L ⊗[B] M)) := by
    rw [← hst, hspan]; exact Submodule.mem_top
  have := key _ hm 1
  rwa [one_smul, hρ, hr, one_smul] at this

/-- `ℤ[1/N]` is a principal ideal domain. -/
private theorem sw327_41_base_pid (N : ℕ+) : IsDomain B(N) ∧ IsPrincipalIdealRing B(N) := by
  refine ⟨IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors
    (Int.natCast_ne_zero.mpr N.ne_zero)), ⟨fun I => ?_⟩⟩
  rw [← IsLocalization.map_under (Submonoid.powers (N : ℤ)) B(N) I]
  exact (IsPrincipalIdealRing.principal _).map_ringHom _

/-- If `B` is a direct factor of `L` as a `B`-module and `L ⊗ H` is finite over `L`, then `B ⊗ H` is
finite over `B`. -/
private theorem sw327_41_finite_int {B L : Type} [CommRing B] [CommRing L] [Algebra B L]
    [mB : Module ℤ B] [@SMulCommClass ℤ B B mB.toSMul _] [mL : Module ℤ L] [@SMulCommClass ℤ L L mL.toSMul _]
    (r : L →ₗ[B] B) (hr : r 1 = 1) (H : Type) [AddCommGroup H] [mH : Module ℤ H]
    (hfin : Module.Finite L (L ⊗[ℤ] H)) : Module.Finite B (B ⊗[ℤ] H) := by
  obtain rfl : mB = AddCommGroup.toIntModule B := Subsingleton.elim _ _
  obtain rfl : mH = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  obtain rfl : mL = AddCommGroup.toIntModule L := Subsingleton.elim _ _
  exact sw327_41_finite_descent r hr (B ⊗[ℤ] H)
    (Module.Finite.equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ B L L H).symm)

/-- The rank of `L ⊗ H` over `L` is that of `B ⊗ H` modulo torsion over `B`. -/
private theorem sw327_41_finrank_int {B L : Type} [CommRing B] (hB : IsDomain B) [CommRing L]
    (hL : IsDomain L) [Algebra B L] [mB : Module ℤ B] [@SMulCommClass ℤ B B mB.toSMul _] [mL : Module ℤ L]
    [@SMulCommClass ℤ L L mL.toSMul _] (r : L →ₗ[B] B) (hr : r 1 = 1) (H : Type) [AddCommGroup H] [mH : Module ℤ H]
    (hfree : Module.Free B ((B ⊗[ℤ] H) ⧸ Submodule.torsion B (B ⊗[ℤ] H))) :
    Module.finrank L (L ⊗[ℤ] H) =
      Module.finrank B ((B ⊗[ℤ] H) ⧸ Submodule.torsion B (B ⊗[ℤ] H)) := by
  obtain rfl : mB = AddCommGroup.toIntModule B := Subsingleton.elim _ _
  obtain rfl : mH = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  obtain rfl : mL = AddCommGroup.toIntModule L := Subsingleton.elim _ _
  refine (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ B L L H).symm.finrank_eq.trans ?_
  refine sw327_41_finrank_tensor (fun a b hab => ?_) (B ⊗[ℤ] H)
  have h := congrArg r hab
  rwa [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
    hr, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h

/-- The constant coefficient `B⸨h⸩ → B` is a `B`-linear retraction of the inclusion of `B`. -/
private theorem sw327_41_coeffZero (B : Type) [CommRing B] :
    ∃ r : @LinearMap B B _ _ (RingHom.id B) (LaurentSeries B) B _ _ Algebra.toModule _, r 1 = 1 := by
  refine ⟨@LinearMap.mk B B _ _ (RingHom.id B) (LaurentSeries B) B _ _ Algebra.toModule _
    ⟨fun x => HahnSeries.coeff x 0, fun _ _ => rfl⟩ fun b x => ?_, ?_⟩
  · refine (congrArg (fun z : LaurentSeries B => z.coeff 0) (Algebra.smul_def b x)).trans ?_
    change (algebraMap B (LaurentSeries B) b * x).coeff 0 = b * x.coeff 0
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
    rfl
  · exact HahnSeries.coeff_one.trans (by simp only [ite_true])

include hg in
private theorem sw327_41_finite_betti (hp : IsProper g) :
    Module.Finite B(N) (B(N) ⊗[ℤ] bettiCoh g i) := by
  have h1 := finite_cohomologyD g hg i hp
  have h2 : Module.Finite L(N) (QY g hg i) :=
    inferInstanceAs (Module.Finite L(N) (L(N) ⊗[D(N)] cohomologyD g hg i))
  obtain ⟨e⟩ := exists_comparison g hg i hp
  obtain ⟨r, hr⟩ := sw327_41_coeffZero B(N)
  exact sw327_41_finite_int r hr (bettiCoh g i) (Module.Finite.equiv (M := QY g hg i) (N := VY g i) e)

include hg in
/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. `E` has a basis of `b = rank_B E` elements
over `B`. -/
theorem nonempty_basis_bettiFree (hp : IsProper g) :
    Nonempty (Module.Basis (Fin (bettiRank g i)) B(N) (bettiFree g i)) := by
  obtain ⟨_, _⟩ := sw327_41_base_pid N
  have _ := sw327_41_finite_betti g hg i hp
  have h1 : Module.Finite B(N) (bettiFree g i) := inferInstanceAs (Module.Finite B(N)
    ((B(N) ⊗[ℤ] bettiCoh g i) ⧸ Submodule.torsion B(N) (B(N) ⊗[ℤ] bettiCoh g i)))
  have h2 : Module.IsTorsionFree B(N) (bettiFree g i) := inferInstanceAs (Module.IsTorsionFree B(N)
    ((B(N) ⊗[ℤ] bettiCoh g i) ⧸ Submodule.torsion B(N) (B(N) ⊗[ℤ] bettiCoh g i)))
  have h3 : Module.Free B(N) (bettiFree g i) := Module.free_of_finite_type_torsion_free'
  exact ⟨Module.finBasis B(N) (bettiFree g i)⟩

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105. `rank_L Q^f = b = rank_B E`. -/
theorem finrank_QYfree (hp : IsProper g) :
    Module.finrank L(N) (QYfree g hg i) = bettiRank g i := by
  obtain ⟨_, _⟩ := sw327_41_base_pid N
  have _ := (Masullo.ADI.Scholze.bettiL_pid N).1
  obtain ⟨e⟩ := exists_comparison g hg i hp
  obtain ⟨e'⟩ := nonempty_basis_bettiFree g hg i hp
  have h1 : Module.finrank L(N) (QYfree g hg i) = Module.finrank L(N) (QY g hg i) :=
    finrank_quotient_eq_of_le_torsion le_rfl
  have h2 : Module.Free B(N) ((B(N) ⊗[ℤ] bettiCoh g i) ⧸
      Submodule.torsion B(N) (B(N) ⊗[ℤ] bettiCoh g i)) := Module.Free.of_basis e'
  obtain ⟨r, hr⟩ := sw327_41_coeffZero B(N)
  exact (h1.trans e.finrank_eq).trans (sw327_41_finrank_int ‹_› ‹_› r hr (bettiCoh g i) h2)

/-- Paper: Complete proof of Proposition I.3.5.3.3, p. 105. `Q^f` is free over the principal ideal
domain `L`, with a basis of `b` elements. -/
theorem nonempty_basis_QYfree (hp : IsProper g) :
    Nonempty (Module.Basis (Fin (bettiRank g i)) L(N) (QYfree g hg i)) := by
  obtain ⟨_, _⟩ := Masullo.ADI.Scholze.bettiL_pid N
  have _ := finite_cohomologyD g hg i hp
  have _ : Module.Finite L(N) (QY g hg i) :=
    inferInstanceAs (Module.Finite L(N) (L(N) ⊗[D(N)] cohomologyD g hg i))
  have h1 : Module.Finite L(N) (QYfree g hg i) :=
    inferInstanceAs (Module.Finite L(N) (QY g hg i ⧸ Submodule.torsion L(N) (QY g hg i)))
  have h2 : Module.IsTorsionFree L(N) (QYfree g hg i) :=
    inferInstanceAs (Module.IsTorsionFree L(N) (QY g hg i ⧸ Submodule.torsion L(N) (QY g hg i)))
  have h3 : Module.Free L(N) (QYfree g hg i) := Module.free_of_finite_type_torsion_free'
  exact ⟨Module.finBasisOfFinrankEq L(N) (QYfree g hg i) (finrank_QYfree g hg i hp)⟩

/-! ### Proposition I.3.5.3.3(1): the torsor of comparisons of the full modules -/

/-- Paper: Complete Proposition I.3.5.3.3(1), p. 104, first assertion. Let `Y` be smooth and proper over
`B = ℤ[1/N]`, `Q_Y = Hⁱ(C)[1/h]` and `V_Y = Hⁱ(Y(ℂ), ℤ) ⊗ L`. The comparisons of the full modules form
the functor `R ↦ Isom_{K_R}(Q_{Y,R}, V_{Y,R})` on `B`-algebras, the subscript `R` denoting extension from
`L` to `K_R = R⟦h⟧[1/h]`. It is a torsor under the group functor `R ↦ Aut_{K_R}(V_{Y,R})`, where an
automorphism `a` acts on a comparison `β` by `a · β = a ∘ β`. -/
theorem comparisons_isTorsorUnder (hp : IsProper g) :
    IsTorsorUnder (autFunctor.{u} N L(N) (VY g i)) (isomFunctor.{u} N L(N) L(N) (QY g hg i) (VY g i))
      fun _ a β => β ≪≫ₗ a :=
  sw327_41_isTorsor_aut N L(N) L(N) (QY g hg i) (VY g i) fun R =>
    (exists_comparison g hg i hp).map fun e => e.baseChange L(N) (loopRing N R) _ _

/-- Paper: Complete Proposition I.3.5.3.3(1), p. 104, second assertion. The torsor
`R ↦ Isom_{K_R}(Q_{Y,R}, V_{Y,R})` is trivialized by any comparison over `L`: there are comparisons
`β₀ : Q_Y ≃ V_Y` over `L`, and for every one of them the map
`Aut_{K_R}(V_{Y,R}) → Isom_{K_R}(Q_{Y,R}, V_{Y,R})`, `a ↦ a ∘ (β₀)_R`, is an isomorphism of functors of
`R` (`trivialization`) which carries left multiplication to the action on comparisons. -/
theorem comparisons_trivialized (hp : IsProper g) :
    Nonempty (QY g hg i ≃ₗ[L(N)] VY g i) ∧
      ∀ β₀ : QY g hg i ≃ₗ[L(N)] VY g i,
        IsIso (trivialization.{u} N β₀) ∧
        ∀ (R : CommAlgCat.{u} B(N)) (a b : (autFunctor.{u} N L(N) (VY g i)).obj R),
          (trivialization.{u} N β₀).app R (a * b) = (trivialization.{u} N β₀).app R b ≪≫ₗ a :=
  ⟨exists_comparison g hg i hp, fun β₀ => ⟨isIso_trivialization N β₀, fun _ _ _ => rfl⟩⟩

/-! ### Proposition I.3.5.3.3(2): the free parts and the canonical lattice -/

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105, first assertion. With `Q^f = Q_Y/(Q_Y)_tors`,
`E = Hⁱ(Y(ℂ), ℤ) ⊗ B` modulo its `B`-torsion and `b = rank_B E`, the functor of comparisons
`R ↦ Isom_{K_R}(Q^f_R, K_R ⊗_B E)` is, after choices of bases, a torsor under the loop group
`R ↦ GL_b(K_R)`. Both `E` and `Q^f` have bases of `b` elements, over `B` and `L`. For every basis `e` of `E`
the matrix `M` acts by composition with the automorphism of `K_R ⊗_B E` of matrix `M` in the basis `e`.
For every basis `f` of `Q^f` it acts by composition on the source with the inverse of the automorphism of
`Q^f_R` of matrix `M` in the basis `f`; this is the action by changes of frame of `Q^f`. -/
theorem freeComparisons_isTorsorUnder (hp : IsProper g) :
    Nonempty (Module.Basis (Fin (bettiRank g i)) B(N) (bettiFree g i)) ∧
    Nonempty (Module.Basis (Fin (bettiRank g i)) L(N) (QYfree g hg i)) ∧
    (∀ e : Module.Basis (Fin (bettiRank g i)) B(N) (bettiFree g i),
      IsTorsorUnder (loopGroup.{u} N (bettiRank g i))
        (isomFunctor.{u} N L(N) B(N) (QYfree g hg i) (bettiFree g i))
        fun R M β => β ≪≫ₗ frameAut e (loopRing N R) M) ∧
    ∀ f : Module.Basis (Fin (bettiRank g i)) L(N) (QYfree g hg i),
      IsTorsorUnder (loopGroup.{u} N (bettiRank g i))
        (isomFunctor.{u} N L(N) B(N) (QYfree g hg i) (bettiFree g i))
        fun R M β => (frameAut f (loopRing N R) M).symm ≪≫ₗ β := by
  obtain ⟨e⟩ := nonempty_basis_bettiFree g hg i hp
  obtain ⟨f⟩ := nonempty_basis_QYfree g hg i hp
  have hne : ∀ R : CommAlgCat.{u} B(N),
      Nonempty ((isomFunctor.{u} N L(N) B(N) (QYfree g hg i) (bettiFree g i)).obj R) := fun R =>
    ⟨(f.baseChange (loopRing N R)).equiv (e.baseChange (loopRing N R)) (Equiv.refl _)⟩
  exact ⟨⟨e⟩, ⟨f⟩, fun e => sw327_41_isTorsor_left N L(N) B(N) _ _ e hne,
    fun f => sw327_41_isTorsor_right N L(N) B(N) _ _ f hne⟩

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105, second assertion, with its proof. There is a
canonical `D`-lattice `Λ_q ⊂ Q^f`. Let `M` be the image of `Hⁱ(C)` in `Q^f`. Then `Λ_q = M^∨∨`, embedded by
the canonical map, and it is the least of the finite free `D`-submodules of `Q^f` containing `M`; so it
depends on no choice. It has rank `b = rank_B E` over `D`, and `Λ_q[1/h] = Q^f`. -/
theorem LambdaQ_isCanonicalLattice (hp : IsProper g) :
    Function.Injective (dualEmbedding g hg i hp) ∧
      IsLeast {Λ : Submodule D(N) (QYfree g hg i) |
        Module.Free D(N) Λ ∧ Module.Finite D(N) Λ ∧ latticeImage g hg i ≤ Λ} (LambdaQ g hg i hp) ∧
      Module.finrank D(N) (LambdaQ g hg i hp) = bettiRank g i ∧
      IsLocalizedModule (Submonoid.powers (PowerSeries.X : D(N))) (LambdaQ g hg i hp).subtype := by
  obtain ⟨_, _⟩ := sw327_41_base_pid N
  obtain ⟨hfree, hfin, hrank, j, hloc, hj⟩ := sw327_41_lattice g hg i hp
  obtain rfl : dualEmbedding g hg i hp = j :=
    sw327_41_dual_unique (latticeImage g hg i) (exists_pow_smul_mem_latticeImage g hg i) j _ hloc hj
      (dualEmbedding_eval g hg i hp)
  have hinj := sw327_41_localization_injective _ hfree hloc
  let ε := LinearEquiv.ofInjective (dualEmbedding g hg i hp) hinj
  refine ⟨hinj, ⟨⟨Module.Free.of_equiv ε, Module.Finite.equiv ε, fun m hm =>
    ⟨_, dualEmbedding_eval g hg i hp ⟨m, hm⟩⟩⟩, ?_⟩, ?_, ?_⟩
  · rintro Λ ⟨h1, h2, h3⟩
    obtain ⟨k, hk⟩ := sw327_41_dual_factor (latticeImage g hg i) Λ h1 h2 h3
    have h4 : Λ.subtype ∘ₗ k = dualEmbedding g hg i hp :=
      (existsUnique_dualEmbedding g hg i hp).unique (fun m => congrArg Subtype.val (hk m))
        (dualEmbedding_eval g hg i hp)
    rintro _ ⟨a, rfl⟩
    rw [← h4]
    exact (k a).2
  · rw [← finrank_QYfree g hg i hp, ← hrank]
    exact ε.finrank_eq.symm
  · have h1 : (LambdaQ g hg i hp).subtype = dualEmbedding g hg i hp ∘ₗ ε.symm.toLinearMap := by
      refine LinearMap.ext fun x => ?_
      exact (congrArg Subtype.val (ε.apply_symm_apply x)).symm
    rw [h1]
    exact IsLocalizedModule.of_linearEquiv_right (Submonoid.powers (PowerSeries.X : D(N)))
      (dualEmbedding g hg i hp) ε.symm

end Cohomology

/-! ### A non-degenerate instance -/

section Witness

open Masullo.ADI.Scholze (ellipticMap elliptic_geometry elliptic_betti)

/-- The free `B`-module `E` of the elliptic curve in degree `1` has rank `2`. -/
private theorem sw327_41_elliptic_rank : bettiRank ellipticMap 1 = 2 := by
  obtain ⟨_, _⟩ := sw327_41_base_pid 2
  obtain ⟨e⟩ := (elliptic_betti.1 1).2
  refine (finrank_quotient_eq_of_le_torsion le_rfl).trans ?_
  exact e.finrank_eq.trans (Module.finrank_fin_fun _)

/-- A module with a nonempty basis over `B⟦X⟧` is not divisible by `X`. -/
private theorem sw327_41_not_divisible {B F : Type} [CommRing B] [Nontrivial B] [AddCommGroup F]
    [Module (PowerSeries B) F] (b : Module.Basis (Fin 2) (PowerSeries B) F)
    (h : ∀ x : F, ∃ y : F, (PowerSeries.X : PowerSeries B) • y = x) : False := by
  obtain ⟨y, hy⟩ := h (b 0)
  have h1 := congrArg (fun z => PowerSeries.constantCoeff (b.repr z 0)) hy
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, PowerSeries.constantCoeff_X,
    zero_mul, Module.Basis.repr_self, Finsupp.single_eq_same, map_one] at h1
  exact zero_ne_one h1

/-- The group `GL₂` of a nonzero ring is nontrivial. -/
private theorem sw327_41_nontrivial_GL (K : Type*) [CommRing K] [Nontrivial K] :
    Nontrivial (Matrix.GeneralLinearGroup (Fin 2) K) := by
  refine ⟨⟨⟨!![1, 1; 0, 1], !![1, -1; 0, 1], ?_, ?_⟩, 1, fun h => ?_⟩⟩
  · simp only [Matrix.mul_fin_two, Matrix.one_fin_two, mul_one, mul_zero, zero_mul, add_zero,
      zero_add, one_mul, neg_add_cancel]
  · simp only [Matrix.mul_fin_two, Matrix.one_fin_two, mul_one, mul_zero, add_zero,
      zero_add, add_neg_cancel]
  · exact one_ne_zero (congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) K => M.1 0 1) h)

/-- Paper: Complete Proposition I.3.5.3.3, pp. 104–105, a non-degenerate instance: the elliptic curve
`y² = x³ − x` over `ℤ[1/2]` in degree `i = 1`. It is smooth and proper, `b = 2`, the comparisons of the
free parts over every nonzero `R` are not all equal, and `Λ_q` is neither `0` nor `Q^f`. -/
theorem elliptic_nondegenerate :
    ∃ (hs : Smooth ellipticMap) (hp : IsProper ellipticMap),
      bettiRank ellipticMap 1 = 2 ∧
      (∀ R : CommAlgCat.{u} B((2 : ℕ+)), Nontrivial R →
        Nontrivial ((isomFunctor.{u} 2 L((2 : ℕ+)) B((2 : ℕ+)) (QYfree ellipticMap hs 1)
          (bettiFree ellipticMap 1)).obj R)) ∧
      LambdaQ ellipticMap hs 1 hp ≠ ⊥ ∧ LambdaQ ellipticMap hs 1 hp ≠ ⊤ := by
  obtain ⟨hs, hp, -⟩ := elliptic_geometry
  have hb := sw327_41_elliptic_rank
  obtain ⟨⟨e⟩, -, htors, -⟩ := freeComparisons_isTorsorUnder.{u} ellipticMap hs 1 hp
  obtain ⟨-, ⟨⟨hfree, hfin, -⟩, -⟩, hrank, hloc⟩ := LambdaQ_isCanonicalLattice ellipticMap hs 1 hp
  obtain ⟨_, _⟩ := sw327_41_base_pid 2
  refine ⟨hs, hp, hb, fun R hR => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨β⟩ := (htors e).nonempty R
    have hK : Nontrivial (loopRing 2 R) := inferInstanceAs (Nontrivial (LaurentSeries R))
    have hG : Nontrivial ((loopGroup.{u} 2 (bettiRank ellipticMap 1)).obj R) := by
      rw [hb]
      exact sw327_41_nontrivial_GL (loopRing 2 R)
    obtain ⟨M, M', hM⟩ := hG
    exact ⟨_, _, fun h => hM (((htors e).existsUnique_act_eq R β _).unique h rfl)⟩
  · rw [h, finrank_bot, hb] at hrank
    exact absurd hrank (by decide)
  · refine sw327_41_not_divisible
      (Module.finBasisOfFinrankEq D((2 : ℕ+)) (LambdaQ ellipticMap hs 1 hp) (hrank.trans hb)) fun x => ?_
    obtain ⟨y, hy⟩ := ((Module.End.isUnit_iff _).mp
      (hloc.map_units ⟨(PowerSeries.X : D((2 : ℕ+))), 1, pow_one _⟩)).2 (x : QYfree ellipticMap hs 1)
    exact ⟨⟨y, h ▸ Submodule.mem_top⟩, Subtype.ext hy⟩

end Witness

end Masullo.Complete.BettiLattices
