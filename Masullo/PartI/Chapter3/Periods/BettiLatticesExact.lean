module

public import Masullo.PartI.Chapter3.QDeRham.CompletedCrisComparison
public import Masullo.PartI.Chapter3.Periods.BettiLatticesExact_Defs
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

section Cohomology

open Masullo.ADII Masullo.ADII.Hab Masullo.Complete.CrystallineSite
open Masullo.ADI.Scholze (shToBettiD shToBettiD_spec bettiCoh)

attribute [local instance] HasDerivedCategory.standard

variable {N : ℕ+} {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N))) (hg : Smooth g) (i : ℤ)

/-! ### The free quotients `Q^f`, `E` -/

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
  exact ProperBetaBMS57.crystalline_etale_periods_unconditional g hg hp n p hpN

include hg in
/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. The inverse limit over finite
coefficients identifies the étale group over `ℂ_p` with integral Betti cohomology
tensored with `ℤ_p`. This step uses proper base change, Artin comparison and the
finite cellular cochain calculation. -/
private theorem etale_betti_comparison (hp : IsProper g) (n : ℕ)
    (p : Nat.Primes) [Fact p.val.Prime] (_hpN : ¬ p.val ∣ N.val) :
    Nonempty (etaleCohomology p g n ≃ₗ[ℤ_[p.val]] (ℤ_[p.val] ⊗[ℤ] bettiCoh g n)) := by
  obtain ⟨e⟩ := EtaleComparison.Embeddings.nonempty p
  exact ⟨EtaleComparison.etaleBetti_unconditional e hg hp n⟩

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

/-- Paper: Complete Proposition I.3.5.3.3(2), p. 105 (TeX 8139, 8157–8172). Intrinsic form of the
canonical `D`-lattice `Λ_q = M^∨∨ ⊂ Q^f`, proved directly from `finite_cohomologyD` and
`canonical_lattice` independently of `exists_comparison`: `dualEmbedding` is injective, `Λ_q` is
the least finite free `D`-submodule of `Q^f` containing the image `M` of `Hⁱ(C)`, its rank over
`D` equals the intrinsic `L`-rank `finrank_L Q^f`, and `Λ_q[1/h] = Q^f`. -/
theorem lambda_intrinsic (hp : IsProper g) :
    Function.Injective (dualEmbedding g hg i hp) ∧
      IsLeast {Λ : Submodule D(N) (QYfree g hg i) |
        Module.Free D(N) Λ ∧ Module.Finite D(N) Λ ∧ latticeImage g hg i ≤ Λ} (LambdaQ g hg i hp) ∧
      Module.finrank D(N) (LambdaQ g hg i hp) = Module.finrank L(N) (QYfree g hg i) ∧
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
  · exact ε.finrank_eq.symm.trans hrank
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
