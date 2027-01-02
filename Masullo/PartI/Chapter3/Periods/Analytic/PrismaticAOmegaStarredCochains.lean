module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredCoordinateTotal
import TauCeti.Topology.Algebra.Monoid

/-!
# The ordinary edge as a map of cochain complexes

Paper: Complete, I.3.5.3.1, p. 102. Use partial products to turn
homogeneous evaluation into an inhomogeneous continuous cochain.
The first face acts on coefficients, all later faces multiply entries.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred

open CategoryTheory TopRep PeriodChart Masullo.ADII Masullo.ADII.ToricPresentation
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "π" => ComplexShape.up ℕ
attribute [local instance] affineTensorSigns

variable {k G : Type} [CommRing k] [TopologicalSpace k] [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] {r : ℕ} (g : Fin r → G) (X : TopRep.{0} k G) (s : S →+* k)
  {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation r R)


variable {p : Nat.Primes} {M : Type} [CommRing M] [Algebra k M]
  [TopologicalSpace M] [IsTopologicalRing M]

namespace Coordinates

variable {g U} (z : Coordinates p U g M)

namespace Realization

variable {z X s} (D : Realization X s z)

local notation "H" n:max => (Fin n → G)
local notation "RES" => ModuleCat.restrictScalars s
local notation "K" => koszul (generatorDiff g X) (generatorDiff_commute g X)

/-- Inhomogeneous evaluation of a full Čech coefficient. -/
def cochain (n : ℕ) (x : (U.blocks n).coeff) : C(H n, X.V) where
  toFun t := D.e (z.val n (Fin.partialProd t) x)
  continuous_toFun := D.cont_e.comp ((D.cont n x).comp
    (continuous_pi fun j => Continuous.finPartialProd (fun i => continuous_apply i) j))

theorem cochain_apply (n : ℕ) (x : (U.blocks n).coeff) (t : H n) :
    D.cochain n x t = D.e (z.val n (Fin.partialProd t) x) := by rfl

private theorem first (n : ℕ) (x : (U.blocks n).coeff) (t : H (n+1)) :
    D.e (z.val (n+1) (Fin.partialProd t)
      (U.blockMap (SimplexCategory.δ 0).toOrderHom x)) =
      X.ρ (t 0) (D.cochain n x (Fin.tail t)) := by
  have h : Fin.partialProd t ∘ (SimplexCategory.δ (0 : Fin (n+2))).toOrderHom =
      fun i => t 0 * Fin.partialProd (Fin.tail t) i := by
    funext i
    change Fin.partialProd t ((0 : Fin (n+2)).succAbove i) = _
    rw [Fin.succAbove_zero]
    exact Fin.partialProd_succ' t i
  rw [z.val_block, h, D.cochain_apply, D.act, z.val_action]

private theorem later (n : ℕ) (x : (U.blocks n).coeff) (t : H (n+1)) (j : Fin (n+1)) :
    D.e (z.val (n+1) (Fin.partialProd t) (U.blockMap (SimplexCategory.δ j.succ).toOrderHom x)) =
      D.cochain n x (Fin.contractNth j (· * ·) t) := by
  rw [z.val_block, D.cochain_apply, Fin.partialProd_contractNth]
  rfl

local notation "CC" hx:max => TopRep.continuousInhomogeneousCochains X hx

theorem cochain_boundary (hX : Continuous fun v : G × X.V => X.ρ v.1 v.2)
    (n : ℕ) (x : U.cech.obj ⦋n⦌) (t : H (n+1)) :
    D.cochain (n+1) (cofaceSum U.cech n x) t =
      (show C(H (n+1), X.V) from ((CC hX).d n (n+1)).hom (D.cochain n x)) t := by
  refine Eq.trans ?_ (TopRep.continuousInhomogeneousCochains_d_apply hX n (D.cochain n x) t).symm
  let a : (U.cech.obj ⦋n+1⦌) →+ X.V :=
    D.e.toLinearMap.toAddMonoidHom.comp (z.val (n+1) (Fin.partialProd t)).toAddMonoidHom
  change a (cofaceSum U.cech n x) = _
  simp only [cofaceSum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul]
  refine congrArg₂ (· + ·) (D.first n x t) (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg ((-1 : ℤ) ^ (j.val+1) • ·) (D.later n x t j)

/-- The linear arrow on normalized terms with the actual restriction of scalars. -/
def normalizedAt (hX : Continuous fun v : G × X.V => X.ρ v.1 v.2)
    (n : ℕ) :
    (normalizedCochains U.cech).X n ⟶ (RES).obj ((CC hX).X n) :=
  ModuleCat.ofHom (X := (normalizedCochains U.cech).X n) (Y := (RES).obj ((CC hX).X n))
    (show (normalizedCochains U.cech).X n →ₗ[S] (RES).obj ((CC hX).X n) from
    { toFun := fun x => D.cochain n x.val
      map_add' := fun x y => ContinuousMap.ext fun t => by
        change D.cochain n (x.val+y.val) t = D.cochain n x.val t + D.cochain n y.val t
        erw [D.cochain_apply, map_add, map_add]
        rfl
      map_smul' := fun c x => ContinuousMap.ext fun t => by
        change D.cochain n (c • x.val) t = s c • D.cochain n x.val t
        erw [D.cochain_apply, D.cochain_apply, ← D.e.map_smul, Algebra.smul_def, map_mul,
          ← polynomial_C, z.val_C, D.scalar, Algebra.smul_def] })

/-- The full Čech-to-continuous arrow on normalized cochains. -/
def ordinary (hX : Continuous fun v : G × X.V => X.ρ v.1 v.2)
    : normalizedCochains U.cech ⟶ ((RES).mapHomologicalComplex π).obj (CC hX) :=
  CochainComplex.ofHom (D.normalizedAt hX) (fun n => by
    have hd : (normalizedCochains U.cech).d n (n+1) = ModuleCat.ofHom (normalizedStep U.cech n) := by
      simp only [normalizedCochains, CochainComplex.of_d]
    rw [hd]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact ContinuousMap.ext fun t => D.cochain_boundary hX n x.val t)

theorem ordinary_apply (hX : Continuous fun v : G × X.V => X.ρ v.1 v.2)
    (n : ℕ) (x : normalizedCoeff U.cech n) (t : H n) :
    (show C(H n, X.V) from (D.ordinary hX).f n x) t = D.e (z.val n (Fin.partialProd t) x.val) := by rfl

theorem ordinary_factor (hX : Continuous fun v : G × X.V => X.ρ v.1 v.2)
    :
    U.iota ≫ D.weighted.tuples.coefficients.evaluation.total =
      D.ordinary hX ≫ ((RES).mapHomologicalComplex π).map (continuousKoszulMap g X hX) := by
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact D.total_iota hX n x ((D.ordinary hX).f n x) (D.ordinary_apply hX n x)

end Realization
end Coordinates
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
