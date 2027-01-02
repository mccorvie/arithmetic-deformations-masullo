module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateDifferential_Twist

/-!
# The Bockstein of a function

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17369–17384), "Composing with the structure map from
`𝒪_Y` ... `df ↦ β (f)`".

Let `M` be a presentation of a smooth algebra `R`. The coordinate ring `R_p^(1)` of the completed
Adams pullback maps to the classes of degree zero by the structure map of the marked diagonal.
`functionForm` identifies a completed function with a completed form of degree zero; it is the only
`C`-linear map with `t ↦ 1 ⊗ t` on the functions `t` of `R`. The Bockstein of the structure section
of `y` is the class of `dy`, first for the functions of `R` and then for all completed functions.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateBockstein

open CategoryTheory HomologicalComplex HodgeTateForms HodgeTateCup
open Masullo.Foundations.PrismaticSite.ContinuousForms (completedDifferential
  completedDifferential_tmul)
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}

section Density

variable {p : Nat.Primes} {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "P" => Ideal.span {(p.val : C)}
local notation "Y" => adamsPullback G R p
local notation "r" => pullbackCoordinate G R p

/-- Linear maps from the completed functions to a `p`-adically separated module agree if they agree
on the functions of `R`. -/
theorem pullback_ext {T : Type u} [AddCommGroup T] [Module C T] [IsHausdorff P T]
    (g h : Y →ₗ[C] T) (H : ∀ t : R, g (r t) = h (r t)) : g = h := by
  let : Algebra A₀ C := (completedResidue G p).toAlgebra
  let S := C ⊗[A₀] R
  let α : S →ₐ[C] Y := Algebra.ofId S (AdicCompletion (Ideal.span {(p.val : S)}) S)
    |>.restrictScalars C
  have hα (x : S) : g (α x) = h (α x) := by
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | tmul c t =>
      have e : α (c ⊗ₜ[A₀] t) = c • r t := by
        have e' : (c ⊗ₜ[A₀] t : S) = c • ((1 : C) ⊗ₜ[A₀] t) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [e', map_smul]
        rfl
      rw [e, map_smul, map_smul, H]
  apply LinearMap.ext
  intro y
  apply (IsHausdorff.eq_iff_smodEq (I := P)).mpr
  intro n
  obtain ⟨a, z₀, hz⟩ := approximate (p.val : S) y n
  let z : Y := z₀
  have hz' : y = α a + (p.val : C) ^ n • z := by
    refine (sub_eq_iff_eq_add'.mp hz).trans (congrArg (α a + ·) ?_)
    have hp : (p.val : S) ^ n = algebraMap C S ((p.val : C) ^ n) := by
      rw [map_pow, map_natCast]
    refine (Algebra.smul_def _ z₀).trans (Eq.trans ?_ (Algebra.smul_def ((p.val : C) ^ n) z).symm)
    refine congrArg (· * z) (Eq.trans ?_ (α.commutes ((p.val : C) ^ n)))
    exact congrArg α hp
  rw [SModEq.sub_mem, hz', map_add, map_add, hα, map_smul, map_smul, add_sub_add_left_eq_sub,
    ← smul_sub]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _) trivial

end Density

section Functions

variable {N : Normalization G} {p : Nat.Primes} [Fact p.val.Prime] {R : CommAlgCat.{u} (A ⧸ G.I)}
  (M : Presentation N p R)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "P" => Ideal.span {(p.val : C)}
local notation "W" n:arg => AdicCompletion P (C ⊗[A₀] (⋀[R]^n (KaehlerDifferential A₀ R)))
local notation "Y" => adamsPullback G R p
local notation "r" => pullbackCoordinate G R p
local notation "dual" => Module.Dual C (Ideal.Cotangent J)
local notation "zeroForm" =>
  LinearEquiv.symm (exteriorPower.zeroEquiv R (KaehlerDifferential A₀ R))

private theorem zeroForm_eq (t : R) (v : Fin 0 → R) : zeroForm t =
    t • exteriorPower.ιMulti R 0 (fun i => KaehlerDifferential.D A₀ R (v i)) := by
  rw [LinearEquiv.symm_apply_eq, map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]

/-- The class of a function of `R` is its structure section. -/
theorem continuous_zeroForm (t : R) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    continuous M.D M.hD 0 (AdicCompletion.of P _ (1 ⊗ₜ[A₀] zeroForm t)) =
      structureMap M.D (r t) := by
  let := (completedResidue G p).toAlgebra
  rw [zeroForm_eq t Fin.elim0, HodgeTateCup.continuous_apply, symbol_apply, products_zero,
    ← structure_cup]
  exact cup_unit M.D 0 _

/-- The differential of a function of `R`, as a form of degree one. -/
theorem differential_zeroForm (t : R) :
    KaehlerDifferential.deRhamDifferential (A := A₀) 0 (zeroForm t) =
      exteriorPower.ιMulti R 1 (fun _ => KaehlerDifferential.D A₀ R t) := by
  rw [zeroForm_eq t Fin.elim0]
  refine (KaehlerDifferential.deRhamDifferential_smul_ιMulti_D (A := A₀) 0
    (Fin.cons t Fin.elim0 : Fin 1 → R)).trans ?_
  exact congrArg (exteriorPower.ιMulti R 1) (funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl)

/-- The completed form of degree zero of a completed function. -/
@[expose] def functionForm :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    Y ≃ₗ[C] W 0 :=
  letI : Algebra A₀ C := (completedResidue G p).toAlgebra
  (LinearEquiv.ofBijective _ (structureMap_bijective M.D M.hD)).trans
    (LinearEquiv.ofBijective _ (continuous_bijective M.D M.hD 0)).symm

theorem continuous_functionForm (y : Y) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    continuous M.D M.hD 0 (functionForm M y) = structureMap M.D y :=
  letI : Algebra A₀ C := (completedResidue G p).toAlgebra
  (LinearEquiv.ofBijective _ (continuous_bijective M.D M.hD 0)).apply_symm_apply _

/-- On the functions of `R` the map is `t ↦ 1 ⊗ t`. -/
theorem functionForm_coordinate (t : R) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    functionForm M (r t) = AdicCompletion.of P _ (1 ⊗ₜ[A₀] zeroForm t) := by
  let := (completedResidue G p).toAlgebra
  exact (continuous_bijective M.D M.hD 0).1
    ((continuous_functionForm M _).trans (continuous_zeroForm M t).symm)

/-- The identification of functions with forms of degree zero is determined by its values on the
functions of `R`. In particular it does not depend on the presentation. -/
theorem functionForm_unique :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ g : Y →ₗ[C] W 0, (∀ t : R, g (r t) = AdicCompletion.of P _ (1 ⊗ₜ[A₀] zeroForm t)) →
      g = (functionForm M).toLinearMap := by
  let := (completedResidue G p).toAlgebra
  intro g hg
  have : IsHausdorff P (W 0) :=
    (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton (p.val : C))).toIsHausdorff
  exact pullback_ext _ _ fun t => (hg t).trans (functionForm_coordinate M t).symm

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. In degree zero the Hodge–Tate comparison of the
presentation is the structure section `𝒪 → H⁰`, for all completed functions. The twist is the empty
tensor of dual factors. -/
theorem iso_functionForm (y : Y) (v : Fin 0 → dual) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    (M.iso 0).hom (functionForm M y ⊗ₜ[C] dualTensor G p 0 v) = structureMap M.D y := by
  let := (completedResidue G p).toAlgebra
  rw [iso_tmul, contractPower_apply, Fin.prod_univ_zero, one_smul, continuous_functionForm]

/-- The dual of the class of `d_p` is the twist of the one-form in the differential equation. -/
theorem lineRaise_empty (v : Fin 0 → dual) (l : dual)
    (hl : l ((J).toCotangent (generator N p)) = 1) :
    lineRaise N p 0 (dualTensor G p 0 v) = dualTensor G p 1 (fun _ => l) := by
  apply (contractPower N p 1).injective
  rw [contractPower_raise, contractPower_apply, contractPower_apply, Fin.prod_univ_zero,
    Fin.prod_univ_one, hl]

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The printed formula `β (f) = df` for a function
`f` of the uncompleted algebra `R`. The dual factor of `df` takes the value `1` on the class of the
generator `d_p` which orients `β`. -/
theorem bockstein_coordinate (t : R) (l : dual) (hl : l ((J).toCotangent (generator N p)) = 1) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    classBockstein M 0 (structureMap M.D (r t)) =
      (M.iso 1).hom (AdicCompletion.of P _ (1 ⊗ₜ[A₀]
        exteriorPower.ιMulti R 1 (fun _ => KaehlerDifferential.D A₀ R t)) ⊗ₜ[C]
          dualTensor G p 1 (fun _ => l)) := by
  let := (completedResidue G p).toAlgebra
  rw [← iso_functionForm M (r t) Fin.elim0, classBockstein_iso, lineRaise_empty _ l hl,
    functionForm_coordinate, completedDifferential_tmul, differential_zeroForm]

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The printed formula `β (f) = df` for every
function `f` on the completed Adams pullback of `Spec R`. -/
theorem bockstein_function (y : Y) (l : dual) (hl : l ((J).toCotangent (generator N p)) = 1) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    classBockstein M 0 (structureMap M.D y) =
      (M.iso 1).hom (completedDifferential P R 0 (functionForm M y) ⊗ₜ[C]
        dualTensor G p 1 (fun _ => l)) := by
  let := (completedResidue G p).toAlgebra
  rw [← iso_functionForm M y Fin.elim0, classBockstein_iso, lineRaise_empty _ l hl]

end Functions

end Masullo.ADIV.PrimeComparison.HodgeTateBockstein
