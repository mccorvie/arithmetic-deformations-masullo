module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateDifferential_Completed

/-!
# The cochain Bockstein is the differential of forms

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17369–17384).
BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Construction 4.9.

Let `D` be an Adams diagonal of a smooth algebra `R` and let `d_p` be the normalized generator of
`J`. The oriented comparison `continuous D hD n` sends completed forms of degree `n` to the classes
of degree `n` of the quotient cochains. We prove `β (ω) = dω`, where `β` is the Bockstein given by
division by `d_p`. On `t dv₁ ∧ ⋯ ∧ dvₙ` this is a computation with cochains. Both sides are linear
over `C = B/J` and the classes are `p`-adically separated, so the equation holds for all completed
forms. No product on classes is transported from the product of forms.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateBockstein

open CategoryTheory HomologicalComplex HodgeTateForms HodgeTateCup
open Masullo.Foundations.PrismaticSite.ContinuousForms
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "r" => pullbackCoordinate G R p
local notation "P" => Ideal.span {(p.val : C)}
local notation "W" n:arg => AdicCompletion P (C ⊗[A₀] (⋀[R]^n (KaehlerDifferential A₀ R)))
local notation:max "β" n:arg =>
  fibreBockstein J D.algebras (algebraMap A B (N.d p)) (equation N p) (markedGenerator_regular D) n

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. On the algebraic forms `t dv₁ ∧ ⋯ ∧ dvₙ` of `R`
the Bockstein of the class of a form is the class of its differential `dt ∧ dv₁ ∧ ⋯ ∧ dvₙ`. -/
theorem bockstein_continuous_symbol (hD : D.IsAdamsDiagonal) (n : ℕ) (t : R) (v : Fin n → R) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    β n (continuous D hD n (AdicCompletion.of P _ (1 ⊗ₜ[A₀]
        (t • exteriorPower.ιMulti R n (fun i => KaehlerDifferential.D A₀ R (v i)))))) =
      continuous D hD (n + 1) (AdicCompletion.of P _ (1 ⊗ₜ[A₀]
        exteriorPower.ιMulti R (n + 1)
          (fun i => KaehlerDifferential.D A₀ R ((Fin.cons t v : Fin (n + 1) → R) i)))) := by
  let := (completedResidue G p).toAlgebra
  have h := HodgeTateCup.continuous_apply D hD (n + 1) 1 (Fin.cons t v)
  rw [one_smul, map_one, map_one] at h
  rw [HodgeTateCup.continuous_apply]
  refine (bockstein_weighted_symbol D n (r t) (r ∘ v)).trans (Eq.trans ?_ h.symm)
  refine congrArg (symbol D (n + 1)) (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · rfl

/-- The oriented comparison of completed forms with classes is bijective in every degree. -/
theorem continuous_bijective (hD : D.IsAdamsDiagonal) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    Function.Bijective (continuous D hD n) :=
  letI : Algebra A₀ C := (completedResidue G p).toAlgebra
  have he : (diagonalFibreHomologyIso D n).toLinearEquiv ∘ HodgeTateCup.comparison D hD n =
      continuous D hD n ∘ untwist R N p n := funext (comparison_untwist D hD n)
  (Function.Bijective.of_comp_iff _ (untwist R N p n).bijective).mp (he ▸
    (diagonalFibreHomologyIso D n).toLinearEquiv.bijective.comp
      (HodgeTateCup.comparison_bijective p D hD n))

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The equation `β (ω) = dω` for all algebraic
forms, that is for the forms of the uncompleted algebra `R`. -/
theorem bockstein_continuous_algebraic (hD : D.IsAdamsDiagonal) (n : ℕ)
    (x : ⋀[R]^n (KaehlerDifferential A₀ R)) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    β n (continuous D hD n (AdicCompletion.of P _ (1 ⊗ₜ[A₀] x))) =
      continuous D hD (n + 1) (AdicCompletion.of P _ (1 ⊗ₜ[A₀]
        KaehlerDifferential.deRhamDifferential (A := A₀) n x)) := by
  let := (completedResidue G p).toAlgebra
  let i (m : ℕ) : ⋀[R]^m (KaehlerDifferential A₀ R) →+ W m :=
    (AdicCompletion.of P _).toAddMonoidHom.comp (TensorProduct.mk A₀ C _ 1).toAddMonoidHom
  refine DFunLike.congr_fun (Masullo.Foundations.PrismaticSite.ContinuousForms.forms_ext
    (f := (β n).toAddMonoidHom.comp ((continuous D hD n).toAddMonoidHom.comp (i n)))
    (g := (continuous D hD (n + 1)).toAddMonoidHom.comp ((i (n + 1)).comp
      (KaehlerDifferential.deRhamDifferential (A := A₀) n).toAddMonoidHom)) n fun t v => ?_) x
  have h := KaehlerDifferential.deRhamDifferential_smul_ιMulti_D (A := A₀) n
    (Fin.cons t v : Fin (n + 1) → R)
  simp only [Fin.cons_zero, Fin.cons_succ] at h
  refine (bockstein_continuous_symbol D hD n t v).trans ?_
  exact congrArg (fun y => continuous D hD (n + 1) (AdicCompletion.of P _ (1 ⊗ₜ[A₀] y))) h.symm

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The equation `β (ω) = dω` for all continuous
forms, by `p`-adic continuity. -/
theorem bockstein_continuous (hD : D.IsAdamsDiagonal) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ w : W n, β n (continuous D hD n w) =
      continuous D hD (n + 1) (completedDifferential P R n w) := by
  let := (completedResidue G p).toAlgebra
  intro w
  have : IsHausdorff P (W (n + 1)) :=
    (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton (p.val : C))).toIsHausdorff
  let e := LinearEquiv.ofBijective _ (continuous_bijective D hD (n + 1))
  have h := completedTensor_ext (p.val : C)
    (e.symm.toLinearMap.comp ((β n).comp (continuous D hD n))) (completedDifferential P R n)
    fun y => (LinearEquiv.symm_apply_eq e).mpr
      ((bockstein_continuous_algebraic D hD n y).trans
        (congrArg (continuous D hD (n + 1)) (completedDifferential_tmul P R n 1 y).symm))
  exact (LinearEquiv.symm_apply_eq e).mp (LinearMap.congr_fun h w)

end Masullo.ADIV.PrimeComparison.HodgeTateBockstein
