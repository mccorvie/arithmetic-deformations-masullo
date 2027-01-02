module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Adams

/-!
# The differential on completed base changes of forms

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17369–17384).

For ring maps `k → S` and `k → R` and `s ∈ S` the exterior differential of `R` over `k` extends to
the `s`-completion of `S ⊗[k] ⋀^j Ω_{R/k}`. On the charts induced from a scheme over `k` this is the
differential `omegaD` of the sheaves of continuous forms.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ContinuousForms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.ADIV.PrimeComparison.HodgeTateCup
open scoped TensorProduct

universe u

section Differential

variable {k S : Type u} [CommRing k] [CommRing S] [Algebra k S] (I : Ideal S)
  (R : Type u) [CommRing R] [Algebra k R] (j : ℕ)

local notation "F" X:arg n:arg => ⋀[X]^n (KaehlerDifferential k X)

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The exterior differential on the completed base
change of the relative `j`-forms of `R`. It is linear over `S`. -/
@[expose] def completedDifferential :
    AdicCompletion I (S ⊗[k] F R j) →ₗ[S] AdicCompletion I (S ⊗[k] F R (j + 1)) :=
  (AdicCompletion.map I ((KaehlerDifferential.deRhamDifferential (A := k) (B := R) j).baseChange
    S)).restrictScalars S

theorem completedDifferential_of (z : S ⊗[k] F R j) :
    completedDifferential I R j (AdicCompletion.of I _ z) = AdicCompletion.of I _
      ((KaehlerDifferential.deRhamDifferential (A := k) (B := R) j).baseChange S z) := by
  rw [completedDifferential, LinearMap.restrictScalars_apply, AdicCompletion.map_of]

theorem completedDifferential_tmul (c : S) (x : F R j) :
    completedDifferential I R j (AdicCompletion.of I _ (c ⊗ₜ[k] x)) =
      AdicCompletion.of I _ (c ⊗ₜ[k] KaehlerDifferential.deRhamDifferential (A := k) j x) := by
  rw [completedDifferential_of, LinearMap.baseChange_tmul]

/-- On `t dv₁ ∧ ⋯ ∧ dvⱼ` the value is `dt ∧ dv₁ ∧ ⋯ ∧ dvⱼ`, with no sign. -/
theorem completedDifferential_symbol (t : R) (v : Fin j → R) :
    completedDifferential I R j (AdicCompletion.of I _ (1 ⊗ₜ[k]
        (t • exteriorPower.ιMulti R j (fun i => KaehlerDifferential.D k R (v i))))) =
      AdicCompletion.of I _ (1 ⊗ₜ[k] exteriorPower.ιMulti R (j + 1)
        (fun i => KaehlerDifferential.D k R ((Fin.cons t v : Fin (j + 1) → R) i))) := by
  rw [completedDifferential_tmul]
  have h := KaehlerDifferential.deRhamDifferential_smul_ιMulti_D (A := k) j
    (Fin.cons t v : Fin (j + 1) → R)
  simp only [Fin.cons_zero, Fin.cons_succ] at h
  rw [h]

variable {R} in
/-- The differential commutes with the maps of completed forms given by algebra maps. -/
theorem completedDifferential_restrict {R' : Type u} [CommRing R'] [Algebra k R'] (ρ : R →ₐ[k] R')
    (s : S) (x : AdicCompletion (Ideal.span {s}) (S ⊗[k] F R j)) :
    completedDifferential (Ideal.span {s}) R' j (restrict ρ j _ x) =
      restrict ρ (j + 1) _ (completedDifferential (Ideal.span {s}) R j x) := by
  have : IsHausdorff (Ideal.span {s}) (AdicCompletion (Ideal.span {s}) (S ⊗[k] F R' (j + 1))) :=
    (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton s)).toIsHausdorff
  refine LinearMap.congr_fun (completedTensor_ext s
    ((completedDifferential (Ideal.span {s}) R' j).comp (restrict ρ j _))
    ((restrict ρ (j + 1) _).comp (completedDifferential (Ideal.span {s}) R j)) fun y => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, restrict_apply, completedDifferential_tmul,
    completedDifferential_tmul, restrict_apply, pullForms_differential]

end Differential

section Level

variable {k S R T : Type u} [CommRing k] [CommRing S] [CommRing R] [CommRing T] [Algebra k S]
  [Algebra k R] [Algebra k T] [Algebra S T] (j : ℕ)

/-- Pullback of forms along a change of base commutes with the exterior differential. -/
theorem changeForms_differential [IsScalarTower k S T] (ρ : R →ₐ[k] T)
    (x : ⋀[R]^j (KaehlerDifferential k R)) :
    changeForms S (j + 1) ρ (KaehlerDifferential.deRhamDifferential j x) =
      KaehlerDifferential.deRhamDifferential (A := S) j (changeForms S j ρ x) := by
  have h : ((changeForms S (j + 1) ρ).comp
        (KaehlerDifferential.deRhamDifferential (A := k) (B := R) j)).toAddMonoidHom =
      (KaehlerDifferential.deRhamDifferential (A := S) (B := T) j).toAddMonoidHom.comp
        (changeForms S j ρ).toAddMonoidHom := by
    apply ContinuousForms.forms_ext
    intro t v
    have a := KaehlerDifferential.deRhamDifferential_smul_ιMulti_D (A := k) j (Fin.cons t v)
    have b := KaehlerDifferential.deRhamDifferential_smul_ιMulti_D (A := S) j
      (fun i => ρ ((Fin.cons t v : Fin (j + 1) → R) i))
    simp only [Fin.cons_zero, Fin.cons_succ] at a b
    change changeForms S (j + 1) ρ (KaehlerDifferential.deRhamDifferential j _) =
      KaehlerDifferential.deRhamDifferential j (changeForms S j ρ _)
    rw [a, changeForms_smul, changeForms_ιMulti, changeForms_ιMulti, b]
  exact DFunLike.congr_fun h x

theorem levelComparison_differential (I : Ideal S) (x : S ⊗[k] ⋀[R]^j (KaehlerDifferential k R)) :
    levelComparison (k := k) I R (j + 1)
        ((KaehlerDifferential.deRhamDifferential (A := k) j).baseChange S x) =
      KaehlerDifferential.deRhamDifferential (A := S) j (levelComparison I R j x) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | tmul s x =>
    rw [LinearMap.baseChange_tmul, levelComparison_tmul, levelComparison_tmul, map_smul,
      changeForms_differential]

end Level

section Adams

open Masullo.ADIV Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.Prismatic

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (j : ℕ)

local notation "A₀" => A ⧸ G.I
local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => TauCeti.PrismCat.carrier Q ⧸ TauCeti.Prism.ideal (TauCeti.PrismCat.prism Q)
local notation "Ip" => Ideal.span {(p.val : C)}

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The differential on the completed base change
of the forms of an affine étale chart, along the Adams residue map. -/
@[expose] def adamsDifferential (U : X.AffineEtaleᵒᵖ) :
    (adamsForms p N f j).obj U →ₗ[C] (adamsForms p N f (j + 1)).obj U :=
  letI := adamsAlgebra p N
  completedDifferential Ip ((chartRings f).obj U) j

private theorem sections_differential_of (U : X.AffineEtale)
    (z : letI := adamsAlgebra p N
      C ⊗[A₀] (⋀[chartRing f U]^j (KaehlerDifferential A₀ (chartRing f U)))) :
    letI := adamsAlgebra p N
    (omegaD j (adamsOver p N f)).hom.app (op ((adamsCharts p N f).obj U))
        (adamsSections p N f j U (AdicCompletion.of Ip _ z)) =
      adamsSections p N f (j + 1) U
        (completedDifferential Ip (chartRing f U) j (AdicCompletion.of Ip _ z)) := by
  let := adamsAlgebra p N
  have := chartPoint_isIso f U
  let a := inducedPresentation (completedBP p N) (chartPoint f U)
  let V := (adamsCharts p N f).obj U
  apply (omegaHatEval (j + 1) V a).injective
  refine Subtype.ext (funext fun n => ?_)
  refine Eq.trans ?_ (congrArg (fun y => (omegaHatEval (j + 1) V a
    (adamsSections p N f (j + 1) U y)).val n)
      (completedDifferential_of Ip (chartRing f U) j z)).symm
  refine (omegaHatEval_differential j V a _ n).trans ?_
  refine Eq.trans ?_ (adamsSections_of p N f (j + 1) U _ n).symm
  refine Eq.trans ?_ (levelComparison_differential j _ z).symm
  exact congrArg (KaehlerDifferential.deRhamDifferential (A := C) j)
    (adamsSections_of p N f j U z n)

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. On the induced chart `U_p^(1)` the differential
of the sheaf `Ω̂^j` is the completed base change of the differential of the coordinate ring of `U`,
for every section. -/
theorem adamsSections_differential (U : X.AffineEtale) (z : (adamsForms p N f j).obj (op U)) :
    (omegaD j (adamsOver p N f)).hom.app (op ((adamsCharts p N f).obj U))
        (adamsSections p N f j U z) =
      adamsSections p N f (j + 1) U (adamsDifferential p N f j (op U) z) := by
  let := adamsAlgebra p N
  have : IsHausdorff Ip ((adamsForms p N f (j + 1)).obj (op U)) :=
    (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton (p.val : C))).toIsHausdorff
  let e := adamsSections p N f (j + 1) U
  let d := ((omegaD j (adamsOver p N f)).hom.app (op ((adamsCharts p N f).obj U))).hom
  have h := completedTensor_ext (p.val : C)
    (e.symm.toLinearMap.comp (d.comp (adamsSections p N f j U).toLinearMap))
    (completedDifferential Ip (chartRing f U) j) fun y =>
      (LinearEquiv.symm_apply_eq e).mpr (sections_differential_of p N f j U (1 ⊗ₜ[A₀] y))
  exact (LinearEquiv.symm_apply_eq e).mp (LinearMap.congr_fun h z)

end Adams

end Masullo.Foundations.PrismaticSite.ContinuousForms
