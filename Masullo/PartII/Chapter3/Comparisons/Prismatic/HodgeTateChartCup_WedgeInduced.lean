module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCup_Wedge

/-!
# The wedge product of continuous forms on induced charts

Complete, Theorem II.3.8.3.1, pp. 209–210, left side of (2:eq:p-ht-forms). On the chart `U_p^(1)`
induced by an affine étale chart `U = Spec R` of `X`, the wedge product of continuous forms is the
completed base change along `σ_p` of the wedge product of `⋀ Ω_{R/A₀}`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ContinuousForms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.ADIV Masullo.ADIV.PrimeComparison
open Masullo.ADIV.PrimeComparison.HodgeTateCup
open Masullo.ADIV.PrimeComparison.Prismatic
open Masullo.ADIV.PrimeComparison.HodgeTateChart (pairs pairing ofBilinear)
open scoped TensorProduct

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

local notation "A₀" => A ⧸ G.I
local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => TauCeti.PrismCat.carrier Q ⧸ TauCeti.Prism.ideal (TauCeti.PrismCat.prism Q)
local notation "Ip" => Ideal.span {(p.val : C)}

variable (U : X.AffineEtale) (i j : ℕ)

local notation "F" n:arg => ⋀[chartRing f U]^n (KaehlerDifferential A₀ (chartRing f U))

private theorem completed_ext {k S M M' T : Type u} [CommRing k] [CommRing S] [Algebra k S]
    [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M'] [AddCommGroup T] [Module S T]
    (s : S) [IsHausdorff (Ideal.span {s}) T]
    {b b' : AdicCompletion (Ideal.span {s}) (S ⊗[k] M) →ₗ[S]
      AdicCompletion (Ideal.span {s}) (S ⊗[k] M') →ₗ[S] T}
    (h : ∀ x y, b (AdicCompletion.of _ _ (1 ⊗ₜ[k] x)) (AdicCompletion.of _ _ (1 ⊗ₜ[k] y)) =
      b' (AdicCompletion.of _ _ (1 ⊗ₜ[k] x)) (AdicCompletion.of _ _ (1 ⊗ₜ[k] y))) : b = b' := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  have e (x : M) : b (AdicCompletion.of _ _ (1 ⊗ₜ[k] x)) = b' (AdicCompletion.of _ _ (1 ⊗ₜ[k] x)) :=
    completedTensor_ext s _ _ (h x)
  have e' : b.flip y = b'.flip y :=
    completedTensor_ext s _ _ fun x => LinearMap.congr_fun (e x) y
  exact LinearMap.congr_fun e' x

private theorem completed_product {k S M M' M'' : Type u} {T T' T'' : Type*} [CommRing k]
    [CommRing S] [Algebra k S] [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']
    [AddCommGroup M''] [Module k M''] [AddCommGroup T] [Module S T] [AddCommGroup T'] [Module S T']
    [AddCommGroup T''] [Module S T''] (s : S)
    (c : AdicCompletion (Ideal.span {s}) (S ⊗[k] M) ≃ₗ[S] T)
    (c' : AdicCompletion (Ideal.span {s}) (S ⊗[k] M') ≃ₗ[S] T')
    (c'' : AdicCompletion (Ideal.span {s}) (S ⊗[k] M'') ≃ₗ[S] T'') (b' : T →ₗ[S] T' →ₗ[S] T'')
    (b : AdicCompletion (Ideal.span {s}) (S ⊗[k] M) →ₗ[S]
      AdicCompletion (Ideal.span {s}) (S ⊗[k] M') →ₗ[S]
        AdicCompletion (Ideal.span {s}) (S ⊗[k] M''))
    (h : ∀ x y, c'' (b (AdicCompletion.of _ _ (1 ⊗ₜ[k] x)) (AdicCompletion.of _ _ (1 ⊗ₜ[k] y))) =
      b' (c (AdicCompletion.of _ _ (1 ⊗ₜ[k] x))) (c' (AdicCompletion.of _ _ (1 ⊗ₜ[k] y)))) (x y) :
    c'' (b x y) = b' (c x) (c' y) := by
  have e : b = (b'.compl₁₂ c.toLinearMap c'.toLinearMap).compr₂ c''.symm.toLinearMap :=
    completed_ext s fun x y => c''.injective ((h x y).trans (c''.apply_symm_apply _).symm)
  rw [e]
  exact c''.apply_symm_apply _

private theorem sections_exact (x : F i) (y : F j) :
    letI := adamsAlgebra p N
    adamsSections p N f (i + j) U
        (AdicCompletion.of Ip _ (1 ⊗ₜ[A₀] formsWedge A₀ (chartRing f U) i j x y)) =
      continuousWedge ((adamsCharts p N f).obj U).obj i j
        (adamsSections p N f i U (AdicCompletion.of Ip _ (1 ⊗ₜ[A₀] x)))
        (adamsSections p N f j U (AdicCompletion.of Ip _ (1 ⊗ₜ[A₀] y))) := by
  let := adamsAlgebra p N
  have := chartPoint_isIso f U
  have e (m : ℕ) (z : F m) (n : ℕ) :=
    (adamsSections_of p N f m U (1 ⊗ₜ[A₀] z) n).trans
      ((levelComparison_tmul (k := A₀) (Ip ^ (n + 1)) (chartRing f U) m 1 z).trans (one_smul _ _))
  refine (omegaHatEval (i + j) ((adamsCharts p N f).obj U)
    (inducedPresentation (completedBP p N) (chartPoint f U))).injective ?_
  refine Subtype.ext (funext fun n => ?_)
  refine (e (i + j) _ n).trans ?_
  refine (changeForms_wedge C _ x y).trans ?_
  refine Eq.trans ?_ (omegaHatEval_wedge ((adamsCharts p N f).obj U)
    (inducedPresentation (completedBP p N) (chartPoint f U)) _ _ n).symm
  exact congrArg₂ (fun a b => formsWedge C _ i j a b) (e i x n).symm (e j y n).symm

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. On an induced chart the wedge product of
continuous forms is the completed wedge product of the forms of the algebraic chart. -/
theorem adamsSections_wedge (x : (adamsForms p N f i).obj (op U))
    (y : (adamsForms p N f j).obj (op U)) :
    letI := adamsAlgebra p N
    adamsSections p N f (i + j) U (completedWedge A₀ (chartRing f U) (p.val : C) i j x y) =
      continuousWedge ((adamsCharts p N f).obj U).obj i j (adamsSections p N f i U x)
        (adamsSections p N f j U y) := by
  let := adamsAlgebra p N
  exact completed_product (k := A₀) (M := F i) (M' := F j) (M'' := F (i + j)) (p.val : C)
    (adamsSections p N f i U) (adamsSections p N f j U) (adamsSections p N f (i + j) U)
    (continuousWedge ((adamsCharts p N f).obj U).obj i j)
    (completedWedge A₀ (chartRing f U) (p.val : C) i j)
    (fun x y => (congrArg (adamsSections p N f (i + j) U)
      (completedWedge_apply A₀ (chartRing f U) (p.val : C) i j x y)).trans
        (sections_exact p N f U i j x y)) x y

end Masullo.Foundations.PrismaticSite.ContinuousForms
