module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateDifferential

/-!
# The structure section and the formula `df ↦ β (f)`

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17369–17384).

Functions on a formal étale chart are the sections of `Ω̂⁰`. The structure section `Ω̂⁰ ⟶ H⁰(K̄)` is
the Hodge–Tate isomorphism of degree zero with the empty twist. On an induced chart it is the
structure map of the marked Adams diagonal of any presentation. For a functional `λ` on `L_J = J/J²`
and `l ∈ L_J` we have `λ(l) β (s) = (ds ⊗ λ) ⊗ l`. If `λ` is dual to the class of `d_p` this reads
`β (s) = (ds ⊗ λ) ⊗ [d_p]`. The sign is positive for the connecting map of the conormal triangle.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateBockstein

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Opposite
open Masullo.Foundations.PrismaticSite Prismatic HodgeTateCup
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.HodgeTateChart
open scoped TensorProduct

universe u
attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G)

local notation "A₀" => A ⧸ G.I
local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)
local notation "Λ" n:arg => linePower (conormal (completedBP p N)) n
local notation "dual" => Module.Dual C (ModuleCat.carrier (ConormalData.L (adamsConormal p N)))

section Twists

/-- The empty tensor of dual factors. -/
@[expose] def emptyTensor : Λ (-((0 : ℕ) : ℤ)) := dualTensor G p 0 Fin.elim0

variable {p N} in
/-- A linear functional on the conormal line as a tensor with one factor. -/
@[expose] def functionalTensor (a : dual) : Λ (-((0 + 1 : ℕ) : ℤ)) := dualTensor G p 1 (fun _ => a)

/-- The empty tensor of dual factors, as a twist of `Ω̂⁰`. -/
@[expose] def emptyTwist : Λ (0 - ((0 : ℕ) : ℤ)) :=
  linePowerCast _ (zero_sub ((0 : ℕ) : ℤ)).symm (emptyTensor p N)

variable {p N} in
/-- A linear functional on the conormal line, as a twist of `Ω̂¹`. -/
@[expose] def dualTwist (a : dual) : Λ (0 - ((0 + 1 : ℕ) : ℤ)) :=
  linePowerCast _ (zero_sub ((0 + 1 : ℕ) : ℤ)).symm (functionalTensor a)

theorem adamsContract_dual (a : dual) (l : (adamsConormal p N).L) :
    adamsContract p N 0 (functionalTensor a) l = a l • emptyTensor p N :=
  (lineContract_dualTensor N p 0 (fun _ => a) l).trans
    (congrArg (fun v => (a l • (show Λ (-((0 : ℕ) : ℤ)) from dualTensor G p 0 v) :
      Λ (-((0 : ℕ) : ℤ)))) (Subsingleton.elim _ _))

/-- The contraction of the twist given by a functional is evaluation of the functional. -/
theorem twistContract_dual (a : dual) (l : (adamsConormal p N).L) :
    twistContract p N 0 (dualTwist a) l = a l • emptyTwist p N := by
  rw [twistContract_apply, dualTwist, linePowerCast_cancel _ (zero_sub ((0 + 1 : ℕ) : ℤ)).symm,
    adamsContract_dual, map_smul, emptyTwist]

/-- There is a functional dual to the class of `d_p`. -/
theorem exists_dualGenerator : ∃ a : dual, a (adamsGenerator p N) = 1 := by
  refine ⟨(HodgeTateForms.conormal N p).symm.toLinearMap, ?_⟩
  exact (congrArg (HodgeTateForms.conormal N p).symm (HodgeTateForms.conormal_one N p).symm).trans
    ((HodgeTateForms.conormal N p).symm_apply_apply 1)

end Twists

section Symbols

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (j : ℕ)

/-- The form `t dv₁ ∧ ⋯ ∧ dvⱼ` of functions on an affine étale chart, without completion, as an
element of the completed forms. -/
@[expose] def chartSymbol (U : X.AffineEtale) (t : chartRing f U) (v : Fin j → chartRing f U) :
    (adamsForms p N f j).obj (op U) :=
  letI := adamsAlgebra p N
  AdicCompletion.of (Ideal.span {(p.val : C)}) _ (1 ⊗ₜ[A₀]
    (t • exteriorPower.ιMulti (chartRing f U) j
      (fun i => KaehlerDifferential.D A₀ (chartRing f U) (v i))))

/-- The differential of `t dv₁ ∧ ⋯ ∧ dvⱼ` is `dt ∧ dv₁ ∧ ⋯ ∧ dvⱼ`. -/
theorem adamsDifferential_symbol (U : X.AffineEtale) (t : chartRing f U)
    (v : Fin j → chartRing f U) :
    adamsDifferential p N f j (op U) (chartSymbol p N f j U t v) =
      chartSymbol p N f (j + 1) U 1 (Fin.cons t v) := by
  let := adamsAlgebra p N
  refine (completedDifferential_symbol (Ideal.span {(p.val : C)}) (chartRing f U) j t v).trans ?_
  rw [chartSymbol, one_smul]
  rfl

end Symbols

section Structure

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

local notation "Y" => adamsOver p N f
local notation "Z" => adamsCharts p N f

/-- A function as a twisted form of degree zero, with the empty twist. -/
@[expose] def functionTwist : omegaHat Y 0 ⟶ twistedOmega Y 0 0 :=
  ⟨{ app V := ModuleCat.ofHom ((TensorProduct.mk C ((omegaHat Y 0).obj.obj V)
        (Λ (0 - ((0 : ℕ) : ℤ)))).flip (emptyTwist p N))
     naturality _ _ _ := rfl }⟩

theorem functionTwist_app (V : (FormalEt Y)ᵒᵖ) (s : (omegaHat Y 0).obj.obj V) :
    (functionTwist p N f).hom.app V s = s ⊗ₜ[C] emptyTwist p N := by rfl

variable [Smooth f]

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The structure section `𝒪 ⟶ H⁰(K̄)` on the formal
étale site of the Adams pullback, where `𝒪 = Ω̂⁰`. -/
@[expose] def structureSection : omegaHat Y 0 ⟶ adamsCohomologySheaf p N f 0 :=
  functionTwist p N f ≫ (adamsHodgeTateIso p N f 0).hom

theorem structureSection_app (V : (FormalEt Y)ᵒᵖ) (s : (omegaHat Y 0).obj.obj V) :
    (structureSection p N f).hom.app V s =
      (adamsHodgeTateIso p N f 0).hom.hom.app V (s ⊗ₜ[C] emptyTwist p N) := by rfl

variable {p N} in
/-- A function on the completed Adams pullback of an affine étale chart `U`, as a section on the
induced chart `U_p^(1)`. -/
@[expose] def chartFunction {U : X.AffineEtale} (M : Presentation N p (chartRing f U))
    (y : adamsPullback G (chartRing f U) p) : (omegaHat Y 0).obj.obj (op ((Z).obj U)) :=
  adamsSections p N f 0 U (functionForm M y)

omit [Smooth f] in
/-- The functions of `U` itself are the algebraic forms of degree zero. -/
theorem chartFunction_coordinate {U : X.AffineEtale} (M : Presentation N p (chartRing f U))
    (t : chartRing f U) : chartFunction f M (pullbackCoordinate G (chartRing f U) p t) =
      adamsSections p N f 0 U (chartSymbol p N f 0 U t Fin.elim0) := by
  let := adamsAlgebra p N
  have h : (exteriorPower.zeroEquiv (chartRing f U) (KaehlerDifferential A₀ (chartRing f U))).symm t =
      t • exteriorPower.ιMulti (chartRing f U) 0
        (fun i : Fin 0 => KaehlerDifferential.D A₀ (chartRing f U) (Fin.elim0 i)) := by
    rw [LinearEquiv.symm_apply_eq, map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
  exact congrArg (adamsSections p N f 0 U) ((functionForm_coordinate M t).trans
    (congrArg (fun x => AdicCompletion.of (Ideal.span {(p.val : C)}) _ ((1 : C) ⊗ₜ[A₀] x)) h))

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. On an induced chart the structure section is the
structure map of the marked Adams diagonal of any presentation, for all completed functions. -/
theorem structureSection_chart
    (M : (U : X.AffineEtaleᵒᵖ) → Presentation N p ((chartRings f).obj U)) (U : X.AffineEtale)
    (y : adamsPullback G (chartRing f U) p) :
    (structureSection p N f).hom.app (op ((Z).obj U)) (chartFunction f (M (op U)) y) =
      (adamsToCohomologySheaf p N f 0).app (op ((Z).obj U))
        ((chartClasses p N f (U := U) (M (op U)) 0).inv
          (ULift.up (HodgeTateForms.structureMap (M (op U)).D y))) := by
  let w : (adamsForms p N f 0).obj (op U) := functionForm (M (op U)) y
  have h := adamsHodgeTateIso_section p N f 0 M U (w ⊗ₜ[C] emptyTensor p N)
  rw [adamsTwistedSections_tmul] at h
  exact h.trans (congrArg (fun c => (adamsToCohomologySheaf p N f 0).app (op ((Z).obj U))
    ((chartClasses p N f (U := U) (M (op U)) 0).inv (ULift.up c)))
      (iso_functionForm (M (op U)) y Fin.elim0))

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The Bockstein of a function `s` on any formal
étale chart, contracted with a functional `a` on `L_J`: `a(l) β (s) = (ds ⊗ a) ⊗ l` for `l ∈ L_J`. -/
theorem bockstein_structureSection (V : (FormalEt Y)ᵒᵖ) (s : (omegaHat Y 0).obj.obj V) (a : dual)
    (l : (adamsConormal p N).L) :
    a l • (adamsSheafBockstein p N f 0).hom.app V ((structureSection p N f).hom.app V s) =
      ((adamsHodgeTateIso p N f 1).hom.hom.app V ((omegaD 0 Y).hom.app V s ⊗ₜ[C] dualTwist a) ⊗ₜ[C] l :
        (adamsCohomologySheaf p N f 1).obj.obj V ⊗[C] (adamsConormal p N).L) := by
  have h := adamsBockstein_contract p N f 0 V s (dualTwist a) l
  rw [twistContract_dual, TensorProduct.tmul_smul] at h
  refine Eq.trans ?_ h
  exact ((congrArg ((adamsSheafBockstein p N f 0).hom.app V)
    (((adamsHodgeTateIso p N f 0).hom.hom.app V).hom.map_smul (a l) _)).trans
      (((adamsSheafBockstein p N f 0).hom.app V).hom.map_smul (a l) _)).symm

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210, the printed formula `df ↦ β (f)`. If `a` is dual
to the class of `d_p` then `β (s) = (ds ⊗ a) ⊗ [d_p]` for every function `s` on every formal étale
chart. The sign is positive. -/
theorem bockstein_structureSection_generator (V : (FormalEt Y)ᵒᵖ) (s : (omegaHat Y 0).obj.obj V)
    (a : dual) (ha : a (adamsGenerator p N) = 1) :
    (adamsSheafBockstein p N f 0).hom.app V ((structureSection p N f).hom.app V s) =
      ((adamsHodgeTateIso p N f 1).hom.hom.app V ((omegaD 0 Y).hom.app V s ⊗ₜ[C] dualTwist a) ⊗ₜ[C]
        adamsGenerator p N :
          (adamsCohomologySheaf p N f 1).obj.obj V ⊗[C] (adamsConormal p N).L) := by
  have h := bockstein_structureSection p N f V s a (adamsGenerator p N)
  rw [ha] at h
  exact (one_smul C _).symm.trans h

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The equation on the algebraic generators of an
induced chart, in every degree: `β (t dv₁ ∧ ⋯ ∧ dvⱼ ⊗ μ(l)) = (dt ∧ dv₁ ∧ ⋯ ∧ dvⱼ ⊗ μ) ⊗ l` for
functions `t, v₁, …, vⱼ` of `U`, where `μ(l)` is the contraction. -/
theorem bockstein_chartSymbol (j : ℕ) (U : X.AffineEtale) (t : chartRing f U)
    (v : Fin j → chartRing f U) (μ : Λ (0 - ((j + 1 : ℕ) : ℤ))) (l : (adamsConormal p N).L) :
    (adamsSheafBockstein p N f j).hom.app (op ((Z).obj U))
        ((adamsHodgeTateIso p N f j).hom.hom.app (op ((Z).obj U))
          (adamsSections p N f j U (chartSymbol p N f j U t v) ⊗ₜ[C] twistContract p N j μ l)) =
      ((adamsHodgeTateIso p N f (j + 1)).hom.hom.app (op ((Z).obj U))
        (adamsSections p N f (j + 1) U (chartSymbol p N f (j + 1) U 1 (Fin.cons t v)) ⊗ₜ[C] μ) ⊗ₜ[C]
          l : (adamsCohomologySheaf p N f (j + 1)).obj.obj (op ((Z).obj U)) ⊗[C]
            (adamsConormal p N).L) := by
  have h := adamsBockstein_contract p N f j (op ((Z).obj U))
    (adamsSections p N f j U (chartSymbol p N f j U t v)) μ l
  rw [adamsSections_differential, adamsDifferential_symbol] at h
  exact h

end Structure

end Masullo.ADIV.PrimeComparison.HodgeTateBockstein
