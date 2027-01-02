module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Adams
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Acyclic
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Cohomology
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Twist

/-!
# The Hodge–Tate terms of the projective line

Complete, §II.3.8.1, p. 206, and Proposition II.3.8.3.2, p. 210.

Let `P` be a bounded prism with residue ring `C` and conormal line `J/J²`, let `k → C` be a ring
map, and let `Y` be the `p`-completion of the base change to `C` of the projective line over `k`. We
state the cohomology of the formal étale site of `Y` in terms of the derived global sections which
form the second page of the Hodge–Tate spectral sequence:

* `H⁰(Y, Ω̂⁰) = C`, by constant functions;
* `H¹(Y, Ω̂¹) = C`, with generator the class of `dT / T`;
* `Hⁱ(Y, Ω̂^j) = 0` for every other pair of an integer `i` and a natural number `j`.

With the conormal twist of weight `n` the two groups are `(J/J²)ⁿ` and `(J/J²)^(n-1)`.

The coordinate is `T = X₁ / X₀`. The class of `dT / T` is that of the Čech cochain `c₀₁ = dT / T`
for the charts `X₀ ≠ 0` and `X₁ ≠ 0` in this order, with coboundary `x₁ - x₀`. Exchanging the
charts and the coordinates does not change the class, since it changes the sign of the cochain and
replaces `dT / T` by `dS / S = -dT / T`.

For the Adams pullback of the projective line over `A / I` the ring map is the Adams residue.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LineCohomology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
open Masullo.ADIV Masullo.Foundations.PrismaticSite
open Masullo.ADIV.PrimeComparison.HodgeTateCup Masullo.Foundations.PrismaticSite.HodgeTate
open Masullo.ADIV.PrimeComparison.Prismatic
open Masullo.Foundations.PrismaticSite.ContinuousForms

attribute [local instance] HasDerivedCategory.standard

universe u

section Global

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} (X : PadicFormalTarget P)

local notation "C" => P.obj.carrier ⧸ P.obj.prism.ideal

/-- The cohomology of a sheaf of modules on the formal étale site, as the cohomology of its derived
global sections. -/
@[expose] def globalCohomology (F : Sheaf (JEt X) (ModuleCat.{u + 1} C)) (i : ℤ) :
    ModuleCat.{u + 1} C :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) i).obj
    ((chartSections X C (FormalEt.whole X)).obj ((DerivedCategory.singleFunctor _ 0).obj F))

/-- In nonnegative degrees the cohomology is the classical derived functor of global sections. -/
def globalCohomologyIso (F : Sheaf (JEt X) (ModuleCat.{u + 1} C)) (n : ℕ) :
    globalCohomology X F n ≅ cohomologyAt (FormalEt.whole X) F n :=
  chartCohomologyIso C (FormalEt.whole X) F n

theorem globalCohomology_negative (F : Sheaf (JEt X) (ModuleCat.{u + 1} C)) (i : ℤ) (hi : i < 0) :
    IsZero (globalCohomology X F i) :=
  chartCohomology_negative C (FormalEt.whole X) F i hi

/-- Twisting a sheaf by a line twists its cohomology. -/
def globalCohomologyTwist (F : Sheaf (JEt X) (ModuleCat.{u + 1} C)) (L : ModuleCat.{u} C)
    [Module.Invertible C L] (n : ℕ) :
    globalCohomology X (tensorLine F L) n ≅ (tensorFunctor L).obj (globalCohomology X F n) :=
  globalCohomologyIso X (tensorLine F L) n ≪≫ tensorCohomology F L (FormalEt.whole X) n ≪≫
    (tensorFunctor L).mapIso (globalCohomologyIso X F n).symm

private theorem twist_zero (F : Sheaf (JEt X) (ModuleCat.{u + 1} C)) (L : ModuleCat.{u} C)
    [Module.Invertible C L] (i : ℤ) (h : IsZero (globalCohomology X F i)) :
    IsZero (globalCohomology X (tensorLine F L) i) := by
  rcases lt_or_ge i 0 with hi | hi
  · exact globalCohomology_negative X _ i hi
  · lift i to ℕ using hi
    have := tensorFunctor_isEquivalence L
    exact ((tensorFunctor L).map_isZero h).of_iso (globalCohomologyTwist X F L i)

private def twistFree (F : Sheaf (JEt X) (ModuleCat.{u + 1} C)) (L : ModuleCat.{u} C)
    [Module.Invertible C L] (n : ℕ) (e : C ≃ₗ[C] globalCohomology X F n) :
    L ≃ₗ[C] globalCohomology X (tensorLine F L) n :=
  ((TensorProduct.lid C L).symm.trans (TensorProduct.congr e (LinearEquiv.refl C L))).trans
    (globalCohomologyTwist X F L n).symm.toLinearEquiv

private theorem twistFree_apply (F : Sheaf (JEt X) (ModuleCat.{u + 1} C)) (L : ModuleCat.{u} C)
    [Module.Invertible C L] (n : ℕ) (e : C ≃ₗ[C] globalCohomology X F n) (l : L) :
    (globalCohomologyTwist X F L n).hom (twistFree X F L n e l) = e 1 ⊗ₜ[C] l :=
  ((globalCohomologyTwist X F L n).symm.toLinearEquiv.symm_apply_apply _).trans
    (congrArg (TensorProduct.congr e (LinearEquiv.refl C L)) (TensorProduct.lid_symm_apply l))

end Global

section Line

variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p)

local notation "C" => P.obj.carrier ⧸ P.obj.prism.ideal

variable (k : Type u) [CommRing k] [Algebra k (P.obj.carrier ⧸ P.obj.prism.ideal)]

local notation "Y" => completionOver P (projectiveLineMap k)

/-- Paper: Complete §II.3.8.1, p. 206. The identification `C = H⁰(Y, 𝒪)` for the formal projective
line, given by constant functions. -/
def lineFunctions : C ≃ₗ[C] globalCohomology Y (omegaHat Y 0) 0 :=
  (LinearEquiv.ofBijective (lineConstants P k) (lineConstants_bijective P k)).trans
    ((cohomologyAtZero (FormalEt.whole Y) (omegaHat Y 0)).toLinearEquiv.trans
      (globalCohomologyIso Y (omegaHat Y 0) 0).symm.toLinearEquiv)

theorem lineFunctions_apply (c : C) : (globalCohomologyIso Y (omegaHat Y 0) 0).hom
    (lineFunctions P k c) =
      (cohomologyAtZero (FormalEt.whole Y) (omegaHat Y 0)).hom (lineConstants P k c) :=
  (globalCohomologyIso Y (omegaHat Y 0) 0).symm.toLinearEquiv.symm_apply_apply _

/-- Paper: Complete §II.3.8.1, p. 206. The class of `dT / T` in `H¹(Y, Ω̂¹)`. -/
def logClass : globalCohomology Y (omegaHat Y 1) 1 :=
  (globalCohomologyIso Y (omegaHat Y 1) 1).inv (lineClass P k)

theorem logClass_eq : (globalCohomologyIso Y (omegaHat Y 1) 1).hom (logClass P k) =
    lineClass P k :=
  (globalCohomologyIso Y (omegaHat Y 1) 1).symm.toLinearEquiv.symm_apply_apply _

/-- Paper: Complete §II.3.8.1, p. 206. The identification `C = H¹(Y, Ω̂¹)` for the formal projective
line, which sends `1` to the class of `dT / T`. -/
def lineDifferentials : C ≃ₗ[C] globalCohomology Y (omegaHat Y 1) 1 :=
  (LinearEquiv.ofBijective _ (lineClass_bijective P k)).trans
    (globalCohomologyIso Y (omegaHat Y 1) 1).symm.toLinearEquiv

theorem lineDifferentials_apply (c : C) : lineDifferentials P k c = c • logClass P k :=
  (globalCohomologyIso Y (omegaHat Y 1) 1).symm.toLinearEquiv.map_smul c (lineClass P k)

/-- Paper: Complete §II.3.8.1, p. 206. Apart from `H⁰(𝒪)` and `H¹(Ω̂¹)`, the cohomology of
continuous forms on the formal projective line vanishes. -/
theorem lineCohomology_zero (i : ℤ) (j : ℕ) (h₀ : ¬(i = 0 ∧ j = 0)) (h₁ : ¬(i = 1 ∧ j = 1)) :
    IsZero (globalCohomology Y (omegaHat Y j) i) := by
  rcases lt_or_ge i 0 with hi | hi
  · exact globalCohomology_negative Y _ i hi
  lift i to ℕ using hi
  refine IsZero.of_iso ?_ (globalCohomologyIso Y (omegaHat Y j) i)
  match j, i with
  | 0, 0 => exact (h₀ ⟨rfl, rfl⟩).elim
  | 0, i + 1 => exact functions_higher_zero P k i
  | 1, 0 => exact (differentials_sections_zero P k).of_iso (cohomologyAtZero _ _).symm
  | 1, 1 => exact (h₁ ⟨rfl, rfl⟩).elim
  | 1, i + 2 => exact differentials_higher_zero P k i
  | j + 2, i => exact higher_forms_zero P k j i

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. In weight `n` the group `H⁰` of the twisted
functions on the formal projective line is `(J/J²)ⁿ`. -/
def lineTwistedFunctions (n : ℤ) :
    linePower (conormal P) n ≃ₗ[C] globalCohomology Y (twistedOmega Y 0 n) 0 :=
  (linePowerCast (conormal P) (sub_zero n).symm).trans
    (twistFree Y (omegaHat Y 0) (linePower (conormal P) (n - (0 : ℕ))) 0 (lineFunctions P k))

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. In weight `n` the group `H¹` of the twisted
one-forms on the formal projective line is `(J/J²)^(n-1)`, by multiplication with the class of
`dT / T`. -/
def lineTwistedDifferentials (n : ℤ) :
    linePower (conormal P) (n - 1) ≃ₗ[C] globalCohomology Y (twistedOmega Y 1 n) 1 :=
  twistFree Y (omegaHat Y 1) (linePower (conormal P) (n - (1 : ℕ))) 1 (lineDifferentials P k)

/-- Under the twist isomorphism the identification of `H¹` is `l ↦ [dT / T] ⊗ l`. -/
theorem lineTwistedDifferentials_apply (n : ℤ) (l : linePower (conormal P) (n - 1)) :
    (globalCohomologyTwist Y (omegaHat Y 1) (linePower (conormal P) (n - (1 : ℕ))) 1).hom
      (lineTwistedDifferentials P k n l) = logClass P k ⊗ₜ[C] l :=
  (twistFree_apply Y (omegaHat Y 1) (linePower (conormal P) (n - (1 : ℕ))) 1
    (lineDifferentials P k) l).trans (congrArg (· ⊗ₜ[C] l)
      ((lineDifferentials_apply P k 1).trans (one_smul C _)))

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. The remaining terms of the Hodge–Tate spectral
sequence of the formal projective line vanish in every weight. -/
theorem lineTwistedCohomology_zero (n i : ℤ) (j : ℕ) (h₀ : ¬(i = 0 ∧ j = 0))
    (h₁ : ¬(i = 1 ∧ j = 1)) : IsZero (globalCohomology Y (twistedOmega Y j n) i) :=
  twist_zero Y (omegaHat Y j) (linePower (conormal P) (n - j)) i
    (lineCohomology_zero P k i j h₀ h₁)

end Line

section Adams

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G)

local notation "𝐏" => completedBP p N
local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => TauCeti.PrismCat.carrier Q ⧸ TauCeti.Prism.ideal (TauCeti.PrismCat.prism Q)
local notation "Y" => adamsOver p N (projectiveLineMap (A ⧸ G.I))

/-- Paper: Complete §II.3.8.1, p. 206. `H⁰` of the structure sheaf of the Adams pullback of the
projective line over `A / I`. -/
def adamsLineFunctions : C ≃ₗ[C] globalCohomology Y (omegaHat Y 0) 0 :=
  letI := adamsAlgebra p N
  lineFunctions 𝐏 (A ⧸ G.I)

/-- Paper: Complete §II.3.8.1, p. 206. `H¹` of the one-forms on the Adams pullback of the projective
line over `A / I`, with generator the class of `dT / T`. -/
def adamsLineDifferentials : C ≃ₗ[C] globalCohomology Y (omegaHat Y 1) 1 :=
  letI := adamsAlgebra p N
  lineDifferentials 𝐏 (A ⧸ G.I)

theorem adamsLineDifferentials_apply (c : C) :
    letI := adamsAlgebra p N
    adamsLineDifferentials p N c = c • logClass 𝐏 (A ⧸ G.I) :=
  letI := adamsAlgebra p N
  lineDifferentials_apply 𝐏 (A ⧸ G.I) c

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. The term `H⁰` of degree zero of the Hodge–Tate
spectral sequence of the projective line over `A / I`, in weight `n`. -/
def adamsLineTwistedFunctions (n : ℤ) :
    linePower (conormal 𝐏) n ≃ₗ[C] globalCohomology Y (twistedOmega Y 0 n) 0 :=
  letI := adamsAlgebra p N
  lineTwistedFunctions 𝐏 (A ⧸ G.I) n

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. The term `H¹` of degree one of the Hodge–Tate
spectral sequence of the projective line over `A / I`, in weight `n`. -/
def adamsLineTwistedDifferentials (n : ℤ) :
    linePower (conormal 𝐏) (n - 1) ≃ₗ[C] globalCohomology Y (twistedOmega Y 1 n) 1 :=
  letI := adamsAlgebra p N
  lineTwistedDifferentials 𝐏 (A ⧸ G.I) n

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. All other terms of the Hodge–Tate spectral
sequence of the projective line over `A / I` vanish. -/
theorem adamsLineTwistedCohomology_zero (n i : ℤ) (j : ℕ) (h₀ : ¬(i = 0 ∧ j = 0))
    (h₁ : ¬(i = 1 ∧ j = 1)) : IsZero (globalCohomology Y (twistedOmega Y j n) i) :=
  letI := adamsAlgebra p N
  lineTwistedCohomology_zero 𝐏 (A ⧸ G.I) n i j h₀ h₁

/-- The isomorphism in weight `n` is multiplication with the class of `dT / T`. -/
theorem adamsLineTwistedDifferentials_apply (n : ℤ) (l : linePower (conormal 𝐏) (n - 1)) :
    letI := adamsAlgebra p N
    (globalCohomologyTwist Y (omegaHat Y 1) (linePower (conormal 𝐏) (n - (1 : ℕ))) 1).hom
        (adamsLineTwistedDifferentials p N n l) = logClass 𝐏 (A ⧸ G.I) ⊗ₜ[C] l :=
  letI := adamsAlgebra p N
  lineTwistedDifferentials_apply 𝐏 (A ⧸ G.I) n l

end Adams

end Masullo.ADIV.PrimeComparison.LineCohomology

namespace Masullo.ADIV.PrimeComparison.LineCohomology

section
universe u
open CategoryTheory
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ContinuousForms

attribute [local instance] HasDerivedCategory.standard
variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} (X : PadicFormalTarget P)
local notation "C₀" => P.obj.carrier ⧸ P.obj.prism.ideal

/-- Global sections are evaluated on the whole chart. -/
theorem globalCohomologyIso_def (F : Sheaf (JEt X) (ModuleCat.{u + 1} C₀)) (n : ℕ) :
    globalCohomologyIso X F n = chartCohomologyIso C₀ (FormalEt.whole X) F n := by
  rfl

/-- Tensor comparison before and after passage to classical cohomology. -/
theorem globalCohomologyTwist_def (F : Sheaf (JEt X) (ModuleCat.{u + 1} C₀))
    (L : ModuleCat.{u} C₀) [Module.Invertible C₀ L] (n : ℕ) :
    globalCohomologyTwist X F L n =
      globalCohomologyIso X (tensorLine F L) n ≪≫ tensorCohomology F L (FormalEt.whole X) n ≪≫
        (tensorFunctor L).mapIso (globalCohomologyIso X F n).symm := by
  rfl

end
end Masullo.ADIV.PrimeComparison.LineCohomology
