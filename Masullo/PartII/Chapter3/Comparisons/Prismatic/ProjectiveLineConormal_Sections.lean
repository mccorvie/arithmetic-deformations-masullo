module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateHypercohomology_Adams
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineConormal_Truncation
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate

/-!
# The second cohomology of the reduced Adams sections on the projective line

Complete, Theorem II.3.8.3.1 and Proposition II.3.8.3.2, pp. 209–210. Let `N` be a normalized global
prism over `A`, let `C = B / J` be the residue ring of its completion at `p`, and let `Y` be the Adams
pullback of the projective line over `A / I`. Let `K` be the Hodge–Tate complex of étale sheaves on
`Y`. We construct the isomorphism

`H²(RΓ(Y, K)) ≅ H¹(Y, Ω̂¹ ⊗ (J/J²)^{-1}) ≅ (J/J²)^{-1} = Hom_C(J/J², C)`.

The first map is the edge map of the two truncation triangles of `K`, for the sheaf identifications
`adamsHodgeTateIso` of Theorem II.3.8.3.1. The second is the inverse of `l ↦ [dT/T] ⊗ l`, with the
coordinate `T = X₁/X₀`, the charts `X₀ ≠ 0`, `X₁ ≠ 0` in this order and the coboundary `x₁ - x₀` of
`ProjectiveLineHodgeTate`. The second page of the Hodge–Tate spectral sequence is not used: its statement
`HasHodgeTateSequence` asserts only the existence of isomorphisms of the pages.
-/

public section
noncomputable section

namespace Masullo.ADIV.LineConormal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimeComparison
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.ADIV.PrimeComparison.HodgeTateChart Masullo.ADIV.PrimeComparison.LineCohomology
open Masullo.ADIV.PrimeComparison.Prismatic
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

universe u

section Dual

variable {R : Type u} [CommRing R] (L : ModuleCat.{u} R)

/-- Paper: Complete, §II.3.8.1, p. 206. The power `-1` of a line is its dual. -/
def powerNegOne : linePower L (-1) ≃ₗ[R] Module.Dual R L :=
  PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => Module.Dual R L) 0

theorem powerNegOne_symm (φ : Module.Dual R L) :
    (powerNegOne L).symm φ = PiTensorProduct.tprod R fun _ : Fin 1 => φ :=
  (LinearEquiv.symm_apply_eq _).mpr
    (PiTensorProduct.subsingletonEquiv_apply_tprod (R := R) (s := fun _ : Fin 1 => Module.Dual R L) 0
      fun _ => φ).symm

end Dual

section Edge

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} (Y : PadicFormalTarget P)

local notation "C" => P.obj.carrier ⧸ P.obj.prism.ideal

/-- Cohomology of isomorphic sheaves. -/
private def cohomologyCongr {F F' : Sheaf (JEt Y) (ModuleCat.{u + 1} C)} (e : F ≅ F') (i : ℤ) :
    globalCohomology Y F i ≅ globalCohomology Y F' i :=
  (DerivedCategory.singleFunctor _ 0 ⋙ chartSections Y C (FormalEt.whole Y) ⋙
    DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) i).mapIso e

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The edge isomorphism
`H²(RΓ(Y, K)) ≅ H¹(Y, Ω̂¹ ⊗ (J/J²)^{-1})` of a connective complex `K` with given identifications
`w` of its cohomology sheaves with the twisted forms. The vanishing hypothesis is used for `(i, j)` equal to
`(0, 2)`, `(2, 0)` and `(3, 0)`. -/
def formsEdge (K : DerivedCategory (Sheaf (JEt Y) (ModuleCat.{u + 1} C))) (hK : K.IsGE 0)
    (w : ∀ j : ℕ, twistedOmega Y j 0 ≅ (DerivedCategory.homologyFunctor _ j).obj K)
    (hv : ∀ (i : ℤ) (j : ℕ), ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) →
      IsZero (globalCohomology Y (twistedOmega Y j 0) i)) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) 2).obj
      ((chartSections Y C (FormalEt.whole Y)).obj K) ≅
        globalCohomology Y (twistedOmega Y 1 0) 1 :=
  edgeIso _ (chartSections_ge Y C (FormalEt.whole Y)) hK
      ((hv 0 2 (by norm_num) (by norm_num)).of_iso (cohomologyCongr Y (w 2) 0).symm)
      ((hv 2 0 (by norm_num) (by norm_num)).of_iso (cohomologyCongr Y (w 0) 2).symm)
      ((hv 3 0 (by norm_num) (by norm_num)).of_iso (cohomologyCongr Y (w 0) 3).symm) ≪≫
    (cohomologyCongr Y (w 1) 1).symm

/-- The edge map of forms is the edge isomorphism, read through the identifications of the cohomology
sheaves. -/
theorem formsEdge_def (K : DerivedCategory (Sheaf (JEt Y) (ModuleCat.{u + 1} C))) (hK : K.IsGE 0)
    (w : ∀ j : ℕ, twistedOmega Y j 0 ≅ (DerivedCategory.homologyFunctor _ j).obj K)
    (hv : ∀ (i : ℤ) (j : ℕ), ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) → IsZero (globalCohomology Y (twistedOmega Y j 0) i)) :
    ∃ (h₀₂ : _) (h₂₀ : _) (h₃₀ : _), formsEdge Y K hK w hv =
      edgeIso _ (chartSections_ge Y C (FormalEt.whole Y)) hK h₀₂ h₂₀ h₃₀ ≪≫
        ((DerivedCategory.singleFunctor _ 0 ⋙ chartSections Y C (FormalEt.whole Y) ⋙
          DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) 1).mapIso (w 1)).symm :=
  ⟨_, _, _, rfl⟩

end Edge

section Adams

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G)

local notation "𝐏" => completedBP p N
local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => TauCeti.PrismCat.carrier Q ⧸ TauCeti.Prism.ideal (TauCeti.PrismCat.prism Q)
local notation "Y" => adamsOver p N (projectiveLineMap (A ⧸ G.I))

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The object of derived global sections of the
Hodge–Tate complex on the Adams pullback of the projective line. -/
@[expose] def adamsLineSections : DerivedCategory (ModuleCat.{u + 1} C) :=
  (chartSections Y C (FormalEt.whole Y)).obj (adamsHodgeTateSheaf p N (projectiveLineMap (A ⧸ G.I)))

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The edge isomorphism of the projective line, for
the sheaf identifications of Theorem II.3.8.3.1. -/
def adamsLineEdge : (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) 2).obj (adamsLineSections p N) ≅
    globalCohomology Y (twistedOmega Y 1 0) 1 :=
  have := projectiveLine_smooth (A ⧸ G.I)
  formsEdge Y (adamsHodgeTateSheaf p N (projectiveLineMap (A ⧸ G.I)))
    (adams_connective p N (projectiveLineMap (A ⧸ G.I)))
    (adamsHodgeTateIso p N (projectiveLineMap (A ⧸ G.I))) (adamsLineTwistedCohomology_zero p N 0)

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The element of `(J/J²)^{0-1}`, the twist of the
one-forms in weight zero, given by a linear form on the conormal line. -/
def conormalDual : Module.Dual C (conormal 𝐏) ≃ₗ[C] linePower (conormal 𝐏) (0 - 1) :=
  ((linePowerCast (conormal 𝐏) (zero_sub 1)).trans (powerNegOne (conormal 𝐏))).symm

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The isomorphism `l ↦ [dT/T] ⊗ l` from
`(J/J²)^{0-1}` to `H¹` of the twisted one-forms, for the Adams residue map `A / I → C`. -/
def twistedLogClass : linePower (conormal 𝐏) (0 - 1) ≃ₗ[C] globalCohomology Y (twistedOmega Y 1 0) 1 :=
  letI := adamsAlgebra p N
  lineTwistedDifferentials 𝐏 (A ⧸ G.I) 0

theorem twistedLogClass_apply (l : linePower (conormal 𝐏) (0 - 1)) :
    letI := adamsAlgebra p N
    (globalCohomologyTwist Y (omegaHat Y 1) (linePower (conormal 𝐏) (0 - (1 : ℕ))) 1).hom
        (twistedLogClass p N l) = logClass 𝐏 (A ⧸ G.I) ⊗ₜ[C] l :=
  letI := adamsAlgebra p N
  lineTwistedDifferentials_apply 𝐏 (A ⧸ G.I) 0 l

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The canonical isomorphism of the second cohomology
of the reduced Adams sections on the formal projective line with the dual of the conormal line. -/
def adamsLineConormal :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) 2).obj (adamsLineSections p N) ≃ₗ[C]
      Module.Dual C (conormal 𝐏) :=
  (adamsLineEdge p N).toLinearEquiv.trans
    ((twistedLogClass p N).symm.trans (conormalDual p N).symm)

/-- The class with value `φ` is sent by the edge map to the twisted differential given by `φ`. -/
theorem adamsLineEdge_symm (φ : Module.Dual C (conormal 𝐏)) :
    (adamsLineEdge p N).hom ((adamsLineConormal p N).symm φ) =
      twistedLogClass p N (conormalDual p N φ) :=
  (adamsLineEdge p N).toLinearEquiv.apply_symm_apply _

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210. The normalization by `dT/T`: the class whose value is
the linear form `φ` is sent by the edge map to `[dT/T] ⊗ φ`. The sign of `[dT/T]` is that of `logClass`. -/
theorem adamsLineConormal_logClass (φ : Module.Dual C (conormal 𝐏)) :
    letI := adamsAlgebra p N
    (globalCohomologyTwist Y (omegaHat Y 1) (linePower (conormal 𝐏) (0 - (1 : ℕ))) 1).hom
        ((adamsLineEdge p N).hom ((adamsLineConormal p N).symm φ)) =
      logClass 𝐏 (A ⧸ G.I) ⊗ₜ[C] conormalDual p N φ :=
  letI := adamsAlgebra p N
  (congrArg (globalCohomologyTwist Y (omegaHat Y 1) (linePower (conormal 𝐏) (0 - (1 : ℕ))) 1).hom
    (adamsLineEdge_symm p N φ)).trans (twistedLogClass_apply p N (conormalDual p N φ))

/-- The edge map of the projective line is the edge map of forms for the Hodge–Tate complex. -/
theorem adamsLineEdge_def :
    have := projectiveLine_smooth (A ⧸ G.I)
    adamsLineEdge p N = formsEdge Y (adamsHodgeTateSheaf p N (projectiveLineMap (A ⧸ G.I)))
      (adams_connective p N (projectiveLineMap (A ⧸ G.I)))
      (adamsHodgeTateIso p N (projectiveLineMap (A ⧸ G.I))) (adamsLineTwistedCohomology_zero p N 0) := by rfl

end Adams

end Masullo.ADIV.LineConormal
