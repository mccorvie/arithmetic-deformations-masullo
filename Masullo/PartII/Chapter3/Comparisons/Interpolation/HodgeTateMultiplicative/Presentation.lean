module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateComparison
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateMultiplicative.Pullback

/-! Complete II.3.8.3.1. The comparison and its restrictions on presented smooth algebras. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory HomologicalComplex
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
local notation "A₀" => A ⧸ G.I

/-- One presentation used to calculate the Cartier fibre on an affine.
The generators may be chosen independently at each object. -/
public structure Presentation (N : Normalization G) (p : Nat.Primes) (R : CommAlgCat.{u} (A ⧸ G.I)) where
  V : Chart G R
  D : MarkedDiagram N V p
  hD : D.IsAdamsDiagonal

namespace Presentation

variable {N : Normalization G} {p : Nat.Primes} {R T U : CommAlgCat.{u} (A ⧸ G.I)}
    (M : Presentation N p R) (M' : Presentation N p T)
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "P" => Ideal.span {(p.val : C)}
local notation "L" n:arg => linePower (ModuleCat.of C (Ideal.Cotangent J)) (-(n : ℤ))
local notation "W" R:arg n:arg =>
  AdicCompletion P (C ⊗[A₀] (⋀[R]^n (KaehlerDifferential A₀ R)))

/-- The actual cohomology of the cosimplicial Cartier quotient. -/
@[expose] public def classes (n : ℕ) : ModuleCat.{u} C :=
  ((affineCochains C).obj (M.D.algebras ⋙ cartierFibre J)).homology n

/-- The twisted comparison, including degree zero, on the given presentation. -/
public def iso (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ModuleCat.of C (W R n ⊗[C] L n) ≅ M.classes n :=
  letI := (completedResidue G p).toAlgebra
  (LinearEquiv.ofBijective _ (comparison_bijective p M.D M.hD n)).toModuleIso ≪≫
    diagonalFibreHomologyIso M.D n

/-- Characterizing equation for the presentation comparison isomorphism. -/
public theorem iso_hom (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    (M.iso n).hom =
      ((LinearEquiv.ofBijective _ (comparison_bijective p M.D M.hD n)).toModuleIso ≪≫
        diagonalFibreHomologyIso M.D n).hom := by
  rfl

/-- The product on actual cohomology comes from the edge cup product. -/
@[expose] public def product (i j : ℕ) :
    M.classes i →ₗ[C] M.classes j →ₗ[C] M.classes (i+j) :=
  cup (M.D.algebras ⋙ cartierFibre J) (rfl : i+j = i+j)

/-- Before any orientation is chosen on forms, exterior multiplication agrees with cup. -/
public theorem iso_mul (i j : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ (x : W R i ⊗[C] L i) (y : W R j ⊗[C] L j),
      (M.iso (i+j)).hom (twistedWedge R N p i j x y) =
        M.product i j ((M.iso i).hom x) ((M.iso j).hom y) := by
  let := (completedResidue G p).toAlgebra
  exact comparison_mul M.D M.hD i j

/-- Restriction of classes computed directly by a map of the two diagonals. -/
@[expose] public def onDiagonal (d : M.D.algebras ⟶ M'.D.algebras) (n : ℕ) :
    M.classes n ⟶ M'.classes n :=
  homologyMap ((affineCochains C).map (Functor.whiskerRight d (cartierFibre J))) n

/-- The square holds for every restriction, independently of the chosen lift. -/
public theorem onDiagonal_iso (ρ : R →ₐ[A₀] T)
    (hρ : ∀ v ∈ M.V.generators, ρ v ∈ M'.V.generators)
    (r : adamsPullback G R p →ₐ[C] adamsPullback G T p)
    (d : M.D.algebras ⟶ M'.D.algebras) (hd : Restricts ρ hρ r M.D M'.D d) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    (M.iso n).hom ≫ M.onDiagonal M' d n =
      ModuleCat.ofHom ((restrict ρ n P).rTensor (L n)) ≫ (M'.iso n).hom := by
  let := (completedResidue G p).toAlgebra
  exact ModuleCat.hom_ext (LinearMap.ext (comparison_natural M.D M'.D ρ d r M.hD M'.hD hρ hd n))

end Presentation
end Masullo.ADIV.PrimeComparison.HodgeTateCup
