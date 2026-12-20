module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateMultiplicative.Refinement

/-! Complete II.3.8.3.1. The Hodge–Tate comparison for diagrams of smooth affine algebras. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory HomologicalComplex Opposite
open scoped TensorProduct

universe u v w

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
variable {N : Normalization G} {p : Nat.Primes}
    {S : Type v} [Category.{w} S] (R : Sᵒᵖ ⥤ CommAlgCat.{u} (A ⧸ G.I))
    (M : ∀ U, Presentation N p (R.obj U))

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "P" => Ideal.span {(p.val : C)}
local notation "L" n:arg => linePower (ModuleCat.of C (Ideal.Cotangent J)) (-(n : ℤ))
local notation "W" X:arg n:arg =>
  AdicCompletion P (C ⊗[A₀] (⋀[X]^n (KaehlerDifferential A₀ X)))

variable (p) in
/-- Completed differential forms with the negative conormal power. -/
@[expose] public def twistedForms (n : ℕ) : Sᵒᵖ ⥤ ModuleCat.{u} C :=
  letI := (completedResidue G p).toAlgebra
  { obj := fun U => ModuleCat.of C (W (R.obj U) n ⊗[C] L n)
    map := fun i => ModuleCat.ofHom ((restrict (R.map i).hom n P).rTensor (L n))
    map_id := by
      intro U
      rw [R.map_id, CommAlgCat.hom_id, restrict_id, LinearMap.rTensor_id]
      rfl
    map_comp := by
      intro X Y Z i j
      rw [R.map_comp, CommAlgCat.hom_comp, restrict_comp, LinearMap.rTensor_comp]
      rfl }

/-- Cohomology of the actual Cartier quotients. The maps are realized by
cosimplicial restriction after a single enlargement of the target. -/
@[expose] public def classPresheaf (n : ℕ) : Sᵒᵖ ⥤ ModuleCat.{u} C where
  obj U := (M U).classes n
  map {U V} i := (M U).map (M V) (R.map i).hom n
  map_id U := by rw [R.map_id, CommAlgCat.hom_id, Presentation.map_id]
  map_comp {U V T} i j := by
    rw [R.map_comp, CommAlgCat.hom_comp, Presentation.map_comp (M U) (M V)]

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. Natural comparison in every
degree, retaining the dual conormal tensor factor. -/
public def comparisonIso (n : ℕ) :
    twistedForms p R n ≅ classPresheaf R M n :=
  letI := (completedResidue G p).toAlgebra
  NatIso.ofComponents (fun U => (M U).iso n)
    (fun {U V} i => ((M U).iso_map (M V) (R.map i).hom n).symm)

/-- Componentwise formula for the diagram-level Hodge–Tate comparison isomorphism. -/
public theorem comparisonIso_hom_app (n : ℕ) (U : Sᵒᵖ) :
    (comparisonIso R M n).hom.app U = ((M U).iso n).hom := by
  rfl

variable (N p) in
/-- The wedge product on twisted continuous forms. -/
public def wedgeAt (U : Sᵒᵖ) (i j : ℕ) :
    (twistedForms p R i).obj U →ₗ[C] (twistedForms p R j).obj U →ₗ[C]
      (twistedForms p R (i+j)).obj U :=
  letI := (completedResidue G p).toAlgebra
  twistedWedge (R.obj U) N p i j

/-- On the full diagram, comparison identifies exterior and cup products. -/
public theorem comparisonIso_mul (U : Sᵒᵖ) (i j : ℕ)
    (x : (twistedForms p R i).obj U) (y : (twistedForms p R j).obj U) :
    (comparisonIso R M (i+j)).hom.app U (wedgeAt N p R U i j x y) =
      (M U).product i j ((comparisonIso R M i).hom.app U x) ((comparisonIso R M j).hom.app U y) := by
  let := (completedResidue G p).toAlgebra
  exact (M U).iso_mul i j x y

/-- Change the generators and the diagonal independently on every chart. -/
@[expose] public def changePresentation (M' : ∀ U, Presentation N p (R.obj U)) (j : ℕ) :
    classPresheaf R M j ≅ classPresheaf R M' j :=
  (comparisonIso R M j).symm ≪≫ comparisonIso R M' j

/-- Each component is the actual change of presentation on cohomology.
The map on the right admits the pair of diagonal lifts of Presentation.realized. -/
public theorem changePresentation_app (M' : ∀ U, Presentation N p (R.obj U)) (j : ℕ) (U : Sᵒᵖ) :
    (changePresentation R M M' j).hom.app U =
      (M U).map (M' U) (AlgHom.id _ _) j := by
  let := (completedResidue G p).toAlgebra
  exact ((M U).map_change (M' U) j).symm

end Masullo.ADIV.PrimeComparison.HodgeTateCup
