module

public import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.ElementaryFibration
public import Mathlib.Analysis.Complex.Polynomial.Basic
import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.GoodSectionsExist
import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.IncidenceAssembly

/-!
# Elementary fibration neighbourhoods over the complex numbers

Use the algebraic existence results with their good section and
incidence hypotheses discharged at the ground field.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory AlgebraicGeometry GoodNeighbourhood

local notation "pt" => Spec (CommRingCat.of ℂ)

/-- The elementary fibration step, with irreducibility and relative
dimension of the base available for further induction. -/
theorem fibration_neighbourhood {X : Scheme.{0}} (s : X ⟶ pt)
    (d : ℕ) [SmoothOfRelativeDimension (d+1) s] [IrreducibleSpace X]
    (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ (U : X.Opens) (S : Scheme.{0}) (q : S ⟶ pt) (f : U.toScheme ⟶ S),
      x ∈ U ∧ IsElementaryFibration f ∧ SmoothOfRelativeDimension d q ∧
        IsAffine S ∧ IrreducibleSpace S ∧ f ≫ q = U.ι ≫ s :=
  exists_elementaryFibrationNeighbourhood_of_goodSections ℂ (existsGoodSections ℂ)
    (incidenceFromGoodSections ℂ) X s (d+1) (Nat.succ_pos d) x hx

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
