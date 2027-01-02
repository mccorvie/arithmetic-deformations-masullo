module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTestEvaluation_Reduction
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_NaturalStrings

/-!
# The evaluation square for derived commutative algebras

Paper: Complete Theorem II.3.8.2.1, p. 208. The homotopy through algebra
maps on strings gives a common morphism on any small models of the endpoints.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked.MarkedFamily

open CategoryTheory AlgebraicGeometry Opposite TauCeti SSet
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.SmallModel Prismatic CrystallineFlatAlgebra
attribute [local instance] HasDerivedCategory.standard

variable {A : Type} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G} (M : MarkedFamily p N f)

local notation "𝐏" => completedBP p N
local notation "π₀" => crystallineProjection p N
local notation "Y" => adamsOver p N f
local notation "e" => adamsTwistIso p N f
local notation "d" => indexDown (DiagonalChart f × SimplexCategory)
local notation "E" => deltaRings 𝐏 Y
local notation "v" => d ⋙ M.adamsTests
local notation "w" => d ⋙ M.pointedQuotientTests ⋙ changeTestsSite π₀ Y
local notation "η" => Functor.whiskerLeft (d) M.changeTestsSquare
local notation "D" => replacement (d ⋙ M.fibre)
local notation "R" => restrictAlgebras (Ideal.Quotient.mk (Ideal.map (toCompletedBase G p) G.I))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The two composites represent
one and the same arrow of derived commutative algebras over the completed base.
Smallness of the target follows from the given model. -/
theorem evaluationSquare_algebra (U : Model (replacement E)) (V : Model (D ⋙ R)) :
    ∃! g : HomotopyCategory.mk (derivedAlgebra U.alg) ⟶ HomotopyCategory.mk (derivedAlgebra V.alg),
      Model.Represents U V (M.integralEvaluation ≫ M.reduceStrings) g ∧
      Model.Represents U V (changePull π₀ Y (e).inv ≫
        Functor.whiskerRight M.quotientEvaluation R) g := by
  have hD := HasSmallCohomology.of_iso V.iso (hasSmallCohomology_raise _)
  let a := restrictStrings E (v) ≫ coefficients (Functor.whiskerRight (η) E)
  let b := restrictStrings E (w)
  obtain ⟨g, hg⟩ := Model.represents_exists U V (a ≫ M.quotientValues) hD
  obtain ⟨h, hh⟩ := Model.represents_exists U V (b ≫ M.quotientValues) hD
  have eq := NaturalStrings.represents_eq E (η) a b (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) M.quotientValues hg hh hD
  subst h
  erw [M.integralEvaluation_reduce, M.changePull_quotientEvaluation]
  exact ⟨g, ⟨hg, hh⟩, fun _ hx => hx.1.unique hg hD⟩

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked.MarkedFamily
