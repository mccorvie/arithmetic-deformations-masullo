module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_Coordinates
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_Action
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementTensor

/-!
# The evaluation on the fibre powers across two bases

Paper: Complete I.3.5.3.1–2, pp. 102–104. Commutation on each tensor factor determines the evaluation of the
whole tensor at the projected tuple of group elements.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale PiTensorProduct
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued TensorProduct


attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic edgeAlgebra

variable {p : Nat.Primes} [hp : Fact p.val.Prime] {c : Cyclo p}
    {A B : Type} [CommRing A] [CommRing B]
    [IsAdicComplete (span {(p.val : A)}) A] [IsAdicComplete (span {(p.val : B)}) B]
    {b : 𝒪[c.C] →+* A} {b' : 𝒪[c.C] →+* B} {d e : ℕ}
    {U : Fin d → Aˣ} {V : Fin e → Bˣ}

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "K" n:max => Kn(q, c, b, U, n)
local notation "K'" n:max => Kn(q, c, b', V, n)
local notation "R" => GenericRing q A
local notation "R'" => GenericRing q B
local notation "Cₙ" k:max n:max => (⨂[R] _ : Fin (k+1), K n)
local notation "Dₙ" k:max n:max => (⨂[R'] _ : Fin (k+1), K' n)

theorem tensorPoint_across (r : Change c b b' U V) (k n : ℕ)
    (m : Cₙ k n →+* Dₙ k n)
    (hm : ∀ (i : Fin (k+1)) (x : K n), m (singleAlgHom i x) = singleAlgHom i (r.atK n x))
    (g : Fin k → gamma (p : ℕ) e 𝒪[c.C]) (x : Cₙ k n) :
    tensorPoint c b' V n g (m x) =
      r.generic (tensorPoint c b U n (project c r.index ∘ g) x) := by
  let f := (tensorPoint c b' V n g).comp m
  let t := r.generic.comp (tensorPoint c b U n (project c r.index ∘ g))
  suffices f = t from DFunLike.congr_fun this x
  refine tensorPoint_ext fun i y => ?_
  change tensorPoint c b' V n g (m (singleAlgHom i y)) =
    r.generic (tensorPoint c b U n (project c r.index ∘ g) (singleAlgHom i y))
  rw [hm, tensorPoint_single, tensorPoint_single, ← Change.generic_intoK,
    Change.generic_action, DirectComparison.Refinement.partial_project]

end Masullo.Foundations.PrismaticSite.AOmega
