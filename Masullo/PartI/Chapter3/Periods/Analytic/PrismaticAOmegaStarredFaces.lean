module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredOperators

/-!
# The two kinds of faces in the completed function model

The first face acts on coefficients and discards the first edge.
The other faces combine adjacent edges or discard the last one.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred

open TauCeti TauCeti.Perfectoid KummerTorus EnlargedKummer Masullo.ADII MvPolynomial
open scoped nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "S" => Polynomial ℤ
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {A : Type} [CommRing A] [IsAdicComplete (Ideal.span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {r : ℕ} (V : Fin r → Aˣ)
  [Fact ¬IsUnit (p.val : Completed c b V)]


local notation "l" => p.val
local notation "O" => 𝒪[Cyclo.C c]
local notation "T" => Completed c b V
local notation "W" => WittVector p.val (PreTilt T p.val)
local notation "G" => gamma p.val r O
local notation "θ" => WittVector.fontaineTheta T p.val
local notation "φ" => DeltaRing.frobenius p.val (WittVector p.val (PreTilt T p.val))
local notation "a₀" => towerBase c b V
local notation "γ" => EtaleKummerTower.direction c r

open EtaleKummerTower
local notation "P" => plus c b V
local notation "L" => GenericLimit c b V
local notation "H" k:max => (Fin k → G)
local notation "LC" k:max => LocallyConstant (H k) ↥P
local notation "N" k:max => PComp(l, LC k)
attribute [local instance] wNerve rNerve
attribute [local instance] nComplete nerve_nonunit
local notation "𝕐" k:max => WittVector l (PreTilt (N k) l)


open Selection
variable {k n m : ℕ}


private theorem selection_eq {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    (σ : Fin (k+1) → Fin (n+1)) (g : Fin n → D) (a : D) (x : Fin k → D)
    (h : ∀ i, Fin.partialProd g (σ i) = a * Fin.partialProd x i) :
    start σ g = a ∧ edges σ g = x := by
  have ha := (vertices σ g 0).symm.trans (h 0)
  rw [Fin.partialProd_zero, Fin.partialProd_zero, mul_one, mul_one] at ha
  refine ⟨ha, ?_⟩
  have e (i : Fin (k+1)) : Fin.partialProd (edges σ g) i = Fin.partialProd x i := by
    apply mul_left_cancel (a := a)
    exact ((congrArg (· * Fin.partialProd (edges σ g) i) ha.symm).trans
      (vertices σ g i).symm).trans (h i)
  funext j
  rw [← Fin.partialProd_right_inv (edges σ g) j, e, e, Fin.partialProd_right_inv]

theorem operator_first (x : 𝕐 k) :
    periodMap l (operator c b V (k := k) (n := k+1) Fin.succ) x = firstFace c b V k x := by
  apply (nerveWittEquiv c b V (k+1)).injective
  ext g : 1
  obtain ⟨ha, hx⟩ := selection_eq (k := k) Fin.succ g (g 0) (Fin.tail g) (Fin.partialProd_succ' g)
  rw [firstFace_apply, point_witt, point_periodMap, ha, hx, point_witt]

theorem operator_later (j : Fin (k+1)) (x : 𝕐 k) :
    periodMap l (operator c b V j.succ.succAbove) x = laterFace c b V j x := by
  apply (nerveWittEquiv c b V (k+1)).injective
  ext g : 1
  obtain ⟨ha, hx⟩ := selection_eq j.succ.succAbove g 1 (Fin.contractNth j (· * ·) g)
    (fun i => by rw [one_mul, Fin.partialProd_contractNth]; rfl)
  rw [laterFace_apply, point_witt, point_periodMap, ha, hx, point_witt, AOmega.wittAction_one]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
