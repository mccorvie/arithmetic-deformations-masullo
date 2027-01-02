module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredOperators

/-!
# Vertex maps for the labelled tower

Paper: Complete, I.3.5.3.1, p. 102. At the i-th vertex, the deck
transformation is the partial product of the first i edges.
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


variable [IsIntegralPerfectoid p.val (Completed c b V)]
attribute [local instance] perfectoid_nerve

/-- Evaluate a coefficient at the chosen vertex of the nerve. -/
@[expose] def vertexMap (i : Fin (k+1)) : T →+* N k :=
  (operator c b V (k := 0) (fun _ => i)).comp (diagonal c b V 0)

theorem point_vertexMap (i : Fin (k+1)) (g : H k) (x : T) :
    point c b V g (vertexMap c b V i x) = completedAction c b V (Fin.partialProd g i) x := by
  rw [vertexMap, RingHom.comp_apply, point_operator, point_diagonal]
  have e := vertices (fun _ : Fin (0+1) => i) g 0
  rw [Fin.partialProd_zero, mul_one] at e
  exact congrArg (fun a => completedAction c b V a x) e.symm

theorem operator_vertex (σ : Fin (k+1) → Fin (n+1)) (i : Fin (k+1)) :
    (operator c b V σ).comp (vertexMap c b V i) = vertexMap c b V (σ i) :=
  RingHom.ext fun x => operator_comp c b V (k := 0) (fun _ => i) σ (diagonal c b V 0 x)

theorem vertex_fixed (i : Fin (k+1)) (x : T) (hx : ∀ g : G, completedAction c b V g x = x) :
    vertexMap c b V i x = diagonal c b V k x :=
  operator_fixed c b V (k := 0) (fun _ => i) x hx

theorem vertex_period (i : Fin (k+1)) (g : H k) (x : W) :
    periodMap l (point c b V g) (periodMap l (vertexMap c b V i) x) =
      AOmega.wittAction c b V (Fin.partialProd g i) x := by
  have h : (point c b V g).comp (vertexMap c b V i) =
      (completedAction c b V (Fin.partialProd g i)).toAlgHom.toRingHom :=
    RingHom.ext (point_vertexMap c b V i g)
  rw [wittAction_period, ← h, periodMap_comp, RingHom.comp_apply]

theorem towerTeich_delta (i : Fin r) : DeltaRing.delta l (towerTeich c b V i) = 0 := by
  have hx := TowerPoint.translate_frobenius c b V 1 i
  rw [AOmega.wittAction_one, RingHom.id_apply] at hx
  apply (WittVector.isRegular_natCast (p := l) (R := PreTilt T l)).left
  change (l : W) * DeltaRing.delta l (towerTeich c b V i) = _ * 0
  rw [mul_zero, ← DeltaRing.frobenius_sub_pow, sub_eq_zero]
  exact hx

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
