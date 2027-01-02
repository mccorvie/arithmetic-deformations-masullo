module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementTensor
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_TensorCharts

/-!
# Compatibility of the tensor coordinates of two towers

Paper: Complete I.3.5.3.1, p. 102. The map on analytic powers restricts on the integral
sections to the prescribed map on every tensor factor.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite ProEtale PiTensorProduct
open TauCeti Ideal KummerTorus EtaleKummerTower EnlargedKummer
open scoped NormedField Valued TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
    {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
    (b : 𝒪[c.C] →+* A) {d e : ℕ} (U : Fin d → Aˣ) (V : Fin e → Aˣ)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "G" r:max => gamma q r O
local notation "K" n:max => Kn(q, c, b, U, n)
local notation "K'" n:max => Kn(q, c, b, V, n)
local notation "R" => GenericRing q A

open AnalyticSite
attribute [local instance] edgeAlgebra

variable {k n : ℕ} {T : TateChart.{0}}

local notation "L" => (⨂[R] _ : Fin (k+1), K n)
local notation "L'" => (⨂[R] _ : Fin (k+1), K' n)
local notation "t" a:max =>
  AlgHom.toRingHom (singleAlgHom («R» := R) (A := fun _ : Fin (k+1) => K n) a)
local notation "t'" a:max =>
  AlgHom.toRingHom (singleAlgHom («R» := R) (A := fun _ : Fin (k+1) => K' n) a)

theorem change_coordinates {i : TateChart.R T →+* Kn(p.val, c, b, U, n)} {i' : TateChart.R T →+* Kn(p.val, c, b, V, n)}
    {D : FiniteModel T i} {D' : FiniteModel T i'}
    {Y Z : AnalyticEtale T.space} {w : Fin (k+1) → (Y ⟶ D.obj)}
    {w' : Fin (k+1) → (Z ⟶ D'.obj)}
    {j : T.R →+* L} {j' : T.R →+* L'} {N : Subring L} {N' : Subring L'}
    (Q : ProductCoordinates D j N (fun a => t a) w)
    (Q' : ProductCoordinates D' j' N' (fun a => t' a) w')
    (r : TowerMap c b U V) (g : Z ⟶ Y) (hr : (r.atK n).comp i = i')
    (hg : ∀ a, g ≫ w a = w' a ≫ D.arrow D' (r.atK n) hr)
    (hw : IsPower w) (x : (analyticPlus T.space).obj (op Y)) :
    (Q'.sections ((analyticPlus _).map g.op x)).val =
      tensorMap c b U V r k n (Q.sections x).val := by
  let u := (tensorMap c b U V r k n).toRingHom
  have hu (a : Fin (k+1)) : u.comp (t a) = (t' a).comp (r.atK n) :=
    RingHom.ext (tensorMap_single c b U V r k n a)
  have he : u.comp j = j' := by
    rw [← Q.over 0, ← RingHom.comp_assoc, hu, RingHom.comp_assoc, hr, Q'.over]
  exact Q.naturality Q' id g (r.atK n) u hr he hg hu hw x

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
