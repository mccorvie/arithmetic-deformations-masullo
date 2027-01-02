module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_TensorPoints
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_AnalyticPowers

/-!
# Integral sections under the geometric comparison

Paper: Complete I.3.5.3.1–2, pp. 102–104. Evaluate the underlying analytic function in the actual product chart.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale PiTensorProduct
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued TensorProduct

variable {T T' : TateChart.{0}} {K L K' L' : Type} [CommRing K] [CommRing L]
  [CommRing K'] [CommRing L'] {i : T.R →+* K} {i' : T'.R →+* K'}
  {k : ℕ} {D : FiniteModel T i} {j : T.R →+* L} {N : Subring L}
  {t : Fin (k+1) → (K →+* L)} {Y : AnalyticEtale T.space}
  {w : Fin (k+1) → (Y ⟶ D.obj)}
  {D' : FiniteModel T' i'} {j' : T'.R →+* L'} {N' : Subring L'}
  {t' : Fin (k+1) → (K' →+* L')} {Z : AnalyticEtale T'.space}
  {v : Fin (k+1) → (Z ⟶ D'.obj)}
  (Q : ProductCoordinates D j N t w) (Q' : ProductCoordinates D' j' N' t' v)

local notation "a" => AnalyticEtale.toAdic T.space
local notation "a'" => AnalyticEtale.toAdic T'.space
local notation "Γ" => globalFunctions

theorem ProductCoordinates.sections_val (x : (analyticPlus T.space).obj (op Y)) :
    (Q.sections x).val =
      Q.globalIso.hom (show ((a).obj Y).obj.plusSubring ⊤ from x).val := by
  let u := (a).map Q.iso.hom
  let y : ((a).obj Y).obj.plusSubring ⊤ := x
  exact (Q.sections_apply x).trans
    ((congrArg Q.model.functionsIso.hom (adicPlus_val u y)).trans
      (Q.globalIso_apply y.val).symm)

end Masullo.Foundations.PrismaticSite.AOmega
