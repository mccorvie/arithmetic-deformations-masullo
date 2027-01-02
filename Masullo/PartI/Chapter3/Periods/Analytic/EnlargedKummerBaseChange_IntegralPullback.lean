module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_IntegralSections

/-!
# The coordinate rule on integral sections

Paper: Complete I.3.5.3.1–2, pp. 102–104. The analytic pullback of integral sections is the restriction of the
map on all functions to the normalized subring.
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


theorem ProductCoordinates.sections_across
    (z : (a').obj Z ⟶ (a).obj Y) (x : (analyticPlus T.space).obj (op Y)) :
    (Q'.sections (adicPlus.map z.op x)).val =
      ProductCoordinates.across Q Q' z (Q.sections x).val := by
  let y : ((a).obj Y).obj.plusSubring ⊤ := x
  erw [Q'.sections_val, Q.sections_val, ProductCoordinates.across_apply]
  exact congrArg Q'.globalIso.hom (adicPlus_val z y)

end Masullo.Foundations.PrismaticSite.AOmega
