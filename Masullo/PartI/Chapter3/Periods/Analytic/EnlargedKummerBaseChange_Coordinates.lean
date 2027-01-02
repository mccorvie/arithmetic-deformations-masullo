module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_Functions

/-!
# The map of tensor coordinates on each leg

Paper: Complete I.3.5.3.1–2, pp. 102–104. The ring map induced by a map across two bases is determined on
each tensor factor by the actual map of finite charts.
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



/-- The ring map on functions written in the two given coordinate systems. -/
def ProductCoordinates.across (Q : ProductCoordinates D j N t w)
    (Q' : ProductCoordinates D' j' N' t' v) (changeSpace : (a').obj Z ⟶ (a).obj Y) :
    L →+* L' :=
  (Q.globalIso.inv ≫ (Γ).map (Quiver.Hom.op changeSpace) ≫ Q'.globalIso.hom).hom

theorem ProductCoordinates.across_apply (changeSpace : (a').obj Z ⟶ (a).obj Y) (x : (Γ).obj (op ((a).obj Y))) :
    ProductCoordinates.across Q Q' changeSpace (Q.globalIso.hom x) = Q'.globalIso.hom ((Γ).map (Quiver.Hom.op changeSpace) x) := by
  have e : Q.globalIso.hom ≫ (Q.globalIso.inv ≫ (Γ).map (Quiver.Hom.op changeSpace) ≫ Q'.globalIso.hom) =
      (Γ).map (Quiver.Hom.op changeSpace) ≫ Q'.globalIso.hom := Iso.hom_inv_id_assoc _ _
  exact ConcreteCategory.congr_hom e x

theorem ProductCoordinates.across_leg (changeSpace : (a').obj Z ⟶ (a).obj Y)
    (φ : Pair.Hom T.pair T'.pair) (r : K →+* K') (h : r.comp i = i'.comp φ.toRingHom)
    (hu : ∀ b, changeSpace ≫ (a).map (w b) = (a').map (v b) ≫ FiniteModel.across D D' φ r h)
    (b : Fin (k+1)) (x : K) :
    ProductCoordinates.across Q Q' changeSpace (t b x) = t' b (r x) := by
  suffices e : CommRingCat.ofHom (t b) ≫
        (Q.globalIso.inv ≫ (Γ).map (Quiver.Hom.op changeSpace) ≫ Q'.globalIso.hom) =
      CommRingCat.ofHom r ≫ CommRingCat.ofHom (t' b) by
    exact ConcreteCategory.congr_hom e x
  apply (cancel_epi D.functionsIso.hom).mp
  erw [← Category.assoc, ← Q.global_leg, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, ← Functor.map_comp, ← op_comp, hu b, op_comp, Functor.map_comp,
      Category.assoc, Q'.global_leg, ← Category.assoc, functions_across, Category.assoc]

end Masullo.Foundations.PrismaticSite.AOmega
