module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_FiniteCharts
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_TensorCharts

/-!
# Coordinate maps of finite analytic powers across bases

Paper: Complete I.3.5.3.1–2, pp. 102–104. Compute pullback on global functions before restricting to the plus subring.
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


theorem functions_across (B : FiniteModel T i) (B' : FiniteModel T' i')
    (φ : Pair.Hom T.pair T'.pair) (r : K →+* K') (h : r.comp i = i'.comp φ.toRingHom) :
    (Γ).map (FiniteModel.across B B' φ r h).op ≫ B'.functionsIso.hom =
      B.functionsIso.hom ≫ CommRingCat.ofHom r := by
  change (Γ).map (FiniteModel.across B B' φ r h).op ≫
      ((chartFunctions B'.chart).hom ≫ B'.coord.toCommRingCatIso.hom) =
    ((chartFunctions B.chart).hom ≫ B.coord.toCommRingCatIso.hom) ≫ _
  erw [FiniteModel.across, ← Category.assoc,
    chartFunctions_naturality (A := B.chart) (B := B'.chart), Category.assoc]
  conv_rhs => rw [Category.assoc]
  apply congrArg ((chartFunctions B.chart).hom ≫ ·)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact FiniteModel.acrossPair_apply B B' φ r h

/-- Global functions on the finite power, in its chosen coordinates. -/
def ProductCoordinates.globalIso :
    (Γ).obj (op ((a).obj Y)) ≅ CommRingCat.of L :=
  (analyticFunctions _).mapIso Q.iso.op ≪≫ Q.model.functionsIso

theorem ProductCoordinates.globalIso_apply (y : (Γ).obj (op ((a).obj Y))) :
    Q.globalIso.hom y = Q.model.functionsIso.hom ((Γ).map ((a).map Q.iso.hom).op y) := by rfl

theorem ProductCoordinates.global_leg (b : Fin (k+1)) :
    (Γ).map ((a).map (w b)).op ≫ Q.globalIso.hom =
      D.functionsIso.hom ≫ CommRingCat.ofHom (t b) := by
  change (analyticFunctions _).map (w b).op ≫
      ((analyticFunctions _).map Q.iso.hom.op ≫ Q.model.functionsIso.hom) = _
  rw [← Category.assoc, ← Functor.map_comp, ← op_comp, Q.leg]
  exact D.functions_naturality Q.model (t b) (Q.over b)

end Masullo.Foundations.PrismaticSite.AOmega
