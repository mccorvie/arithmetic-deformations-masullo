module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelPath_Roof

/-!
# Reading a comparison between roofs

Paper: Complete I.3.5.3.1, pp. 102–103. Changing by quasi-isomorphisms at the two ends preserves invertibility.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory Limits HomologicalComplex DerivedCategory BEDecalage.Residue
attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R] {X A B Y : CochainComplex (ModuleCat.{0} R) ℤ}

theorem iso_iff_square (a : X ⟶ A) (u : Q.obj A ⟶ Q.obj B)
    (v : Q.obj X ⟶ Q.obj Y) (b : Y ⟶ B) (ha : QuasiIso a) (hb : QuasiIso b)
    (e : Q.map a ≫ u = v ≫ Q.map b) : IsIso v ↔ IsIso u := by
  have h1 := (isIso_Q_map_iff_quasiIso _ _).mpr ha
  have h2 := (isIso_Q_map_iff_quasiIso _ _).mpr hb
  rw [← isIso_comp_left_iff (Q.map a) u,e,isIso_comp_right_iff]

theorem conjugate (a : X ⟶ A) (u : Q.obj A ⟶ Q.obj B)
    (v : Q.obj X ⟶ Q.obj Y) (b : Y ⟶ B) (ha : QuasiIso a)
    (e : Q.map a ≫ u = v ≫ Q.map b) :
    (by
      have := (isIso_Q_map_iff_quasiIso _ _).mpr ha
      exact inv (Q.map a) ≫ v ≫ Q.map b : Q.obj A ⟶ Q.obj B) = u := by
  have := (isIso_Q_map_iff_quasiIso _ _).mpr ha
  rw [← e,IsIso.inv_hom_id_assoc]

end Masullo.Complete.EInfinity.Levels
