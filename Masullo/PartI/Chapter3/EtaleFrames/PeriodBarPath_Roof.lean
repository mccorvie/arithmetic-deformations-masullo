module

public import Masullo.PartI.Chapter3.EtaleFrames.MultiplicativeBEDecalage_Cohomology

/-!
# Comparing two representatives of an arrow

Paper: Complete I.3.5.3.1, pp. 102–103. A span and a cochain map agreeing strictly after changing representatives define the same arrow after localization.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard
variable {A B P X Y : CochainComplex (ModuleCat.{0} R) ℤ}

/-- The forward arrow represented by a span of cochains. -/
@[expose] def roof (l : P ⟶ A) (r : P ⟶ B) (hl : QuasiIso l) : Q.obj A ⟶ Q.obj B := by
  have := (isIso_Q_map_iff_quasiIso _ l).mpr hl
  exact inv (Q.map l) ≫ Q.map r

theorem roof_commutes (l : P ⟶ A) (r : P ⟶ B) (hl : QuasiIso l)
    (a : X ⟶ A) (b : Y ⟶ B) (f : X ⟶ Y)
    (h : ∃ t : X ⟶ P, t ≫ l = a ∧ t ≫ r = f ≫ b) :
    Q.map a ≫ roof l r hl = Q.map f ≫ Q.map b := by
  obtain ⟨t,rfl,ht⟩ := h
  have := (isIso_Q_map_iff_quasiIso _ l).mpr hl
  unfold roof
  rw [Q.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, ← Q.map_comp, ht, Q.map_comp]

theorem roof_iff (l : P ⟶ A) (r : P ⟶ B) (hl : QuasiIso l)
    (a : X ⟶ A) (b : Y ⟶ B) (f : X ⟶ Y)
    (h : ∃ t : X ⟶ P, t ≫ l = a ∧ t ≫ r = f ≫ b)
    (ha : QuasiIso a) (hb : QuasiIso b) :
    QuasiIso r ↔ QuasiIso f := by
  obtain ⟨t,rfl,ht⟩ := h
  have := (quasiIso_iff_comp_right t l).mp ha
  rw [← quasiIso_iff_comp_left t r, ht, quasiIso_iff_comp_right]

end Masullo.Complete.EInfinity.BEDecalage.Residue
