module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarPath_Roof

/-!
# Naturality of derived roofs

Paper: Complete I.3.5.3.1, pp. 102–103. A comparison of spans over fixed endpoint maps identifies the derived arrows.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Levels

open CategoryTheory Limits HomologicalComplex BEDecalage.Residue DerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R]
variable {A B P X Y Z : CochainComplex (ModuleCat.{0} R) ℤ}

theorem roof_left (l : P ⟶ A) (r : P ⟶ B) (hl : QuasiIso l) :
    Q.map l ≫ roof l r hl = Q.map r := by
  have := (isIso_Q_map_iff_quasiIso _ l).mpr hl
  unfold roof
  rw [IsIso.hom_inv_id_assoc]

theorem roof_square (l : P ⟶ A) (r : P ⟶ B) (hl : QuasiIso l)
    (u : Z ⟶ X) (v : Z ⟶ Y) (hu : QuasiIso u) (a : X ⟶ A) (b : Y ⟶ B)
    (h : ∃ t : Z ⟶ P, t ≫ l = u ≫ a ∧ t ≫ r = v ≫ b) :
    Q.map a ≫ roof l r hl = roof u v hu ≫ Q.map b := by
  have := (isIso_Q_map_iff_quasiIso _ u).mpr hu
  apply (cancel_epi (Q.map u)).mp
  rw [← Category.assoc, ← Q.map_comp, roof_commutes l r hl _ b v h,
    ← Category.assoc (Q.map u),roof_left]

theorem roof_iso_iff (l : P ⟶ A) (r : P ⟶ B) (hl : QuasiIso l) :
    IsIso (roof l r hl) ↔ QuasiIso r := by
  have := (isIso_Q_map_iff_quasiIso _ l).mpr hl
  rw [← isIso_comp_left_iff (Q.map l),roof_left,isIso_Q_map_iff_quasiIso]

end Masullo.Complete.EInfinity.Levels
