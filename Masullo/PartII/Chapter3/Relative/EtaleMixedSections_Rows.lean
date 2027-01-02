module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSections_Fibre
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSections_Evaluation
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSections_Tower
public import Masullo.PartII.Chapter3.Relative.EtaleMixedAlternatingRoof_Derived

/-!
# Invariance of the reduced rows under label enlargement
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.Sections

open AlgebraicGeometry CategoryTheory Limits
open Masullo.PartII.Chapter2 (Chart chartScalars)
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}
  {M L T : MixedChart g f}

open PerfectTower DiagramRoof FullComparison SmoothLift

variable [Smooth g] [Smooth f] (M : MixedChart g f) (a : SimplexCategory)

/-- Paper: Complete II.3.5.2.3, p. 191. After taking the totalization in b
at any finite order, adjoining the base labels induces a quasi-isomorphism. -/
theorem row_add (n : ℕ+) :
    QuasiIso ((rowTotalization f M.base a n).obj.asFunctor.map (addLabels M)) := by
  obtain ⟨s⟩ := nonempty_chartSection M.base a.len n
  apply (test (addLabels M) (AlternatingRoof.inclusion f M.base a n)
    (AlternatingRoof.inclusion_quasiIso f M.base a n)).mpr
  apply (test (addLabels M) (plusMap (rings f M.base a n))
    (plusMap_quasiIso _ (rings_quasiIso f M.base a n))).mp
  apply (test (addLabels M) (plusMap (deRham f M.base a n s))
    (plusMap_quasiIso _ (deRham_quasiIso f M.base a n s))).mpr
  have := plus_iso (ordinary f M.base a n s) (addLabels M) (forms_add M a n s)
  infer_instance

/-- Paper: Complete II.3.5.2.3, p. 191. The enlargement is an equivalence
on the actual reduced fibre totalization, before taking chart limits. -/
theorem special_add :
    QuasiIso ((specialTotalization f M.base a).obj.asFunctor.map (addLabels M)) :=
  tower_quasi (rows_isTowerLimit (f := f) M.base a) (addLabels M) (fun n ↦ row_add M a n.succPNat)

end Masullo.PartII.Chapter3.EtaleMixed.Sections
