module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Faces
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Bounded
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Ordinary
public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Comparison
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Finite

/-!
# Reduction of the actual row along the coefficient transition
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory Limits DerivedCategory AlgebraicGeometry
open Masullo.PartII.Chapter2 (Chart)
open PerfectTower SpecialDiagonal SmoothLift AmbientDeRham ChartCech DiagramRoof
open FiniteRoof
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f] [IsProper f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}

private theorem identity_cartesian (M : MixedChart g f) :
    IsPullback (Spec.map (𝟙 M.fibre.U.left.unop)) M.fibre.U.hom M.fibre.U.hom
      (fibreSourceMap f (𝟙 M.base)) := by
  rw [Spec.map_id, fibreSourceMap_id]
  exact IsPullback.of_id_fst

theorem down_mate (a : SimplexCategory) (s : ChartSection C a.len n) (h : r ≤ n)
    (W : Chart (fibreStructure f C)) (k : ℕ) :
    IsIso (mate (levelMap C a h).hom.toRingHom
      (((ordinary f C a n s).map (𝟙 W)).f k ≫ ((ordinaryDown f a s h).app W).f k)) := by
  erw [(ordinary f C a n s).map_id, HomologicalComplex.id_f, Category.id_comp]
  exact ordinary_mate (𝟙 ((fibreInclusion f C).obj W)) (𝟙 a) h s (reduceSection a h s)
    (s.change_comp (𝟙 C) (𝟙 a) h) (identity_cartesian f _) k

private theorem down_of_finite (a : SimplexCategory) (s : ChartSection C a.len n) (h : r ≤ n)
    {J : Type u} [PartialOrder J] [Finite J] (Z : J ⥤ Chart (fibreStructure f C))
    (hs : IsIso (pull Z (plus (ordinary f C a n s))))
    (ht : IsIso (pull Z (plus (ordinary f C a r (reduceSection a h s))))) :
    IsIso (scalarTranspose (levelMap C a h).hom.toRingHom (down f a s h).hom) := by
  have hf : BoundedFlat (VerticalTotal.degreewise.obj (Z ⋙ ordinary f C a n s)) :=
    bounded_level f Z a s
  exact arrow_transpose (levelMap C a h).hom.toRingHom
    (X := ordinary f C a n s) (Y := ordinary f C a r (reduceSection a h s))
    (w := 𝟭 _) (Z := Z) (V := Z) (𝟙 Z) (ordinaryDown f a s h)
    hs ht
    hf (fun k j ↦ down_mate f a s h (Z.obj j) k)

/-- Paper: Complete II.3.5.2.2, p. 190. Derived scalar extension along
the transition agrees with reduction of the chosen smooth lift. -/
theorem down_isIso (a : SimplexCategory) (s : ChartSection C a.len n) (h : r ≤ n) :
    IsIso (scalarTranspose (levelMap C a h).hom.toRingHom (down f a s h).hom) := by
  obtain ⟨I, hI, U, ha, hc⟩ := fibre_cover f C
  obtain ⟨Z, hz⟩ := label_cover f C U ha
  exact down_of_finite f a s h Z
    (forms_restriction Z a s U hc (fun j ↦ (hz j).1) (fun j ↦ (hz j).2))
    (forms_restriction Z a (reduceSection a h s) U hc (fun j ↦ (hz j).1) (fun j ↦ (hz j).2))

/-- Paper: Complete II.3.5.2.2, p. 190. The transpose of the specified
row transition is invertible for every decrease of positive order. -/
theorem transition_isIso (C : Chart g) (a : SimplexCategory) (h : r ≤ n) :
    IsIso (scalarTranspose (levelMap C a h).hom.toRingHom (rowTransition f C a h).hom) := by
  obtain ⟨s⟩ := nonempty_chartSection C a.len n
  exact (transition_iff f a s h).mpr (down_isIso f a s h)

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
