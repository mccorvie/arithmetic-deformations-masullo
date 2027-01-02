module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedAlternatingRoof_Change
public import Masullo.PartII.Chapter3.Relative.EtaleMixedAlternatingRoof_Extend
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Special

/-!
# The normalized row and the derived limit of the crystalline nerve

Complete II.3.5.2.2, pp. 189–190. We use the given normalized row maps
for changes of order and for transport along base charts.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.AlternatingRoof

open CategoryTheory AlgebraicGeometry DerivedCategory
open Masullo.Foundations.ChartSite
open Masullo.PartII.Chapter2 (Chart)
open PerfectTower

universe u
attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f]
  {C D : Chart g} {a b : SimplexCategory} {q r : ℕ+}


section Comparison

variable (C : Chart g) (a : SimplexCategory) (n : ℕ+)

/-- The comparison starts at the normalized row before any derived functor is applied. -/
@[expose] def inclusion : rowTotalization f C a n ⟶ DiagramRoof.plus (diagram f C a n) :=
  extendComparison (algebraOver (rowCone f C a n)) (compareNat f C a n)

/-- Paper: Complete II.3.5.2.2, p. 189. The comparison is a quasi-isomorphism
of diagrams over the base truncation. -/
theorem inclusion_quasiIso : QuasiIso (inclusion f C a n).hom := by
  refine extendComparison_quasiIso _ (compareNat f C a n) ?_
  exact quasiIso_of_isIso (VerticalTotal.degreewise.mapIso (diagramIso f C a n)).hom

/-- Paper: Complete II.3.5.2.2, p. 189. Comparison of derived limits with
the actual row complex, still over the finite base. -/
@[expose] def rowIso :
    rowComplex f C a n ≅ DiagramRoof.sections (DiagramRoof.plus (diagram f C a n)) :=
  DiagramRoof.compare (inclusion f C a n) (inclusion_quasiIso f C a n)

end Comparison

section Changes

/-- The chain comparison intertwines the given reduction of rows. -/
theorem inclusion_down (C : Chart g) (a : SimplexCategory) (h : r ≤ q) :
    (pullDiagram (𝟭 _) (levelRing C a q)).mapCochainComplexPlus.map (inclusion f C a q) ≫
        DiagramRoof.change (X := diagram f C a q) (U := diagram f C a r) (𝟭 _) (levelMap C a h).hom.toRingHom (down f C a h) =
      (rowDown f C a h).cochains ≫ (restrictDiagram (rowDown f C a h).ringHom _).mapCochainComplexPlus.map
        (inclusion f C a r) :=
  extendComparison_square (rowDown f C a h) (compareNat f C a q) (compareNat f C a r)
    (down f C a h) (compareNat_down f C a h)

/-- The chain comparison intertwines the change of base on normalized cochains. -/
theorem inclusion_change (t : C ⟶ D) (θ : a ⟶ b) (n : ℕ+) :
    (pullDiagram (transport f t) (levelRing C a n)).mapCochainComplexPlus.map (inclusion f C a n) ≫
        DiagramRoof.change (transport f t) (levelChange t θ n).hom.toRingHom
          (transportMap f t θ n) =
      (rowChange f t θ n).cochains ≫
        (restrictDiagram (rowChange f t θ n).ringHom _).mapCochainComplexPlus.map (inclusion f D b n) :=
  extendComparison_square (rowChange f t θ n) (compareNat f C a n) (compareNat f D b n)
    (transportMap f t θ n) (compareNat_change f t θ n)

/-- The order change on the nerve computes the given derived transition. -/
theorem rowIso_down (C : Chart g) (a : SimplexCategory) (h : r ≤ q) :
    (rowIso f C a q).hom ≫
        DiagramRoof.arrow (X := diagram f C a q) (U := diagram f C a r) (𝟭 _) (levelMap C a h).hom.toRingHom (down f C a h) =
      rowTransition f C a h ≫
        (ModuleCat.restrictScalars.{u} (levelMap C a h).hom.toRingHom).mapDerivedCategoryPlus.map
          (rowIso f C a r).hom :=
  DiagramRoof.compare_square (w := 𝟭 _) (σ := (levelMap C a h).hom.toRingHom) (inclusion f C a q) (inclusion f C a r)
    (inclusion_quasiIso f C a q) (inclusion_quasiIso f C a r)
    (rowDown f C a h).cochains _ (inclusion_down f C a h)

/-- The transported nerve arrow computes the given derived row base change. -/
theorem rowIso_change (t : C ⟶ D) (θ : a ⟶ b) (n : ℕ+) :
    (rowIso f C a n).hom ≫
        DiagramRoof.arrow (transport f t) (levelChange t θ n).hom.toRingHom
          (transportMap f t θ n) =
      rowBaseChange f t θ n ≫
        (ModuleCat.restrictScalars.{u} (levelChange t θ n).hom.toRingHom).mapDerivedCategoryPlus.map
          (rowIso f D b n).hom :=
  DiagramRoof.compare_square (w := transport f t) (σ := (levelChange t θ n).hom.toRingHom) (inclusion f C a n) (inclusion f D b n)
    (inclusion_quasiIso f C a n) (inclusion_quasiIso f D b n)
    (rowChange f t θ n).cochains _ (inclusion_change f t θ n)

end Changes

end Masullo.PartII.Chapter3.EtaleMixed.AlternatingRoof
