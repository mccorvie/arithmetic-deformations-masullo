module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Diagrams

/-!
# The squares in the module category of each row

Read the polynomial squares at a single chart, degree and element.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open AlgebraicGeometry CategoryTheory DerivedCategory
open Masullo.PartII.Chapter2 (Chart)
open PerfectTower SpecialDiagonal SmoothLift AmbientDeRham

universe u
attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}


open AmbientForms (restrict)
open AlternatingRoof (onBase)

section Orders

variable (a : SimplexCategory) (s : ChartSection C a.len n)

/-- Reduction of the ring projection in the bundled presentation. -/
theorem rings_down (h : r ≤ n) (C : Chart g) :
    rings f C a n ≫ AlternatingRoof.down f C a h =
      middleDown f a h C ≫ Functor.whiskerRight (rings f C a r)
        (restrict (levelMap C a h).hom.toRingHom) := by
  apply NatTrans.ext
  funext W
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (NatTrans.congr_app (PolynomialRoof.toRings_transition f C a h) W) q) x

/-- Reduction of the ordinary forms projection. -/
theorem deRham_down (h : r ≤ n) :
    deRham f C a n s ≫ ordinaryDown f a s h =
      middleDown f a h C ≫ Functor.whiskerRight (deRham f C a r (reduceSection a h s))
        (restrict (levelMap C a h).hom.toRingHom) := by
  apply NatTrans.ext
  funext W
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (NatTrans.congr_app (PolynomialRoof.toForms_transition f a s h) W) q) x

end Orders

section Transport

variable (t : C ⟶ D) (θ : a ⟶ b) (s : ChartSection C a.len n) (v : ChartSection D b.len n)

/-- Transport of the ring projection. -/
theorem rings_change (n : ℕ+) :
    Functor.whiskerLeft (transport f t) (rings f C a n) ≫ AlternatingRoof.onNerve f t θ n =
      middleChange f t θ n ≫ Functor.whiskerRight (rings f D b n) (restrict (onBase t θ n)) := by
  apply NatTrans.ext
  funext W
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (NatTrans.congr_app (PolynomialRoof.toRings_baseChange f t θ (le_refl n)) W) q) x

/-- Transport of the ordinary forms projection over a compatible pair. -/
theorem deRham_change (h : v.hom.comp (baseChartMap t).toRingHom =
    (baseTruncationMap t θ (le_refl n)).toRingHom.comp s.hom) :
    Functor.whiskerLeft (transport f t) (deRham f C a n s) ≫ ordinaryChange f t θ s v h =
      middleChange f t θ n ≫ Functor.whiskerRight (deRham f D b n v) (restrict (onBase t θ n)) := by
  apply NatTrans.ext
  funext W
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (NatTrans.congr_app (PolynomialRoof.toForms_baseChange f t θ (le_refl n) s v h) W) q) x

end Transport

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
