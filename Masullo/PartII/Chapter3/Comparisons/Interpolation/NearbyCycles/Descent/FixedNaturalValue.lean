module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalFinite
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalUniverse

/-! Complete II.3.8.4.1, p. 211. The finite value of a Laurent diagram. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


open ArtinSchreier
variable {X Y : CosimplicialObject CommRingCat.{u}} (a : X ⟶ X) (b : Y ⟶ Y)
local notation "red" => FiniteFixed.derivedReduction

/-- Paper: Complete (II.3.8.4.3), p. 211. The lifted finite fixed fibre on
the alternating Laurent complex. -/
@[expose] def value (m : ℕ) : DerivedCategory AddCommGrpCat.{u+1} :=
  FiniteFixed.lift.obj (finiteFixedPoints (cochains.obj X) (cochains.map a) m)

/-- The coefficient section is the reduction of the integral fixed cocycle
through the two changes of cone order. -/
@[expose] def valueOne (m : ℕ) : (red m).obj scalar.{u} ⟶ value a m :=
  (red m).map (fixedOne a) ≫ (finiteIso (cochains.map a) m).hom

variable (t : X ⟶ Y)

private theorem rows_comm (h : a ≫ t = t ≫ b) :
    cochains.map a ≫ cochains.map t = cochains.map t ≫ cochains.map b := by
  rw [← Functor.map_comp, h, Functor.map_comp]

/-- Restrict by the actual fixed map on reduced cochains. -/
def valueMap (h : a ≫ t = t ≫ b) (m : ℕ) : value a m ⟶ value b m :=
  FiniteFixed.lift.map (finiteMap _ _ _ (rows_comm a b t h) m)

theorem value_natural (h : a ≫ t = t ≫ b) (m : ℕ) :
    (red m).map (Choices.induced a b t h) ≫ (finiteIso (cochains.map b) m).hom =
      (finiteIso (cochains.map a) m).hom ≫ valueMap a b t h m := by
  rw [Choices.induced_eq a b t h (rows_comm a b t h)]
  exact finite_natural _ _ _ (rows_comm a b t h) m

theorem valueMap_one (h : a ≫ t = t ≫ b) (m : ℕ) :
    valueOne a m ≫ valueMap a b t h m = valueOne b m := by
  unfold valueOne
  erw [assoc, ← value_natural, ← assoc, ← Functor.map_comp, fixedOne_natural]

theorem valueOne_coefficients {m n i j : ℕ} (h : m * j = i * n) :
    (derivedCoefficientMap h).app scalar.{u} ≫ valueOne a n =
      valueOne a m ≫ FiniteFixed.lift.map (finiteCoefficient (cochains.map a) h) := by
  unfold valueOne
  erw [← assoc, ← (derivedCoefficientMap h).naturality (fixedOne a), assoc,
    finite_coefficients, assoc ((red m).map (fixedOne a))]
  rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
