module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralTotalReduction
public import Mathlib.Algebra.Homology.TotalComplexShift

/-!
# The derived fibre of the reduced map on the total complex
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Total

open CategoryTheory Category Limits HomologicalComplex HomologicalComplex₂
open CochainComplex Preadditive

variable {B : Type*} [Category* B] [Abelian B] [HasCoproducts.{0} B]

local notation "Z" => ComplexShape.up ℤ
variable {K L : HomologicalComplex₂ B (.up ℤ) (.up ℤ)} (f : K ⟶ L)

open NearbyRoof

local notation "S" => CategoryTheory.shiftFunctor (CochainComplex B ℤ) (-1 : ℤ)

/-- Interchange of the actual finite fibre with totalization, using
the sign convention of the outer differential. -/
@[expose] def finiteIso (m : ℕ) :
    total (finiteFibre m f) Z ≅ finiteFibre m (total.map f Z) :=
  totalShift₁Iso (mappingCone (reduceMap m f)) (-1 : ℤ) ≪≫ (S).mapIso (doubleIso f m)

variable {K₁ L₁ : HomologicalComplex₂ B (.up ℤ) (.up ℤ)} (g : K₁ ⟶ L₁)
    (a : K ⟶ K₁) (b : L ⟶ L₁)

private theorem shifted {U V : HomologicalComplex₂ B (.up ℤ) (.up ℤ)}
    {W Y : CochainComplex B ℤ} (x : U ⟶ V) (y : W ⟶ Y)
    (u : U.total Z ⟶ W) (v : V.total Z ⟶ Y) (h : total.map x Z ≫ v = u ≫ y) :
    total.map ((shiftFunctor₁ B (-1 : ℤ)).map x) Z ≫
        (V.totalShift₁Iso (-1)).hom ≫ (S).map v =
      ((U.totalShift₁Iso (-1)).hom ≫ (S).map u) ≫ (S).map y := by
  rw [← assoc, totalShift₁Iso_hom_naturality, assoc, assoc, ← (S).map_comp]
  exact congrArg (_ ≫ ·) (((S).map_comp _ _).symm.trans (congrArg (S).map h))

theorem finiteIso_square (m : ℕ) (h : f ≫ b = a ≫ g)
    (w : total.map f Z ≫ total.map b Z = total.map a Z ≫ total.map g Z) :
    total.map (fibreSquare m a b h) Z ≫ (finiteIso g m).hom =
      (finiteIso f m).hom ≫ fibreSquare m (total.map a Z) (total.map b Z) w :=
  shifted _ _ _ _ (doubleIso_square f g a b m
    ((reduceMap_comp m f b).symm.trans ((congrArg (reduceMap m) h).trans (reduceMap_comp m a g)))
    ((reduceMap_comp m _ _).symm.trans ((congrArg (reduceMap m) w).trans (reduceMap_comp m _ _))))

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Total
