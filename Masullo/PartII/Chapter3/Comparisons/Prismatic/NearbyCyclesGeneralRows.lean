module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralTotalFibre
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Value
public import StacksFrontier.Algebra.Homology.TotalComplexShortExact

/-!
# Passage between a descent map of finite fibres and the fibre of a descent square
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Total

open CategoryTheory Category Limits HomologicalComplex HomologicalComplex₂
open CochainComplex Preadditive

variable {B : Type*} [Category* B] [Abelian B] [HasCoproducts.{0} B]

local notation "Z" => ComplexShape.up ℤ
open NearbyRoof

variable {D : Type*} [Category* D] [Abelian D]
    {F G : D ⥤ CochainComplex B ℤ} [F.Additive] [G.Additive]

/-- Apply the cochain functor termwise and totalize. -/
@[expose] def rows (F : D ⥤ CochainComplex B ℤ) [F.Additive] :
    CochainComplex D ℤ ⥤ CochainComplex B ℤ :=
  F.mapHomologicalComplex Z ⋙ totalFunctor B Z Z Z

/-- The map of total complexes induced by a transformation on rows. -/
@[expose] def transform (η : F ⟶ G) : rows F ⟶ rows G :=
  Functor.whiskerRight (η.mapHomologicalComplex Z) (totalFunctor B Z Z Z)

variable (η : F ⟶ G) {U V : CochainComplex D ℤ} (f : U ⟶ V)

/-- Totalizing a diagram of finite fibres gives the finite fibre
on the total complex, with the same integer scalar. -/
@[expose] def rowsFiniteIso (F : D ⥤ CochainComplex B ℤ) [F.Additive] (m : ℕ) :
    (rows F).obj (finiteFibre m f) ≅ finiteFibre m ((rows F).map f) :=
  (totalFunctor B Z Z Z).mapIso (fibreValue F m f) ≪≫ finiteIso _ _

theorem rowsFiniteIso_square (m : ℕ) :
    (transform η).app (finiteFibre m f) ≫ (rowsFiniteIso f G m).hom =
      (rowsFiniteIso f F m).hom ≫
        fibreSquare m ((transform η).app U) ((transform η).app V) ((transform η).naturality f) := by
  let T := totalFunctor B Z Z Z
  let t := η.mapHomologicalComplex Z
  have h := fibreValue_functor η m f (t.naturality f)
  have w := finiteIso_square ((F.mapHomologicalComplex Z).map f)
    ((G.mapHomologicalComplex Z).map f) (t.app U) (t.app V) m (t.naturality f)
    ((transform η).naturality f)
  have k := (T.map_comp _ _).symm.trans ((congrArg T.map h).trans (T.map_comp _ _))
  exact (assoc _ _ _).symm.trans ((congrArg (· ≫ _) k).trans
    ((assoc _ _ _).trans ((congrArg (_ ≫ ·) w).trans (assoc _ _ _).symm)))

theorem transform_finite_iff (m : ℕ) :
    QuasiIso ((transform η).app (finiteFibre m f)) ↔
    QuasiIso (fibreSquare m ((transform η).app U) ((transform η).app V)
      ((transform η).naturality f)) :=
  quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (rowsFiniteIso f F m) (rowsFiniteIso f G m) (rowsFiniteIso_square η f m).symm)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Total
