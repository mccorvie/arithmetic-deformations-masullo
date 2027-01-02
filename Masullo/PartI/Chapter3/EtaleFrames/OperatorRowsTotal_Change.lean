module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsTotal_Cochains

/-!
# Changing coefficients in the Čech total complex

Paper: Complete I.3.5.3.1, pp. 102–103. We need the comparison in the direction from the total of the image to the image of the total. This allows a direct calculation on the two axes.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open DerivedCech Simplicial AlgebraicTopology

attribute [local instance] HasDerivedCategory.standard

namespace CoverRows

open ComplexShape HomologicalComplex₂.TotalMap

variable {X Y : Type*} [Category* X] [Category* Y] [Abelian X] [Abelian Y] (F : X ⥤ Y) [F.Additive]

local notation "Ch" B:max => CochainComplex B ℤ
local notation "ac" B:max => alternatingCofaceMapComplex B
local notation "ch" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "emb" => ComplexShape.embeddingUpNat

variable (Z : CosimplicialObject (CochainComplex X ℤ))

/-- The map from the double complex of the image to the image of the double complex. -/
@[expose] def doubleAcross :
    cechDouble.obj (Z ⋙ ch F) ⟶ mapBicomplex F (cechDouble.obj Z) :=
  (HomologicalComplex₂.flipFunctor _ _ _).map (mapChains (ch F) Z).hom

theorem doubleAcross_f (p : ℤ) (n : ℕ) :
    (cechDoubleTerm (Z ⋙ ch F) p n).inv ≫ ((doubleAcross F Z).f p).f (n : ℤ) =
      F.map (cechDoubleTerm Z p n).inv := by
  have e := congrArg (fun f => HomologicalComplex.Hom.f f p) (mapChains_f (ch F) Z n)
  have he : ((doubleAcross F Z).f p).f (n : ℤ) =
      (cechDoubleTerm (Z ⋙ ch F) p n).hom ≫ F.map (cechDoubleTerm Z p n).inv := e
  rw [he, Iso.inv_hom_id_assoc]

variable [∀ x : CosimplicialObject (CochainComplex X ℤ), (cechDouble.obj x).HasTotal (up ℤ)]
    [∀ y : CosimplicialObject (CochainComplex Y ℤ), (cechDouble.obj y).HasTotal (up ℤ)]
    [∀ x : CosimplicialObject (CochainComplex X ℤ), (mapBicomplex F (cechDouble.obj x)).HasTotal (up ℤ)]

/-- A comparison of total complexes which does not need preservation of countable coproducts. -/
@[expose] def totalAcross :
    cechTotal.obj (Z ⋙ ch F) ⟶ (ch F).obj (cechTotal.obj Z) :=
  HomologicalComplex₂.total.map (doubleAcross F Z) (up ℤ) ≫ totalMap F (cechDouble.obj Z)

theorem totalAcross_f (p : ℤ) (n : ℕ) (k : ℤ) (h : p + (n : ℤ) = k) :
    (cechDoubleTerm (Z ⋙ ch F) p n).inv ≫
      (cechDouble.obj (Z ⋙ ch F)).ιTotal (up ℤ) p (n : ℤ) k h ≫ (totalAcross F Z).f k =
    F.map ((cechDoubleTerm Z p n).inv ≫ (cechDouble.obj Z).ιTotal (up ℤ) p (n : ℤ) k h) := by
  unfold totalAcross
  erw [HomologicalComplex.comp_f, HomologicalComplex₂.ιTotal_map_assoc]
  erw [ι_totalMapf, ← Category.assoc, doubleAcross_f, F.map_comp]
  rfl

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
