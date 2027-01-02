module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_DerivedLimits
import Mathlib.Algebra.Homology.Functor
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# Comparison after transposing diagrams of complexes

Paper: Complete Theorem II.3.8.2.1, p. 208. Raise coefficients and reindex the diagram before taking its derived limit.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.StringCobar
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard

universe u

variable {I : Type u} [SmallCategory I] {J : Type (u + 1)} [SmallCategory J]
  (R : Type u) [CommRing R] (e : J ≌ I)
open Masullo.ADIV.Interpolation.HodgeTateSpectral
attribute [local instance] diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

local notation "H" => raiseDiagram R e
local notation:max "mc" L:arg => CategoryTheory.Functor.mapHomologicalComplex L (ComplexShape.up ℤ)
open HomologicalComplex
local notation "E₊" => ComplexShape.embeddingUpNat


/-- A nonnegative complex with values in large modules on the larger category. -/
@[expose] def transposeLarge (K : J ⥤ CochainComplex (ModuleCat.{u + 1} R) ℕ) :
    CochainComplex (J ⥤ ModuleCat.{u + 1} R) ℕ where
  X n := K ⋙ HomologicalComplex.eval _ _ n
  d m n :=
    { app := fun t => (K.obj t).d m n
      naturality := fun _ _ i => (K.map i).comm m n }
  shape m n h := NatTrans.ext (funext fun t => (K.obj t).shape m n h)
  d_comp_d' m n k _ _ := NatTrans.ext (funext fun t => (K.obj t).d_comp_d m n k)

/-- Localize on the category of diagrams, after extending by zero. -/
@[expose] def largeObject (K : J ⥤ CochainComplex (ModuleCat.{u + 1} R) ℕ) :
    DerivedCategory (J ⥤ ModuleCat.{u + 1} R) :=
  Q.obj ((transposeLarge R K).extend E₊)

theorem large_quasiIso {K L : J ⥤ CochainComplex (ModuleCat.{u + 1} R) ℕ}
    (α : K ⟶ L) (h : ∀ i, QuasiIso (α.app i)) :
    Nonempty (largeObject R K ≅ largeObject R L) := by
  let a : transposeLarge R K ⟶ transposeLarge R L :=
    { f := fun n => Functor.whiskerRight α (HomologicalComplex.eval _ _ n)
      comm' := fun n m _ => NatTrans.ext (funext fun i => (α.app i).comm n m) }
  have hq : QuasiIso a := (quasiIso_iff_evaluation _).mpr fun i => h i
  have : QuasiIso (extendMap a E₊) := (quasiIso_extendMap_iff a E₊).mpr hq
  let c := asIso (Q.map (extendMap a E₊))
  exact ⟨c⟩

/-- The large diagram from the lifted nonnegative complexes agrees with
the exact functor on the derived category of small diagrams. -/
def raiseIso (K : I ⥤ CochainComplex (ModuleCat.{u} R) ℕ) :
    largeObject R (e.functor ⋙ K ⋙
      (ModuleCat.uliftFunctor.{u + 1,u} R).mapHomologicalComplex (.up ℕ)) ≅
        (H).mapDerivedCategory.obj (Plus.ι.obj (diagramPlus K)) :=
  Q.mapIso (mapHomologicalComplexExtendIso (H) (diagramComplex K) E₊) ≪≫
    ((H).mapDerivedCategoryFactors.app ((diagramComplex K).extend E₊)).symm

end Masullo.ADIV.PrimeComparison.MarkedDescent
