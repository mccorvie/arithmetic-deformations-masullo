module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Limits
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution

/-!
# Computing the derived limit on the small category

Paper: Complete Theorem II.3.8.2.1, p. 208. Resolve before raising the diagram to the universe of pointed tests.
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

/-- For any comparison on diagrams, derived sections agree after the universe change.
This statement involves a comparison in the derived category of diagrams. -/
theorem derivedLimit (K : I ⥤ CochainComplex (ModuleCat.{u} R) ℕ)
    (T : Plus (J ⥤ ModuleCat.{u + 1} R))
    (j : Plus.ι.obj T ≅ (H).mapDerivedCategory.obj (Plus.ι.obj (diagramPlus K))) :
    Nonempty (Plus.ι.obj ((diagramRlim R J).obj T) ≅
      (ModuleCat.uliftFunctor.{u + 1, u} R).mapDerivedCategory.obj (derivedDiagram K)) := by
  let W : CochainComplex (I ⥤ ModuleCat.{u} R) ℤ := (diagramComplex K).extend ComplexShape.embeddingUpNat
  have : W.IsStrictlyGE 0 := by unfold W; infer_instance
  obtain ⟨Z, _, hZ⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0 W
  let L := Z.cocomplex
  let L' : CochainComplex (J ⥤ ModuleCat.{u + 1} R) ℤ := (mc (H)).obj L
  have hl : ∀ n, Injective (L.X n) := fun n => by unfold L; infer_instance
  have hl' : ∀ n, Injective (L'.X n) := fun n => raised_injective R e _ (hl n)
  have : L'.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun n hn => (H).map_isZero (L.isZero_of_isStrictlyGE 0 n hn)
  have hz : IsIso (Q.map Z.ι) := (isIso_Q_map_iff_quasiIso _ _).mpr Z.quasiIso
  let sz := @asIso _ _ _ _ (Q.map Z.ι) hz
  let s : Plus.ι.obj (diagramPlus K) ≅ Q.obj L := sz
  let t : Plus.ι.obj T ≅ Q.obj L' := j ≪≫ (H).mapDerivedCategory.mapIso s ≪≫
    (H).mapDerivedCategoryFactors.app L
  obtain ⟨a⟩ := sections_of_injective (diagramPlus K) L hl s
  obtain ⟨b⟩ := sections_injective R T L' hl' t
  let U := ModuleCat.uliftFunctor.{u + 1,u} R
  exact ⟨b ≪≫ Q.mapIso ((NatIso.mapHomologicalComplex (raiseLimit R e) (.up ℤ)).app L).symm ≪≫
    (U.mapDerivedCategoryFactors.app ((mc lim).obj L)).symm ≪≫ U.mapDerivedCategory.mapIso a.symm⟩

end Masullo.ADIV.PrimeComparison.MarkedDescent
