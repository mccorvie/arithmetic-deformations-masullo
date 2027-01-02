module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedSourceComparison_Cofaces
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedReindexMap

/-!
# Identifying the reindexed chart comparison

Paper: Complete, II.3.8.2.1, pp. 208–209. The change of indexing category is
read with the same chosen injective complex on both sides. Both formulas
retain the maps of cofaces at chain level.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory
open StacksDraft.StupidFiltration
attribute [local instance] HasDerivedCategory.standard openLimits
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "upZ" => ComplexShape.up ℤ

variable {D E M : Type*} [Category* D] [Category* E] [Category* M]
  [Abelian D] [Abelian E] [Abelian M] [EnoughInjectives D] [EnoughInjectives E]
  (T : D ⥤ M) [T.Additive] (V : D ⥤ E) [V.Additive]

/-- The diagram calculation with identity coefficients and an equivalence
of diagram categories uses the same bounded-below injective replacement. -/
public theorem deriveDiagram_equivalence [V.IsEquivalence] (G : E ⥤ M) [G.Additive]
    (t : T ⋙ 𝟭 M ≅ V ⋙ G) (K : CochainComplex.Plus D) :
    deriveDiagram T V G (𝟭 M) t.hom (fun _ _ => inferInstance)
      (fun _ h => V.injective_obj_of_injective h) K
      (fun _ a ha _ => quasiIso_map_of_preservesHomology a V (hφ := ha)) =
    MarkedDescent.Reindex.compareDerived T V G t K := by
  have hn : K.obj.IsStrictlyGE K.property.choose := K.property.choose_spec
  exact deriveDiagram_resolution T V G t K
    (CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K.obj K.property.choose)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite


public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory CategoryTheory.Limits DerivedCategory HomologicalComplex
open Masullo.ADIV.Interpolation.HodgeTateSpectral CrystallineTower.Finite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.SectionModels
open _root_.Masullo.ADIV.PrimeComparison.CechCochains AlgebraicTopology
attribute [local instance] HasDerivedCategory.standard

universe u
variable {I : Type u} [SmallCategory I] {J : Type (u + 1)} [SmallCategory J]
  {R : Type u} [CommRing R]


section
attribute [local instance] openLimits chartEnough chartAdd chartConst
variable (e : J ≌ I)

/-- Compute the comparison with the raised cofaces through the explicit
resolution model of reindexing. -/
theorem sourceChartIso_eq_reindex (Z : I ⥤ CosimplicialObject (CommAlgCat.{u} R))
    (T : Plus (J ⥤ ModuleCat.{u+1} R))
    (a : Plus.ι.obj T ≅ largeObject R (cofaceModels (e.functor ⋙ Z))) :
    sourceChartIso e Z T a = Reindex.sourceComparison e Z T a := by
  rw [sourceChartIso_formula]
  erw [deriveDiagram_equivalence]
  rfl

end

/-- The coface comparison comes from inverse currying before localization. -/
theorem sourceCofaceIso_hom (Z : I ⥤ CosimplicialObject (CommAlgCat.{u} R)) :
    (sourceCofaceIso Z).hom = chartLimitMap (Reindex.kappa Z).hom := sourceCofaceIso_formula Z

end Masullo.ADIV.PrimeComparison.MarkedDescent
