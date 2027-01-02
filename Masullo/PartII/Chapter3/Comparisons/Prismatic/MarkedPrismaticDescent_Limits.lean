module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Raise

/-!
# Comparison of limits before and after universe change

Paper: Complete Theorem II.3.8.2.1, p. 208. Use exact reindexing and the comparison for injective diagrams.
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
local instance smallModuleLimits : HasLimitsOfSize.{u,u} (ModuleCat.{u+1} R) :=
  ModuleCat.hasLimitsOfSize.{u,u,u+1,u}
local notation:max "mc" L:arg => CategoryTheory.Functor.mapHomologicalComplex L (ComplexShape.up ℤ)

/-- Comparison before deriving the two functors. -/
def raiseLimit :
    (lim (J := I) (C := ModuleCat.{u} R)) ⋙ (ModuleCat.uliftFunctor.{u+1,u} R) ≅
      (H) ⋙ (lim (J := J) (C := ModuleCat.{u + 1} R)) :=
  let U := (Functor.whiskeringRight I _ _).obj (ModuleCat.uliftFunctor.{u+1,u} R)
  let T := (Functor.whiskeringLeft J I (ModuleCat.{u + 1} R)).obj e.functor
  preservesLimitNatIso (J := I) (ModuleCat.uliftFunctor.{u+1,u} R) ≪≫
    Functor.isoWhiskerLeft U (Functor.Initial.limIso (E := ModuleCat.{u + 1} R)
      e.functor).symm ≪≫ (Functor.associator U T lim).symm

instance raise_additive : (H).Additive := by
  unfold raiseDiagram
  infer_instance

instance raise_finiteLimits : PreservesFiniteLimits (H) := by
  apply preservesFiniteLimits_of_evaluation
  intro j
  exact comp_preservesFiniteLimits ((evaluation I (ModuleCat.{u} R)).obj (e.functor.obj j))
    (ModuleCat.uliftFunctor.{u+1,u} R)

instance raise_finiteColimits : PreservesFiniteColimits (H) := by
  apply preservesFiniteColimits_of_evaluation
  intro j
  exact comp_preservesFiniteColimits ((evaluation I (ModuleCat.{u} R)).obj (e.functor.obj j))
    (ModuleCat.uliftFunctor.{u+1,u} R)

theorem raise_exact : (H).PreservesHomology := by
  infer_instance

/-- Compute the derived limit of a diagram of large modules by any bounded below
complex of injective diagrams resolving it. -/
theorem sections_injective (K : Plus (J ⥤ ModuleCat.{u + 1} R))
    (L : CochainComplex (J ⥤ ModuleCat.{u + 1} R) ℤ)
    [L.IsStrictlyGE 0] (hL : ∀ n, Injective (L.X n)) (i : Plus.ι.obj K ≅ Q.obj L) :
    Nonempty (Plus.ι.obj ((diagramRlim R J).obj K) ≅
      Q.obj ((lim.mapHomologicalComplex _).obj L)) := by
  let Z : CochainComplex (InjectiveObject (J ⥤ ModuleCat.{u + 1} R)) ℤ :=
    HomologicalComplex.liftObjectProperty _ L hL
  have hZ : Z.IsStrictlyGE 0 := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    exact inferInstanceAs (L.IsStrictlyGE 0)
  let F := lim (J := J) (C := ModuleCat.{u + 1} R)
  let D := (InjectiveObject.ι (J ⥤ ModuleCat.{u + 1} R)).mapCochainComplexPlus.obj ⟨Z, 0, hZ⟩
  let k : K ≅ Plus.Q.obj D := Plus.ι.preimageIso i
  exact ⟨Plus.ι.mapIso (F.rightDerivedFunctorPlus.mapIso k ≪≫
    (asIso (F.rightDerivedFunctorPlusUnit.app D)).symm) ≪≫
    (Plus.QCompιIso _).app (F.mapCochainComplexPlus.obj D)⟩

end Masullo.ADIV.PrimeComparison.MarkedDescent
