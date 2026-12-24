module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Double
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Exact_Imports

/-!
# Exactness of totalization for abelian groups

In each degree take the coproduct of the short exact sequences on the
corresponding diagonal. This uses exactness of coproducts of abelian groups.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape Opposite

section

private def diagonalTerms (n : ℤ) :
    HomologicalComplex₂ AddCommGrpCat.{1} (.up ℤ) (.up ℤ) ⥤
      Discrete {i : ℤ × ℤ // i.1 + i.2 = n} ⥤ AddCommGrpCat.{1} where
  obj Z := Discrete.functor fun i => (Z.X i.val.1).X i.val.2
  map f := Discrete.natTrans fun i => (f.f i.as.val.1).f i.as.val.2
  map_id _ := NatTrans.ext (by rfl)
  map_comp _ _ := NatTrans.ext (by rfl)

private instance diagLimits (n : ℤ) : PreservesFiniteLimits (diagonalTerms n) := by
  constructor
  intro I _ _
  apply preservesLimitsOfShape_of_evaluation
  intro i
  exact inferInstanceAs (PreservesLimitsOfShape I
    (HomologicalComplex.eval (CochainComplex AddCommGrpCat.{1} ℤ) (.up ℤ) i.as.val.1 ⋙
      HomologicalComplex.eval _ _ i.as.val.2))

private instance diagColimits (n : ℤ) : PreservesFiniteColimits (diagonalTerms n) := by
  constructor
  intro I _ _
  apply preservesColimitsOfShape_of_evaluation
  intro i
  exact inferInstanceAs (PreservesColimitsOfShape I
    (HomologicalComplex.eval (CochainComplex AddCommGrpCat.{1} ℤ) (.up ℤ) i.as.val.1 ⋙
      HomologicalComplex.eval _ _ i.as.val.2))

local instance extZero : extendBoth.PreservesZeroMorphisms := by unfold extendBoth; infer_instance

local instance totalZero : (HomologicalComplex₂.totalFunctor AddCommGrpCat.{1}
    (.up ℤ) (.up ℤ) (.up ℤ)).PreservesZeroMorphisms where
  map_zero X Y := by
    change HomologicalComplex₂.total.map (0 : X ⟶ Y) (.up ℤ) = 0
    refine HomologicalComplex.hom_ext _ _ fun n =>
      HomologicalComplex₂.total.hom_ext _ fun i j h => ?_
    rw [HomologicalComplex₂.ιTotal_map, HomologicalComplex.zero_f, HomologicalComplex.zero_f,
      HomologicalComplex.zero_f, zero_comp, comp_zero]

private def diagIso (n : ℤ) :
    HomologicalComplex₂.totalFunctor AddCommGrpCat.{1} (.up ℤ) (.up ℤ) (.up ℤ) ⋙
      HomologicalComplex.eval _ _ n ≅ diagonalTerms n ⋙ colim := by
  refine NatIso.ofComponents (fun Z => Iso.refl _) ?_
  intro X Y f
  erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id]

private theorem total_exact
    (S : ShortComplex (HomologicalComplex₂ AddCommGrpCat.{1} (.up ℤ) (.up ℤ)))
    (h : S.ShortExact) : (S.map (HomologicalComplex₂.totalFunctor _ (.up ℤ) (.up ℤ) (.up ℤ))).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  have : AB4OfSize.{0} AddCommGrpCat.{1} := AB4OfSize_shrink.{0,1} _
  have : (diagonalTerms n ⋙ colim).Additive := Functor.additive_of_preserves_binary_products _
  exact ShortComplex.shortExact_of_iso (S.mapNatIso (diagIso n)).symm
    (h.map_of_exact (diagonalTerms n ⋙ colim))

private theorem extended_exact
    (S : ShortComplex (HomologicalComplex₂ AddCommGrpCat.{1} (.up ℕ) (.up ℕ)))
    (h : S.ShortExact) : (S.map extendBoth).ShortExact := by
  let E := (embeddingUpNat.extendFunctor AddCommGrpCat.{1}).mapHomologicalComplex (.up ℕ)
  refine embeddingUpNat.shortExact_map_extendFunctor (S := S.map E) ?_
  apply shortExact_of_degreewise_shortExact
  intro i
  exact embeddingUpNat.shortExact_map_extendFunctor (S := S.map (HomologicalComplex.eval _ _ i))
    ((shortExact_iff_degreewise_shortExact S).mp h i)

/-- The total quotient represents the cone of the map of total complexes. -/
theorem total_augmentation_exact {D : Type 1} [Category.{0} D] (J : GrothendieckTopology D)
    [HasSheafify J AddCommGrpCat.{1}] (U : SimplexCategory ⥤ Dᵒᵖ) {F : Sheaf J AddCommGrpCat.{1}}
    (I : InjectiveResolution F) :
    ∃ h : totalize.map (augmentation J U I) ≫ totalize.map (cokernel.π (augmentation J U I)) = 0,
      (ShortComplex.mk _ _ h).ShortExact := by
  have : totalize.PreservesZeroMorphisms := by unfold totalize extendBoth; infer_instance
  have hs := total_exact _ (extended_exact _ (augmentation_exact J U I))
  exact ⟨by rw [← totalize.map_comp, cokernel.condition, totalize.map_zero],hs⟩

end

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
