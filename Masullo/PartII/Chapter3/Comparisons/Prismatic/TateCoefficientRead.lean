module

public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedPostcomposeIndexing
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomologyFactorsh

/-!
# Evaluation of a right derived functor on the chosen resolution

Complete II.3.8.1.2, p. 207. We compute the two ends of the chart
comparison before and after extension of the resolution by zero.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

open CategoryTheory CategoryTheory.Limits Stacks.DerivedIndexing DerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C]
  (U : C ⥤ D) [U.Additive] (T : D ⥤ E) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  (F : C) (n : ℕ)

local notation "I" => injectiveResolution F
local notation "ι" => ComplexShape.embeddingUpNat
local notation "K" => Functor.obj (U.mapHomologicalComplex (ComplexShape.up ℕ)) (InjectiveResolution.cocomplex I)
local notation "M" => Functor.obj (U.mapHomologicalComplex (ComplexShape.up ℤ)) (HomologicalComplex.extend (InjectiveResolution.cocomplex I) ι)
local notation "H" => homologyFunctor E (n : ℤ)

/-- Exact postcomposition on the chosen resolution commutes with the
classical comparison. -/
theorem postcompose_resolution :
    (U.rightDerivedCompIso T n).hom.app F ≫ T.map ((I).isoRightDerivedObj U n).hom =
      ((I).isoRightDerivedObj (U ⋙ T) n).hom ≫ (mapExactHomologyIso T K n).hom := by
  have h := mapHomotopyCategoryHomologyIso_hom_app_quotient T K n
  erw [rightDerivedCompIso_hom_app U T n F, h, isoRightDerivedObj_injectiveResolution U,
    isoRightDerivedObj_injectiveResolution (U ⋙ T), Category.assoc, Category.assoc,
    ← T.map_comp, Iso.inv_hom_id_app, T.map_id, Category.comp_id]
  rfl

private theorem evaluate_model {Y : DerivedCategory D} (L : CochainComplex D ℤ)
    (e : Y ≅ Q.obj L) :
    (T.mapDerivedCategoryHomologyIso n).hom.app Y ≫
      T.map ((homologyFunctor D (n : ℤ)).map e.hom) ≫
      T.map ((homologyFunctorFactors D (n : ℤ)).hom.app L) =
    (H).map (T.mapDerivedCategory.map e.hom ≫ T.mapDerivedCategoryFactors.hom.app L) ≫
      (homologyFunctorFactors E (n : ℤ)).hom.app ((T.mapHomologicalComplex _).obj L) ≫
      (mapExactHomologyIso T L (n : ℤ)).hom := by
  have he := (T.mapDerivedCategoryHomologyIso n).hom.naturality e.hom
  dsimp only [CategoryTheory.Functor.comp_map] at he
  erw [← Category.assoc, ← he, T.mapDerivedCategoryHomologyIso_hom_app_Q,
    (H).map_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    ← T.map_comp, Iso.inv_hom_id_app, T.map_id, Category.comp_id, Category.assoc]
  rfl

/-- The chart comparison computed on a specified model. -/
@[expose] def readResolution {Y : DerivedCategory D} (e : Y ≅ Q.obj M) :
    (H).obj (T.mapDerivedCategory.obj Y) ≅ ((U ⋙ T).rightDerived n).obj F :=
  (T.mapDerivedCategoryHomologyIso n).app Y ≪≫
    T.mapIso ((homologyFunctor D (n : ℤ)).mapIso e ≪≫
      (homologyFunctorFactors D (n : ℤ)).app M ≪≫
      (HomologicalComplex.homologyFunctor _ _ (n : ℤ)).mapIso
        (mapExtendIsoSymm U ι (I).cocomplex) ≪≫
      HomologicalComplex.extendHomologyIso K ι rfl ≪≫
      ((I).isoRightDerivedObj U n).symm) ≪≫ ((U.rightDerivedCompIso T n).app F).symm

theorem readResolution_hom {Y : DerivedCategory D} (e : Y ≅ Q.obj M) :
    (readResolution U T F n e).hom ≫ ((I).isoRightDerivedObj (U ⋙ T) n).hom ≫
        (mapExactHomologyIso T K n).hom =
      (H).map (T.mapDerivedCategory.map e.hom ≫ T.mapDerivedCategoryFactors.hom.app M) ≫
        (homologyFunctorFactors E (n : ℤ)).hom.app ((T.mapHomologicalComplex _).obj M) ≫
        (mapExactHomologyIso T M (n : ℤ)).hom ≫
        T.map (HomologicalComplex.homologyMap (mapExtendIsoSymm U ι (I).cocomplex).hom (n : ℤ)) ≫
        T.map ((K).extendHomologyIso ι (j := n) rfl).hom := by
  rw [← postcompose_resolution]
  simp only [readResolution, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
    Iso.app_hom, Iso.app_inv, CategoryTheory.Functor.map_comp, Category.assoc]
  erw [Iso.inv_hom_id_app_assoc, ← T.map_comp ((I).isoRightDerivedObj U n).inv,
    Iso.inv_hom_id, T.map_id, Category.comp_id]
  erw [← (H).map_comp_assoc]
  exact (reassoc_of% (evaluate_model T n M e)) _

local notation "K₁" => Functor.obj (T.mapHomologicalComplex (ComplexShape.up ℕ)) K
local notation "M₁" => Functor.obj (T.mapHomologicalComplex (ComplexShape.up ℤ)) M
local notation "u₀" => Iso.hom (mapExtendIsoSymm U ι (InjectiveResolution.cocomplex I))

private theorem read_cycle :
    HomologicalComplex.cyclesMap u₀ (n : ℤ) ≫ ((K).extendCyclesIso ι (j := n) rfl).hom ≫
      (K).iCycles n =
      (M).iCycles (n : ℤ) ≫ U.map ((I).cocomplex.extendXIso ι (i := n) rfl).hom := by
  have h := mapExtendXIsoSymm_hom_of_r_eq_some U ι (I).cocomplex
    (ComplexShape.Embedding.r_eq_some ι (rfl : (ι).f n = (n : ℤ)))
  erw [HomologicalComplex.extendCyclesIso_hom_iCycles, HomologicalComplex.cyclesMap_i_assoc]
  have h₁ : (u₀).f (n : ℤ) =
      U.map ((I).cocomplex.extendXIso ι (i := n) rfl).hom ≫
        ((K).extendXIso ι (i := n) rfl).inv := h
  erw [h₁, Category.assoc (U.map _), Iso.inv_hom_id, Category.comp_id]

/-- The change of cycles from the extended to the original resolution
respects the projection to cohomology. -/
theorem read_cycle_class :
    ∃ r : (M₁).cycles (n : ℤ) ⟶ T.obj ((K).cycles n),
      r ≫ T.map ((K).iCycles n) =
        (M₁).iCycles (n : ℤ) ≫ T.map (U.map ((I).cocomplex.extendXIso ι (i := n) rfl).hom) ∧
      r ≫ T.map ((K).homologyπ n) = (M₁).homologyπ (n : ℤ) ≫
        (mapExactHomologyIso T M (n : ℤ)).hom ≫
        T.map (HomologicalComplex.homologyMap u₀ (n : ℤ)) ≫
        T.map ((K).extendHomologyIso ι (j := n) rfl).hom := by
  refine ⟨(mapExactCyclesIso T M (n : ℤ)).hom ≫ T.map
    (HomologicalComplex.cyclesMap u₀ (n : ℤ) ≫ ((K).extendCyclesIso ι (j := n) rfl).hom), ?_, ?_⟩
  · rw [Category.assoc, ← T.map_comp, Category.assoc, read_cycle,
      T.map_comp, mapExactCyclesIso_hom_iCycles_assoc]
  · have hπ : (HomologicalComplex.cyclesMap u₀ (n : ℤ) ≫
        ((K).extendCyclesIso ι (j := n) rfl).hom) ≫ (K).homologyπ n =
        (M).homologyπ (n : ℤ) ≫ HomologicalComplex.homologyMap u₀ (n : ℤ) ≫
          ((K).extendHomologyIso ι (j := n) rfl).hom := by
      rw [Category.assoc, ← HomologicalComplex.homologyπ_extendHomologyIso_hom]
      exact (HomologicalComplex.homologyπ_naturality_assoc u₀ (n : ℤ) _).symm
    rw [Category.assoc, ← T.map_comp, hπ, T.map_comp, T.map_comp,
      homologyπ_mapExactHomologyIso_hom_assoc]


/-- Read a cycle of the evaluated complex in classical cohomology. -/
theorem readResolution_cycles :
    ∃ r : (M₁).cycles (n : ℤ) ⟶ (K₁).cycles n,
      r ≫ (K₁).iCycles n =
        (M₁).iCycles (n : ℤ) ≫ T.map (U.map ((I).cocomplex.extendXIso ι (i := n) rfl).hom) ∧
      r ≫ (K₁).homologyπ n ≫ (mapExactHomologyIso T K n).hom =
        (M₁).homologyπ (n : ℤ) ≫
        (mapExactHomologyIso T M (n : ℤ)).hom ≫
        T.map (HomologicalComplex.homologyMap u₀ (n : ℤ)) ≫
        T.map ((K).extendHomologyIso ι (j := n) rfl).hom := by
  obtain ⟨r, hr, hπ⟩ := read_cycle_class U T F n
  refine ⟨r ≫ (mapExactCyclesIso T K n).inv, ?_, ?_⟩
  · rw [Category.assoc, ← mapExactCyclesIso_hom_iCycles T K n, Iso.inv_hom_id_assoc, hr]
  · rw [Category.assoc, homologyπ_mapExactHomologyIso_hom, Iso.inv_hom_id_assoc, hπ]


/-- A cycle on the evaluated model gives a cycle on the original
resolution computing the same class through the chart comparison. -/
theorem readResolution_compare {Y : DerivedCategory D} (e : Y ≅ Q.obj M) :
    ∃ r : (M₁).cycles (n : ℤ) ⟶ (K₁).cycles n,
      r ≫ (K₁).iCycles n =
        (M₁).iCycles (n : ℤ) ≫ T.map (U.map ((I).cocomplex.extendXIso ι (i := n) rfl).hom) ∧
      r ≫ (K₁).homologyπ n ≫ ((I).isoRightDerivedObj (U ⋙ T) n).inv ≫
        (readResolution U T F n e).inv ≫
        (H).map (T.mapDerivedCategory.map e.hom ≫ T.mapDerivedCategoryFactors.hom.app M) ≫
        (homologyFunctorFactors E (n : ℤ)).hom.app M₁ = (M₁).homologyπ (n : ℤ) := by
  obtain ⟨r, hr, hπ⟩ := readResolution_cycles U T F n
  refine ⟨r, hr, ?_⟩
  let j := T.mapIso ((HomologicalComplex.homologyFunctor _ _ (n : ℤ)).mapIso
    (mapExtendIsoSymm U ι (I).cocomplex) ≪≫ (K).extendHomologyIso ι (j := n) rfl)
  have hj : j.hom = T.map (HomologicalComplex.homologyMap u₀ (n : ℤ)) ≫
        T.map ((K).extendHomologyIso ι (j := n) rfl).hom := T.map_comp _ _
  rw [← cancel_mono ((mapExactHomologyIso T M (n : ℤ)).hom ≫ j.hom), hj]
  simp only [Category.assoc]
  erw [← readResolution_hom U T F n e, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  exact hπ

end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
