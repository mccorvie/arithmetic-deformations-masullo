module

public import Masullo.Foundations.ChartSite.Comparison

/-!
# Quasi-coherent modules in degree zero and the Zariski comparison

`Masullo.Foundations.ChartSite.zariski_hypercohomology_iso` is stated for complexes of modules with
quasi-coherent cohomology, as needed in Part II. Complete Theorem I.2.1.2.1, p. 55, concerns a single
module: "For any module quasi-coherent on each `T_i`, its cohomology is unchanged if we use the Zariski
topology on the `T_i`". Here the hypotheses on complexes are verified for a quasi-coherent module in
degree zero. The diagram `D` is arbitrary.
-/

public section
noncomputable section

namespace Masullo.Foundations.ChartSite

open AlgebraicGeometry CategoryTheory Opposite Limits

universe u v

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {I : Type v} [Category.{u} I] [EssentiallySmall.{u} I]
variable {D : I ⥤ CommAlgCat.{u} A}

section Helpers

private theorem qsite_zariskiModel_of_zero_d
    (K : CochainComplex.Plus (Sheaf (EtaleChart.topology D) (ModuleCat.{u} A)))
    (hK : ∀ i j, K.obj.d i j = 0) :
    IsZariskiModel (K := K) (M := (toZariski D).mapCochainComplexPlus.obj K) (𝟙 _) := by
  have hM : ∀ i j, ((toZariski D).mapCochainComplexPlus.obj K).obj.d i j = 0 := fun i j => by
    show (toZariski D).map (K.obj.d i j) = 0
    rw [hK i j]
    exact Functor.map_zero _ _ _
  refine ⟨fun q => ?_⟩
  have hn : (ComplexShape.up ℤ).next q = q + 1 := ComplexShape.next_eq' _ (rfl : q + 1 = q + 1)
  have hp : (ComplexShape.up ℤ).prev q = q - 1 := ComplexShape.prev_eq' _ (by simp : q - 1 + 1 = q)
  have h1 : IsIso (K.obj.iCycles q) :=
    K.obj.isIso_iCycles q (q + 1) hn (hK q (q + 1))
  have h2 : IsIso (K.obj.homologyπ q) := K.obj.isIso_homologyπ (q - 1) q hp (hK _ _)
  have h3 : IsIso (((toZariski D).mapCochainComplexPlus.obj K).obj.iCycles q) :=
    _root_.HomologicalComplex.isIso_iCycles _ q (q + 1) hn (hM q (q + 1))
  have h4 : IsIso (((toZariski D).mapCochainComplexPlus.obj K).obj.homologyπ q) :=
    _root_.HomologicalComplex.isIso_homologyπ _ (q - 1) q hp (hM _ _)
  let F := toZariski D
  let M := F.mapCochainComplexPlus.obj K
  let z : M.obj.cycles q ⟶ F.obj (K.obj.cycles q) := M.obj.iCycles q ≫ F.map (inv (K.obj.iCycles q))
  have hz : IsIso z := by
    have : IsIso (F.map (inv (K.obj.iCycles q))) := inferInstance
    exact IsIso.comp_isIso
  have hz2 : z ≫ F.map (K.obj.iCycles q) = M.obj.iCycles q ≫ (𝟙 M : M ⟶ M).hom.f q := by
    show M.obj.iCycles q ≫ F.map (inv (K.obj.iCycles q)) ≫ F.map (K.obj.iCycles q) = _
    rw [← F.map_comp, IsIso.inv_hom_id, F.map_id]
    exact (Category.comp_id _).trans (Category.comp_id _).symm
  have h5 : IsIso (z ≫ F.map (K.obj.homologyπ q)) := by
    have : IsIso (F.map (K.obj.homologyπ q)) := inferInstance
    exact IsIso.comp_isIso
  refine ⟨z, asIso (inv (M.obj.homologyπ q) ≫ z ≫ F.map (K.obj.homologyπ q)), hz2, ?_⟩
  show _ ≫ (inv (M.obj.homologyπ q) ≫ z ≫ F.map (K.obj.homologyπ q)) = _
  rw [IsIso.hom_inv_id_assoc]

private theorem qsite_qc_extend_hom_ext {B B' : Type u} [CommRing B] [CommRing B'] {φ : B →+* B'}
    {M : ModuleCat.{u} B} {M' : ModuleCat.{u} B'} {g g' : (ModuleCat.extendScalars φ).obj M ⟶ M'}
    (h : ∀ m, g ((ModuleCat.extendRestrictScalarsAdj φ).unit.app M m) =
      g' ((ModuleCat.extendRestrictScalarsAdj φ).unit.app M m)) : g = g' := by
  apply ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _).injective
  exact ModuleCat.hom_ext (LinearMap.ext h)

private theorem qsite_chartPullback_naturality {C : Type*} [Category C] (R : Cᵒᵖ ⥤ CommRingCat.{u})
    {M M' : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)} (φ : M ⟶ M') {i j : Cᵒᵖ} (g : i ⟶ j) :
    (ModuleCat.extendScalars (R.map g).hom).map (φ.app i) ≫ chartPullback R M' g =
      chartPullback R M g ≫ φ.app j := by
  apply qsite_qc_extend_hom_ext
  intro m
  have e1 : (ModuleCat.extendScalars (R.map g).hom).map (φ.app i)
      ((ModuleCat.extendRestrictScalarsAdj (R.map g).hom).unit.app (M.obj i) m) =
      (ModuleCat.extendRestrictScalarsAdj (R.map g).hom).unit.app (M'.obj i) (φ.app i m) :=
    (ConcreteCategory.congr_hom
      ((ModuleCat.extendRestrictScalarsAdj (R.map g).hom).unit.naturality (φ.app i)) m).symm
  show chartPullback R M' g
      ((ModuleCat.extendScalars (R.map g).hom).map (φ.app i)
        ((ModuleCat.extendRestrictScalarsAdj (R.map g).hom).unit.app (M.obj i) m)) =
    φ.app j (chartPullback R M g
      ((ModuleCat.extendRestrictScalarsAdj (R.map g).hom).unit.app (M.obj i) m))
  rw [e1, chartPullback_one_tmul, chartPullback_one_tmul]
  exact (PresheafOfModules.naturality_apply φ g m).symm

private theorem qsite_isIso_chartPullback_of_iso {C : Type*} [Category C]
    (R : Cᵒᵖ ⥤ CommRingCat.{u})
    {M M' : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)} (φ : M ⟶ M') (hφ : IsIso φ) {i j : Cᵒᵖ}
    (g : i ⟶ j) (h : IsIso (chartPullback R M' g)) : IsIso (chartPullback R M g) := by
  have hi : IsIso (φ.app i) := (PresheafOfModules.evaluation _ i).map_isIso φ
  have hj : IsIso (φ.app j) := (PresheafOfModules.evaluation _ j).map_isIso φ
  have h2 : IsIso (chartPullback R M g ≫ φ.app j) := by
    rw [← qsite_chartPullback_naturality R φ g]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (φ.app j)

private theorem qsite_qc_of_iso {M M' : SheafOfModules.{u} (EtaleChart.ringSheaf D)} (e : M ≅ M')
    (h : QuasiCoherentOnCharts M') : QuasiCoherentOnCharts M := by
  intro Y W v
  have h1 := ((SheafOfModules.forget (EtaleChart.ringSheaf D)).mapIso e).isIso_hom
  have h1' : IsIso e.hom.val := h1
  exact qsite_isIso_chartPullback_of_iso _ e.hom.val h1' _ (h Y W v)

private theorem qsite_isIso_chartPullback_of_isZero {C : Type*} [Category C]
    (R : Cᵒᵖ ⥤ CommRingCat.{u})
    (M : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)) (hM : ∀ i, Limits.IsZero (M.obj i))
    {i j : Cᵒᵖ} (g : i ⟶ j) : IsIso (chartPullback R M g) := by
  have h3 : Limits.IsZero ((ModuleCat.extendScalars (R.map g).hom).obj (M.obj i)) :=
    Functor.map_isZero _ (hM i)
  exact Limits.IsZero.isIso h3 (hM j) (chartPullback R M g)

private theorem qsite_qc_of_isZero {M : SheafOfModules.{u} (EtaleChart.ringSheaf D)}
    (hM : Limits.IsZero M) :
    QuasiCoherentOnCharts M := fun _ _ _ =>
  qsite_isIso_chartPullback_of_isZero _ M.val (fun i => Functor.map_isZero
    (PresheafOfModules.evaluation _ i)
    (Functor.map_isZero (SheafOfModules.forget (EtaleChart.ringSheaf D)) hM)) _

private theorem qsite_inDegreeZero_d {C : Type*} [Category C] [Abelian C] (M : C) (i j : ℤ) :
    (inDegreeZero M).obj.d i j = 0 := by
  show ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M).d i j = 0
  exact HomologicalComplex.single_obj_d (ComplexShape.up ℤ) 0 M i j

end Helpers

/-- Paper: Complete Theorem I.2.1.2.1, p. 55. A module `M` which is quasi-coherent on each `T_i`,
placed in degree zero, satisfies the hypotheses of `zariski_hypercohomology_iso`: the cohomology of
`M[0]` is quasi-coherent, and the Zariski version of `M[0]` is its restriction. -/
theorem module_isZariskiModel (M : SheafOfModules.{u} (EtaleChart.ringSheaf D))
    (hM : QuasiCoherentOnCharts M) :
    (∀ q : ℤ, QuasiCoherentOnCharts ((inDegreeZero M).obj.homology q)) ∧
      IsZariskiModel (K := underlyingComplex (inDegreeZero M)) (𝟙 _) := by
  refine ⟨fun q => ?_, ?_⟩
  · have hn : (ComplexShape.up ℤ).next q = q + 1 := ComplexShape.next_eq' _ (rfl : q + 1 = q + 1)
    have hp : (ComplexShape.up ℤ).prev q = q - 1 :=
      ComplexShape.prev_eq' _ (by simp : q - 1 + 1 = q)
    let K := inDegreeZero M
    have e : K.obj.homology q ≅ K.obj.X q :=
      (K.obj.isoHomologyπ (q - 1) q hp (qsite_inDegreeZero_d _ _ _)).symm ≪≫
        K.obj.iCyclesIso q (q + 1) hn (qsite_inDegreeZero_d _ _ _)
    refine qsite_qc_of_iso e ?_
    by_cases hq : q = 0
    · subst hq
      exact qsite_qc_of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M) hM
    · exact qsite_qc_of_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ q hq)
  · refine qsite_zariskiModel_of_zero_d _ fun i j => ?_
    show ((EtaleChart.scalarAction D).sheaf).map ((inDegreeZero M).obj.d i j) = 0
    rw [qsite_inDegreeZero_d]
    exact Functor.map_zero _ _ _

end Masullo.Foundations.ChartSite
