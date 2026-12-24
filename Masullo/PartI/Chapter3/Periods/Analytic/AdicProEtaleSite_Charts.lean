module

public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Geometry
import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Charts_Imports

/-!
# Realizing diagrams of finite étale algebras on the analytic site

Paper: Complete, I.3.5.3.1, p. 102. Each ring carries the finite module
topology and the integral closure of the base plus ring. The construction
recovers the diagram by taking sections of the analytic structure sheaf.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open AnalyticSite

universe u

/-- Global analytic functions on adic spaces and their pullback maps. -/
@[expose] def globalFunctions : AdicSpace.{u}ᵒᵖ ⥤ CommRingCat.{u} where
  obj X := CommRingCat.of (X.unop.obj.toPresheafedSpace.presheaf.obj (op ⊤)).obj
  map f := CommRingCat.ofHom f.unop.hom.appTop
  map_id X := CommRingCat.hom_ext (PreAdicSpace.Hom.appTop_id X.unop.obj)
  map_comp f g := CommRingCat.hom_ext (PreAdicSpace.Hom.appTop_comp g.unop.hom f.unop.hom)

/-- Analytic sections on the small site. -/
@[expose] def analyticFunctions (X : AdicSpace.{u}) : (AnalyticEtale X)ᵒᵖ ⥤ CommRingCat.{u} :=
  (AnalyticEtale.toAdic X).op ⋙ globalFunctions

section Functions

private def presIso (A : TateChart.{u}) (P : PairOfDefinition A.R)
    (h : P.ringOfDefinition ≤ A.pair.plus) :
    globalFunctions.obj (op (ofPresentation A.pair P h (A.sheaf.isSheaf P h))) ≅
      CommRingCat.of A.R :=
  (forget₂ TopCommRingCat CommRingCat).mapIso (presentationLimitPreAdicSpaceTopIso P
    A.pair.plus A.pair.isRingOfIntegralElements.isPowerBounded_of_mem h)

private theorem presNat (A B : TateChart.{u}) (P : PairOfDefinition A.R)
    (h : P.ringOfDefinition ≤ A.pair.plus) (Q : PairOfDefinition B.R)
    (k : Q.ringOfDefinition ≤ B.pair.plus) (φ : Pair.Hom A.pair B.pair) :
    globalFunctions.map (comapOfPresentation A.pair P h (A.sheaf.isSheaf P h)
      B.pair Q k (B.sheaf.isSheaf Q k) φ).op ≫ (presIso B Q k).hom =
        (presIso A P h).hom ≫ CommRingCat.ofHom φ.toRingHom := by
  apply (cancel_epi (presIso A P h).inv).mp
  rw [Iso.inv_hom_id_assoc]
  have e := congrArg Pair.Hom.toRingHom
    (presentationLimitHomPairHom_presentationLimitPreAdicSpacePairComap
      P Q A.pair B.pair h k (B.sheaf.isSheaf Q k) φ)
  rw [presentationLimitHomPairHom_toRingHom, presentationLimitHomRingHom_eq_comp_presentationLimitAppTop,
    presentationLimitAppTop_eq_appTop_comp] at e
  apply CommRingCat.hom_ext
  change _ = φ.toRingHom
  simp only [globalFunctions, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    Quiver.Hom.unop_op, comapOfPresentation_hom]
  exact e

/-- The actual sections of a complete Tate chart, identified with the chart ring. -/
def chartFunctions (A : TateChart.{u}) :
    globalFunctions.obj (op A.space) ≅ CommRingCat.of A.R :=
  globalFunctions.mapIso (ofPairIsoOfPresentation A.pair A.sheaf
    A.sheaf.exists_compatible_isSheaf.choose A.sheaf.exists_compatible_isSheaf.choose_spec.1).symm.op ≪≫
    presIso A A.sheaf.exists_compatible_isSheaf.choose A.sheaf.exists_compatible_isSheaf.choose_spec.1

theorem chartFunctions_naturality {A B : TateChart.{u}} (φ : Pair.Hom A.pair B.pair) :
    globalFunctions.map (comapOfPair A.sheaf B.sheaf φ).op ≫ (chartFunctions B).hom =
      (chartFunctions A).hom ≫ CommRingCat.ofHom φ.toRingHom := by
  let P := A.sheaf.exists_compatible_isSheaf.choose
  let Q := B.sheaf.exists_compatible_isSheaf.choose
  have h : P.ringOfDefinition ≤ A.pair.plus := A.sheaf.exists_compatible_isSheaf.choose_spec.1
  have k : Q.ringOfDefinition ≤ B.pair.plus := B.sheaf.exists_compatible_isSheaf.choose_spec.1
  change _ ≫ globalFunctions.map (ofPairIsoOfPresentation B.pair B.sheaf Q k).inv.op ≫
      (presIso B Q k).hom =
    (globalFunctions.map (ofPairIsoOfPresentation A.pair A.sheaf P h).inv.op ≫
      (presIso A P h).hom) ≫ _
  rw [Category.assoc, ← presNat A B P h Q k]
  erw [← globalFunctions.map_comp_assoc, ← globalFunctions.map_comp_assoc,
    ← op_comp, ← op_comp, comapOfPresentation_ofPairIsoOfPresentation_inv]

/-- Evaluating `chartFunctions A` on `presentationLimitAppTop` for the chosen
compatible presentation recovers the identity on `A.R`. -/
theorem chartFunctions_presentationLimitAppTop (A : TateChart.{u}) (x : A.R) :
    (chartFunctions A).hom.hom
      (presentationLimitAppTop
        A.sheaf.exists_compatible_isSheaf.choose A.pair.plus
        A.pair.isRingOfIntegralElements.isPowerBounded_of_mem
        A.sheaf.exists_compatible_isSheaf.choose_spec.1
        (ofPairIsoOfPresentation A.pair A.sheaf
          A.sheaf.exists_compatible_isSheaf.choose
          A.sheaf.exists_compatible_isSheaf.choose_spec.1).hom.hom x) = x := by
  let P := A.sheaf.exists_compatible_isSheaf.choose
  have h : P.ringOfDefinition ≤ A.pair.plus := A.sheaf.exists_compatible_isSheaf.choose_spec.1
  let f := (ofPairIsoOfPresentation A.pair A.sheaf P h).hom.hom
  have heq : presentationLimitAppTop P A.pair.plus
      A.pair.isRingOfIntegralElements.isPowerBounded_of_mem h f =
      (chartFunctions A).inv.hom := by
    rw [presentationLimitAppTop_eq_appTop_comp]
    rfl
  rw [heq]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (chartFunctions A).inv_hom_id) x

end Functions

/-- A realization of a finite étale algebra, with its identification on functions. -/
structure FiniteModel (A : TateChart.{u}) {K : Type u} [CommRing K] (i : A.R →+* K) where
  chart : TateChart.{u}
  map : Pair.Hom A.pair chart.pair
  finite : map.IsFiniteEtale
  coord : chart.R ≃+* K
  over (x : A.R) : coord (map.toRingHom x) = i x

namespace FiniteModel

variable {A : TateChart.{u}} {K L M : Type u} [CommRing K] [CommRing L] [CommRing M]
  {i : A.R →+* K} {j : A.R →+* L} {k : A.R →+* M}

/-- Equip a finite étale algebra with its complete Tate topology and normalized plus ring. -/
def realize [IsStronglyNoetherian A.R] (i : A.R →+* K) (hi : i.Finite ∧ i.Etale) :
    FiniteModel A i := by
  let := i.toAlgebra
  have : Module.Finite A.R K := hi.1
  have : Algebra.Etale A.R K := hi.2
  have : Module.FinitePresentation A.R K := .of_finite_of_finitePresentation A.R K
  have : Module.Projective A.R K := Module.Flat.projective_of_finitePresentation
  let : TopologicalSpace K := moduleTopology A.R K
  have : IsModuleTopology A.R K := ⟨rfl⟩
  have : IsTopologicalRing K := IsModuleTopology.isTopologicalRing A.R K
  let : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  have : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  have hc : IsNaturallyComplete A.R K := .of_projective
  have : CompleteSpace K := (isNaturallyComplete_iff.mp hc).1
  have : T2Space K := (isNaturallyComplete_iff.mp hc).2
  have : IsHuberRing K := IsHuberRing.of_isModuleTopology (A := A.R)
  let φ := Pair.finiteAlgebra.algebraHom A.pair K
  have hφ : φ.IsFiniteEtale := Pair.finiteAlgebra.isFiniteEtale_algebraHom A.pair K
  have : IsTateRing K := IsTateRing.of_continuous (φ := φ.toRingHom) φ.continuous_toRingHom
  have : IsStronglyNoetherian K :=
    hφ.isFinite.isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom.isStronglyNoetherian
  let B : TateChart.{u} :=
    { R := K
      pair := A.pair.finiteAlgebra K
      sheaf := isSheafyForEveryPresentation_of_isStronglyNoetherian
        (A.pair.finiteAlgebra K).isRingOfIntegralElements }
  refine ⟨B, φ, hφ, RingEquiv.refl K, fun x => ?_⟩
  exact DFunLike.congr_fun (Pair.finiteAlgebra.algebraHom_toRingHom A.pair K) x

variable (B : FiniteModel A i) (C : FiniteModel A j)

/-- Structure map of the finite chart. -/
@[expose] def π : B.chart.space ⟶ A.space := comapOfPair A.sheaf B.chart.sheaf B.map

theorem finiteπ : FiniteChart B.π := by
  erw [FiniteChart, π, ofPairHomEquiv_comapOfPair]
  exact B.finite

/-- The object of the small étale site corresponding to this algebra. -/
@[expose] def obj : AnalyticEtale A.space :=
  AnalyticEtale.mk B.π (.of_isFiniteEtale B.finiteπ.geom)

/-- Cancellation over a fixed finite étale base handles every arrow between these charts. -/
theorem arrow_finite (f : C.obj ⟶ B.obj) :
    FiniteChart (A := B.chart) (B := C.chart) ((AnalyticEtale.toAdic _).map f) := by
  let g : C.chart.space ⟶ B.chart.space := (AnalyticEtale.toAdic _).map f
  have e : g ≫ B.π = C.π := AnalyticEtale.w f
  have h : FiniteChart (A := A) (B := C.chart) (g ≫ B.π) := e.symm ▸ C.finiteπ
  erw [FiniteChart, ofPairHomEquiv_comp A.sheaf B.chart.sheaf C.chart.sheaf] at h
  exact Pair.Hom.IsFiniteEtale.of_comp (Pair.Hom.IsFiniteEtale.etale B.finiteπ) h

/-- A faithfully flat structural algebra map covers the base on adic points. -/
theorem π_surj (hi : i.FaithfullyFlat) : Function.Surjective B.π.hom.base := by
  have hφ : B.map.toRingHom.FaithfullyFlat := by
    have e : B.map.toRingHom = B.coord.symm.toRingHom.comp i := by
      ext x
      exact (B.coord.symm_apply_eq.mpr (B.over x).symm).symm
    rw [e]
    exact RingHom.FaithfullyFlat.stableUnderComposition _ _ hi
      (.of_bijective B.coord.symm.bijective)
  intro x
  obtain ⟨y, hy⟩ := Pair.Hom.IsFiniteEtale.surjective_spaComap B.finite hφ
    (ofPairHomeomorph A.pair A.sheaf x)
  refine ⟨(ofPairHomeomorph B.chart.pair B.chart.sheaf).symm y,
    (ofPairHomeomorph A.pair A.sheaf).injective ?_⟩
  erw [π, ofPairHomeomorph_comapOfPair_apply A.sheaf B.chart.sheaf,
    Homeomorph.apply_symm_apply, hy]

section Arrow

variable (r : K →+* L)

private theorem existsMap (h : r.comp i = j) :
    ∃ φ : Pair.Hom B.chart.pair C.chart.pair,
      φ.toRingHom = C.coord.symm.toRingHom.comp (r.comp B.coord.toRingHom) := by
  apply B.finite.exists_hom C.map
  ext x
  apply C.coord.injective
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply, B.over, C.over]
  exact DFunLike.congr_fun h x

/-- Pullback of functions, as a morphism of complete Huber pairs. -/
def pairMap (h : r.comp i = j) := (existsMap B C r h).choose

theorem pairMap_apply (h : r.comp i = j) (x : B.chart.R) :
    C.coord ((B.pairMap C r h).toRingHom x) = r (B.coord x) := by
  rw [pairMap, (existsMap B C r h).choose_spec]
  exact C.coord.apply_symm_apply _

/-- Contravariant realization of a homomorphism over the base. -/
def arrow (h : r.comp i = j) : C.obj ⟶ B.obj := by
  refine AnalyticEtale.homMk (comapOfPair B.chart.sheaf C.chart.sheaf (B.pairMap C r h)) ?_
  change _ ≫ B.π = C.π
  erw [π, π, ← comapOfPair_comp A.sheaf B.chart.sheaf C.chart.sheaf]
  congr 1
  apply Pair.Hom.ext
  ext x
  apply C.coord.injective
  rw [Pair.Hom.toRingHom_comp, RingHom.comp_apply, pairMap_apply, B.over, C.over]
  exact DFunLike.congr_fun h x

theorem arrow_map (h : r.comp i = j) :
    (AnalyticEtale.toAdic _).map (B.arrow C r h) =
      comapOfPair B.chart.sheaf C.chart.sheaf (B.pairMap C r h) := by rfl

/-- A faithfully flat algebra map is surjective on adic points. -/
theorem arrow_surj (h : r.comp i = j) (hr : r.FaithfullyFlat) :
    Function.Surjective ((AnalyticEtale.toAdic _).map (B.arrow C r h)).hom.base := by
  have hf := B.arrow_finite C (B.arrow C r h)
  erw [arrow_map, FiniteChart, ofPairHomEquiv_comapOfPair] at hf
  have hφ : (B.pairMap C r h).toRingHom.FaithfullyFlat := by
    rw [pairMap, (existsMap B C r h).choose_spec]
    exact RingHom.FaithfullyFlat.stableUnderComposition _ _
      (RingHom.FaithfullyFlat.stableUnderComposition _ _
        (.of_bijective B.coord.bijective) hr) (.of_bijective C.coord.symm.bijective)
  rw [arrow_map]
  intro x
  obtain ⟨y, hy⟩ := Pair.Hom.IsFiniteEtale.surjective_spaComap hf hφ
    (ofPairHomeomorph B.chart.pair B.chart.sheaf x)
  refine ⟨(ofPairHomeomorph C.chart.pair C.chart.sheaf).symm y,
    (ofPairHomeomorph B.chart.pair B.chart.sheaf).injective ?_⟩
  erw [ofPairHomeomorph_comapOfPair_apply B.chart.sheaf C.chart.sheaf, Homeomorph.apply_symm_apply, hy]

end Arrow

theorem arrow_id (h : (RingHom.id K).comp i = i) : B.arrow B (RingHom.id K) h = 𝟙 _ := by
  apply (AnalyticEtale.toAdic _).map_injective
  have e : B.pairMap B (RingHom.id K) h = Pair.Hom.id _ := by
    apply Pair.Hom.ext
    ext x
    apply B.coord.injective
    rw [pairMap_apply, Pair.Hom.toRingHom_id]
    rfl
  erw [arrow_map, e, comapOfPair_id, (AnalyticEtale.toAdic _).map_id]
  rfl

theorem arrow_comp (D : FiniteModel A k) (r : K →+* L) (s : L →+* M)
    (hr : r.comp i = j) (hs : s.comp j = k) (ht : (s.comp r).comp i = k) :
    B.arrow D (s.comp r) ht = C.arrow D s hs ≫ B.arrow C r hr := by
  apply (AnalyticEtale.toAdic _).map_injective
  have e : B.pairMap D (s.comp r) ht = (C.pairMap D s hs).comp (B.pairMap C r hr) := by
    apply Pair.Hom.ext
    ext x
    apply D.coord.injective
    rw [Pair.Hom.toRingHom_comp, RingHom.comp_apply, pairMap_apply, pairMap_apply, pairMap_apply]
    rfl
  erw [(AnalyticEtale.toAdic _).map_comp, arrow_map, arrow_map, arrow_map, e,
    comapOfPair_comp B.chart.sheaf C.chart.sheaf D.chart.sheaf]
  rfl

/-- Coordinate identification including the chosen model of the algebra. -/
@[expose] def functionsIso : (analyticFunctions A.space).obj (op B.obj) ≅ CommRingCat.of K :=
  chartFunctions B.chart ≪≫ B.coord.toCommRingCatIso

theorem functions_naturality (r : K →+* L) (h : r.comp i = j) :
    (analyticFunctions A.space).map (B.arrow C r h).op ≫ C.functionsIso.hom =
      B.functionsIso.hom ≫ CommRingCat.ofHom r := by
  change globalFunctions.map ((AnalyticEtale.toAdic _).map (B.arrow C r h)).op ≫
      ((chartFunctions C.chart).hom ≫ C.coord.toCommRingCatIso.hom) =
    ((chartFunctions B.chart).hom ≫ B.coord.toCommRingCatIso.hom) ≫ _
  erw [arrow_map, ← Category.assoc, chartFunctions_naturality (A := B.chart) (B := C.chart),
    Category.assoc]
  conv_rhs => rw [Category.assoc]
  apply congrArg ((chartFunctions B.chart).hom ≫ ·)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact B.pairMap_apply C r h

end FiniteModel

end Masullo.Foundations.PrismaticSite.ProEtale
