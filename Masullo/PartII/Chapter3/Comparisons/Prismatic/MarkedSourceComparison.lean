module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedSourceComparison_Cofaces
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedSourceComparison_Evaluation

/-!
# The prismatic source comparison under a change of markings

Paper: Complete Theorem II.3.8.2.1, pp. 208–209. From sections of the Adams
pullback, pass through the common rooted diagram and the alternating cofaces
of the fixed cover. Evaluation is the only arrow there that depends on the
marking. The comparison on pairs is natural even when the injective resolution
is changed. This gives the additive square before and after scalar extension.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.SectionModels
open Masullo.ADIV.Interpolation.HodgeTateSpectral
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open ProjectionBC ProjectionDescent Prismatic CrystallineTower.Finite CrystallineTower.Marked
attribute [local instance] HasDerivedCategory.standard diagram_injectives

universe u

section
variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]
  {D E F : I × SimplexCategory ⥤ ModuleCat.{u} R}

local notation:max "onMap" a:arg => chartLimitMap (largeMap (CategoryTheory.Functor.map simplexComplex a))

private theorem coface_triangle (a : D ⟶ E) (b : D ⟶ F) (g : E ⟶ F) (h : a ≫ g = b) :
    onMap a ≫ onMap g = onMap b := by
  rw [← largeLimitMap_comp, ← Functor.map_comp, h]

private theorem compare_triangle {C : Type*} [Category* C] {X Y Z V W : C}
    (a : X ⟶ Y) (b : X ⟶ Z) (i : V ≅ Y) (j : W ≅ Z)
    (g : Y ⟶ Z) (t : V ⟶ W) (h : a ≫ g = b) (k : t ≫ j.hom = i.hom ≫ g) :
    (a ≫ i.inv) ≫ t = b ≫ j.inv := by
  rw [← cancel_mono j.hom, Category.assoc, k, Category.assoc, Iso.inv_hom_id_assoc,
    h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem comparison_fac {C : Type*} [Category* C] {X Y Z W : C}
    (a : X ⟶ Y) (b : Y ⟶ Z) (j : W ≅ Z) :
    (a ≫ b ≫ j.inv) ≫ j.hom = a ≫ b := by
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem source_triangle (a : D ⟶ E) (b : D ⟶ F) (g : E ⟶ F)
    (h : a ≫ g = b) (J : InjectiveResolution E) (K : InjectiveResolution F) :
    (onMap a ≫ (sourceProductIso J).inv) ≫
        (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.map ((sourceRow _ R).map g) =
      onMap b ≫ (sourceProductIso K).inv :=
  compare_triangle _ _ _ _ _ _ (coface_triangle a b g h) (sourceProductIso_natural J K g)

end

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G} (M M₁ : MarkedFamily p N f)

local notation "B" => CompletedBase G p
local notation "𝐏" => completedBP p N
local notation "π₀" => crystallineProjection p N
local notation "M₀" => sourceReference p N f
local notation "D₀" => Functor.uncurry.obj (resolution M₀) ⋙ forgetMod B
local notation:max "D" M:arg => MarkedFamily.algebras M ⋙ forgetMod B

/-- The comparison on the fixed cover, before evaluating in any marked family. -/
def unmarkedSourceIso (p : Nat.Primes) [Fact p.val.Prime] (N : Normalization G)
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] :
    RGammaDelta (completedBP p N) (adamsOver p N f) ≅
      chartLimit (largeDiagram (simplexComplex.obj
        (Functor.uncurry.obj (resolution (sourceReference p N f)) ⋙ forgetMod (CompletedBase G p)))) := by
  let e : (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖᵒᵖ ≌ DiagonalChart f :=
    (opOpEquivalence (AsSmall.{u + 1} (DiagonalChart f))).trans AsSmall.equiv.symm
  let Z := resolution (sourceReference p N f)
  exact sections p f N ≪≫ sourceChartIso e Z
    (sectionDiagram (completedBP p N) (targets p f N))
    (rootedSourceIso (chartFamily (sourceReference p N f))) ≪≫ (sourceCofaceIso Z).symm

/-- Evaluation on the diagrams of modules indexed by chart-simplex pairs. -/
@[expose] def sourceModuleEvaluation : D₀ ⟶ D M :=
  Functor.whiskerRight (Functor.uncurry.map (sourceEvaluation M)) (forgetMod B)

/-- The comparison on chart limits induced by the actual evaluation map. -/
def sourceEvaluationIso :
    chartLimit (largeDiagram (simplexComplex.obj (D₀))) ≅
      chartLimit (largeDiagram (simplexComplex.obj (D M))) := by
  have h : QuasiIso (simplexComplex.map (sourceModuleEvaluation M)) :=
    sourceCofaces_quasiIso (sourceEvaluation M) fun C =>
      p_comparison (cover p N C) (M.diagram C) (cover_spec p N C) (M.adams C)
        (evaluate M C) (evaluate_spec M C)
  exact @asIso _ _ _ _ (chartLimitMap (largeMap (simplexComplex.map (sourceModuleEvaluation M))))
    (chartLimitMap_isIso _ (largeMap_quasiIso _ h))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The source comparison with the
resolution of the marked diagram left as a parameter. -/
def markedSourceResolved (J : InjectiveResolution (D M)) :
    RGammaDelta (𝐏) (adamsOver p N f) ≅
      (ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.obj (derivedRow (D M)) :=
  unmarkedSourceIso p N f ≪≫ sourceEvaluationIso M ≪≫ (sourceProductIso J).symm

/-- The resolved comparison respects every label-preserving map and every
choice of resolutions at its two ends. -/
theorem markedSourceResolved_change (J : InjectiveResolution (D M))
    (K : InjectiveResolution (D M₁)) (a : M.algebras ⟶ M₁.algebras)
    (ha : MarkedFamily.KeepsLabels a) :
    (markedSourceResolved M J).hom ≫ (ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.map
        ((sourceRow _ B).map (Functor.whiskerRight a (forgetMod B))) =
      (markedSourceResolved M₁ K).hom := by
  have h : sourceModuleEvaluation M ≫ Functor.whiskerRight a (forgetMod B) =
      sourceModuleEvaluation M₁ := by
    have t := congrArg ((Functor.whiskeringRight _ _ _).obj (forgetMod B)).map
      (sourceEvaluation_keepsLabels M M₁ ha)
    erw [Functor.map_comp] at t
    exact t
  exact (Category.assoc _ _ _).trans
    (congrArg ((unmarkedSourceIso p N f).hom ≫ ·) (source_triangle _ _ _ h J K))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The explicit isomorphism from
prismatic sections of the Adams pullback to the raised derived row. -/
def markedSourceComparison :
    RGammaDelta (𝐏) (adamsOver p N f) ≅
      (ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.obj
        (derivedRow (M.algebras ⋙ forgetMod B)) :=
  markedSourceResolved M (InjectiveResolution.of _)

/-- In any injective resolution the comparison is computed by the fixed
rooted comparison followed by the map of cofaces induced by evaluation. -/
theorem markedSourceComparison_fac (J : InjectiveResolution (D M)) :
    (markedSourceComparison M).hom ≫ (sourceProductIso J).hom =
      (unmarkedSourceIso p N f).hom ≫
        chartLimitMap (largeMap (simplexComplex.map (sourceModuleEvaluation M))) := by
  have h := markedSourceResolved_change M M (InjectiveResolution.of _) J (𝟙 _)
    (fun _ _ => rfl)
  erw [Functor.whiskerRight_id', CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.comp_id] at h
  refine (congrArg (· ≫ (sourceProductIso J).hom) h).trans ?_
  exact comparison_fac (unmarkedSourceIso p N f).hom (sourceEvaluationIso M).hom (sourceProductIso J)

/-- The raised derived row isomorphism induced by change of markings. -/
@[expose] def sourceRowChange :
    (ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.obj (derivedRow (D M)) ≅
      (ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.obj (derivedRow (D M₁)) :=
  (ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.mapIso
    ((sourceRow _ B).mapIso (Functor.isoWhiskerRight (sourceChange M M₁) (forgetMod B)))

/-- The arrow on the raised row is the derived limit of the underlying
module map of the specified change of marked algebras. -/
theorem sourceRowChange_hom :
    (sourceRowChange M M₁).hom =
      (ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.map
        ((sourceRow _ B).map (Functor.whiskerRight (M.change M₁) (forgetMod B))) := rfl

/-- Paper: Complete Theorem II.3.8.2.1, pp. 208–209. The comparison commutes
with the unique change that preserves the common generators. -/
theorem markedSourceComparison_change :
    (markedSourceComparison M).hom ≫ (sourceRowChange M M₁).hom =
      (markedSourceComparison M₁).hom :=
  markedSourceResolved_change M M₁ (InjectiveResolution.of _) (InjectiveResolution.of _)
    (M.change M₁) (M.change_keepsLabels M₁)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The same square after derived
extension of scalars along the crystalline projection. -/
theorem markedSourceComparison_ext_change :
    ((ext π₀).mapIso (markedSourceComparison M)).hom ≫
        ((ext π₀).mapIso (sourceRowChange M M₁)).hom =
      ((ext π₀).mapIso (markedSourceComparison M₁)).hom :=
  ((ext π₀).map_comp _ _).symm.trans
    (congrArg (ext π₀).map (markedSourceComparison_change M M₁))

/-- Computation on the common cover. -/
theorem unmarkedSourceIso_def :
    unmarkedSourceIso p N f =
      let e : (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖᵒᵖ ≌ DiagonalChart f :=
        (opOpEquivalence (AsSmall.{u + 1} (DiagonalChart f))).trans AsSmall.equiv.symm
      let Z := resolution (sourceReference p N f)
      sections p f N ≪≫ sourceChartIso e Z
        (sectionDiagram (completedBP p N) (targets p f N))
        (rootedSourceIso (chartFamily (sourceReference p N f))) ≪≫ (sourceCofaceIso Z).symm := by rfl

end Masullo.ADIV.PrimeComparison.MarkedDescent
