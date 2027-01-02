module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedStringTotals

/-!
# Underlying sections of evaluation on the small algebra model
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.StringMaps

open CategoryTheory Limits Opposite DerivedCategory HomologicalComplex
open Masullo.Foundations.PrismaticSite SectionModels Masullo.Roos
open Masullo.ADIV.SmallModel Masullo.ADIV.PrimewiseComparisonUncompleted
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open Prismatic CrystallineFlatAlgebra CrystallineEvaluationAlgebra CrystallineCoefficientAlgebras
open Masullo.ADIV.CompletedSupplements
attribute [local instance] HasDerivedCategory.standard uliftCategory

local notation "emb" => ComplexShape.embeddingUpNat
variable {I : Type} [SmallCategory I]

section
variable {R : Type} [CommRing R] (D : I ⥤ CommAlgCat.{0} R)
  (K : InjectiveResolution (D ⋙ forgetMod R))

local notation "U" => ModuleCat.uliftFunctor R
local notation "V" => D ⋙ forgetMod R

private theorem lift_exchange :
    lifted (V) ≫ (raiseTotal R).hom.app (strings D) =
      Q.map (extendMap (liftedStrings D).hom emb) := by
  obtain ⟨g, hg, he⟩ := raiseTotal_coordinates (strings D)
  erw [he, lifted_eq, Category.assoc, Iso.inv_hom_id_app_assoc, ← Q.map_comp]
  apply congrArg Q.map
  apply SectionModels.ext_nat
  intro n
  let X := (SmallModel.cochains R).obj (strings D)
  let Y := (SmallModel.cochains R).obj ((lift R).obj (strings D))
  let F := ModuleCat.uliftFunctor.{1,0} R
  erw [← cancel_mono (Y.extendXIso emb (i := n) rfl).hom, comp_f, Category.assoc, hg n,
    mapHomologicalComplexExtendIso_hom_f F X emb (i := n) rfl, Category.assoc,
    ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id,
    extendMap_f (liftedStrings D).hom emb (i := n) rfl, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  exact (Category.comp_id _).symm

private theorem lifted_model :
    lifted (V) ≫ (totalSections D K).hom = (model K).hom := by
  let F := (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory
  change lifted (V) ≫ F.map ((Fibre.roosIso (V)).inv ≫ (Fibre.resolution K).hom) = _
  rw [model_hom, raisedRoosIso, lifted_eq, F.map_comp]
  dsimp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.app_inv]
  simp only [Category.assoc]
  exact Category.assoc _ _ _

private theorem lift_model_iso (C : CosimplicialObject (CommAlgCat.{0} R)) :
    (liftModel C).iso = (raiseTotal R).app C := by
  apply Iso.ext
  erw [Model.iso_hom, (total R).map_id, Category.comp_id]
  rfl

theorem strings_model :
    Q.map (extendMap (liftedStrings D).hom emb) ≫
      (modelUnderlying (liftModel (strings D))).inv ≫ (stringsUnderlying D K).hom =
        (model K).hom := by
  rw [← lift_exchange, modelUnderlying_def, lift_model_iso, stringsUnderlying]
  erw [Iso.trans_inv, Iso.trans_hom, Category.assoc, Category.assoc ((raiseTotal R).app _).inv,
    Iso.hom_inv_id_assoc ((raiseTotal R).app _), Iso.inv_hom_id_assoc]
  exact lifted_model D K

end

variable {l : ℕ} [Fact l.Prime] {P : BP.{0} l} {Y : PadicFormalTarget P}
  {D : I ⥤ CommAlgCat.{0} P.obj.carrier}
  (V : I ⥤ (Site P Y)ᵒᵖ) (e : V ⋙ deltaRings P Y ≅ D)
  (K : InjectiveResolution (D ⋙ forgetMod P.obj.carrier))

/-- Paper: Complete II.3.8.2.1, pp. 208–209. The underlying map of the
multiplicative evaluation is restriction to strings followed by the specified
resolution isomorphism. -/
theorem evaluationSections_eq :
    evaluationSections V e K = restrict V e ≫ (model K).hom := by
  erw [evaluationSections, ← Category.assoc, ← restrict_lifted, Category.assoc, strings_model]

end Masullo.ADIV.PrimeComparison.MarkedDescent.StringMaps
