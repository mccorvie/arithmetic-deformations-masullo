module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedStringMaps
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineEvaluationAlgebra
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTestEvaluation_Reduction
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.SiteSquare

/-!
# From the raised Roos model to multiplicative evaluation on test strings
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.StringMaps

open CategoryTheory Limits Opposite DerivedCategory HomologicalComplex TauCeti
open scoped Simplicial
open Masullo.Foundations.PrismaticSite SectionModels
open Masullo.ADIV.SmallModel Masullo.ADIV.PrimewiseComparisonUncompleted
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open Prismatic CrystallineFlatAlgebra CrystallineEvaluationAlgebra CrystallineCoefficientAlgebras
attribute [local instance] HasDerivedCategory.standard

universe u
local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℕ)

variable {I : Type u} [SmallCategory I]
section
variable {R S : Type u} [CommRing R] [CommRing S]
  (D : I ⥤ CommAlgCat.{u} R) (E : I ⥤ CommAlgCat.{u} S)

/-- Exchange lifting and alternating cochains before changing the indexing universe. -/
@[expose] def liftedStrings :
    cochains (D ⋙ forgetMod R) ≅ (SmallModel.cochains R).obj ((lift R).obj (strings D)) :=
  (StringCobar.cofaceIso (ModuleCat.uliftFunctor.{u+1,u} R) (strings D ⋙ forgetMod R)).symm

/-- Change from the small strings to strings on the enlarged category. -/
@[expose] def enlarged :
    cochains (D ⋙ forgetMod R) ≅ (SmallModel.cochains R).obj (replacement (indexDown I ⋙ D)) :=
  liftedStrings D ≪≫ (SmallModel.cochains R).mapIso (stringsIso D)

/-- The preceding comparison on totals. -/
@[expose] def enlargedTotal :
    Q.obj ((cochains (D ⋙ forgetMod R)).extend emb) ≅
      (total R).obj (replacement (indexDown I ⋙ D)) :=
  Q.mapIso (((emb).extendFunctor _).mapIso (enlarged D))

variable (q : R →+* S)
  (a : D ⋙ forgetMod R ⟶ (E ⋙ forgetMod S) ⋙ ModuleCat.restrictScalars q)
  (b : replacement (indexDown I ⋙ D) ⟶ replacement (indexDown I ⋙ E) ⋙ restrictAlgebras q)

private theorem enlarged_values
    (h : ∀ (n : ℕ) (x : (replacement (indexDown I ⋙ D)).obj ⦋n⦌)
      (s : Fin (n+1) ⥤ AsSmall.{u+1} I),
      (b.app ⦋n⦌).hom x s = (a.app ((indexDown I).obj (s.obj (Fin.last n)))).hom (x s)) :
    (enlarged D).hom ≫ (SmallModel.cochains R).map b ≫
      (StringCobar.cofaceIso (ModuleCat.restrictScalars.{u+1} q)
        (replacement (indexDown I ⋙ E) ⋙ modules S)).hom =
    values q a ≫ (mc (ModuleCat.restrictScalars.{u+1} q)).map (enlarged E).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s => ?_)
  exact h n (((enlarged D).hom.f n).hom x) s

theorem enlarged_transport
    (h : ∀ (n : ℕ) (x : (replacement (indexDown I ⋙ D)).obj ⦋n⦌)
      (s : Fin (n+1) ⥤ AsSmall.{u+1} I),
      (b.app ⦋n⦌).hom x s = (a.app ((indexDown I).obj (s.obj (Fin.last n)))).hom (x s)) :
    (enlargedTotal D).hom ≫ (total R).map b ≫
        (restrictTotal q (replacement (indexDown I ⋙ E))).hom =
      transport q a ≫ (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategory.map
        (enlargedTotal E).hom := by
  rw [restrictTotal_hom]
  let F := ModuleCat.restrictScalars.{u+1} q
  let t := (StringCobar.cofaceIso F (replacement (indexDown I ⋙ E) ⋙ modules S)).hom
  refine (congrArg ((enlargedTotal D).hom ≫ ·)
    (act_pre F ((SmallModel.cochains R).map b) t)).trans ?_
  refine (act_pre F (enlarged D).hom _).trans ?_
  rw [enlarged_values D E q a b h]
  exact (SiteSquare.act_post F (values q a) (enlarged E).hom).symm

end

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} {Y : PadicFormalTarget P}
  {D : I ⥤ CommAlgCat.{u} P.obj.carrier}
  (V : I ⥤ (Site P Y)ᵒᵖ) (e : V ⋙ deltaRings P Y ≅ D)
local notation "R" => P.obj.carrier

theorem read_lifted :
    read V e ≫ (liftedStrings D).hom =
      (roosToTotalComplexIso P Y).hom ≫ (SmallModel.cochains R).map (CrystallineEvaluationAlgebra.evaluate V e) :=
  evaluate_roos_ext V e _ (fun _ _ _ => rfl)

theorem restrict_lifted :
    restrict V e ≫ Q.map (extendMap (liftedStrings D).hom emb) =
      (toDelta P Y).inv ≫ (total R).map (CrystallineEvaluationAlgebra.evaluate V e) := by
  apply (cancel_epi (roosToDelta P Y).hom).mp
  erw [restrict, Category.assoc (roosToDelta P Y).inv, Iso.hom_inv_id_assoc, ← toDelta_roos,
    Category.assoc, Iso.hom_inv_id_assoc]
  erw [← Q.map_comp, ← extendMap_comp, read_lifted, extendMap_comp, Q.map_comp]
  rfl

theorem restrict_enlarged :
    restrict V e ≫ (enlargedTotal D).hom =
      evaluateDelta V ≫ (total R).map (replacementMapIso (Functor.isoWhiskerLeft (indexDown I) e)).hom := by
  change restrict V e ≫ Q.map (extendMap ((liftedStrings D).hom ≫
    (SmallModel.cochains R).map (stringsIso D).hom) emb) = _
  erw [extendMap_comp, Q.map_comp, ← Category.assoc, restrict_lifted,
    Category.assoc, ← Functor.map_comp, evaluate_strings, Functor.map_comp,
    evaluateDelta, Category.assoc (toDelta P Y).inv]
  rfl

end Masullo.ADIV.PrimeComparison.MarkedDescent.StringMaps
