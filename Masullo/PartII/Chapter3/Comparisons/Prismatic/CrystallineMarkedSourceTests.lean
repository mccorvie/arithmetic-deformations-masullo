module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedSourcePlacement
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedOpenNerve

/-!
# The source calculation on the curried nerve
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots

open CategoryTheory Limits HomologicalComplex DerivedCategory Opposite
open Masullo.Foundations.PrismaticSite SectionModels
open Masullo.ADIV.Interpolation.HodgeTateSpectral CrystallineTower.Finite SimplexEdges Reindex
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
attribute [local instance] HasDerivedCategory.standard openLimits chartAdd chartEnough
  chartConst AffineCris.cochainSigns

universe u
local notation "E" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
open Masullo.Roos CobarRestriction NerveRoos SiteSquare Simplicial

namespace Placement

variable {I : Type u} [SmallCategory I] {l : ℕ} [Fact l.Prime] {P : BP.{u} l}
  {J : Type (u + 1)} [SmallCategory J] (e : J ≌ I)
  (Z : I ⥤ CosimplicialObject (CommAlgCat.{u} P.obj.carrier))
  {V : J ⥤ (PadicFormalTarget P)ᵒᵖ} {X : PadicFormalTarget P}
  {F : FrameFamily V (e.functor ⋙ Z)}
  {c : (Functor.const J).obj (op X) ⟶ V}
  (T : Placement F c) (b : I × SimplexCategory ⥤ (Site P X)ᵒᵖ)
  (d : onTests P.obj.carrier (e.functor ⋙ Functor.curry.obj b) ⟶ T.rooted)

local notation "R" => P.obj.carrier
local notation "δ" => deltaPre P X
local notation "H" => Functor.obj (Functor.whiskeringLeft _ _ _) e.functor
local notation "pull" => Functor.obj (Functor.whiskeringLeft _ _ _) b ⋙
  Functor.obj (Functor.whiskeringRight (I × SimplexCategory) _ _) (low R)
local notation "K" => Functor.obj (mc (pull)) (cobar (δ))
local notation "s" => coneEdge (Z := sectionObjC P X)
  (CategoryTheory.Functor.map (mc (pull)) (evaluationCone (δ)))
local notation "r" => Placement.compare T e.functor b d (δ)

private theorem post_nerve {C : Type*} [Category* C] {W Y A B D L M : C}
    {a : W ⟶ Y} {b : Y ⟶ L} {x : W ⟶ A} {y : A ⟶ B} {z : B ⟶ D}
    {f : A ⟶ M} (v : D ⟶ L) (i : D ≅ M)
    (h : a ≫ b = (x ≫ y) ≫ z ≫ v) (g : y ≫ z ≫ i.hom = f) :
    a ≫ b = x ≫ f ≫ i.inv ≫ v := by
  rw [h, ← g, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]

theorem source_tests
    (a : (CochainComplex.single₀ _).obj
      ((Functor.uncurry.obj Z ⋙ forgetMod R) ⋙ ModuleCat.uliftFunctor.{u+1,u} R) ⟶ K)
    (z : transposeLarge R (cofaceModels (e.functor ⋙ Z)) ⟶
      (onTests R (e.functor ⋙ Functor.curry.obj b)).obj (δ))
    (hd : QuasiIso (r))
    (hg : (mc H).map (j a) ≫ (r) =
      ((curried e.functor Z).hom ≫ z) ≫ d.app (δ) ≫ T.vertical (δ))
    (hz : z ≫ d.app (δ) ≫ T.rootedIso.hom = (transpose R).map F.fromCofaces)
    (h : T.Vertex (δ) (e.functor ⋙ Functor.curry.obj b) d) :
    (roosToDelta P X).hom ≫ toRlim P V X c ≫
      (sourceChartIso e Z (sectionDiagram P V) (rootedSourceIso F)).hom ≫
      (sourceCofaceIso Z).inv ≫ chartLimitMap (CobarProduct.coefficient a) =
      Q.map (StrictCone.into (s)) ≫ chartUnit (pos (L.obj (K))) := by
  refine source e Z T a (s) (r) hd ?_ ?_
  · exact post_nerve (T.vertical (δ)) T.rootedIso hg hz
  · exact T.compare_evaluations e.functor b d (δ) h

end Placement
end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots
