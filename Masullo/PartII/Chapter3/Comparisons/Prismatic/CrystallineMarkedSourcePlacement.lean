module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedSourceProof

/-!
# The rooted computation of the source comparison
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
namespace Placement

variable {I : Type u} [SmallCategory I] {l : ℕ} [Fact l.Prime] {P : BP.{u} l}
  {J : Type (u + 1)} [SmallCategory J] (e : J ≌ I)
  (Z : I ⥤ CosimplicialObject (CommAlgCat.{u} P.obj.carrier))
  {V : J ⥤ (PadicFormalTarget P)ᵒᵖ} {X : PadicFormalTarget P}
  {F : FrameFamily V (e.functor ⋙ Z)}
  {c : (Functor.const J).obj (op X) ⟶ V}
  (T : Placement F c)
  {K : CochainComplex (I × SimplexCategory ⥤ ModuleCat.{u+1} P.obj.carrier) ℕ}
  (a : (CochainComplex.single₀ _).obj
    ((Functor.uncurry.obj Z ⋙ forgetMod P.obj.carrier) ⋙ ModuleCat.uliftFunctor.{u+1,u} P.obj.carrier) ⟶ K)
  (s : constant I (sectionObjC P X) ⟶ L.obj K)

local notation "R" => P.obj.carrier
local notation "δ" => deltaPre P X
local notation "H" => Functor.obj (Functor.whiskeringLeft _ _ _) e.functor
local notation "A" => sectionDiagram P V
local notation "B" => T.double (δ)
local notation "b" => rootedSourceIso F
local notation "v" => T.rootedIso.inv ≫ T.vertical (δ)

private theorem rooted_after {Y : CochainComplex (J ⥤ ModuleCat.{u+1} R) ℕ}
    (m : transposeLarge R F.rootedDiagram ⟶ Y) :
    (b).hom ≫ Q.map (extendMap ((transpose R).map F.fromCofaces ≫ m) E) =
      Q.map (extendMap ((transpose R).map F.fromSections ≫ m) E) := by
  erw [extendMap_comp, extendMap_comp, Q.map_comp, Q.map_comp, ← Category.assoc,
    rootedSourceIso_fac]
  rfl

private theorem post_restriction {A₀ : Type*} [Category* A₀] {B₀ : Type*} [Category* B₀]
    (D : A₀ ⥤ B₀) {L M N : A₀} {W Y : B₀}
    (x : L ⟶ M) (y : M ⟶ N) (r : D.obj L ⟶ W) (i : W ≅ D.obj N) (t : W ⟶ Y)
    (h : r ≫ i.hom = D.map (x ≫ y)) :
    D.map x ≫ D.map y ≫ i.inv ≫ t = r ≫ t := by
  rw [← Category.assoc, ← D.map_comp, ← h, Category.assoc, Iso.hom_inv_id_assoc]

private theorem restriction_edge :
    (transpose R).map (family P X c) ≫ (transpose R).map F.fromSections ≫ (v) =
      T.restriction.app (δ) ≫ T.vertical (δ) :=
  post_restriction (transpose R) (family P X c) F.fromSections (T.restriction.app (δ))
    T.rootedIso (T.vertical (δ)) T.restriction_fromSections

/-- Paper: Complete II.3.8.2.1, p. 208. Read the strict family and the
rooted comparison through the same totalization, including reindexing. -/
theorem source (d : (mc H).obj (L.obj K) ⟶ (B).total (.up ℕ))
    (hd : QuasiIso d)
    (hg : (mc H).map (j a) ≫ d =
      (curried e.functor Z).hom ≫ (transpose R).map F.fromCofaces ≫ (v))
    (hs : (mc H).map s ≫ d = T.horizontal (δ)) :
    (roosToDelta P X).hom ≫ toRlim P V X c ≫
      (sourceChartIso e Z (A) (b)).hom ≫ (sourceCofaceIso Z).inv ≫
      chartLimitMap (CobarProduct.coefficient a) =
      Q.map (StrictCone.into s) ≫ chartUnit (pos (L.obj K)) := by
  erw [← Category.assoc, toRlim_arrive]
  refine agree e Z a s ((transpose R).map (family P X c)) d (b)
    ((transpose R).map F.fromCofaces ≫ (v)) ((transpose R).map F.fromSections ≫ (v))
    hd hg (rooted_after e Z (v)) ?_
  erw [hs, restriction_edge]
  exact T.edges_homotopic (δ)

end Placement
end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots
