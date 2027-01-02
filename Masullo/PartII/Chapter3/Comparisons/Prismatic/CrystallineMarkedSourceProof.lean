module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedSourceDiagram
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedHomotopy

/-!
# Equality after the two changes of complex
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

section
variable {I : Type u} [SmallCategory I] {J : Type (u + 1)} [SmallCategory J]
  {R : Type u} [CommRing R] (e : J ≌ I)
  (Z : I ⥤ CosimplicialObject (CommAlgCat.{u} R))
  {V : CochainComplex (I × SimplexCategory ⥤ ModuleCat.{u+1} R) ℕ}
  (a : (CochainComplex.single₀ _).obj
    ((Functor.uncurry.obj Z ⋙ forgetMod R) ⋙ ModuleCat.uliftFunctor.{u+1,u} R) ⟶ V)
  {T S : CochainComplex (J ⥤ ModuleCat.{u+1} R) ℕ}

local notation "H" => Functor.obj (Functor.whiskeringLeft _ _ _) e.functor
local notation "vp" => reindexComplex e R
local notation "rl" => diagramRlim R J ⋙ Plus.ι
local notation "A" => Plus.Q.obj (pos S)

open StrictCone
variable {X : CochainComplex (ModuleCat.{u+1} R) ℕ}
  (s : constant I X ⟶ L.obj V) (t : constant J X ⟶ S)
  (d : (mc ((Functor.whiskeringLeft _ _ _).obj e.functor)).obj (L.obj V) ⟶ T)
  (b : Plus.ι.obj (Plus.Q.obj (pos S)) ≅ largeObject R (cofaceModels (e.functor ⋙ Z)))
  (g : transposeLarge R (cofaceModels (e.functor ⋙ Z)) ⟶ T) (h : S ⟶ T)

private theorem source_after
    (hg : (mc H).map (j a) ≫ d = (curried e.functor Z).hom ≫ g)
    (hb : b.hom ≫ Q.map (extendMap g E) = Q.map (extendMap h E)) :
    (sourceChartIso e Z (A) b).hom ≫ (sourceCofaceIso Z).inv ≫
      chartLimitMap (CobarProduct.coefficient a) ≫ (reindexLimit e (pos (L.obj V))).hom ≫
      (rl).map (Plus.Q.map (across e d)) = (rl).map (Plus.Q.map (posMap h)) := by
  rw [← Category.assoc (chartLimitMap _), ← sourceCofaceIso_natural e Z _
    (sourceCofaceIso_hom Z), Category.assoc (sourceCofaceIso Z).hom, Iso.inv_hom_id_assoc,
    ← Category.assoc, ← Category.assoc, sourceChartIso_fac e Z (A) b (sourceChartIso_eq_reindex e Z (A) b),
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp, diagram_edge e Z a d b g h hg hb]

/-- Comparison of the two constructions after the derived unit. The only
homotopy is supplied on complexes of whole diagrams. -/
theorem agree
    (hd : QuasiIso d)
    (hg : (mc H).map (j a) ≫ d = (curried e.functor Z).hom ≫ g)
    (hb : b.hom ≫ Q.map (extendMap g E) = Q.map (extendMap h E))
    (hs : Nonempty (Homotopy ((mc H).map s ≫ d) (t ≫ h))) :
    arrive t ≫ (sourceChartIso e Z (A) b).hom ≫ (sourceCofaceIso Z).inv ≫
        chartLimitMap (CobarProduct.coefficient a) =
      Q.map (into s) ≫ chartUnit (pos (L.obj V)) := by
  have : IsIso (Plus.Q.map (across e d)) := by
    have : IsIso (Plus.ι.map (Plus.Q.map (across e d))) :=
      (isIso_Q_map_iff_quasiIso _ _).mpr (across_quasiIso e d hd)
    exact isIso_of_reflects_iso _ Plus.ι
  apply (cancel_mono ((reindexLimit e (pos (L.obj V))).hom ≫
    (rl).map (Plus.Q.map (across e d)))).mp
  simp only [Category.assoc]
  rw [source_after e Z a d b g h hg hb, arrive_comp]
  erw [Category.assoc (Q.map (into s)), arrive_reindex, arrive, arrive,
    into_homotopy hs.some]
  rfl

end

end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots
