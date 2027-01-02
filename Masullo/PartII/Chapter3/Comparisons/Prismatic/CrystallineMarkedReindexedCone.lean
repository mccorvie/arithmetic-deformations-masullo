module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedReindexedEdge

/-!
# Reindexing strict cones and applying the derived unit
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.StrictCone

open CategoryTheory Limits HomologicalComplex DerivedCategory
open Masullo.Foundations.PrismaticSite SectionModels
open CrystallineTower.Finite SimplexEdges Reindex CobarRoots
attribute [local instance] HasDerivedCategory.standard openLimits chartAdd chartEnough

universe u
local notation "E" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation:max "mz" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

variable {I : Type u} [SmallCategory I] {J : Type (u + 1)} [SmallCategory J]
  {R : Type u} [CommRing R] (e : J ≌ I)
  {Z : CochainComplex (ModuleCat.{u+1} R) ℕ}
  {X : CochainComplex (I ⥤ ModuleCat.{u+1} R) ℕ}
  {T Y : CochainComplex (J ⥤ ModuleCat.{u+1} R) ℕ}

local notation "H" => Functor.obj (Functor.whiskeringLeft _ _ _) e.functor
local notation "rl" => diagramRlim R J ⋙ Plus.ι

private theorem across_f (d : (mc H).obj X ⟶ T) (n : ℕ) :
    (across e d).hom.f n ≫ (T.extendXIso E (i := n) rfl).hom =
      (H).map (X.extendXIso E (i := n) rfl).hom ≫ d.f n := by
  let a := mapHomologicalComplexExtendIso (H) X E
  change (a.inv ≫ extendMap d E).f _ ≫ _ = _
  erw [← cancel_epi (a.hom.f n), ← Category.assoc, ← comp_f, Iso.hom_inv_id_assoc,
    extendMap_f d E (i := n) rfl, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, mapHomologicalComplexExtendIso_hom_f _ _ _ (i := n) rfl,
    Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

theorem into_reindex (s : constant I Z ⟶ X) (d : (mc H).obj X ⟶ T) :
    into s ≫ strictReindex e (pos X) ≫ (mz lim).map (across e d).hom =
      into ((mc H).map s ≫ d) := by
  apply SectionModels.ext_nat
  intro n
  apply (cancel_mono (lim.map (T.extendXIso E (i := n) rfl).hom)).mp
  apply limit.hom_ext
  intro i
  have h : (strictReindex e (pos X)).f n ≫ limit.π ((H).obj ((X.extend E).X n)) i =
      limit.π ((X.extend E).X n) (e.functor.obj i) := limit.pre_π _ _ _
  have hs := into_π s n (e.functor.obj i)
  erw [limMap_π, ← Category.assoc] at hs
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (into_π ((mc H).map s ≫ d) n i)).symm
  erw [comp_f (into s), comp_f (strictReindex e _), Functor.mapHomologicalComplex_map_f lim]
  erw [Category.assoc _ _ (limit.π (T.X n) i), Category.assoc ((into s).f n) _ (lim.map _ ≫ _),
    Category.assoc ((strictReindex e (pos X)).f n)]
  erw [← Functor.map_comp_assoc, across_f, limMap_π, ← Category.assoc ((strictReindex e _).f _),
    h, ← Category.assoc, NatTrans.comp_app, ← Category.assoc, hs, Category.assoc]

private theorem lift_comp (s : constant J Z ⟶ T) :
    lift s = lift (𝟙 (constant J Z)) ≫ (mc lim).map s := by
  ext n : 1
  apply limit.hom_ext
  intro i
  erw [comp_f, Category.assoc, limMap_π, ← Category.assoc, lift_π, lift_π,
    id_f, NatTrans.id_app, Category.id_comp]

theorem into_homotopy {s t : constant J Z ⟶ T} (h : Homotopy s t) :
    Q.map (into s) = Q.map (into t) := by
  have hl : Nonempty (Homotopy (lift s) (lift t)) := by
    rw [lift_comp s, lift_comp t]
    exact ⟨(lim.mapHomotopy h).compLeft _⟩
  exact Q_map_eq_of_homotopy _ ((hl.some.extend E).compRight _)

/-- The derived cone from a strict cone of nonnegative complexes. -/
@[expose] def arrive (s : constant J Z ⟶ T) :
    Q.obj (Z.extend E) ⟶ (rl).obj (Plus.Q.obj (pos T)) :=
  Q.map (into s) ≫ Plus.ι.map (lim.rightDerivedFunctorPlusUnit.app (pos T))

private theorem unit_natural {A B : CochainComplex.Plus (J ⥤ ModuleCat.{u+1} R)} (b : A ⟶ B) :
    Plus.ι.map (lim.rightDerivedFunctorPlusUnit.app A) ≫ (rl).map (Plus.Q.map b) =
      Q.map ((mz lim).map b.hom) ≫ Plus.ι.map (lim.rightDerivedFunctorPlusUnit.app B) := by
  have h := congrArg Plus.ι.map (lim.rightDerivedFunctorPlusUnit.naturality b)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h.symm

theorem arrive_comp (s : constant J Z ⟶ T) (b : T ⟶ Y) :
    arrive s ≫ (rl).map (Plus.Q.map (posMap b)) = arrive (s ≫ b) := by
  have h : into s ≫ (mz lim).map (extendMap b E) = into (s ≫ b) := by
    have hh := into_natural s (s ≫ b) (𝟙 _) b (by erw [CategoryTheory.Functor.map_id, Category.id_comp])
    rwa [extendMap_id, Category.id_comp] at hh
  erw [arrive, arrive, Category.assoc, unit_natural, ← Category.assoc, ← Q.map_comp, h]
  rfl

theorem arrive_reindex (s : constant I Z ⟶ X) (d : (mc H).obj X ⟶ T) :
    Q.map (into s) ≫ chartUnit (pos X) ≫ (Reindex.reindexLimit e (pos X)).hom ≫
        (rl).map (Plus.Q.map (across e d)) =
      arrive ((mc H).map s ≫ d) := by
  erw [← Category.assoc (chartUnit _), reindexLimit_unit, Category.assoc, unit_natural,
    ← Category.assoc (Q.map (strictReindex _ _)), ← Q.map_comp, ← Category.assoc, ← Q.map_comp,
    into_reindex]
  rfl

end Masullo.ADIV.PrimeComparison.MarkedDescent.StrictCone
