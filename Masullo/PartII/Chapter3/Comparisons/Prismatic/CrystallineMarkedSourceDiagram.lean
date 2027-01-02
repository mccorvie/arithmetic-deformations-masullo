module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedReindexedCone
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedCobarRoots

/-!
# The source isomorphism on a diagram of rooted tests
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
variable {J : Type (u + 1)} [SmallCategory J]
  {l : ℕ} [Fact l.Prime] {P : BP.{u} l} {X : PadicFormalTarget P}
  {V : J ⥤ (PadicFormalTarget P)ᵒᵖ} (c : (Functor.const J).obj (op X) ⟶ V)

local notation "R" => P.obj.carrier

theorem family_lift :
    StrictCone.lift (Z := sectionObjC P X) ((transpose R).map (Placement.family P X c)) =
      familyComplex P V X c := by
  ext n : 1
  apply limit.hom_ext
  intro i
  exact (StrictCone.lift_π _ n i).trans (familyComplex_π P V X c n i).symm

theorem toRlim_arrive :
    (roosToDelta P X).hom ≫ toRlim P V X c =
      StrictCone.arrive (Z := sectionObjC P X) ((transpose R).map (Placement.family P X c)) := by
  erw [toRlim, Iso.hom_inv_id_assoc, Functor.map_comp, StrictCone.arrive,
    StrictCone.into, family_lift]
  rfl

end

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
local notation "K" => diagramComplex (Z ⋙ affineCochains R)

private theorem cancel_extended {A₀ : Type*} [Category* A₀] [Abelian A₀]
    {B C : CochainComplex A₀ ℕ} (i : B ≅ C) {L : CochainComplex A₀ ℤ}
    {m n : C.extend E ⟶ L} (h : extendMap i.hom E ≫ m = extendMap i.hom E ≫ n) : m = n := by
  let t := ((E).extendFunctor _).mapIso i
  exact (cancel_epi t.hom).mp h

theorem diagram_edge (d : (mc H).obj (L.obj V) ⟶ T)
    (b : Plus.ι.obj (A) ≅ largeObject R (cofaceModels (e.functor ⋙ Z)))
    (g : transposeLarge R (cofaceModels (e.functor ⋙ Z)) ⟶ T) (h : S ⟶ T)
    (hg : (mc H).map (j a) ≫ d = (curried e.functor Z).hom ≫ g)
    (hb : b.hom ≫ Q.map (extendMap g E) = Q.map (extendMap h E)) :
    (sourceDiagramIso e Z (A) b).hom ≫
      Plus.Q.map ((vp).map ((kappa Z).inv ≫ CobarProduct.coefficient a)) ≫
      Plus.Q.map (across e d) = Plus.Q.map (posMap h) := by
  let x := (mapHomologicalComplexExtendIso (raiseDiagram R e) (K) E).hom
  let y := ((vp).map ((kappa Z).inv ≫ CobarProduct.coefficient a)).hom
  have hy : x ≫ y ≫ (across e d).hom = extendMap g E := by
    have := reindexed_edge e Z a d
    rw [hg, extendMap_comp] at this
    exact cancel_extended (curried e.functor Z) this
  apply Plus.ι.map_injective
  rw [Functor.map_comp, Functor.map_comp, sourceDiagramIso_hom]
  change (b.hom ≫ Q.map x ≫ 𝟙 _) ≫ Q.map y ≫ Q.map (across e d).hom = _
  erw [Category.comp_id, Category.assoc, ← Q.map_comp, ← Q.map_comp, hy]
  exact hb

end

end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots
