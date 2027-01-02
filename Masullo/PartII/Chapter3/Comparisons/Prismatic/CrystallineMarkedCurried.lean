module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedReindexCoordinates
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedProduct

/-!
# Currying raised cofaces on the reindexed chart category
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots

open CategoryTheory Limits HomologicalComplex DerivedCategory
open Masullo.Foundations.PrismaticSite.SectionModels
open Masullo.ADIV.Interpolation.HodgeTateSpectral CrystallineTower.Finite SimplexEdges Reindex
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
attribute [local instance] HasDerivedCategory.standard openLimits chartAdd AffineCris.cochainSigns

universe u
local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation:max "mz" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

variable {I : Type u} [SmallCategory I] {J : Type (u + 1)} [SmallCategory J]
  {R : Type u} [CommRing R] (w : J ⥤ I)
  (Z : I ⥤ CosimplicialObject (CommAlgCat.{u} R))

local notation "D" => Functor.uncurry.obj Z ⋙ forgetMod R
local notation "U" => ModuleCat.uliftFunctor R
local notation "H" => Functor.obj (Functor.whiskeringLeft _ _ _) w
local notation "K" => diagramComplex (Z ⋙ affineCochains R)

@[expose] def changeRows :
    (mc H).obj (alt.obj ((D) ⋙ ModuleCat.uliftFunctor.{u+1,u} R)) ⟶
      transposeLarge R (cofaceModels (w ⋙ Z)) :=
  let V := (Functor.whiskeringRight I _ _).obj (ModuleCat.uliftFunctor.{u+1,u} R)
  (mc H).map ((altIso (U)).hom.app (D) ≫ (mc V).map (assembleMap (cofaceChange Z).hom))

theorem changeRows_app (n : ℕ) (i : J) :
    ((changeRows w Z).f n).app i = 𝟙 _ := by
  erw [changeRows, Functor.mapHomologicalComplex_map_f, comp_f, altIso_f, Category.id_comp]
  change (ModuleCat.uliftFunctor.{u+1,u} R).map (((assembleMap (cofaceChange Z).hom).f n).app (w.obj i)) = _
  rw [assembleMap_app]
  rfl

/-- Reindexing the alternating complex on pairs recovers the transpose
of the large cofaces. -/
@[expose] def curried :
    (mc H).obj (alt.obj ((D) ⋙ ModuleCat.uliftFunctor.{u+1,u} R)) ≅
      transposeLarge R (cofaceModels (w ⋙ Z)) := by
  have (n : ℕ) (i : J) : IsIso (((changeRows w Z).f n).app i) := by
    rw [changeRows_app]
    exact ⟨𝟙 _, Category.id_comp _, Category.comp_id _⟩
  have (n : ℕ) : IsIso ((changeRows w Z).f n) := NatIso.isIso_of_isIso_app _
  have : IsIso (changeRows w Z) := HomologicalComplex.Hom.isIso_of_components _
  exact asIso (changeRows w Z)

theorem curried_app (n : ℕ) (i : J) :
    ((curried w Z).hom.f n).app i = 𝟙 _ := changeRows_app w Z n i

end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots
