module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalProduct_Singleton

/-!
# The localized counit on a diagram

Paper: Complete I.3.5.5.1, pp. 107–108. Localization of the chain-level augmentation gives an isomorphism for every diagram of K-flat complexes, natural for maps of diagrams.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U


open TauCeti CAlgEndpoint CategoryOfOperators DiscreteResolution
attribute [local instance high] resolutionFlatBraided
variable (R : Type) [CommRing R]
local notation "H" w:max => hm (ℒ w)
local notation "M" φ:max τ:max => homMk (mapTransformation φ τ)
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "ι" => ObjectProperty.ι (flatCochains R)
local notation "one" => FinPointed.mk 1
local notation "π" => CategoryTheory.Pi.eval (fun _ : Fin 1 ↦ Flat) 0
local notation "T₁" => onTuples R one
local notation "S₁" => onSingleton R
local notation "Q" => toSingleton R
variable {B C : Type 1} [Category.{0} B] [Category.{0} C]

local notation "RS" => CommRingCat.of R

/-- The counit applied term by term to a diagram of K-flat complexes. -/
@[expose] def flatResolve (F : C ⥤ Flat) :
    (F ⋙ ι) ⋙ flatReplacement R ⟶ F :=
  Functor.whiskerLeft F (flatCounit (RS))

theorem flatResolve_equiv (F : C ⥤ Flat) :
    (mapTransformation (S₁) (flatResolve R F)).IsEquivalence := by
  have := TotalLoc.quasicategory_singleton R
  refine mapTransformation_equivalence (S₁) (flatResolve R F) fun A => ?_
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr (isEquivalence_flatCounit (RS) (F.obj A))
  rfl

theorem flatResolve_square {F G : C ⥤ Flat} (f : F ⟶ G) :
    M S₁ (flatResolve R F) ≫ M S₁ f =
      M Q (Functor.whiskerRight f ι) ≫ M S₁ (flatResolve R G) := by
  erw [flat_stage]
  apply stage_square
  exact NatTrans.ext (funext fun a => ((flatCounit (RS)).naturality (f.app a)).symm)

theorem pre_flatResolve (F : C ⥤ Flat) (A : B ⥤ C) :
    preArrow (nerveMap A) (M S₁ (flatResolve R F)) = M S₁ (flatResolve R (A ⋙ F)) :=
  pre_stage (S₁) A (flatResolve R F)

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
