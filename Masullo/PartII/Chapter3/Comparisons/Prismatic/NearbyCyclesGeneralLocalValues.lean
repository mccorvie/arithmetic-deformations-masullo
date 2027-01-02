module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralLocalTilt
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralProjection
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralTestLaurent
import Masullo.Foundations.PrismaticSite.FlatDescent.SheafBridge
import Mathlib.Algebra.Homology.Functor

/-!
# The structure sheaf and its twist on the perfect marked diagram
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}

local notation "A" => P.obj.carrier
local notation "J" => P.obj.prism.ideal


namespace PerfectChart

open Simplicial AlgebraicTopology HomologicalComplex CochainComplex
open ComplexShape (embeddingUpNat)
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles Descent
open NearbyLaurent NearbyCech NearbyRoof

attribute [local instance] HasDerivedCategory.standard

variable {X : PadicFormalTarget P} {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    (x : target P R ⟶ X) (o : P.obj.prism.Orientation) (D : RelativeCech p R)

local notation "V" => affineModel x
local notation "𝒫" => ObjectProperty.FullSubcategory (Reflection.tests p R)
local notation "S" => Coherent.chart D ⋙ Reflection.reflect (p := p) R o.ideal_eq

open ArcTopology WithInitial
local notation "𝒲" => WithInitial (𝒫)ᵒᵖᵒᵖ
local notation "T" => FixedRecovery.simplices o.ideal_eq D

attribute [local instance] sheafify_large resolutions_large
open DerivedCategory FixedResidue

local notation "ℛ" =>
  (Equivalence.functor (opOpEquivalence (𝒫)) ⋙ Marked.residueModels x)
local notation "𝒥" => LiftConstants.testTopology p R
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ

local notation "j" => modelTests P X (affineModel x)
local notation "ℒ" => additiveLocalization (denominators P)
local notation "𝒢" => laurentFamilies X _ (denominators P)
local notation "𝓊" => untwistFamilies X _ (denominators P) (liftedFrobenius P) (frob_denominators P)
local notation "𝒯" => frobTwist P X
local notation "𝒪" => deltaO P X
local notation "𝒬" => Equivalence.functor (opOpEquivalence (𝒫)) ⋙ ObjectProperty.ι (Reflection.tests p R)
local notation "𝒩" => (𝒬) ⋙ Marked.pointed P R
local notation "I₀" => InjectiveResolution.of 𝒪
local notation "I₁" => InjectiveResolution.of (Functor.obj (𝒯) 𝒪)

/-- Evaluate a module sheaf on the original marked tests and localize. -/
@[expose] def values :
    Sheaf (flatTopology P X) (ModuleCat.{u+1} (ULift.{u+1} A)) ⥤
      (𝒫)ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1} :=
  chartDiagram (flatTopology P X) (j) (ULift.{u+1} A) ⋙
    (Functor.whiskeringLeft _ _ _).obj (𝒩) ⋙ (Functor.whiskeringRight _ _ _).obj (ℒ)

instance valuesAdditive : (values x).Additive := by
  unfold values
  infer_instance

private def valuesMap :
    (𝒢) ⋙ (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (ℛ) ⟶ values x where
  app H := Functor.whiskerLeft (opOpEquivalence (𝒫)).functor (Marked.evaluate x H)
  naturality H K v := by
    refine NatTrans.ext (funext fun Y => ?_)
    exact ((ℒ).map_comp _ _).symm.trans
      ((congrArg (ℒ).map (Marked.projection_sheaf x v.hom Y.unop.unop)).trans ((ℒ).map_comp _ _))

/-- The same evaluations result from first taking compatible families
over each of the residue models. -/
def valuesIso (o : P.obj.prism.Orientation) (hp : DeltaRing.IsPerfect p.val A) :
    (𝒢) ⋙ (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (ℛ) ≅ values x := by
  have h (H) : IsIso ((valuesMap x).app H) := by
    have := Marked.evaluate_iso x H o hp
    exact (Functor.isoWhiskerLeft (opOpEquivalence (𝒫)).functor (asIso (Marked.evaluate x H))).isIso_hom
  have := NatIso.isIso_of_isIso_app (valuesMap x)
  exact asIso (valuesMap x)

/-- The component on a sheaf is evaluation at the chosen marked tests. -/
theorem valuesIso_apply (o : P.obj.prism.Orientation) (hp : DeltaRing.IsPerfect p.val A)
    (H : Sheaf (flatTopology P X) (ModuleCat.{u+1} (ULift.{u+1} A))) :
    (valuesIso x o hp).hom.app H =
      Functor.whiskerLeft (opOpEquivalence (𝒫)).functor (Marked.evaluate x H) := by rfl

private theorem frob_app (Y : (Reflection.tests p R).FullSubcategory) :
    IsIso ((deltaOFrob P X).hom.app (Marked.test x Y.obj.point)) := by
  let c := Marked.test x Y.obj.point
  let u := (toSheafify (flatTopology P X) (deltaPre P X)).app c
  let U := ModuleCat.restrictScalars.{u+1} (liftedFrobenius P)
  have hu : IsIso u := by
    have := isIso_toSheafify (flatTopology P X) (bs_3_12_sheaf_and_acyclic P X).1
    exact inferInstanceAs (IsIso ((toSheafify (flatTopology P X) (deltaPre P X)).app c))
  have hf : IsIso ((deltaPreFrob P X).app c) := by
    let := Y.obj.point.delta
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (ULift.ringEquiv.symm.bijective.comp (Y.property.bijective.comp ULift.ringEquiv.bijective))
  have h : u ≫ (deltaOFrob P X).hom.app c =
      (deltaPreFrob P X).app c ≫ U.map u :=
    congrArg (fun z => z.app c) (toSheafify_sheafifyLift (flatTopology P X)
      (deltaPreFrob P X ≫ Functor.whiskerRight (toSheafify (flatTopology P X) (deltaPre P X)) U)
      ((sheafCompose (flatTopology P X) U).obj (deltaO P X)).property)
  have hi : IsIso (u ≫ (deltaOFrob P X).hom.app c) := by
    rw [h]
    exact IsIso.comp_isIso' hf (U.map_isIso u)
  exact IsIso.of_isIso_comp_left u _

theorem values_frob : IsIso ((values x).map (deltaOFrob P X)) := by
  have h (Y : (𝒫)ᵒᵖᵒᵖ) : IsIso (((values x).map (deltaOFrob P X)).app Y) := by
    have := frob_app x Y.unop.unop
    exact (ℒ).map_isIso ((deltaOFrob P X).hom.app (Marked.test x Y.unop.unop.obj.point))
  exact NatIso.isIso_of_isIso_app _


open NearbyTotal

section Point

variable (c : (Site P (ULift.down (affineModel x)).left)ᵒᵖ)
local notation "E" => NearbyCech.chartValue (flatTopology P X) (j) c

private theorem augmentation :
    QuasiIso (((ℒ).mapHomologicalComplex upN).map
      (((E).mapHomologicalComplex upN).map (I₀).ι)) := by
  have h := quasiIso_structure_value P X V I₀ c
  exact quasiIso_map_of_preservesHomology _ _

private theorem twisted :
    QuasiIso (((ℒ).mapHomologicalComplex upN).map
      (((E).mapHomologicalComplex upN).map (((𝒯).mapHomologicalComplex upN).map (I₀).ι))) := by
  let U := ModuleCat.restrictScalars.{u+1} (liftedFrobenius P)
  have h := quasiIso_structure_value P X V I₀ c
  have ht : QuasiIso ((U.mapHomologicalComplex upN).map
      (((E).mapHomologicalComplex upN).map (I₀).ι)) := quasiIso_map_of_preservesHomology _ _
  have he : QuasiIso (((E).mapHomologicalComplex upN).map
      (((𝒯).mapHomologicalComplex upN).map (I₀).ι)) := ht
  exact quasiIso_map_of_preservesHomology _ _

end Point

theorem values_augmentation :
    QuasiIso (((values x).mapHomologicalComplex upN).map (I₀).ι) :=
  (quasiIso_iff_evaluation _).mpr fun Y => augmentation x ((𝒩).obj Y)

theorem values_twisted :
    QuasiIso (((values x).mapHomologicalComplex upN).map (twistedAugmentation (𝒯) (I₀).ι)) := by
  unfold twistedAugmentation
  rw [Functor.map_comp, quasiIso_iff_comp_left]
  exact (quasiIso_iff_evaluation _).mpr fun Y => twisted x ((𝒩).obj Y)

end PerfectChart


end Masullo.Foundations.PrismaticSite.NearbyAssembly
