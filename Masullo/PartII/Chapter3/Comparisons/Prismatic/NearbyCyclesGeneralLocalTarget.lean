module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralReductionArc
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralLocalMod
import StacksFrontier.Homology.DerivedIndexing.Extend

/-!
# Singleton arc descent of the target restricted to perfect marked tests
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

/-- Restriction of the actual arc reflection of the constant coefficients
to the perfect residue models satisfies derived descent for singleton covers. -/
theorem local_target (hp : DeltaRing.IsPerfect p.val A) (m : ℕ) [NeZero m] :
    IsLocalComplex (presheafToSheaf (𝒥) AddCommGrpCat.{u+1})
      (((Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (ℛ)).mapDerivedCategory.obj
      ((arcSections X).obj (modelCoefficients X m))) := by
  obtain ⟨I, hi, ⟨e⟩⟩ := arc_model x m
  let U := (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj
    (WithInitial.incl : (𝒫)ᵒᵖᵒᵖ ⥤ 𝒲)
  let W := (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (rings p R)
  let Z := (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (augmentedModels x)
  let K := (W.mapHomologicalComplex upN).obj (underlying I)
  let Y := (arcSections X).obj (modelCoefficients X m)
  let i := ((Functor.mapDerivedCategoryCompIso Z U).app Y).symm ≪≫
    U.mapDerivedCategory.mapIso e ≪≫ U.mapDerivedCategoryFactors.app _ ≪≫
    Q.mapIso ((Stacks.DerivedIndexing.mapExtendNatIso U embeddingUpNat).app K).symm
  let F := toSingle ⋙ MarkedCover.pull P.obj.prism R hp.bijective
  let E := (F.mapHomologicalComplex upN).obj I
  have hj (n : ℕ) : Injective (E.X n) := by
    have := single_injective (I.X n)
    exact inferInstanceAs (Injective ((MarkedCover.pull P.obj.prism R hp.bijective).obj
      (toSingle.obj (I.X n))))
  exact local_congr _ i.symm (local_derived _ (sheafificationAdjunction (𝒥) _) E hj)

end PerfectChart


end Masullo.Foundations.PrismaticSite.NearbyAssembly
