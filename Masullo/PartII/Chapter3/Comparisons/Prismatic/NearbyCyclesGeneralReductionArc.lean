module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralTarget
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralRestrict
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralFactor
import StacksFrontier.Homology.DerivedIndexing.Extend

/-!
# Reducing the actual arc unit on a smooth affine to perfect test affines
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

open DerivedCategory

private theorem restrict_eq {C B : Type*} [Category* C] [Category* B] [Abelian C] [Abelian B]
    {F G : C ⥤ B} [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (h : F = G) (Y : DerivedCategory C) :
    Nonempty (F.mapDerivedCategory.obj Y ≅ G.mapDerivedCategory.obj Y) := by
  subst G
  exact ⟨Iso.refl _⟩

section Models

variable (m : ℕ) [NeZero m]

/-- On the augmented diagram the target of the normalized arc unit
has a resolution by the restrictions of injective sheaves on rings. -/
theorem arc_model :
    ∃ I : CochainComplex (Sheaf (familyTopology.{u} p.val) AddCommGrpCat.{u+1}) ℕ,
      (∀ n, Injective (I.X n)) ∧
      Nonempty ((((Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (augmentedModels x)).mapDerivedCategory.obj
        ((arcSections X).obj (modelCoefficients X m))) ≅
        Q.obj (((((Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (rings p R)).mapHomologicalComplex
          (.up ℕ)).obj (underlying I)).extend embeddingUpNat)) := by
  let L := (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (augmentedTests x)
  let W := (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (rings p R)
  obtain ⟨I, hi, ⟨e⟩⟩ := resolved.{u} p.val m
  have h : restrictPresheaf.{u+1} (testRing X) ⋙ L = W :=
    congrArg (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (tests_rings x)
  let Y := (arcSections X).obj (modelCoefficients X m)
  let Z := puncturedConstant.{u} p.val m
  have j : Nonempty (((restrictPresheaf (testRing X) ⋙ L).mapDerivedCategory.obj Z) ≅
      W.mapDerivedCategory.obj Z) := restrict_eq h Z
  obtain ⟨i⟩ := j
  exact ⟨I, hi, ⟨((Functor.mapDerivedCategoryCompIso
    (restrictPresheaf (testModel X)) L).app Y).symm ≪≫
    L.mapDerivedCategory.mapIso (arcSectionsIso X m) ≪≫
    (Functor.mapDerivedCategoryCompIso (restrictPresheaf (testRing X)) L).app Z ≪≫ i ≪≫
    W.mapDerivedCategory.mapIso e ≪≫ W.mapDerivedCategoryFactors.app _ ≪≫
    Q.mapIso ((Stacks.DerivedIndexing.mapExtendNatIso W embeddingUpNat).app (underlying I)).symm⟩⟩

end Models

variable [Algebra.Smooth (P.obj.carrier ⧸ P.obj.prism.ideal) R]

/-- Paper: Complete II.3.8.4.1, p. 211. Descent of the normalized
arc unit at the smooth affine follows from invertibility at the terms
of its perfected relative Čech presentation. -/
theorem arc_on_affine (hp : DeltaRing.IsPerfect p.val A) (r : ℕ+)
    (h : ∀ i, IsIso ((evalAt P X (affineModel (Marked.pull x ((S).obj i)))).mapDerivedCategory.map
      (fixedToConstants X o hp r))) :
    IsIso ((evalAt P X V).mapDerivedCategory.map (fixedToConstants X o hp r)) := by
  obtain ⟨I, hi, ⟨e⟩⟩ := arc_model x (p.val ^ r.val)
  let W := (Functor.whiskeringLeft _ _ AddCommGrpCat.{u+1}).obj (rings p R)
  let K := (W.mapHomologicalComplex (.up ℕ)).obj (underlying I)
  have hk (n : ℕ) : Injective (K.X n) := target_injective (R := R) (I.X n) hp
  exact Total.derived_restrict (Star.augment (T)) (augmentedModels x)
    (fixedToConstants X o hp r) K e (fixed_negative r) (source_recovers x o D hp r)
    (fun i => target_row o D (I.X i) hp) h

end PerfectChart


end Masullo.Foundations.PrismaticSite.NearbyAssembly
