module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TwoTransfers
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedLinear
import StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveCorepresents

/-!
# Linearity and the two transfers

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Apply naturality to multiplication by scalars on the chosen resolution
and recover a linear change of target on the cohomology group.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Pretriangulated ConstantsArrow DerivedCategory.Plus
open Stacks.DerivedIndexing
attribute [local instance] HasDerivedCategory.standard Functor.commShiftRightDerivedFunctorPlus
  Functor.isTriangulated_rightDerivedFunctorPlus
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C D : Type 2} [Category.{1} C] [Category.{1} D] [Abelian C] [Abelian D]
    [EnoughInjectives C] [EnoughInjectives D] (P : D ⥤ C) [P.Additive]
local notation "I(" C ")" => DerivedCategory.Plus.singleFunctor C 0

variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)
    (G : C ⥤ ModuleCat.{1} R) [G.Additive] (H : D ⥤ ModuleCat.{1} S) [H.Additive]

local notation "MR" => (ModuleCat R : Type 2)
local notation "MS" => (ModuleCat S : Type 2)
local notation "L" => (ModuleCat.extendScalars f : MR ⥤ MS)
local notation "W" => (ModuleCat.restrictScalars f : MS ⥤ MR)

variable (i : ℤ)
local notation "V" => (Q ⋙ groups H i)
local notation "T" => (P.mapCochainComplexPlus ⋙ Q ⋙ groups G i)
local notation "B" => (ι ⋙ DerivedCategory.homologyFunctor MR i)

private theorem q_linear {A : Type 2} [Category.{1} A]
    [Abelian A] [Linear S A] : (Q (C := A)).Linear S := by
  rw [Functor.linear_iff]
  intro K r
  apply ι.map_injective
  exact (Functor.linear_iff (R := S) DerivedCategory.Q).mp inferInstance K.obj r

theorem groups_linear [Linear S D] [H.Linear S] : (groups H i).Linear S := by
  have := q_linear (S := S) (A := D)
  have := q_linear (S := S) (A := ModuleCat.{1} S)
  have : H.mapCochainComplexPlus.Linear S := by
    rw [Functor.linear_iff]
    intro K r
    apply (CochainComplex.Plus.ι _).map_injective
    exact (Functor.linear_iff (R := S) (H.mapHomologicalComplex _)).mp inferInstance K.obj r
  have := Functor.linear_of_isRightDerivedFunctor S (CochainComplex.Plus.quasiIso D)
    H.rightDerivedFunctorPlus H.rightDerivedFunctorPlusUnit
  have := DerivedCategory.homologyFunctor_linear (C := ModuleCat.{1} S) S i
  unfold groups
  infer_instance


/-- The two computations agree up to an automorphism over the larger
coefficient ring, without a chosen compatibility for their units. -/
theorem transfers_iso [Linear S D] [H.Linear S] (e : P ⋙ G ≅ H ⋙ W) (h : AcyclicImage P G)
    (d : P.rightDerivedFunctorPlus ⋙ groups G i ≅ groups H i ⋙ W)
    (K : CochainComplex.Plus D) :
    ∃ u : (V).obj K ≅ (V).obj K, (scalarOnGroups P f G H i e h).app K ≫ (W).map u.hom =
      (unitOnGroups P f G H i d).app K := by
  obtain ⟨n, hn⟩ := K.property
  obtain ⟨J, _, j, hj⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  have := q_linear (S := S) (A := D)
  have := groups_linear H i
  have : (groups H i).Additive := by unfold groups; infer_instance
  have : IsIso (Q.map j) := Localization.inverts Q (CochainComplex.Plus.quasiIso D) _ hj
  have : IsIso ((V).map j) := by rw [Functor.comp_map]; infer_instance
  let J' := (InjectiveObject.ι D).mapCochainComplexPlus.obj J
  have hi : ∀ t : ℤ, Injective (J'.obj.X t) := fun t => (J.obj.X t).property
  have := scalarOnGroups_iso P f G H i e h J' hi
  have := unitOnGroups_iso P f G H i d J' hi
  obtain ⟨z, hz, hs⟩ := transfer_change S T V W (scalarOnGroups P f G H i e h)
    (unitOnGroups P f G H i d) j
  obtain ⟨u,hu⟩ := lift_restricted f z hs
  exact ⟨u, by rw [hu]; exact hz⟩

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
