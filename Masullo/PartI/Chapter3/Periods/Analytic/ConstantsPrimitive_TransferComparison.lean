module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TransferAmbiguity
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedLinear

/-!
# Scalar compatibility of the comparison of transfers

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
On a bounded below injective resolution both natural transformations
are invertible. The resulting change of target commutes with every
scalar from the original target.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus ConstantsArrow TiltedCech

attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "Δ(" C ")" => (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)


attribute [local instance] levelLex levelRex

variable {C D : Type 2} [Category.{1} C] [Category.{1} D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [EnoughInjectives D]
    [EnoughInjectives (ℕᵒᵖ ⥤ C)] [EnoughInjectives (ℕᵒᵖ ⥤ D)]
    {R S : Type 1} [CommRing R] [CommRing S]
    (f : R →+* S) (P : D ⥤ C) [P.Additive] (G : C ⥤ ModuleCat.{1} R) [G.Additive]
    (H : D ⥤ ModuleCat.{1} S) [H.Additive]

local notation "W" => (ModuleCat.restrictScalars f : (ModuleCat S : Type 2) ⥤ (ModuleCat R : Type 2))
local notation "V" => (Q ⋙ H.rightDerivedFunctorPlus)
local notation "U" => (P.mapCochainComplexPlus ⋙ Q ⋙ G.rightDerivedFunctorPlus)
local notation "Z" => (Functor.mapCochainComplexPlus (Functor.const ℕᵒᵖ : D ⥤ ℕᵒᵖ ⥤ D) ⋙ Q ⋙ Functor.rightDerivedFunctorPlus (levelwise H))
local notation "L" => (Functor.mapCochainComplexPlus (Functor.const ℕᵒᵖ : D ⥤ ℕᵒᵖ ⥤ D) ⋙ Functor.mapCochainComplexPlus (levelwise P) ⋙
   Q ⋙ Functor.rightDerivedFunctorPlus (levelwise G))

private theorem localization_linear {A : Type 2} [Category.{1} A]
    [Abelian A] [Linear S A] : (Q (C := A)).Linear S := by
  rw [Functor.linear_iff]
  intro K r
  apply ι.map_injective
  exact (Functor.linear_iff (R := S) DerivedCategory.Q).mp inferInstance K.obj r

private theorem linear_sections [Linear S D] [H.Linear S] : (V).Linear S := by
  have := localization_linear (S := S) (A := D)
  have := localization_linear (S := S) (A := ModuleCat.{1} S)
  have : H.mapCochainComplexPlus.Linear S := by
    rw [Functor.linear_iff]
    intro K r
    apply (CochainComplex.Plus.ι _).map_injective
    exact (Functor.linear_iff (R := S) (H.mapHomologicalComplex _)).mp inferInstance K.obj r
  have := Functor.linear_of_isRightDerivedFunctor S (CochainComplex.Plus.quasiIso D)
    H.rightDerivedFunctorPlus H.rightDerivedFunctorPlusUnit
  infer_instance

/-- The ordinary transfer and the one using constant towers agree after
a change of target commuting with S. -/
theorem transfer_comparison [Linear S D] [H.Linear S]
    (d : P ⋙ G ≅ H ⋙ W) (hd : AcyclicImage P G)
    (e : levelwise P ⋙ levelwise G ≅ levelwise H ⋙ levelwise W)
    (hf : f.Flat) (h : AcyclicImage (levelwise P) (levelwise G))
    (K : CochainComplex.Plus D) :
    ∃ z : (W).mapDerivedCategoryPlus.obj ((V).obj K) ≅ (W).mapDerivedCategoryPlus.obj ((V).obj K),
      (scalarTransfer P G H W d.hom hd).app K ≫ z.hom =
        (constantTransfer f P G H e hf h).app K ∧
      ∀ r : S, (W).mapDerivedCategoryPlus.map (r • 𝟙 ((V).obj K)) ≫ z.hom =
        z.hom ≫ (W).mapDerivedCategoryPlus.map (r • 𝟙 ((V).obj K)) := by
  obtain ⟨n, hn⟩ := K.property
  obtain ⟨J, _, j, hj⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  have := linear_sections H
  have : IsIso (Q.map j) := Localization.inverts Q (CochainComplex.Plus.quasiIso D) _ hj
  have : IsIso ((V).map j) := by rw [Functor.comp_map]; infer_instance
  let J' := (InjectiveObject.ι D).mapCochainComplexPlus.obj J
  have hi : ∀ t : ℤ, Injective (J'.obj.X t) := fun t => (J.obj.X t).property
  have := transfer_iso_on_injectives P G H W d hd J' hi
  have := constantTransfer_iso f P G H e hf h J' hi
  exact transfer_change S U V (W).mapDerivedCategoryPlus
    (scalarTransfer P G H W d.hom hd) (constantTransfer f P G H e hf h) j

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
