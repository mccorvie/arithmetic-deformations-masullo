module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_RestrictionLift
import StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveCorepresents

/-!
# Scalar compatibility on ordinary cohomology

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
A change of target on the restricted complex gives a change of target
over the full ring in cohomology.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus ConstantsArrow TiltedCech

attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "Δ(" C ")" => (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)


variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)
local notation "W" => (ModuleCat.restrictScalars f : (ModuleCat S : Type 2) ⥤ (ModuleCat R : Type 2))

local notation "H(" R "," n ")" => DerivedCategory.homologyFunctor (ModuleCat R : Type 2) n
local notation "U" => Functor.mapDerivedCategory W

/-- The action on cohomology of a restricted endomorphism commuting
with all scalars is linear over the target ring. -/
theorem lift_on_homology (i : ℤ) {Y : DerivedCategory (ModuleCat.{1} S)}
    (z : (U).obj Y ≅ (U).obj Y)
    (hz : ∀ r : S, (U).map (r • 𝟙 Y) ≫ z.hom = z.hom ≫ (U).map (r • 𝟙 Y)) :
    ∃ u : (H(S,i)).obj Y ≅ (H(S,i)).obj Y,
      (H(R,i)).map z.hom ≫ ((W).mapDerivedCategoryHomologyIso i).hom.app Y =
        ((W).mapDerivedCategoryHomologyIso i).hom.app Y ≫ (W).map u.hom := by
  have : (H(S,i)).Linear S := DerivedCategory.homologyFunctor_linear S i
  let a := ((W).mapDerivedCategoryHomologyIso i).app Y
  let b := (H(R,i)).mapIso z
  have hw (r : S) : (W).map (r • 𝟙 ((H(S,i)).obj Y)) ≫ (a.symm ≪≫ b ≪≫ a).hom =
      (a.symm ≪≫ b ≪≫ a).hom ≫ (W).map (r • 𝟙 ((H(S,i)).obj Y)) := by
    have h₁ : (H(R,i)).map ((U).map (r • 𝟙 Y)) ≫ a.hom =
        a.hom ≫ (W).map (r • 𝟙 ((H(S,i)).obj Y)) := by
      have hu := ((W).mapDerivedCategoryHomologyIso i).hom.naturality (r • 𝟙 Y)
      rw [Functor.comp_map, Functor.comp_map, (H(S,i)).map_smul, (H(S,i)).map_id] at hu
      exact hu
    have h₂ : (H(R,i)).map ((U).map (r • 𝟙 Y)) ≫ b.hom =
        b.hom ≫ (H(R,i)).map ((U).map (r • 𝟙 Y)) :=
      ((H(R,i)).map_comp _ _).symm.trans
        ((congrArg (H(R,i)).map (hz r)).trans ((H(R,i)).map_comp _ _))
    apply (cancel_epi a.hom).mp
    change a.hom ≫ _ ≫ a.inv ≫ b.hom ≫ a.hom =
      a.hom ≫ (a.inv ≫ b.hom ≫ a.hom) ≫ _
    rw [← Category.assoc, ← h₁, Category.assoc, a.hom_inv_id_assoc, Category.assoc,
      a.hom_inv_id_assoc, reassoc_of% h₂, h₁, Category.assoc]
  obtain ⟨u,hu⟩ := lift_restricted f (a.symm ≪≫ b ≪≫ a) hw
  refine ⟨u, ?_⟩
  rw [hu]
  exact (a.hom_inv_id_assoc (b.hom ≫ a.hom)).symm

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
