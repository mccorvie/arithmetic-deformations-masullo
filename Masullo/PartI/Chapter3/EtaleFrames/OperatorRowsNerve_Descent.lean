module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsNerve_Models

/-!
# Augmented comparison in the derived category of diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. Compute sections on every simplicial family at once and use the inverse of the actual augmentation for descent.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open DerivedCech Simplicial AlgebraicTopology

attribute [local instance] HasDerivedCategory.standard

namespace CoverRows

variable {D C : Type 1} [Category.{0} D] [Category.{0} C] {A : Type 1} [CommRing A]
local notation "V" => (ModuleCat A : Type 2)
local notation "Ch" B:max => CochainComplex B ℤ
local notation "sing" B:max => HomologicalComplex.single B (ComplexShape.up ℤ) 0
local notation "emb" => ComplexShape.embeddingUpNat

variable {P P' : SimplicialObject (D ⥤ C)} {T T' : D ⥤ C}

open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback DirectComparison
open PullbackClosure ConstantsAssembly FormalLeg PrincipalOpens

attribute [local instance 10000] directSheafify
attribute [local instance] legSheafGrothendieck

variable {J : GrothendieckTopology C} {K : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    (R : InjectiveModel K) (a : Augments P T) (h : CechCovering J T P)

include h in
theorem descent_isIso : IsIso (Q.map (nerveToTotal R.presheaves a.app a.naturality)) := by
  rw [isIso_Q_map_iff_quasiIso]
  exact descent_quasiIso h a.app a.naturality R.complex R.bound R.bounded R.injective

/-- Čech descent for a whole diagram, on a chosen resolution. -/
@[expose] def descent :
    Q.obj (complexSections R.presheaves T) ≅ Q.obj (cechTotal.obj (nerveSections R.presheaves P)) :=
  @asIso _ _ _ _ _ (descent_isIso R a h)

variable {M : Cᵒᵖ ⥤ ModuleCat.{1} A} (g : (HomologicalComplex.single _ (.up ℤ) 0).obj M ⟶ R.presheaves)

/-- The actual derived arrow for the family, using the inverse of the Čech augmentation. -/
@[expose] def mapToSections : Q.obj (cochains M P) ⟶ sectionsOver J A T K :=
  Q.map (toNerve P g) ≫ (descent R a h).inv ≫ (sections R T).hom

variable (b : Augments P' T') (h' : CechCovering J T' P') (u : P' ⟶ P) (r : T' ⟶ T)

theorem descent_change (hc : ∀ n, u.app n ≫ a.app n = b.app n ≫ r) :
    Q.map (cechTotal.map (onComplex R.presheaves u)) ≫ (descent R b h').inv =
      (descent R a h).inv ≫ Q.map (complexRestrict R.presheaves r) := by
  rw [← cancel_epi (descent R a h).hom, Iso.hom_inv_id_assoc,
    ← cancel_mono (descent R b h').hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (Q.map_comp _ _).symm.trans
    ((congrArg Q.map (augment_change a b u r R.presheaves hc)).trans (Q.map_comp _ _))

theorem mapToSections_change (hc : ∀ n, u.app n ≫ a.app n = b.app n ≫ r) :
    Q.map (along M u) ≫ mapToSections R b h' g =
      mapToSections R a h g ≫ sectionsRestrict J A r K := by
  unfold mapToSections
  rw [← Q.map_comp_assoc, toNerve_change, Q.map_comp, Category.assoc,
    reassoc_of% descent_change R a h b h' u r hc, sections_natural R, Category.assoc, Category.assoc]

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
