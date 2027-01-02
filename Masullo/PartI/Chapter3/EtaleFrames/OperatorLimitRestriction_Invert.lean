module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitRestriction_Unit

/-!
# Testing equations on K-injective complexes

Paper: Complete I.3.5.3.1, pp. 102–103. Quasi-isomorphisms suffice to move equations about
derived limits from K-injective representatives to arbitrary complexes.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.PrismaticSite AOmega.DirectComparison
open Stacks.DerivedFunctor

attribute [local instance] HasDerivedCategory.standard

namespace Restriction

variable (R : Type) [CommRing R]
  {I J L : Type} [SmallCategory I] [SmallCategory J] [SmallCategory L]

local notation "N" => (ModuleCat R : Type 2)
local notation "Z" => ComplexShape.up ℤ
local notation "pre(" w ")" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R : Type 2)) w
local notation "q(" I ")" => HomotopyCategory.quotient (I ⥤ (ModuleCat R : Type 2)) (ComplexShape.up ℤ)
local notation "T(" I ")" => coverDerivedLimit I R

theorem total_map_iff {K E : CochainComplex (I ⥤ N) ℤ} (f : K ⟶ E) :
    IsIso ((total R I).map f) ↔ IsIso ((T(I)).map (Q.map f)) :=
  Holim.Detection.move_test (𝟭 _) ((totalIso R I).hom.naturality f)
    (Iso.isIso_hom ((totalIso R I).app K)) (Iso.isIso_hom ((totalIso R I).app E))

theorem total_inv {K E : CochainComplex (I ⥤ N) ℤ} (f : K ⟶ E) [QuasiIso f] :
    IsIso ((total R I).map f) := by
  rw [total_map_iff]
  infer_instance

theorem unit_inv (K : CochainComplex (I ⥤ N) ℤ) [K.IsKInjective] :
    IsIso (unit R K) :=
  isIso_totalRightDerivedUnit_app_of_isKInjective (lim : (I ⥤ N) ⥤ N) K

theorem resolve (K : CochainComplex (I ⥤ N) ℤ) :
    ∃ (E : CochainComplex (I ⥤ N) ℤ) (f : K ⟶ E), IsIso (unit R E) ∧ QuasiIso f := by
  obtain ⟨E, f, h, k⟩ := Stacks.Cohomology.Localization.enoughKInjectives K
  exact ⟨E, f, unit_inv R E, k⟩

theorem along_inv (w : J ⥤ I) {K E : CochainComplex (I ⥤ N) ℤ} (f : K ⟶ E)
    [QuasiIso f] : IsIso ((total R J).map ((along R w).map f)) := by
  have h : QuasiIso ((along R w).map f) := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    intro j
    exact (HomologicalComplex.quasiIso_iff_evaluation f).mp inferInstance (w.obj j)
  exact total_inv R _

end Restriction

end Masullo.Complete.EInfinity.CechLimit
