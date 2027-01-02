module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLimitRestriction_Invert

/-!
# Detecting identities out of the derived limit

Paper: Complete I.3.5.3.1, pp. 102–103. A compatible family of maps is determined by its
restriction to ordinary cones.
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

/-- Test a family of maps by precomposing it with the ordinary limit unit. -/
theorem determine (H : CochainComplex (I ⥤ N) ℤ ⥤ DerivedCategory N)
    (a b : ∀ K, (total R I).obj K ⟶ H.obj K)
    (ha : ∀ {K E} (f : K ⟶ E), (total R I).map f ≫ a E = a K ≫ H.map f)
    (hb : ∀ {K E} (f : K ⟶ E), (total R I).map f ≫ b E = b K ≫ H.map f)
    (hh : ∀ {K E} (f : K ⟶ E), QuasiIso f → IsIso (H.map f))
    (h : ∀ K, unit R K ≫ a K = unit R K ≫ b K) (K) : a K = b K := by
  obtain ⟨E, f, hE, hf⟩ := resolve R K
  have := hh f hf
  apply (cancel_mono (H.map f)).mp
  exact (ha f).symm.trans ((congrArg (_ ≫ ·) ((cancel_epi (unit R E)).mp (h E))).trans (hb f))

theorem restrict_id (K : CochainComplex (I ⥤ N) ℤ) :
    restrict R (𝟭 I) K = 𝟙 ((ordinary R I).obj K) := by
  apply HomologicalComplex.Hom.ext
  funext n
  change limit.pre (K.X n) (𝟭 I) = 𝟙 (limit (K.X n))
  apply limit.hom_ext
  intro i
  exact (limit.pre_π (K.X n) (𝟭 I) i).trans (Category.id_comp _).symm

theorem pull_id (K : CochainComplex (I ⥤ N) ℤ) :
    pull R (𝟭 I) K = 𝟙 ((total R I).obj K) := by
  refine determine R (total R I) (pull R (𝟭 I)) (fun E => 𝟙 ((total R I).obj E))
    (fun f => pull_natural R (𝟭 I) f)
    (fun f => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun f _ => total_inv R f) ?_ K
  intro E
  erw [unit_pull, restrict_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  rfl

end Restriction

end Masullo.Complete.EInfinity.CechLimit
