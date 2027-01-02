module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Lifting
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Leray

/-!
# Higher limits of flasque diagrams on finite posets
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open CategoryTheory Limits
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {J : Type u} [PartialOrder J] {R : Type u} [CommRing R]

/-- An element of a limit is a compatible family. -/
theorem compatible_limit (E : J ⥤ ModuleCat.{u} R) (x : ↥(limit E)) :
    Compatible E Set.univ (fun i ↦ limit.π E i x) :=
  fun _ _ _ t ↦ ConcreteCategory.congr_hom (limit.w E t) x

/-- Realize a compatible family of elements in the chosen limit object. -/
theorem realize_family (E : J ⥤ ModuleCat.{u} R) (x : ∀ i, E.obj i)
    (h : Compatible E Set.univ x) : ∃ y : ↥(limit E), ∀ i, limit.π E i y = x i := by
  let c : Cone E :=
    { pt := ModuleCat.of R R
      π :=
        { app := fun i ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton R (E.obj i) (x i))
          naturality := by
            intro i j t
            apply ModuleCat.hom_ext
            refine LinearMap.ext fun (a : R) ↦ ?_
            change a • x j = (E.map t).hom (a • x i)
            rw [map_smul]
            exact congrArg (a • ·) (h i trivial j t).symm } }
  refine ⟨limit.lift E c (1 : R), fun i ↦ ?_⟩
  exact (ConcreteCategory.congr_hom (limit.lift_π c i) (1 : R)).trans (one_smul R (x i))

variable [Finite J]

/-- The limit of a short exact sequence is exact on the right for a flasque kernel. -/
theorem epi_lim (L : ShortComplex (J ⥤ ModuleCat.{u} R)) (h : L.ShortExact)
    (hf : Flasque L.X₁) : Epi (lim.map L.g) := by
  refine (ModuleCat.epi_iff_surjective _).mpr fun x ↦ ?_
  obtain ⟨y, hy, e⟩ := lift_family L h hf _ isUpperSet_univ _ (compatible_limit _ x)
  obtain ⟨z, hz⟩ := realize_family _ y hy
  refine ⟨z, Concrete.limit_ext L.X₃ _ _ fun j ↦ ?_⟩
  exact (ConcreteCategory.congr_hom (limMap_π L.g j) z).trans
    ((congrArg (L.g.app j) (hz j)).trans (e j trivial))

/-- A flasque diagram is acyclic for the limit over a finite poset. -/
theorem flasque_acyclic (E : J ⥤ ModuleCat.{u} R) (h : Flasque E) :
    (lim : (J ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightAcyclic E := by
  let T := (lim : (J ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R)
  refine T.le_rightAcyclic Flasque
    (fun M ↦ ⟨Injective.under M, flasque_injective _, Injective.ι M, inferInstance⟩) ?_ E h
  intro L hL h₁ h₂
  obtain ⟨he, hm⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono T).mp
    inferInstance L hL
  exact ⟨flasque_quotient L hL h₁ h₂, { exact := he, mono_f := hm, epi_g := epi_lim L hL h₁ }⟩

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
