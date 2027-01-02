module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralRecover
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Fibre

/-!
# Descent of derived morphisms with an injective target
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Total

open CategoryTheory Category Limits HomologicalComplex CochainComplex
open Simplicial AlgebraicTopology NearbyRoof NearbyLaurent
open ComplexShape (embeddingUpNat)

universe u

variable {C : Type*} [Category* C] {B : Type*} [Category* B] [Abelian B]
variable {v : C} {S : SimplexCategory ⥤ C} (s : (Functor.const _).obj v ⟶ S)
local notation "Z" => ComplexShape.up ℤ
local notation "N" => ComplexShape.up ℕ

open DerivedCategory

section Lift

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]

theorem represent {U V : CochainComplex D ℤ} [V.IsKInjective]
    (f : Q.obj U ⟶ Q.obj V) : ∃ g : U ⟶ V, Q.map g = f := by
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient _ _).obj U) V).surjective
    ((quotientCompQhIso D).hom.app U ≫ f ≫ (quotientCompQhIso D).inv.app V)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨g, ?_⟩
  have e := quotientCompQhIso_hom_naturality g
  rw [hg] at e
  rw [← cancel_epi ((quotientCompQhIso D).hom.app U), ← e]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

variable [HasDerivedCategory B]

theorem map_quasi (E : D ⥤ B) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    {U V : CochainComplex D ℤ} (g : U ⟶ V) :
    IsIso (E.mapDerivedCategory.map (Q.map g)) ↔ QuasiIso ((E.mapHomologicalComplex Z).map g) := by
  let t := E.mapDerivedCategoryFactors
  have h : E.mapDerivedCategory.map (Q.map g) ≫ t.hom.app V =
      t.hom.app U ≫ Q.map ((E.mapHomologicalComplex Z).map g) := t.hom.naturality g
  rw [← isIso_comp_right_iff _ (t.hom.app V), h, isIso_comp_left_iff,
    isIso_Q_map_iff_quasiIso]

end Lift

variable [HasCoproducts.{0} B] [HasDerivedCategory B] [HasDerivedCategory (C ⥤ B)]
variable {U : CochainComplex (C ⥤ B) ℤ} {I : CochainComplex (C ⥤ B) ℕ}
  [∀ n, Injective (I.X n)] {Y : DerivedCategory (C ⥤ B)}
  (f : Q.obj U ⟶ Y) (e : Y ≅ Q.obj (I.extend embeddingUpNat))

include e in
/-- Descent for a bounded below source and an injective resolution transfers
a derived morphism from all the simplices to the augmentation object. -/
theorem derived_of_recovers
    (hu : ∀ i, i < -1 → IsZero (U.X i)) (ku : recovers s U)
    (ki : ∀ i, QuasiIso ((sectionMap s B).app (I.X i)))
    (h : ∀ i, IsIso (((evaluation C B).obj (S.obj i)).mapDerivedCategory.map f)) :
    IsIso (((evaluation C B).obj v).mapDerivedCategory.map f) := by
  obtain ⟨g, hg⟩ := represent (f ≫ e.hom)
  have test (x : C) : IsIso (((evaluation C B).obj x).mapDerivedCategory.map f) ↔
      QuasiIso ((((evaluation C B).obj x).mapHomologicalComplex Z).map g) := by
    rw [← map_quasi, hg, CategoryTheory.Functor.map_comp, isIso_comp_right_iff]
  apply (test v).mpr
  refine quasi_of_recovers s g (-1) hu ?_ ku (recovers_of_rows s I ki)
    (fun i => (test _).mp (h i))
  exact fun i hi => I.isZero_extend_X embeddingUpNat i (fun n => by change (n : ℤ) ≠ i; omega)

theorem finite_negative {D : Type*} [Category* D] [Abelian D] {K L : CochainComplex D ℕ}
    (g : K ⟶ L) (m : ℕ) (i : ℤ) (hi : i < -1) :
    IsZero ((finiteFibre m (extendMap g embeddingUpNat)).X i) := by
  have hn (W : CochainComplex D ℕ) (j : ℤ) (hj : j < 0) : IsZero ((W.extend embeddingUpNat).X j) :=
    W.isZero_extend_X embeddingUpNat j (fun n => by change (n : ℤ) ≠ j; omega)
  refine (mappingCone.isZero_X_iff (reduceMap m (extendMap g embeddingUpNat)) (i + -1)).mpr ?_
  exact ⟨(mappingCone.isZero_X_iff _ _).mpr ⟨hn _ _ (by omega), hn _ _ (by omega)⟩,
    (mappingCone.isZero_X_iff _ _).mpr ⟨hn _ _ (by omega), hn _ _ (by omega)⟩⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Total
