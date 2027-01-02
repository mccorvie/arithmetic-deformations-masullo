module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralDiagram
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralBound
import StacksFrontier.Algebra.Homology.TotalComplexQuasiIso

/-!
# Transfer along an augmented diagram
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


variable [HasCoproducts.{0} B] {U V : CochainComplex (C ⥤ B) ℤ} (f : U ⟶ V)

open StacksDraft.TotalComplexQuasiIso

private def termIso (S : SimplexCategory ⥤ C) (n : ℕ) :
    diagram S B ⋙ HomologicalComplex.eval B Z n ≅ (evaluation C B).obj (S.obj ⦋n⦌) :=
  NatIso.ofComponents
    (fun U => ((alternatingCofaceMapComplex B).obj (S ⋙ U)).extendXIso embeddingUpNat (i := n) rfl)
    (fun g => (embeddingUpNat.extendFunctorCompEvalIso B (i := n) rfl).hom.naturality
      ((alternatingCofaceMapComplex B).map (Functor.whiskerLeft S g)))

private theorem diagram_neg (S : SimplexCategory ⥤ C) (U : C ⥤ B) (q : ℤ) (hq : q < 0) :
    IsZero (((diagram S B).obj U).X q) :=
  ((alternatingCofaceMapComplex B).obj (S ⋙ U)).isZero_extend_X embeddingUpNat q
    (fun n => by change (n : ℤ) ≠ q; omega)

theorem quasi_diagram (S : SimplexCategory ⥤ C) (a : ℤ)
    (hu : ∀ i, i < a → IsZero (U.X i)) (hv : ∀ i, i < a → IsZero (V.X i))
    (h : ∀ i, QuasiIso ((((evaluation C B).obj (S.obj i)).mapHomologicalComplex Z).map f)) :
    QuasiIso ((rows (diagram S B)).map f) := by
  apply quasi_rows f _ a hu hv (diagram_neg S)
  intro q
  by_cases hq : q < 0
  · let g := (((diagram S B ⋙ HomologicalComplex.eval B Z q).mapHomologicalComplex Z).map f)
    have (i : ℤ) : IsIso (g.f i) := by
      let x := diagram_neg S (U.X i) q hq
      let y := diagram_neg S (V.X i) q hq
      exact ⟨⟨0, x.eq_of_src _ _, y.eq_of_src _ _⟩⟩
    have := HomologicalComplex.Hom.isIso_of_components g
    exact (inferInstance : QuasiIso g)
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = n := ⟨q.toNat, by omega⟩
    let e := NatIso.mapHomologicalComplex (termIso (B := B) S n) Z
    exact (quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk (e.app U) (e.app V) (e.hom.naturality f).symm)).mpr (h ⦋n⦌)

private theorem quasi_single_rows (v : C) :
    QuasiIso ((rows ((evaluation C B).obj v ⋙ single B Z 0)).map f) ↔
    QuasiIso ((((evaluation C B).obj v).mapHomologicalComplex Z).map f) := by
  let E := ((evaluation C B).obj v).mapHomologicalComplex Z
  let e (W : CochainComplex (C ⥤ B) ℤ) := @asIso _ _ _ _ (totalSingleRowZeroUnit (E.obj W))
    (isIso_totalSingleRowZeroUnit _)
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e U) (e V)
    (totalSingleRowZeroUnit_naturality (E.map f)))).symm

/-- Descent for both complexes transfers a comparison on every simplex
to the augmentation object. -/
theorem quasi_of_recovers (a : ℤ)
    (hu : ∀ i, i < a → IsZero (U.X i)) (hv : ∀ i, i < a → IsZero (V.X i))
    (ku : recovers s U) (kv : recovers s V)
    (h : ∀ i, QuasiIso ((((evaluation C B).obj (S.obj i)).mapHomologicalComplex Z).map f)) :
    QuasiIso ((((evaluation C B).obj v).mapHomologicalComplex Z).map f) := by
  let t := transform (sectionMap s B)
  have : QuasiIso (t.app U) := ku
  have : QuasiIso (t.app V) := kv
  apply (quasi_single_rows f v).mp
  rw [← quasiIso_iff_comp_right _ (t.app V), t.naturality, quasiIso_iff_comp_left]
  exact quasi_diagram f S a hu hv h

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Total
