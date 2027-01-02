module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralRows
import StacksFrontier.Algebra.Homology.TotalRowComparison
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Invariance of totalized rows for bounded below complexes
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Total

open CategoryTheory Category Limits HomologicalComplex HomologicalComplex₂
open CochainComplex Preadditive

variable {B : Type*} [Category* B] [Abelian B] [HasCoproducts.{0} B]

local notation "Z" => ComplexShape.up ℤ
open NearbyRoof

variable {D : Type*} [Category* D] [Abelian D]
    {F G : D ⥤ CochainComplex B ℤ} [F.Additive] [G.Additive]

open StacksDraft.TotalComplexQuasiIso
open StacksDraft.TotalRowComparison (quasiIso_total_map_flip)

section Shift

private theorem eval_shift {K L : HomologicalComplex₂ B (.up ℤ) (.up ℤ)} (f : K ⟶ L)
    (a q : ℤ) (h : QuasiIso (((HomologicalComplex.eval B Z q).mapHomologicalComplex Z).map f)) :
    QuasiIso (((HomologicalComplex.eval B Z q).mapHomologicalComplex Z).map
      ((shiftFunctor₁ B a).map f)) := by
  let E := (HomologicalComplex.eval B Z q).mapHomologicalComplex Z
  have k : QuasiIso ((E.map f)⟦a⟧') := (quasiIso_shift_iff _ _).mpr h
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk ((E.commShiftIso a).app K) ((E.commShiftIso a).app L)
      ((E.commShiftIso a).hom.naturality f).symm)).mpr k

/-- If all evaluated complexes map by quasi-isomorphisms, so do the
totals. The resolution degrees need only have a common lower bound. -/
theorem quasi_total_eval {K L : HomologicalComplex₂ B (.up ℤ) (.up ℤ)} (f : K ⟶ L)
    (a : ℤ) (hp : ∀ p, p < a → IsZero (K.X p)) (hq : ∀ p q, q < 0 → IsZero ((K.X p).X q))
    (hr : ∀ p, p < a → IsZero (L.X p)) (hs : ∀ p q, q < 0 → IsZero ((L.X p).X q))
    (h : ∀ q, QuasiIso (((HomologicalComplex.eval B Z q).mapHomologicalComplex Z).map f)) :
    QuasiIso (total.map f Z) := by
  let g := (shiftFunctor₁ B a).map f
  have ht := quasiIso_total_map_flip g (fun p q => hq (p+a) q)
    (fun p e => hp (p+a) (by omega)) (fun p q => hs (p+a) q)
    (fun p e => hr (p+a) (by omega)) (fun q => eval_shift f a q (h q))
  have hv : QuasiIso (total.map g Z) :=
    (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
      (totalFlipIso ((shiftFunctor₁ B a).obj K) Z)
      (totalFlipIso ((shiftFunctor₁ B a).obj L) Z)
      (totalFlipIso_naturality g).symm)).mp ht
  exact (quasiIso_shift_iff _ a).mp
    ((quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
      (K.totalShift₁Iso a) (L.totalShift₁Iso a)
      (totalShift₁Iso_hom_naturality f a).symm)).mp hv)

end Shift

variable {U V : CochainComplex D ℤ} (f : U ⟶ V)

/-- Quasi-isomorphisms on the terms of a diagram suffice for the
induced map of totals, with arbitrary common lower bound. -/
theorem quasi_rows (F : D ⥤ CochainComplex B ℤ) [F.Additive] (a : ℤ)
    (hu : ∀ i, i < a → IsZero (U.X i)) (hv : ∀ i, i < a → IsZero (V.X i))
    (hf : ∀ X i, i < 0 → IsZero ((F.obj X).X i))
    (h : ∀ q, QuasiIso (((F ⋙ HomologicalComplex.eval B Z q).mapHomologicalComplex Z).map f)) :
    QuasiIso ((rows F).map f) :=
  quasi_total_eval ((F.mapHomologicalComplex Z).map f) a
    (fun p hp => F.map_isZero (hu p hp)) (fun p => hf (U.X p))
    (fun p hp => F.map_isZero (hv p hp)) (fun p => hf (V.X p)) h

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Total
