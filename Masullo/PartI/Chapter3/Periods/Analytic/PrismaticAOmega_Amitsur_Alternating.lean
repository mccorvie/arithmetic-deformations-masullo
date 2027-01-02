module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Intersections

/-!
# The alternating differential componentwise

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS Lemmas 5.5–5.6. On every Čech component the cofaces are restrictions along the corresponding omissions.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

variable {D : Type 1} [Category.{0} D] {U : D} (E : PreZeroHypercover.{1} U)
  [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun j ↦ Over.mk (E.f (i j)))]

variable (P : Dᵒᵖ ⥤ AddCommGrpCat.{1})

private def cosimplicialSections : CosimplicialObject AddCommGrpCat.{1} :=
  (FormalCoproduct.cosimplicialObjectFunctor (cechSimplicialObject E)).obj
    ((Over.forget U).op ⋙ P)

private theorem component (n : ℕ) (k : Fin (n+2) → E.I₀) (i : Fin (n+2)) :
    (cosimplicialSections E P).δ i ≫ Pi.π (cochainFactor E P (n+1)) k =
      Pi.π (cochainFactor E P n) (k ∘ i.succAbove) ≫ P.map (omitFace E k i).op := by
  simp only [cosimplicialSections, CosimplicialObject.δ,
    FormalCoproduct.cosimplicialObjectFunctor_obj_map]
  exact Pi.lift_comp_π _ _

private theorem alternating_eval (X : CosimplicialObject AddCommGrpCat.{1}) (n : ℕ)
    {T : AddCommGrpCat.{1}} (q : X.obj (.mk (n+1)) ⟶ T)
    (r : Fin (n+2) → (X.obj (.mk n) ⟶ T))
    (h : ∀ i, X.δ i ≫ q = r i) (x : X.obj (.mk n)) :
    q (((AlgebraicTopology.alternatingCofaceMapComplex _).obj X).d n (n+1) x) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • r i x := by
  let e : (X.obj (.mk n) ⟶ T) →+ T :=
    { toFun z := z x, map_zero' := rfl, map_add' _ _ := rfl }
  have hd : ((AlgebraicTopology.alternatingCofaceMapComplex _).obj X).d n (n+1) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • X.δ i := by
    simp [AlgebraicTopology.alternatingCofaceMapComplex,
      AlgebraicTopology.AlternatingCofaceMapComplex.obj]
  rw [hd]
  change e ((∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • X.δ i) ≫ q) = _
  rw [Preadditive.sum_comp, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.zsmul_comp, h, map_zsmul]
  rfl

theorem differential_apply (n : ℕ) (k : Fin (n+2) → E.I₀)
    (x : (cechComplex E P).X n) :
    Pi.π (cochainFactor E P (n+1)) k ((cechComplex E P).d n (n+1) x) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • P.map (omitFace E k i).op
        (Pi.π (cochainFactor E P n) (k ∘ i.succAbove) x) := by
  exact alternating_eval (cosimplicialSections E P) n (Pi.π (cochainFactor E P (n+1)) k)
    _ (component E P n k) x

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Amitsur
