module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Functorial
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Paths

/-!
# Algebra-valued homotopies descend to small model maps

Paper: Complete II.3.7.1.2, pp. 202–204. The comparison is made inside
the homotopy category of commutative algebras, before forgetting products.
-/

public section
noncomputable section

namespace Masullo.ADIV.SmallModel

open CategoryTheory SSet SSet.HomotopyCategory TauCeti Opposite
open Masullo.Complete.EInfinity
open Masullo.Complete.EInfinity.CAlgEndpoint Masullo.Complete.EInfinity.SectionLimit
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.DiscreteResolution
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.CompletedSupplements
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R] {C D : CosimplicialObject (CommAlgCat.{1} R)}

local notation "Rc" => CommRingCat.of R

namespace Model

variable {F : CosimplicialObject (CommAlgCat.{1} R)}

local notation "H(" M ")" => HomotopyCategory.mk (derivedAlgebra (Model.alg M))
local notation "φ(" f ")" => homMk (derivedMap f)

open AlgebraPaths

variable {M : Model C} {N : Model D} {f g : C ⟶ D} {u v : H(M) ⟶ H(N)}

/-- Invariance of the induced morphism under a homotopy in algebras. -/
theorem Represents.homotopy (a : Represents M N f u) (b : Represents M N g v)
    (hD : HasSmallCohomology ((total R).obj D))
    (h : ∀ a : SimplexCategory, (Δ[1] : SSet.{0}).obj (op a) → (C.obj a ⟶ D.obj a))
    (hn : ∀ ⦃a b : SimplexCategory⦄ (θ : a ⟶ b) (z : (Δ[1] : SSet.{0}).obj (op b)),
      C.map θ ≫ h b z = h a ((Δ[1] : SSet.{0}).map θ.op z) ≫ D.map θ)
    (hf : ∀ a, h a (stdSimplex.const 1 0 (op a)) = f.app a)
    (hg : ∀ a, h a (stdSimplex.const 1 1 (op a)) = g.app a) :
    u = v := by
  have := constPath_isIso D
  have hP : HasSmallCohomology ((total R).obj (paths D)) :=
    .of_iso (asIso ((total R).map (constPath D))) hD
  let P := (model_nonempty hP).some
  obtain ⟨e, he, hu, -⟩ := exists_equivalence N P (constPath D) (constPath_isIso D) hP
  have hU : Represents N P (constPath D) (homMk e) := hu
  have := he.isIso_homotopyCategoryHomMk
  obtain ⟨x, hx⟩ := represents_exists M P (ofHomotopy h hn) hP
  obtain ⟨i, hi⟩ := represents_exists P N (evalPath D 0) hD
  obtain ⟨j, hj⟩ := represents_exists P N (evalPath D 1) hD
  have eq : i = j := by
    apply (cancel_epi (homMk e)).mp
    have r := hU.comp hi hD
    have s := hU.comp hj hD
    rw [const_eval] at r s
    exact r.unique s hD
  have r := hx.comp hi hD
  have s := hx.comp hj hD
  rw [ofHomotopy_eval h hn hf] at r
  rw [ofHomotopy_eval h hn hg] at s
  exact (a.unique r hD).trans ((congrArg (x ≫ ·) eq).trans (s.unique b hD))

/-- Reindexing along isomorphic testing functors preserves the actual
morphism in the homotopy category of derived commutative algebras. -/
theorem Represents.strings {T : Type 1} [SmallCategory T] {L : Type 1} [Category.{0} L]
    (E : T ⥤ CommAlgCat.{0} R) (r s : L ⥤ T) (ρ : r ≅ s)
    (d : replacement E ⟶ replacement (s ⋙ E))
    (hd : ∀ a (x : (replacement E).obj a) (q : Fin (a.len+1) ⥤ L),
      (d.app a).hom x q = (E.map (ρ.hom.app (q.obj (Fin.last a.len)))).hom (x (q ⋙ r)))
    {M : Model (replacement E)} {N : Model (replacement (s ⋙ E))}
    {e e' : H(M) ⟶ H(N)} (a : Represents M N d e)
    (b : Represents M N (evaluateStrings E s) e')
    (hD : HasSmallCohomology ((total R).obj (replacement (s ⋙ E)))) : e = e' := by
  obtain ⟨h, hn, hf, hg⟩ := evaluateStrings_homotopy E r s ρ d hd
  exact a.homotopy b hD h hn hf hg

end Model
end Masullo.ADIV.SmallModel
