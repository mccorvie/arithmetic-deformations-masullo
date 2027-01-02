module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_DeRham
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Pushout
public import Masullo.PartII.Chapter3.Relative.EtaleMixedAmbientChange
public import Masullo.PartII.Chapter3.Relative.EtaleMixedVerticalTotal_Edge

/-!
# Affine verification on the ordinary mixed de Rham diagram
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof

open CategoryTheory Limits AlgebraicGeometry
open Masullo.PartII.Chapter2 SpecialDiagonal SmoothLift ChartIntersection

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} {C D : Chart g}
  [Smooth g] [Smooth f] {M N : MixedChart g f} {a b : SimplexCategory} {n r : ℕ+}

open Crystalline DividedPowers AmbientForms AmbientChange
attribute [local instance] CrisNerve.finiteType ambientSmooth

/-- The pullback of forms on a cartesian mixed chart passes the
coefficient test in each degree. -/
theorem ordinary_mate (e : M ⟶ N) (θ : a ⟶ b) (hn : r ≤ n)
    (s : ChartSection M.base a.len n) (v : ChartSection N.base b.len r)
    (h : v.hom.comp (baseChartMap e.base).toRingHom =
      (baseTruncationMap e.base θ hn).toRingHom.comp s.hom)
    (he : IsPullback (Spec.map e.pull) N.fibre.U.hom M.fibre.U.hom (fibreSourceMap f e.base)) (k : ℕ) :
    IsIso (mate (baseTruncationMap e.base θ hn).toRingHom ((ordinaryMap e θ s v hn h).f k)) :=
  pull_mate (B := (ambientObject M a n s).B) (C := (ambientObject N b r v).B)
    (baseTruncationMap e.base θ hn).toRingHom (chartAmbientMap e θ hn s v h).toRingHom
    (chartAmbientMap_structure e θ hn s v h) (ambient_pushout e θ hn s v h he) k

private theorem flat_each (M : MixedChart g f) (a : SimplexCategory) (s : ChartSection M.base a.len n)
    (k : ℕ) : Module.Flat (truncation (baseEnvelope M.base a.len) n) ((ordinary M a n s).X k) :=
  forms_flat (truncation (baseEnvelope M.base a.len) n) (ambientObject M a n s).B k

private theorem bound_each (M : MixedChart g f) (a : SimplexCategory) (s : ChartSection M.base a.len n) :
    ∃ d, ∀ k : ℕ, d < k → IsZero ((ordinary M a n s).X k) :=
  forms_bound (truncation (baseEnvelope M.base a.len) n) (ambientObject M a n s).B

section

variable {J : Type u} [PartialOrder J] [Finite J]
  (Z : J ⥤ Chart (fibreStructure f C)) (a : SimplexCategory) (s : ChartSection C a.len n)

open VerticalTotal

/-- A finite diagram has a uniform upper bound if it has a bound at every vertex. -/
theorem finite_bound {R : Type u} [CommRing R]
    (K : CochainComplex (J ⥤ ModuleCat.{u} R) ℕ)
    (h : ∀ j, ∃ d, ∀ n : ℕ, d < n → IsZero ((K.X n).obj j)) :
    ∃ d, ∀ n : ℕ, d < n → IsZero (K.X n) := by
  choose d hd using h
  let := Fintype.ofFinite J
  refine ⟨Finset.univ.sup d, fun n hn ↦ (Functor.isZero_iff _).mpr fun j ↦ hd j n ?_⟩
  exact lt_of_le_of_lt (Finset.le_sup (f := d) (Finset.mem_univ j)) hn

/-- No global bound on the dimensions of all affine charts is needed.
Choose bounds only on the finitely many intersections. -/
theorem ordinary_bounded :
    BoundedFlat (degreewise.obj (Z ⋙ diagram f C a n s)) := by
  refine ⟨fun k j ↦ ?_, finite_bound _ (fun j ↦ ?_)⟩
  · exact flat_each ((fibreInclusion f C).obj (Z.obj j)) a s k
  · exact bound_each ((fibreInclusion f C).obj (Z.obj j)) a s

end

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
