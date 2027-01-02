module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_Tests
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Charts
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Flat
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Delta
import Masullo.PartII.Chapter3.PrimewiseComparison.ResPrime
import Masullo.PartII.Chapter3.PrimewiseComparison.Reduced
import Masullo.PartII.Chapter2.Globalisation.Restriction
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.QuotSMulTop
import StacksFrontier.RingTheory.AdicCompletion.LiftToComplete
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module

/-!
# The smooth tests on the affine étale charts

Paper: Complete Theorem II.3.7.1.2, p. 202, and Theorem II.3.7.1.4, p. 205. An affine étale chart
`(U, V)` of `X` gives two prisms over `X_p^(1)`: the smooth test `(U → X, V)`, whose étale scheme is
`X` itself, and the marked chart, whose étale scheme is `U`. Here we construct the morphism of tests
between them. It is the identity of the polynomials `A[T_{j,v}]` and the map `U → X` on the étale
schemes, and it is natural in `(U, V)` and in the degree.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory Opposite TauCeti
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements PrimeComparison PrimewiseComparisonUncompleted

universe u

section Charts

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {N : AllOrders.Normalized G}
  {k : AllOrders.Choice} {p : Nat.Primes} {J : JointCompletion N} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  (E : AdamsPresentations N k p J) (M : MarkedCharts f N k p J)

local notation "B" => CompletedBase J.prism p
local notation "Â" => AdicCompletion G.I A
local notation "D" => Masullo.PartII.Chapter2.Chart f × SimplexCategory
local notation "q(" i ")" =>
  Prod.mk (SmoothChart.presentation (Functor.obj (SmoothChart.ofEtale f) (Prod.fst i))) (Prod.snd i)
local notation "vars(" i ")" =>
  Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation "P(" i ")" => MvPolynomial vars(i) A
local notation "F(" i ")" => (AllOrders.adams N vars(i) k
  (Masullo.PartII.Chapter2.Chart.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)
local notation "S(" i ")" => @Functor.obj (Presentation (A ⧸ G.I) × SimplexCategory) _
  (CommAlgCat B) _ (AdamsPresentations.D E) q(i)
local notation "T(" i ")" => PrismTest.ring (Functor.obj (MarkedCharts.test M) i)
local notation "a(" x ")" => toCompletedBase J.prism p (algebraMap A Â x)

-- The completed envelope of the chart, with the ring of `F_{U,V}` read on the chart.
private def ct_ring (i : D) : AdicCompletion H(i) F(i) ≃+* S(i) := E.ring q(i)

private def ct_poly (i : D) : P(i) →+* S(i) := E.poly q(i)

private theorem ct_poly_eq (i : D) (x : P(i)) : ct_poly E i x =
    ct_ring E i (algebraMap F(i) (AdicCompletion H(i) F(i)) (algebraMap P(i) F(i) x)) :=
  E.poly_eq q(i) x

private theorem ct_base (i : D) (x : A) :
    ct_poly E i (algebraMap A P(i) x) = algebraMap B S(i) a(x) :=
  E.base q(i) x

private theorem ct_inverse_base (i : D) (x : A) :
    (M.ring i).symm (algebraMap B T(i) a(x)) =
      algebraMap F(i) (AdicCompletion H(i) F(i)) (algebraMap A F(i) x) := by
  rw [← M.base, M.poly_eq, RingEquiv.symm_apply_apply]
  rfl

private theorem ct_ext (i j : D) (τ : A →+* A) (hτ : G.I.map τ ≤ G.I) (r s : S(i) →+* T(j))
    (hs : ∀ x : A, s (ct_poly E i (algebraMap A P(i) x)) = algebraMap B T(j) a(τ x))
    (he : ∀ x : P(i), r (ct_poly E i x) = s (ct_poly E i x)) : r = s := by
  let t (u : S(i) →+* T(j)) := (M.ring j).symm.toRingHom.comp (u.comp (ct_ring E i).toRingHom)
  have ht (u : S(i) →+* T(j)) (x : P(i)) :
      t u (algebraMap F(i) (AdicCompletion H(i) F(i)) (algebraMap P(i) F(i) x)) =
        (M.ring j).symm (u (ct_poly E i x)) := by rw [ct_poly_eq]; rfl
  have eq : t r = t s := by
    apply jointAdams_hom_ext f N k p J (i.1.kernel i.2.len) j τ hτ
    · intro x
      exact (ht s _).trans ((congrArg (M.ring j).symm (hs x)).trans (ct_inverse_base M j (τ x)))
    · exact fun x => (ht r x).trans ((congrArg (M.ring j).symm (he x)).trans (ht s x).symm)
  refine RingHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (ct_ring E i).surjective x
  exact (M.ring j).symm.injective (RingHom.congr_fun eq y)

private theorem ct_alg_ext (i j : D) {r s : S(i) ⟶ T(j)}
    (he : ∀ x : P(i), r.hom (ct_poly E i x) = s.hom (ct_poly E i x)) : r = s := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  exact RingHom.congr_fun (ct_ext E M i j (RingHom.id _) (by rw [Ideal.map_id])
    r.hom.toRingHom s.hom.toRingHom
    (fun x => (congrArg s.hom (ct_base E i x)).trans (s.hom.commutes _)) he)

private theorem ct_exists (i : D) :
    ∃ u : S(i) ⟶ T(i), (∀ x, u.hom (ct_poly E i x) = M.poly i x) ∧
      ∀ y, u.hom (ct_ring E i y) = M.ring i y := by
  let e : S(i) ≃+* T(i) := (ct_ring E i).symm.trans (M.ring i)
  have h (x : P(i)) : e (ct_poly E i x) = M.poly i x := by
    rw [ct_poly_eq, M.poly_eq]
    exact congrArg (M.ring i) ((ct_ring E i).symm_apply_apply _)
  have he : (M.ring i).symm.toRingHom.comp (e.toRingHom.comp (algebraMap B S(i))) =
      (M.ring i).symm.toRingHom.comp (algebraMap B T(i)) := by
    apply jointAdams_base_ext f N k p J i
    · intro x
      exact (congrArg (M.ring i).symm ((congrArg e (ct_base E i x).symm).trans
        ((h _).trans (M.base i x)))).trans (ct_inverse_base M i x)
    · exact ct_inverse_base M i
  let u : S(i) →ₐ[B] T(i) :=
    { toRingHom := e.toRingHom
      commutes' := fun b => (M.ring i).symm.injective (RingHom.congr_fun he b) }
  exact ⟨CommAlgCat.ofHom u, h, fun y => congrArg (M.ring i) ((ct_ring E i).symm_apply_apply y)⟩

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The identification of the completed envelope of the
presentation of a chart `(U, V)` with the ring of the marked chart. It is the only map of
`B`-algebras which fixes the polynomials. -/
def chartEnvelopeRing (i : D) : S(i) ⟶ T(i) := (ct_exists E M i).choose

/-- The identification fixes the polynomials. -/
theorem chartEnvelopeRing_poly (i : D) (x : P(i)) :
    (chartEnvelopeRing E M i).hom (E.poly q(i) x) = M.poly i x :=
  (ct_exists E M i).choose_spec.1 x

/-- On the joint completion of the Adams algebra the identification is the identity. -/
theorem chartEnvelopeRing_ring (i : D) (y : AdicCompletion H(i) F(i)) :
    (chartEnvelopeRing E M i).hom (E.ring q(i) y) = M.ring i y :=
  (ct_exists E M i).choose_spec.2 y

/-- The identification of the completed envelopes is an isomorphism. -/
theorem chartEnvelopeRing_bijective (i : D) :
    Function.Bijective (chartEnvelopeRing E M i).hom := by
  have h : ⇑(chartEnvelopeRing E M i).hom = ((ct_ring E i).symm.trans (M.ring i)) := by
    funext x
    obtain ⟨y, rfl⟩ := (ct_ring E i).surjective x
    exact (chartEnvelopeRing_ring E M i y).trans
      (congrArg (M.ring i) ((ct_ring E i).symm_apply_apply y)).symm
  rw [h]
  exact RingEquiv.bijective _

private theorem ct_natural {i j : D} (g : i ⟶ j) :
    E.D.map (X := q(i)) (Y := q(j)) (((SmoothChart.ofEtale f).map g.1).labels, g.2) ≫
        chartEnvelopeRing E M j =
      chartEnvelopeRing E M i ≫ PrismTest.Hom.ring (M.test.map g) := by
  apply ct_alg_ext E M i j
  intro x
  have h := E.substitution (i := q(i)) (j := q(j)) (((SmoothChart.ofEtale f).map g.1).labels, g.2) x
  exact (congrArg (chartEnvelopeRing E M j).hom h).trans ((chartEnvelopeRing_poly E M j _).trans
    ((M.substitution g x).symm.trans
      (congrArg (PrismTest.Hom.ring (M.test.map g)).hom (chartEnvelopeRing_poly E M i x).symm)))

local instance ct_prime : Fact p.val.Prime := ⟨p.property⟩

private theorem ct_regular (i : D) : IsRegular (p.val : T(i)) := by
  refine isLeftRegular_iff_isRegular.mp fun x y h => (M.ring i).symm.injective ?_
  have he := congrArg (M.ring i).symm h
  simp only [map_mul, map_natCast] at he
  exact (jointAdams_regular f N k p J i).left he

/-- The identification of the completed envelopes is compatible with the `p`-derivations. -/
theorem chartEnvelopeRing_delta (i : D) (x : S(i)) :
    (chartEnvelopeRing E M i).hom ((E.δ q(i)).delta x) =
      (M.test.obj i).delta.delta ((chartEnvelopeRing E M i).hom x) := by
  let := E.δ q(i)
  let := (M.test.obj i).delta
  let φ := DeltaRing.frobenius p.val S(i)
  let φ' := DeltaRing.frobenius p.val T(i)
  let r := (chartEnvelopeRing E M i).hom.toRingHom
  have h (y : P(i)) : r (ct_poly E i y) = M.poly i y := chartEnvelopeRing_poly E M i y
  have h₁ (y : P(i)) : φ (ct_poly E i y) =
      ct_poly E i (AllOrders.polyPsi G _ p.val p.property.ne_zero y) :=
    (DeltaRing.frobenius_apply _).trans (E.frobenius q(i) y).symm
  have h₂ (y : P(i)) : φ' (M.poly i y) =
      M.poly i (AllOrders.polyPsi G _ p.val p.property.ne_zero y) :=
    (DeltaRing.frobenius_apply _).trans (M.frobenius i y).symm
  refine DeltaRing.IsDeltaMap.map_delta (f := r)
    ((DeltaRing.isDeltaMap_iff_comp_frobenius (ct_regular M i) r).mpr ?_) x
  apply ct_ext E M i i (G.psi p.val p.property.ne_zero) (N.psi_I _ _) (r.comp φ) (φ'.comp r)
  · intro b
    exact (congrArg φ' (h _)).trans ((h₂ _).trans
      ((congrArg (M.poly i) (AllOrders.polyPsi_C _ _ _ _ b)).trans (M.base i _)))
  · intro y
    exact (congrArg r (h₁ y)).trans ((h _).trans ((h₂ y).symm.trans (congrArg φ' (h y).symm)))

private theorem ct_residue (i : D) (n : ℕ) :
    (Ideal.Quotient.factor (show cartierIdeal J.prism p T(i) ≤ residueIdeal p T(i) n
        from le_sup_left)).comp (M.mark i) =
      (Ideal.quotientMap _ (chartEnvelopeRing E M i).hom.toRingHom
        (residueIdeal_le_comap p (chartEnvelopeRing E M i) n)).comp (envelopeResidue E q(i) n) := by
  refine RingHom.ext fun y => ?_
  obtain ⟨x, rfl⟩ := chart_evaluation_surjective f i y
  have h₁ := congrArg (Ideal.Quotient.factor (show cartierIdeal J.prism p T(i) ≤
    residueIdeal p T(i) n from le_sup_left)) (M.residue i x)
  have h₂ := congrArg (Ideal.quotientMap _ (chartEnvelopeRing E M i).hom.toRingHom
    (residueIdeal_le_comap p (chartEnvelopeRing E M i) n)) (envelopeResidue_evaluation E q(i) n x)
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  exact congrArg (Ideal.Quotient.mk (residueIdeal p T(i) n)) (chartEnvelopeRing_poly E M i _).symm

/-- The residue points of the smooth test `(U → X, V)` and of the marked chart `(U, V)` agree as points
of `X`. -/
theorem chartEnvelopeRing_point (i : D) (n : ℕ) :
    (M.test.obj i).point n ≫ (M.test.obj i).space.hom =
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ (chartEnvelopeRing E M i).hom.toRingHom
        (residueIdeal_le_comap p (chartEnvelopeRing E M i) n))) ≫
          envelopePoint E q(i) n ≫ i.1.U.hom := by
  have h₁ : (M.space i).hom.left ≫ i.1.U.hom = (M.test.obj i).space.hom :=
    (M.space i).hom.w.trans (Category.comp_id _)
  have h₂ := (Spec.map_comp (CommRingCat.ofHom (envelopeResidue E q(i) n)) (CommRingCat.ofHom
    (Ideal.quotientMap _ (chartEnvelopeRing E M i).hom.toRingHom
      (residueIdeal_le_comap p (chartEnvelopeRing E M i) n))))
  have h₃ := (M.point i n).trans ((congrArg (fun t => Spec.map (CommRingCat.ofHom t))
    (ct_residue E M i n)).trans h₂)
  exact (congrArg (_ ≫ ·) h₁.symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ i.1.U.hom) h₃).trans (Category.assoc _ _ _)))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, and Theorem II.3.7.1.4, p. 205. The morphism of tests
from the smooth test `(U → X, V)` to the marked chart `(U, V)`, for an affine étale chart of `X`. On
the étale schemes it is `U → X`, and on the rings it fixes the polynomials. It is natural for all
maps of charts and all simplicial operators. -/
@[expose] def chartTests :
    (SmoothChart.ofEtale f).prod (𝟭 SimplexCategory) ⋙ smoothTests E f ⟶ M.test where
  app i :=
    { space := MorphismProperty.Over.homMk (M.test.obj i).space.hom (Category.comp_id _)
      ring := chartEnvelopeRing E M i
      delta := chartEnvelopeRing_delta E M i
      point := chartEnvelopeRing_point E M i }
  naturality i j g := by
    apply PrismTest.Hom.ext
    · apply MorphismProperty.Over.Hom.ext
      have h : (PrismTest.Hom.space (M.test.map g)).left ≫ (M.test.obj i).space.hom =
          (M.test.obj j).space.hom :=
        (PrismTest.Hom.space (M.test.map g)).w.trans (Category.comp_id _)
      exact (Category.comp_id _).trans h.symm
    · exact ct_natural E M g

/-- The morphism of tests `chartTests` on the rings. -/
theorem chartTests_ring (i : D) :
    PrismTest.Hom.ring ((chartTests E M).app i) = chartEnvelopeRing E M i := rfl

end Charts

end Masullo.ADIV.CompletedEtaleComparison
