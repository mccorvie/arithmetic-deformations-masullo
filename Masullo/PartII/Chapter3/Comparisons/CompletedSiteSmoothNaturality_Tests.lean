module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_Adams
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure
public import Masullo.PartII.Chapter3.Relative.SmoothSiteFunctorPullbacks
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
# The prisms of all smooth tests

Paper: Complete Theorem II.3.7.1.2, p. 202, Equations (II.3.7.1.7)–(II.3.7.1.8), and Theorem
II.3.7.1.4, pp. 205–206. For a smooth test `(U → X, V)` and a degree `a`, the completed envelope
`LΛ_(p,I) F^a_V` is a bounded prism over `B`, and Frobenius on the polynomials gives the points
`Spec(S/(J_p, p^(n+1))) → U → X`. So we have a functor `smoothTests` from all smooth tests of `X` to
the relative prismatic site of `X_p^(1)`. A map `g : Y ⟶ X` of schemes, which need not be étale,
takes the tests of `Y` to tests of `X` by composition of the points with `g`.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory Opposite TauCeti
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements PrimeComparison PrimewiseComparisonUncompleted

universe u

section Marks

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {N : AllOrders.Normalized G}
  {k : AllOrders.Choice} {p : Nat.Primes} {J : JointCompletion N}

local notation "B" => CompletedBase J.prism p
local notation "L" => Presentation (A ⧸ G.I) × SimplexCategory
local notation "vars(" i ")" =>
  Presentation.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation "P(" i ")" => MvPolynomial vars(i) A
local notation "ev(" i ")" =>
  Presentation.evaluation (Prod.fst i) (SimplexCategory.len (Prod.snd i))

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The evaluation `A[T_{j,v}] → R` of a presentation
is surjective in every degree. -/
theorem presentation_evaluation_surjective (C : Presentation (A ⧸ G.I)) (a : ℕ) :
    Function.Surjective (C.evaluation a) := by
  intro y
  obtain ⟨w, rfl⟩ := C.generates y
  obtain ⟨z, rfl⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk G.I)
    Ideal.Quotient.mk_surjective w
  let d : C.V → C.Variables a := fun v => (0, v)
  exact ⟨MvPolynomial.rename d z, (MvPolynomial.eval₂Hom_rename
    ((algebraMap (A ⧸ G.I) C.R.ring).comp (Ideal.Quotient.mk G.I)) d (fun v => v.2.val) z).trans
      (MvPolynomial.eval₂Hom_map_hom _ _ _ _).symm⟩

open AllOrders in
private theorem st_dvd (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes)
    (σ : Type u) (K : Ideal (MvPolynomial σ A)) (x : MvPolynomial σ A) (hx : x ∈ K) :
    algebraMap A (adams N σ k K) (N.d p.val) ∣
      algebraMap (MvPolynomial σ A) (adams N σ k K) (polyPsi G σ p.val p.property.ne_zero x) := by
  have hsub : fractions N σ K ≤ adams N σ k K := by
    cases k with
    | primePower => exact le_rfl
    | all => exact MixedOrders.le_fractions _ _ _ _ _
  have hz : primeFraction N σ p x ∈ primeFractions N σ p K :=
    Algebra.mem_sInf.mpr fun _ h => h.1 x hx
  refine ⟨⟨primeInclude N σ p (primeFraction N σ p x),
    hsub (Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, _, hz, rfl⟩))⟩, Subtype.ext ?_⟩
  have he := congrArg (primeInclude N σ p) (mul_primeFraction N σ p x)
  rw [map_mul, AlgHom.commutes, AlgHom.commutes] at he
  exact he.symm

variable (E : AdamsPresentations N k p J)

private theorem st_mark (i : L) :
    ∃ mark : i.1.R.ring →+* E.D.obj i ⧸ cartierIdeal J.prism p (E.D.obj i),
      ∀ x, mark (ev(i) x) =
        Ideal.Quotient.mk _ (E.poly i (AllOrders.polyPsi G _ p.val p.property.ne_zero x)) := by
  let t := (Ideal.Quotient.mk (cartierIdeal J.prism p (E.D.obj i))).comp
    ((E.poly i).comp (AllOrders.polyPsi G _ p.val p.property.ne_zero))
  have h : RingHom.ker ev(i) ≤ RingHom.ker t := by
    intro x hx
    simp only [RingHom.mem_ker, t, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    have hd : E.poly i (algebraMap A P(i) (N.d p.val)) ∈ cartierIdeal J.prism p (E.D.obj i) := by
      rw [E.base, ← J.orders]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (by
        rw [← J.normalization.generates p]
        exact Ideal.mem_span_singleton_self _))
    refine Ideal.mem_of_dvd _ ?_ hd
    rw [E.poly_eq, E.poly_eq]
    exact map_dvd (E.ring i) (map_dvd _ (st_dvd N k p _ (i.1.kernel i.2.len) x hx))
  have hs := presentation_evaluation_surjective i.1 i.2.len
  exact ⟨ev(i).liftOfSurjective hs ⟨t, h⟩, ev(i).liftOfSurjective_comp_apply hs ⟨t, h⟩⟩

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, Equation (II.3.7.1.7). The map `R → S/J_p S` for the
completed envelope `S` of a presentation `(R, V)`, induced by Frobenius on the polynomials. -/
def envelopeMark (i : L) : i.1.R.ring →+* E.D.obj i ⧸ cartierIdeal J.prism p (E.D.obj i) :=
  (st_mark E i).choose

/-- Characterizing lemma for `envelopeMark`. -/
theorem envelopeMark_evaluation (i : L) (x : P(i)) :
    envelopeMark E i (ev(i) x) =
      Ideal.Quotient.mk _ (E.poly i (AllOrders.polyPsi G _ p.val p.property.ne_zero x)) :=
  (st_mark E i).choose_spec x

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, Equation (II.3.7.1.7). The map
`R → S/(J_p, p^(n+1))`, for the completed envelope `S` of a presentation `(R, V)`. -/
@[expose] def envelopeResidue (i : L) (n : ℕ) :
    i.1.R.ring →+* E.D.obj i ⧸ residueIdeal p (E.D.obj i) n :=
  (Ideal.Quotient.factor (show cartierIdeal J.prism p (E.D.obj i) ≤
    residueIdeal p (E.D.obj i) n from le_sup_left)).comp (envelopeMark E i)

/-- Characterizing lemma for `envelopeResidue`. -/
theorem envelopeResidue_evaluation (i : L) (n : ℕ) (x : P(i)) :
    envelopeResidue E i n (ev(i) x) =
      Ideal.Quotient.mk _ (E.poly i (AllOrders.polyPsi G _ p.val p.property.ne_zero x)) :=
  congrArg (Ideal.Quotient.factor (show cartierIdeal J.prism p (E.D.obj i) ≤
    residueIdeal p (E.D.obj i) n from le_sup_left)) (envelopeMark_evaluation E i x)

private theorem st_scalars (i : L) (n : ℕ) :
    (envelopeResidue E i n).comp ((algebraMap (A ⧸ G.I) i.1.R.ring).comp
        (RingEquiv.ofBijective _ J.residueMap_bijective).symm.toRingHom) =
      residueScalars p (E.D.obj i) n := by
  refine RingHom.ext fun y => ?_
  let e := RingEquiv.ofBijective _ J.residueMap_bijective
  obtain ⟨a, rfl⟩ := e.surjective y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have ha : ev(i) (algebraMap A P(i) a) =
      algebraMap (A ⧸ G.I) i.1.R.ring (Ideal.Quotient.mk G.I a) := by
    rw [Presentation.evaluation, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C,
      RingHom.comp_apply]
  simp only [e, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply, ← ha, envelopeResidue_evaluation, AllOrders.polyPsi_C, E.base]
  rw [residueScalars, RingHom.comp_apply, RingEquiv.ofBijective_apply, J.residueMap_mk,
    completedResidue_mk, Ideal.quotientMap_mk, GlobalPrism.phi, J.prism.special.coe_adamsRingHom,
    J.adams _ p.property.ne_zero, AllOrders.Prism.psi_apply]
  rfl

private theorem st_succ (i : L) (n : ℕ) :
    (Ideal.Quotient.factor (residueIdeal_succ_le p (E.D.obj i) n)).comp
      (envelopeResidue E i (n + 1)) = envelopeResidue E i n := by
  refine RingHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := presentation_evaluation_surjective i.1 i.2.len x
  rw [RingHom.comp_apply, envelopeResidue_evaluation, envelopeResidue_evaluation,
    Ideal.Quotient.factor_mk]

private theorem st_map {i j : L} (g : i ⟶ j) (n : ℕ) :
    (envelopeResidue E j n).comp (SmoothAlgebra.map g.1.base).toRingHom =
      (Ideal.quotientMap _ (E.D.map g).hom.toRingHom
        (residueIdeal_le_comap p (E.D.map g) n)).comp (envelopeResidue E i n) := by
  refine RingHom.ext fun y => ?_
  obtain ⟨x, rfl⟩ := presentation_evaluation_surjective i.1 i.2.len y
  have h := Presentation.evaluation_substitute g.1 g.2 x
  refine (congrArg (envelopeResidue E j n) h.symm).trans ?_
  rw [envelopeResidue_evaluation, RingHom.comp_apply, envelopeResidue_evaluation,
    Ideal.quotientMap_mk, ← AllOrders.rename_polyPsi]
  exact congrArg (Ideal.Quotient.mk _) (E.substitution g _).symm

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, Equation (II.3.7.1.7). The point
`Spec(S/(J_p, p^(n+1))) → Spec R` of the completed envelope `S` of a presentation `(R, V)`. -/
@[expose] def envelopePoint (i : L) (n : ℕ) :
    Spec (CommRingCat.of (E.D.obj i ⧸ residueIdeal p (E.D.obj i) n)) ⟶
      Spec (CommRingCat.of i.1.R.ring) :=
  Spec.map (CommRingCat.ofHom (envelopeResidue E i n))

/-- The points of the completed envelopes are compatible with reduction to lower precision. -/
theorem envelopePoint_succ (i : L) (n : ℕ) :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (residueIdeal_succ_le p (E.D.obj i) n))) ≫
      envelopePoint E i (n + 1) = envelopePoint E i n :=
  (Spec.map_comp _ _).symm.trans
    (congrArg (fun t => Spec.map (CommRingCat.ofHom t)) (st_succ E i n))

/-- The points of the completed envelopes are natural for all maps of presentations. -/
theorem envelopePoint_map {i j : L} (g : i ⟶ j) (n : ℕ) :
    envelopePoint E j n ≫ affineMap g.1.base =
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ (E.D.map g).hom.toRingHom
        (residueIdeal_le_comap p (E.D.map g) n))) ≫ envelopePoint E i n :=
  (Spec.map_comp _ _).symm.trans ((congrArg (fun t => Spec.map (CommRingCat.ofHom t))
    (st_map E g n)).trans (Spec.map_comp (CommRingCat.ofHom (envelopeResidue E i n))
      (CommRingCat.ofHom (Ideal.quotientMap _ (E.D.map g).hom.toRingHom
        (residueIdeal_le_comap p (E.D.map g) n)))))

/-- The points of the completed envelopes lie over `σ_p`. -/
theorem envelopePoint_structural (i : L) (n : ℕ) :
    envelopePoint E i n ≫ J.structureMap
        (Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) i.1.R.ring))) =
      Spec.map (CommRingCat.ofHom (residueScalars p (E.D.obj i) n)) := by
  rw [← st_scalars E i n, JointCompletion.structureMap, envelopePoint, ← Spec.map_comp,
    ← Spec.map_comp]
  rfl

end Marks

section Tests

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {N : AllOrders.Normalized G}
  {k : AllOrders.Choice} {p : Nat.Primes} {J : JointCompletion N} (E : AdamsPresentations N k p J)
  {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

local notation "tests(" g ")" => PrismTest (JointCompletion.structureMap J g) J.normalization p

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, Equation (II.3.7.1.7). The prism
`LΛ_(p,I) F^a_V` of a smooth test `(U → X, V)` and a degree `a`, with its points
`Spec(S/(J_p, p^(n+1))) → U → X`. -/
@[expose] def smoothTest (i : SmoothChart f × SimplexCategory) : tests(f) where
  space := (wholeSpace X).unop
  ring := E.D.obj (i.1.presentation, i.2)
  delta := E.δ (i.1.presentation, i.2)
  prism := E.Q (i.1.presentation, i.2)
  bounded := E.bounded (i.1.presentation, i.2)
  ideal_eq := E.ideal_eq (i.1.presentation, i.2)
  base_delta := E.base_delta (i.1.presentation, i.2)
  point n := envelopePoint E (i.1.presentation, i.2) n ≫ i.1.point
  «over» n := by
    have h : (envelopePoint E (i.1.presentation, i.2) n ≫ i.1.point) ≫ 𝟙 X ≫ J.structureMap f =
        envelopePoint E (i.1.presentation, i.2) n ≫ J.structureMap (Spec.map
          (CommRingCat.ofHom (algebraMap (A ⧸ G.I) i.1.presentation.R.ring))) := by
      rw [Category.id_comp, Category.assoc, ← i.1.structural, JointCompletion.structureMap,
        JointCompletion.structureMap, Category.assoc]
    exact h.trans (envelopePoint_structural E (i.1.presentation, i.2) n)
  point_compatible n := (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ i.1.point) (envelopePoint_succ E (i.1.presentation, i.2) n))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The functor from the smooth tests `(U → X, V)` of `X`,
in all degrees, to the relative prismatic site of `X_p^(1)`. -/
@[expose] def smoothTests : SmoothChart f × SimplexCategory ⥤ tests(f) where
  obj i := smoothTest E f i
  map {i j} g :=
    { space := 𝟙 _
      ring := E.D.map (X := (i.1.presentation, i.2)) (Y := (j.1.presentation, j.2))
        (g.1.labels, g.2)
      delta := E.map_delta (i := (i.1.presentation, i.2)) (j := (j.1.presentation, j.2))
        (g.1.labels, g.2)
      point := fun n => by
        have h := envelopePoint_map E (i := (i.1.presentation, i.2))
          (j := (j.1.presentation, j.2)) (g.1.labels, g.2) n
        refine (Category.comp_id _).trans ((congrArg (_ ≫ ·) g.1.point.symm).trans ?_)
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ i.1.point) h).trans (Category.assoc _ _ _)) }
  map_id i := PrismTest.Hom.ext rfl (E.D.map_id (i.1.presentation, i.2))
  map_comp {i j l} g h := PrismTest.Hom.ext (Category.comp_id _).symm
    (E.D.map_comp (X := (i.1.presentation, i.2)) (Y := (j.1.presentation, j.2))
      (Z := (l.1.presentation, l.2)) (g.1.labels, g.2) (h.1.labels, h.2))

/-- The rings of the tests `smoothTests` are the completed envelopes of the presentations. -/
theorem smoothTests_rings :
    smoothTests E f ⋙ PrismTest.rings (J.structureMap f) J.normalization p =
      (SmoothChart.toPresentation f).prod (𝟭 SimplexCategory) ⋙ E.D := rfl

variable {f} {f' : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (g : Y ⟶ X)
variable (N p J) in
/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. A prism over `Y_p^(1)` is a prism over `X_p^(1)`
by composition of its points with an arbitrary map `g : Y ⟶ X` over `A₀`. -/
@[expose] def pushTests (w : g ≫ f = f') : tests(f') ⥤ tests(f) where
  obj S :=
    { space := (wholeSpace X).unop
      ring := S.ring
      delta := S.delta
      prism := S.prism
      bounded := S.bounded
      ideal_eq := S.ideal_eq
      base_delta := S.base_delta
      point := fun n => S.point n ≫ S.space.hom ≫ g
      «over» := fun n => by
        have hw : J.structureMap f' = g ≫ J.structureMap f :=
          (congrArg J.structureMap w.symm).trans (Category.assoc _ _ _)
        have h : (S.point n ≫ S.space.hom ≫ g) ≫ 𝟙 X ≫ J.structureMap f =
            S.point n ≫ S.space.hom ≫ J.structureMap f' := by
          refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ((Category.assoc _ _ _).trans ?_)
          exact congrArg (S.point n ≫ ·) ((Category.assoc _ _ _).trans
            (congrArg (S.space.hom ≫ ·) hw.symm))
        exact h.trans (S.over n)
      point_compatible := fun n => (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ S.space.hom ≫ g) (S.point_compatible n)) }
  map {S T} t :=
    { space := 𝟙 _
      ring := t.ring
      delta := t.delta
      point := fun n => by
        have hs : t.space.left ≫ S.space.hom = T.space.hom :=
          t.space.w.trans (Category.comp_id _)
        refine (Category.comp_id _).trans ((congrArg (fun z => T.point n ≫ z ≫ g) hs.symm).trans ?_)
        exact (congrArg (T.point n ≫ ·) (Category.assoc _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ S.space.hom ≫ g) (t.point n)).trans
            (Category.assoc _ _ _))) }
  map_id _ := PrismTest.Hom.ext rfl rfl
  map_comp _ _ := PrismTest.Hom.ext (Category.comp_id _).symm rfl

private theorem quotient_identity {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    (S : CommAlgCat.{u} (CompletedBase G p)) (n : ℕ) :
    Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ (𝟙 S : S ⟶ S).hom.toRingHom
      (residueIdeal_le_comap p (𝟙 S) n))) = 𝟙 _ := by
  rw [PrismTest.quotientMap_id, CommRingCat.ofHom_id, Spec.map_id]

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. Composition of the smooth tests of `Y` with an
arbitrary map `g : Y ⟶ X` corresponds to composition of the points of the prisms with `g`. The map on
all rings is the identity. -/
@[expose] def smoothTestsPush (w : g ≫ f = f') : smoothTests E f' ⋙ pushTests N p J g w ⟶
    (SmoothChart.postcompose g w).prod (𝟭 SimplexCategory) ⋙ smoothTests E f where
  app i :=
    { space := 𝟙 _
      ring := 𝟙 _
      delta := fun _ => rfl
      point := fun n => by
        have h : (envelopePoint E (i.1.presentation, i.2) n ≫ i.1.point ≫ g) ≫ 𝟙 X =
            (envelopePoint E (i.1.presentation, i.2) n ≫ i.1.point) ≫ 𝟙 Y ≫ g := by
          rw [Category.comp_id, Category.id_comp, Category.assoc]
        exact h.trans ((Category.id_comp _).symm.trans (congrArg (· ≫ _)
          (quotient_identity (E.D.obj (i.1.presentation, i.2)) n).symm)) }
  naturality i j t := PrismTest.Hom.ext rfl ((Category.comp_id _).trans (Category.id_comp _).symm)

end Tests

end Masullo.ADIV.CompletedEtaleComparison
