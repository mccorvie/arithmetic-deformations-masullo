module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.BlockSmallEnvelope
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.BlockEnvelopeExistence
import Masullo.Foundations.PrismaticSite.Wiring
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Envelope
import Masullo.PartII.Chapter3.PrimewiseComparison.Bounded
import Mathlib.RingTheory.AdicCompletion.Topology

/-!
# Period blocks and arbitrary families of small envelopes

Complete, Theorem I.3.5.3.1, p. 102; BS, Lemma 16.10(2), p. 110, and
Remark 16.16, pp. 112–113.

The completed period block is itself a small q-PD envelope of the labelled
presentation. It is therefore uniquely isomorphic, as a pointed test, to any
small envelope of the same presentation. We assemble these isomorphisms into
a comparison of cosimplicial algebras for an arbitrary family of envelopes,
and check it is compatible with every substitution of labels. No existence
statement for envelopes from the literature is used.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Opposite TauCeti
open Masullo.ADII Masullo.ADII.Scholze ToricNerve PeriodEnvelope DeltaRing QCrys
open Masullo.Foundations.ChartSite
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

/-! ### Uniqueness of small envelopes -/

section Unique

variable {p : Nat.Primes} [Fact p.val.Prime] {B : QBase p} {R : smoothZ.FullSubcategory}
  {t : QPresentation B R} {m : SimplexCategory}

/-- Paper: BS Lemma 16.10(2), p. 110, and Remark 16.16, p. 113. Two small
envelopes of the same presentation are isomorphic as pointed tests. -/
def smallEnvelopeIso (X Y : SmallEnvelope B R t m) : X.test ≅ Y.test where
  hom := (X.universal Y.test Y.lift).choose
  inv := (Y.universal X.test X.lift).choose
  hom_inv_id := by
    let f := X.universal Y.test Y.lift
    let g := Y.universal X.test X.lift
    refine (X.universal _ X.lift).unique ?_ (fun _ _ => Prism.Hom.id_apply _ _)
    intro i j
    exact (Prism.Hom.comp_apply g.choose.hom.map.right.hom f.choose.hom.map.right.hom _).trans
      ((congrArg g.choose.hom.map.right.hom.toRingHom (f.choose_spec.1 i j)).trans
        (g.choose_spec.1 i j))
  inv_hom_id := by
    let f := X.universal Y.test Y.lift
    let g := Y.universal X.test X.lift
    refine (Y.universal _ Y.lift).unique ?_ (fun _ _ => Prism.Hom.id_apply _ _)
    intro i j
    exact (Prism.Hom.comp_apply f.choose.hom.map.right.hom g.choose.hom.map.right.hom _).trans
      ((congrArg f.choose.hom.map.right.hom.toRingHom (g.choose_spec.1 i j)).trans
        (f.choose_spec.1 i j))

/-- The isomorphism carries distinguished lifts to distinguished lifts. -/
theorem smallEnvelopeIso_hom_apply (X Y : SmallEnvelope B R t m)
    (i : Fin (m.len + 1)) (j : Fin t.n) :
    (smallEnvelopeIso X Y).hom.hom.map.right.hom.toRingHom (X.lift.x i j) = Y.lift.x i j :=
  (X.universal Y.test Y.lift).choose_spec.1 i j

private theorem via_lift_square {T T' U U' : QTest B} (w : T ⟶ T') (a : T ⟶ U) (a' : T' ⟶ U')
    (v : U ⟶ U') {x : T.U.right.obj.carrier} {x' : T'.U.right.obj.carrier}
    {y : U.U.right.obj.carrier} {y' : U'.U.right.obj.carrier}
    (hw : w.map.right.hom.toRingHom x = x') (ha : a.map.right.hom.toRingHom x = y)
    (ha' : a'.map.right.hom.toRingHom x' = y') (hv : v.map.right.hom.toRingHom y = y') :
    (w ≫ a').map.right.hom.toRingHom x = (a ≫ v).map.right.hom.toRingHom x :=
  ((Prism.Hom.comp_apply a'.map.right.hom w.map.right.hom _).trans
    ((congrArg a'.map.right.hom.toRingHom hw).trans ha')).trans
    ((Prism.Hom.comp_apply v.map.right.hom a.map.right.hom _).trans
      ((congrArg v.map.right.hom.toRingHom ha).trans hv)).symm

end Unique

/-! ### Period blocks and an arbitrary family of small envelopes -/

section Blocks

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
local notation "b" => QBase.period c

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "ξ₀" => xi p.val c.C c.ε c.roots
local notation "μ₀" => mu p.val c.C c.ε
local notation "P[" D "]" => MvPolynomial (Fin (Chart.vars D)) S
local notation "E(" D ")" => periodObj p c.C c.ε c.roots D
local notation "ι(" D ")" => algebraMap W E(D)

local instance viaNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance viaComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

section Polynomial

variable (D : Chart) {T : Type} [CommRing T]
local notation "q₀" => algebraMap S P[D] Polynomial.X

private theorem via_poly_closure :
    Subring.closure (insert q₀ (Set.range (MvPolynomial.X (σ := Fin D.vars) (R := S)))) = ⊤ := by
  refine top_unique fun z hz => ?_
  clear hz
  induction z using MvPolynomial.induction_on with
  | C a =>
    induction a using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => rw [map_add]; exact Subring.add_mem _ h₁ h₂
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      refine Subring.mul_mem _ ?_ (Subring.pow_mem _ (Subring.subset_closure (Or.inl rfl)) n)
      rw [← show (Int.cast a : ℤ) = a from Int.cast_id, map_intCast, map_intCast]
      exact intCast_mem _ _
  | add _ _ h₁ h₂ => exact Subring.add_mem _ h₁ h₂
  | mul_X _ j hz =>
    exact Subring.mul_mem _ hz (Subring.subset_closure (Or.inr (Set.mem_range_self j)))

private theorem via_poly_delta [DeltaRing p.val T] (f : P[D] →+* T)
    (hq : delta p.val (f q₀) = 0) (hx : ∀ j, delta p.val (f (MvPolynomial.X j)) = 0) :
    letI := D.setup.toAmbient.deltaRing p
    IsDeltaMap p.val f := by
  let := D.setup.toAmbient.deltaRing p
  have hzero (z : P[D]) (hz : D.setup.lambda.adams p.val z = z ^ p.val) :
      delta p.val z = 0 := by
    rw [← (D.setup.toAmbient.prime_regular p).left.mul_left_eq_zero_iff,
      ← DeltaRing.frobenius_sub_pow, D.setup.toAmbient.frobenius_deltaRing, hz, sub_self]
  apply isDeltaMap_of_closure_eq_top (via_poly_closure D)
  rintro z (rfl | ⟨j, rfl⟩)
  · rw [hzero _ (D.setup.adams_q _ p.property.ne_zero), map_zero, hq]
  · rw [hzero _ (D.pres.toric p j), map_zero, hx j]

private theorem via_poly_h {a : W →+* T} {f : P[D] →+* T} (hq : f q₀ = a (b).q) :
    f (algebraMap S P[D] h) = a μ₀ := by
  change f (algebraMap S P[D] (Polynomial.X - 1)) = a ((WittVector.teichmuller p.val c.ε : W) - 1)
  rw [map_sub, map_one, map_sub, map_one, hq, map_sub, map_one]
  rfl

private theorem via_period_q : periodPolynomial c D q₀ = ι(D) (b).q := by
  have hh : periodPolynomial c D (algebraMap S P[D] (Polynomial.X - 1)) =
      ι(D) ((WittVector.teichmuller p.val c.ε : W) - 1) :=
    (period_scalars p c.C c.ε D.setup c.roots).2.2.2
  rw [map_sub, map_one, map_sub, map_one, map_sub, map_one] at hh
  exact sub_left_inj.mp hh

private theorem via_period_equation (s : D.setup.indices) :
    periodPolynomial c D (D.setup.x s) ∈ periodIdeal c D := by
  have hs : D.setup.x s ∈ D.setup.toPresentation.J := by
    rw [Presentation.J, ← D.setup.generates]
    exact Ideal.subset_span (Set.mem_range_self s)
  exact period_carries p c.C c.ε D.setup c.roots D.equations.finite (Ideal.mem_sup_left hs)

end Polynomial

section Uniqueness

variable {B : QBase p} {T U : QTest B}

private theorem via_test_ext {f g : T ⟶ U}
    (he : f.map.right.hom.toRingHom = g.map.right.hom.toRingHom) : f = g := by
  apply QTest.Hom.ext
  apply Under.UnderMorphism.ext
  apply ObjectProperty.hom_ext
  exact Prism.Hom.ext he

private theorem via_test_scalar (f : T ⟶ U) :
    f.map.right.hom.toRingHom.comp T.U.hom.hom.toRingHom = U.U.hom.hom.toRingHom :=
  (Prism.Hom.comp_toRingHom f.map.right.hom T.U.hom.hom).symm.trans
    (congrArg (fun g : B.P ⟶ U.U.right => g.hom.toRingHom) (Under.w f.map))

end Uniqueness

variable [PeriodPair c]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. A map from the test of a period
chart to any receiving q-PD test is determined by the toric variables. The
receiving residue need not be separated or p-torsion free. -/
theorem periodChartTest_hom_ext (D : Chart) (A : SmoothZ) (φ : red(D.R) ≃+* A.obj)
    {T : QTest b} {f g : periodChartTest c D A φ ⟶ T}
    (hx : ∀ j, f.map.right.hom.toRingHom (periodPolynomial c D (MvPolynomial.X j)) =
      g.map.right.hom.toRingHom (periodPolynomial c D (MvPolynomial.X j))) : f = g := by
  let a := T.U.hom.hom.toRingHom
  let z := g.map.right.hom.toRingHom.comp (periodPolynomial c D)
  have hs (u : periodChartTest c D A φ ⟶ T) (w : W) :
      u.map.right.hom.toRingHom (ι(D) w) = a w :=
    RingHom.congr_fun (via_test_scalar u) w
  have hq (u : periodChartTest c D A φ ⟶ T) :
      u.map.right.hom.toRingHom (periodPolynomial c D (algebraMap S P[D] Polynomial.X)) =
        a (b).q :=
    (congrArg u.map.right.hom.toRingHom (via_period_q c D)).trans (hs u _)
  have hd (j) : delta p.val (z (MvPolynomial.X j)) = 0 :=
    (g.map.right.hom.isDeltaMap.map_delta _).symm.trans
      ((congrArg g.map.right.hom.toRingHom (periodPolynomial_delta_X c D j)).trans
        (map_zero _))
  have ha' : @IsDeltaMap p.val W _ _ _ (periodDeltaRing p.val c.C) _ a := by
    rw [period_delta_eq c]
    exact T.U.hom.hom.isDeltaMap
  have hξ : a ξ₀ ∈ T.J := by
    rw [← period_xi_eq c]
    exact T.over (Ideal.mem_span_singleton_self _)
  obtain ⟨_, _, hu⟩ := period_presentation_universal p c.C c.ε D.setup c.roots
    D.equations.finite a z _
    (receiving_target c T) ha' (via_poly_delta D z ((hq g).symm ▸ T.pair.delta_q) hd)
    (via_poly_h c D (hq g)) (T.pair.frobenius hξ)
    (fun s => T.pair.frobenius (g.ideal_le (via_period_equation c D s)))
  apply via_test_ext
  refine (hu _ ⟨f.map.right.hom.isDeltaMap, via_test_scalar f, ?_,
      f.ideal_le.trans (Ideal.comap_mono T.pair.frobenius)⟩).trans
    (hu _ ⟨g.map.right.hom.isDeltaMap, via_test_scalar g, rfl,
      g.ideal_le.trans (Ideal.comap_mono T.pair.frobenius)⟩).symm
  exact MvPolynomial.ringHom_ext' (Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    ((hq f).trans (hq g).symm)) hx

variable {R : Type} [CommRing R] [Algebra S R] {l : ℕ} {V : ToricPresentation l R}
    (q : Equations V) (A : SmoothZ) (φ : red(R) ≃+* A.obj)
  {R' : Type} [CommRing R'] [Algebra S R'] {k : ℕ} {V' : ToricPresentation k R'}
    (q' : Equations V') {A' : SmoothZ} (ψ : red(R') ≃+* A'.obj)

section Comparison

variable {m n : SimplexCategory}

/-- Paper: Complete Theorem I.3.5.3.1, p. 102, and BS Remark 16.16, p. 113.
The unique isomorphism of pointed tests from the period block to a small
envelope of the same presentation. -/
def periodEnvelopeIso (X : SmallEnvelope b A (present c q A φ) m) :
    periodTest c q A φ m ≅ X.test :=
  smallEnvelopeIso (periodEnvelope c q A φ m) X

/-- The isomorphism carries the toric variables to the distinguished lifts. -/
theorem periodEnvelopeIso_hom_apply (X : SmallEnvelope b A (present c q A φ) m)
    (i : Fin (m.len + 1)) (j : Fin l) :
    (periodEnvelopeIso c q A φ X).hom.hom.map.right.hom.toRingHom
      ((blockLifts c q A φ m).x i j) = X.lift.x i j :=
  smallEnvelopeIso_hom_apply (periodEnvelope c q A φ m) X i j

/-- Any map on envelopes which moves the lifts as the variables are moved
by a chart map agrees with that chart map on the period blocks. -/
private theorem via_block_square (X : SmallEnvelope b A (present c q A φ) m)
    (Y : SmallEnvelope b A' (present c q' A' ψ) n)
    (u : (cech q).obj m ⟶ (cech q').obj n) (v : X.test.obj ⟶ Y.test.obj)
    (r : Fin (m.len + 1) × Fin l → Fin (n.len + 1) × Fin k)
    (hu : ∀ i j, u.toRingHom (MvPolynomial.X (finProdFinEquiv (i,j))) =
      MvPolynomial.X (finProdFinEquiv (r (i,j))))
    (hv : ∀ i j, v.map.right.hom.toRingHom (X.lift.x i j) =
      Y.lift.x (r (i,j)).1 (r (i,j)).2) :
    periodChartMap c _ _ A A' φ ψ u ≫ (periodEnvelopeIso c q' A' ψ Y).hom.hom =
      (periodEnvelopeIso c q A φ X).hom.hom ≫ v := by
  apply periodChartTest_hom_ext c ((cech q).obj m) A φ
  intro z
  obtain ⟨⟨i,j⟩, rfl⟩ := (finProdFinEquiv (m := m.len + 1) (n := l)).surjective z
  have hmap : (periodChartMap c _ _ A A' φ ψ u).map.right.hom.toRingHom
      ((blockLifts c q A φ m).x i j) =
        (blockLifts c q' A' ψ n).x (r (i,j)).1 (r (i,j)).2 :=
    (periodChartMap_apply c A (D := (cech q).obj m) (D' := (cech q').obj n) (A' := A') φ ψ u
      (MvPolynomial.X (finProdFinEquiv (i,j)))).trans
        (congrArg (periodPolynomial c ((cech q').obj n)) (hu i j))
  exact via_lift_square _ (periodEnvelopeIso c q A φ X).hom.hom
    (periodEnvelopeIso c q' A' ψ Y).hom.hom v hmap
    (periodEnvelopeIso_hom_apply c q A φ X i j)
    (periodEnvelopeIso_hom_apply c q' A' ψ Y _ _) (hv i j)

end Comparison

section Nerves

private theorem via_algebra_ext {K : Type} [CommRing K] {X Y : CommAlgCat.{0} K}
    {f g : X ⟶ Y} (he : f.hom.toRingHom = g.hom.toRingHom) : f = g :=
  CommAlgCat.hom_ext (AlgHom.toRingHom_injective he)

private theorem via_map_square {C E : Type*} [Category* C] [Category* E] (F : C ⥤ E)
    {T U T' U' : C} {X Y : E} {g : X ⟶ Y} {i : X ⟶ F.obj T} {j : Y ⟶ F.obj U}
    {u : T ⟶ U} {v : T' ⟶ U'} {a : T ⟶ T'} {d : U ⟶ U'}
    (hg : g ≫ j = i ≫ F.map u) (hu : u ≫ d = a ≫ v) :
    g ≫ j ≫ F.map d = (i ≫ F.map a) ≫ F.map v := by
  rw [← Category.assoc, hg, Category.assoc, ← F.map_comp, hu, F.map_comp, Category.assoc]

local notation "algs" => CategoryTheory.Functor.comp (QTest.forget b) (underAlgebras (QBase.P b))

private def viaChartAlgebraIso (D : Chart) (A : SmoothZ) (φ : red(D.R) ≃+* A.obj) :
    E(D) ≅ (algs).obj (periodChartTest c D A φ) where
  hom := QTest.overHom (A := E(D)) (B := (algs).obj (periodChartTest c D A φ))
    (RingHom.id E(D)) (fun _ => rfl)
  inv := QTest.overHom (A := (algs).obj (periodChartTest c D A φ)) (B := E(D))
    (RingHom.id E(D)) (fun _ => rfl)
  hom_inv_id := by apply CommAlgCat.hom_ext; apply AlgHom.toRingHom_injective; rfl
  inv_hom_id := by apply CommAlgCat.hom_ext; apply AlgHom.toRingHom_injective; rfl

private theorem viaChartAlgebraIso_natural {D D' : Chart} (A A' : SmoothZ)
    (φ : red(D.R) ≃+* A.obj) (ψ : red(D'.R) ≃+* A'.obj) (u : D ⟶ D') :
    (period p c.C c.ε c.roots).map u ≫ (viaChartAlgebraIso c D' A' ψ).hom =
      (viaChartAlgebraIso c D A φ).hom ≫ (algs).map (periodChartMap c D D' A A' φ ψ u) := by
  apply via_algebra_ext
  exact (periodChartMap_algebra c A (D := D) (D' := D') (A' := A') φ ψ u).symm

/-- Degree m of the comparison with a family of small envelopes, as a map of
algebras over the period ring. -/
def periodNerveIsoAt [s : SmallEnvelopes b A (present c q A φ)] (m : SimplexCategory) :
    (period p c.C c.ε c.roots).obj ((cech q).obj m) ≅ (smallNerve b A (present c q A φ)).obj m :=
  viaChartAlgebraIso c ((cech q).obj m) A φ ≪≫
    (Functor.Elements.π ((qPoints b).obj (op A)) ⋙ algs).mapIso
      (periodEnvelopeIso c q A φ (s.env m))

private theorem via_operator [s : SmallEnvelopes b A (present c q A φ)]
    {m n : SimplexCategory} (u : m ⟶ n) :
    periodChartMap c _ _ A A φ φ ((cech q).map u) ≫
        (periodEnvelopeIso c q A φ (s.env n)).hom.hom =
      (periodEnvelopeIso c q A φ (s.env m)).hom.hom ≫
        (SmallEnvelopes.operator b A (present c q A φ) u).hom := by
  refine via_block_square c q A φ q (A' := A) φ (m := m) (n := n) (s.env m) (s.env n) _ _
    (fun z => (u.toOrderHom z.1, z.2)) ?_
    (SmallEnvelopes.operator_apply b A (present c q A φ) u)
  intro i j
  exact (RingHom.congr_fun (Hab.blockPresentationMap_toRingHom V u.toOrderHom)
    (MvPolynomial.X (finProdFinEquiv (i,j)))).trans
    ((MvPolynomial.rename_X _ _).trans (congrArg MvPolynomial.X (by
      simp only [ToricPresentation.blockIndex, Equiv.symm_apply_apply])))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The comparison of the
cosimplicial period algebras with the nerve of any family of small envelopes
of the same presentation, before normalization. -/
def periodNerveIso [s : SmallEnvelopes b A (present c q A φ)] :
    cech q ⋙ period p c.C c.ε c.roots ≅ smallNerve b A (present c q A φ) :=
  NatIso.ofComponents (periodNerveIsoAt c q A φ) (by
    intro m n u
    have h := viaChartAlgebraIso_natural c (D := (cech q).obj m) (D' := (cech q).obj n)
      A A φ φ ((cech q).map u)
    exact via_map_square algs h (via_operator c q A φ u))

/-- On underlying rings the comparison is the isomorphism of pointed tests. -/
theorem periodNerveIsoAt_hom [s : SmallEnvelopes b A (present c q A φ)] (m : SimplexCategory) :
    ((forget₂ (CommAlgCat.{0} W) CommRingCat).map (periodNerveIsoAt c q A φ m).hom).hom =
      (periodEnvelopeIso c q A φ (s.env m)).hom.hom.map.right.hom.toRingHom := by rfl

/-- The component in degree m of the comparison of nerves. -/
theorem periodNerveIso_hom_app [s : SmallEnvelopes b A (present c q A φ)] (m : SimplexCategory) :
    (periodNerveIso c q A φ).hom.app m = (periodNerveIsoAt c q A φ m).hom := by rfl

variable (f : A ⟶ A') (v : Fin l → Fin k)
local notation "redMap" => ψ.symm.toRingHom.comp (f.hom.hom.comp φ.toRingHom)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Substitution of labels on the
period blocks agrees with the universal substitution on any two families of
small envelopes. The label map need not be injective. -/
theorem periodNerveIso_substitution [s : SmallEnvelopes b A (present c q A φ)]
    [s' : SmallEnvelopes b A' (present c q' A' ψ)]
    (hv : ∀ j, (redMap) (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X j))) =
      Ideal.Quotient.mk _ (V'.ε (MvPolynomial.X (v j)))) :
    Functor.whiskerRight (ToricNerve.substitution q q' redMap v hv) (period p c.C c.ε c.roots) ≫
        (periodNerveIso c q' A' ψ).hom =
      (periodNerveIso c q A φ).hom ≫ smallNerveSubstitution (t := present c q A φ)
        (s := present c q' A' ψ) f v (present_coord_map c q A φ q' ψ f v hv) := by
  apply NatTrans.ext
  funext m
  have h := viaChartAlgebraIso_natural c (D := (cech q).obj m) (D' := (cech q').obj m)
    A A' φ ψ ((ToricNerve.substitution q q' redMap v hv).app m)
  refine via_map_square algs h (via_block_square c q A φ q' (A' := A') ψ (m := m) (n := m)
    (s.env m) (s'.env m) _ _ (fun z => (z.1, v z.2)) ?_
    (smallSubstitution_apply (t := present c q A φ) (s := present c q' A' ψ) f v
      (present_coord_map c q A φ q' ψ f v hv) m))
  intro i j
  exact (RingHom.congr_fun (onBlock_map q q' redMap v hv m)
    (MvPolynomial.X (finProdFinEquiv (i,j)))).trans
    ((MvPolynomial.rename_X _ _).trans (congrArg MvPolynomial.X (by
      simp only [relabel, Equiv.symm_apply_apply])))

end Nerves

end Blocks

end Masullo.Foundations.PrismaticSite
