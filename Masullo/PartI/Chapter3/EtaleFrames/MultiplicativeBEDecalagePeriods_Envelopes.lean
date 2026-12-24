module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.BlockPoint
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Chart
import Masullo.PartI.Chapter3.EtaleFrames.MultiplicativeBEDecalagePeriods_Envelopes_Imports

/-!
# Regularity of the completed period envelopes

Paper: Complete I.3.5.3.1, p. 102. Use the cofinality of (p,μ) and (p,ξ)
on a completed period block. To apply this to an arbitrary representing
family we need the comparison *before* choosing the envelopes. The public
`blockIso` specializes to the literature choice. The private fraction
adjunction argument below adapts `BlockSmallEnvelope` to keep the given
representative, and uses no existence theorem for small envelopes.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.BEPeriods

open Masullo.Foundations.PrismaticSite
open CategoryTheory Opposite TauCeti
open Masullo.ADII Masullo.ADII.Scholze ToricNerve PeriodEnvelope DeltaRing QCrys
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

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

local instance smallNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit

local instance smallComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

section Separation

/-- The period pair is determined by the q-integer and by the image of q
under the Taylor base map. This lets us use the site adjunction also with
an explicit period pair. -/
private theorem pair_unique (s t : PeriodPair c) : s = t := by
  cases s with
  | mk P hp f hf hP =>
    cases t with
    | mk Q hq g hg hQ =>
      have e : P = Q := Prism.ext (hP.prismIdeal.trans hQ.prismIdeal.symm)
      subst Q
      have e : f = g := by
        apply ObjectProperty.hom_ext
        apply Prism.Hom.ext
        exact (periodPadicBase_unique p.val c.C c.ε c.roots _ hf).trans
          (periodPadicBase_unique p.val c.C c.ε c.roots _ hg).symm
      subst g
      rfl

private theorem completion_separated (n : ℕ) {B T : Type} [CommRing B] [CommRing T]
    (f : AdicCompletion (Ideal.span {(n : B)}) B →+* T) (hf : Function.Bijective f) :
    IsHausdorff (Ideal.span {(n : T)}) T := by
  let I := Ideal.span {(n : B)}
  have hs : IsHausdorff (Ideal.span {(n : AdicCompletion I B)}) (AdicCompletion I B) := by
    have hu : IsHausdorff (I.map (algebraMap B (AdicCompletion I B))) (AdicCompletion I B) :=
      IsHausdorff.map_algebraMap_iff.mpr
        (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton (n : B))).toIsHausdorff
    simpa only [I, Ideal.map_span, Set.image_singleton, map_natCast] using hu
  have he := (IsHausdorff.congr_ringEquiv _ (RingEquiv.ofBijective f hf)).mpr hs
  simpa only [Ideal.map_span, Set.image_singleton, map_natCast] using he

variable [s : PeriodPair c]

/-- Boundedness gives separation for the oriented prism. On the q-PD
quotient use the envelope's bijective point, independently of that prism. -/
private theorem small_target {A : SmoothZ} {t : QPresentation b A} {m : SimplexCategory}
    (D : SmallEnvelope b A t m) :
    IsTarget p.val (D.test.obj.U.hom.hom.toRingHom (b).q)
      (D.test.obj.U.hom.hom.toRingHom ξ₀) D.test.obj.J := by
  have e := pair_unique c s (instPeriodPairCyclo c)
  subst s
  refine siteTarget c D.test.obj ?_ ?_
  · have hc := Masullo.ADIV.PrimeComparison.boundedPrism_complete
      D.test.obj.U.right.obj.prism D.test.obj.U.right.property ⟨_, D.test.obj.pair.prismIdeal⟩
    rw [D.test.obj.pair.prismIdeal, ← Ideal.span_union, Set.singleton_union] at hc
    exact hc.toIsHausdorff
  · exact completion_separated p.val (B := (b).V ⊗[ℤ] A.obj)
      (qPointHom b (R := A) (E := D.test.obj) D.test.val).toRingHom D.residue

end Separation

variable [PeriodPair c]
section TestMaps

variable {B : QBase p} {T U : QTest B}

private theorem test_ext {f g : T ⟶ U}
    (he : f.map.right.hom.toRingHom = g.map.right.hom.toRingHom) : f = g := by
  apply QTest.Hom.ext
  apply Under.UnderMorphism.ext
  apply ObjectProperty.hom_ext
  exact Prism.Hom.ext he

private theorem test_scalar (f : T ⟶ U) (w : B.P.obj.carrier) :
    f.map.right.hom.toRingHom (T.U.hom.hom.toRingHom w) = U.U.hom.hom.toRingHom w :=
  (Prism.Hom.comp_apply f.map.right.hom T.U.hom.hom w).symm.trans
    (congrArg (fun g : B.P ⟶ U.U.right => g.hom.toRingHom w) (Under.w f.map))

/-- The prism ideal condition follows from the coefficient condition
because both ideals are generated by the q-integer. -/
private def pairTestMap (T U : QTest B) (f : T.U.right.obj.carrier →+* U.U.right.obj.carrier)
    (hd : IsDeltaMap p.val f) (ha : f.comp T.U.hom.hom.toRingHom = U.U.hom.hom.toRingHom)
    (hJ : T.J ≤ U.J.comap f) : T ⟶ U := by
  have hi : T.U.right.obj.prism.ideal.map f ≤ U.U.right.obj.prism.ideal := by
    rw [T.pair.prismIdeal, U.pair.prismIdeal, Ideal.map_span, Set.image_singleton,
      map_qInteger, ← RingHom.comp_apply, ha]
  let k : Prism.Hom T.U.right.obj.prism U.U.right.obj.prism := ⟨f, hd, hi⟩
  refine ⟨Under.homMk (ObjectProperty.homMk k) ?_, hJ⟩
  apply ObjectProperty.hom_ext
  apply Prism.Hom.ext
  exact (Prism.Hom.comp_toRingHom k T.U.hom.hom).trans ha

end TestMaps

section Polynomial

variable (D : Chart) {T : Type} [CommRing T]

local notation "q₀" => algebraMap S P[D] Polynomial.X

/-- Over the integers it suffices to check the single coefficient q
and the individual variables. -/
private theorem toric_ext {f g : P[D] →+* T} (hq : f q₀ = g q₀)
    (hx : ∀ j, f (MvPolynomial.X j) = g (MvPolynomial.X j)) : f = g :=
  MvPolynomial.ringHom_ext' (Polynomial.ringHom_ext' (Subsingleton.elim _ _) hq) hx

private theorem toric_closure :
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

private theorem toric_delta [DeltaRing p.val T] (f : P[D] →+* T)
    (hq : delta p.val (f q₀) = 0) (hx : ∀ j, delta p.val (f (MvPolynomial.X j)) = 0) :
    letI := D.setup.toAmbient.deltaRing p
    IsDeltaMap p.val f := by
  let := D.setup.toAmbient.deltaRing p
  have hzero (z : P[D]) (hz : D.setup.lambda.adams p.val z = z ^ p.val) :
      delta p.val z = 0 := by
    rw [← (D.setup.toAmbient.prime_regular p).left.mul_left_eq_zero_iff,
      ← DeltaRing.frobenius_sub_pow, D.setup.toAmbient.frobenius_deltaRing, hz, sub_self]
  apply isDeltaMap_of_closure_eq_top (toric_closure D)
  rintro z (rfl | ⟨j, rfl⟩)
  · rw [hzero _ (D.setup.adams_q _ p.property.ne_zero), map_zero, hq]
  · rw [hzero _ (D.pres.toric p j), map_zero, hx j]

private theorem toric_h {a : W →+* T} {f : P[D] →+* T} (hq : f q₀ = a (b).q) :
    f (algebraMap S P[D] h) = a μ₀ := by
  change f (algebraMap S P[D] (Polynomial.X - 1)) = a ((WittVector.teichmuller p.val c.ε : W) - 1)
  rw [map_sub, map_one, map_sub, map_one, hq, map_sub, map_one]
  rfl

private theorem periodPolynomial_q : periodPolynomial c D q₀ = ι(D) (b).q := by
  have hh : periodPolynomial c D (algebraMap S P[D] (Polynomial.X - 1)) =
      ι(D) ((WittVector.teichmuller p.val c.ε : W) - 1) :=
    (period_scalars p c.C c.ε D.setup c.roots).2.2.2
  rw [map_sub, map_one, map_sub, map_one, map_sub, map_one] at hh
  exact sub_left_inj.mp hh

private theorem periodPolynomial_equation (s : D.setup.indices) :
    periodPolynomial c D (D.setup.x s) ∈ periodIdeal c D := by
  have hs : D.setup.x s ∈ D.setup.toPresentation.J := by
    rw [Presentation.J, ← D.setup.generates]
    exact Ideal.subset_span (Set.mem_range_self s)
  exact period_carries p c.C c.ε D.setup c.roots D.equations.finite (Ideal.mem_sup_left hs)

end Polynomial

section Adjunction

variable (D : Chart) (A : SmoothZ) (φ : red(D.R) ≃+* A.obj)
local notation "U" => periodChartTest c D A φ
local notation "q₀" => algebraMap S P[D] Polynomial.X

/-- The polynomial form of the completed fraction adjunction, bundled
as uniqueness of an arrow of unpointed tests. -/
private theorem chart_universal (T : QTest b)
    (ht : IsTarget p.val (T.U.hom.hom.toRingHom (b).q) (T.U.hom.hom.toRingHom ξ₀) T.J)
    (z : P[D] →+* T.U.right.obj.carrier) (hq : z q₀ = T.U.hom.hom.toRingHom (b).q)
    (hx : ∀ j, delta p.val (z (MvPolynomial.X j)) = 0)
    (he : ∀ s, z (D.setup.x s) ∈ T.J) :
    ∃! f : U ⟶ T, f.map.right.hom.toRingHom.comp (periodPolynomial c D) = z := by
  have ha : @IsDeltaMap p.val W _ _ _ (periodDeltaRing p.val c.C) _
      T.U.hom.hom.toRingHom := by
    rw [period_delta_eq c]
    exact T.U.hom.hom.isDeltaMap
  have hξ : T.U.hom.hom.toRingHom ξ₀ ∈ T.J := by
    rw [← period_xi_eq c]
    exact T.over (Ideal.mem_span_singleton_self _)
  have hd := toric_delta (p := p) D z (hq.symm ▸ T.pair.delta_q) hx
  obtain ⟨f, ⟨hf, hb, hp, hJ⟩, hu⟩ := period_presentation_universal p c.C c.ε D.setup
    c.roots D.equations.finite T.U.hom.hom.toRingHom z T.J ht ha hd
    (toric_h c D hq) hξ he
  refine ⟨pairTestMap U T f hf hb hJ, hp, fun g hg => test_ext ?_⟩
  exact hu g.map.right.hom.toRingHom ⟨g.map.right.hom.isDeltaMap,
    RingHom.ext (test_scalar g), hg, g.ideal_le⟩

/-- Maps out of the completed fraction ring agree if they agree on
the polynomial variables. The value of q is forced over the base. -/
private theorem chart_ext (T : QTest b)
    (ht : IsTarget p.val (T.U.hom.hom.toRingHom (b).q) (T.U.hom.hom.toRingHom ξ₀) T.J)
    {f g : U ⟶ T}
    (hx : ∀ j, f.map.right.hom.toRingHom (periodPolynomial c D (MvPolynomial.X j)) =
      g.map.right.hom.toRingHom (periodPolynomial c D (MvPolynomial.X j))) :
    f = g := by
  have hq (u : U ⟶ T) : u.map.right.hom.toRingHom (periodPolynomial c D q₀) =
      T.U.hom.hom.toRingHom (b).q :=
    (congrArg u.map.right.hom.toRingHom (periodPolynomial_q c D)).trans (test_scalar u _)
  have hd (j) : delta p.val (g.map.right.hom.toRingHom
      (periodPolynomial c D (MvPolynomial.X j))) = 0 :=
    (g.map.right.hom.isDeltaMap.map_delta _).symm.trans
      ((congrArg g.map.right.hom.toRingHom (periodPolynomial_delta_X c D j)).trans
        (map_zero _))
  have hu := chart_universal c D A φ T ht
    (g.map.right.hom.toRingHom.comp (periodPolynomial c D)) (hq g) hd
    (fun s => g.ideal_le (periodPolynomial_equation c D s))
  exact hu.unique (toric_ext D ((hq f).trans (hq g).symm) hx) rfl

/-- Detect membership in the q-PD ideal by reduction along a map
injective on residues. -/
private theorem detect_ideal {B : QBase p} {T V : QTest B} (g : T ⟶ V)
    (hg : Function.Injective (QTest.modJ B g)) (z : T.U.right.obj.carrier)
    (hz : g.map.right.hom.toRingHom z ∈ V.J) : z ∈ T.J := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hg
  rw [QTest.modJ_mk, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hz

/-- Lift the variables back along g. The composite is the identity
on the period test by uniqueness in the fraction adjunction. -/
private theorem chart_section (T : QTest b)
    (ht : IsTarget p.val (T.U.hom.hom.toRingHom (b).q) (T.U.hom.hom.toRingHom ξ₀) T.J)
    (g : T ⟶ U) (hg : Function.Injective (QTest.modJ b g))
    (y : Fin D.vars → T.U.right.obj.carrier) (hy : ∀ j, delta p.val (y j) = 0)
    (hgy : ∀ j, g.map.right.hom.toRingHom (y j) = periodPolynomial c D (MvPolynomial.X j)) :
    ∃ f : U ⟶ T, f ≫ g = 𝟙 U ∧
      ∀ j, f.map.right.hom.toRingHom (periodPolynomial c D (MvPolynomial.X j)) = y j := by
  let z : P[D] →+* T.U.right.obj.carrier := MvPolynomial.eval₂Hom
    (Polynomial.eval₂RingHom (Int.castRingHom _) (T.U.hom.hom.toRingHom (b).q)) y
  have hq : z q₀ = T.U.hom.hom.toRingHom (b).q :=
    (MvPolynomial.eval₂Hom_C _ _ Polynomial.X).trans (Polynomial.eval₂_X _ _)
  have hx (j) : z (MvPolynomial.X j) = y j := MvPolynomial.eval₂Hom_X' _ _ _
  have eg : g.map.right.hom.toRingHom.comp z = periodPolynomial c D := by
    apply toric_ext
    · rw [RingHom.comp_apply, hq, test_scalar g]
      exact (periodPolynomial_q c D).symm
    · intro j
      exact (congrArg g.map.right.hom.toRingHom (hx j)).trans (hgy j)
  have he (s : D.setup.indices) : z (D.setup.x s) ∈ T.J := by
    apply detect_ideal g hg
    rw [← RingHom.comp_apply, eg]
    exact periodPolynomial_equation c D s
  obtain ⟨f, hf, _⟩ := chart_universal c D A φ T ht z hq
    (fun j => (congrArg (delta p.val) (hx j)).trans (hy j)) he
  refine ⟨f, chart_ext c D A φ U
    (period_qPD p c.C c.ε D.setup c.roots D.equations.finite) ?_,
    fun j => (RingHom.congr_fun hf _).trans (hx j)⟩
  intro j
  exact (Prism.Hom.comp_apply g.map.right.hom f.map.right.hom _).trans
    ((congrArg g.map.right.hom.toRingHom ((RingHom.congr_fun hf _).trans (hx j))).trans
      ((hgy j).trans (Prism.Hom.id_apply _ _).symm))

end Adjunction

section Point

variable {B : QBase p} {A : SmoothZ} {T V : ((qPoints B).obj (op A)).Elements}

/-- The arrow back to the period test is injective modulo J because it
lies over the same completed point. -/
private theorem point_injective (g : T ⟶ V)
    (ht : Function.Surjective (qPointHom B (R := A) (E := T.obj) T.val))
    (hv : Function.Injective (qPointHom B (R := A) (E := V.obj) V.val)) :
    Function.Injective (QTest.modJ B g.hom) := by
  have hw (a : (qTarget B).obj A) :
      QTest.modJ B g.hom (qPointHom B (R := A) (E := T.obj) T.val a) =
        qPointHom B (R := A) (E := V.obj) V.val a :=
    congrArg (fun y => qPointHom B (R := A) (E := V.obj) y a) g.map_val
  intro x y hxy
  obtain ⟨a, rfl⟩ := ht x
  obtain ⟨a', rfl⟩ := ht y
  exact congrArg _ (hv ((hw a).symm.trans (hxy.trans (hw a'))))

/-- A section on tests then automatically preserves the point on the
whole completion. -/
private theorem section_pointed (g : T ⟶ V) (hg : Function.Injective (QTest.modJ B g.hom))
    (f : V.obj ⟶ T.obj) (hf : f ≫ g.hom = 𝟙 V.obj) :
    ((qPoints B).obj (op A)).map f V.val = T.val := by
  have hw : ((qPoints B).obj (op A)).map g.hom
      (((qPoints B).obj (op A)).map f V.val) = ((qPoints B).obj (op A)).map g.hom T.val := by
    rw [g.map_val, ← CategoryTheory.Functor.map_comp_apply, hf, CategoryTheory.Functor.map_id]
    rfl
  change (_ : (qTarget B).obj A ⟶ (QTest.residues B).obj T.obj) = _
  apply ConcreteCategory.hom_ext
  intro x
  apply hg
  exact congrArg (fun y => qPointHom B (R := A) (E := V.obj) y x) hw

end Point

variable {R : Type} [CommRing R] [Algebra S R] {l : ℕ} {V : ToricPresentation l R}
    (q : Equations V) (A : SmoothZ) (φ : red(R) ≃+* A.obj)

section Comparison

variable (m : SimplexCategory)
local notation "Dₘ" => Functor.obj (cech q) m
local notation "test" => periodTest c q A φ m
local notation "lifts" => blockLifts c q A φ m

/-- Use the two universal properties in opposite directions, for any
small envelope of the specified presentation. -/
private theorem block_comparison (D : SmallEnvelope b A (present c q A φ) m) :
    ∃ e : test ≅ D.test,
      (∀ i j, e.hom.hom.map.right.hom.toRingHom ((lifts).x i j) = D.lift.x i j) ∧
      (∀ i j, e.inv.hom.map.right.hom.toRingHom (D.lift.x i j) = (lifts).x i j) := by
  obtain ⟨g, hg, _⟩ := D.universal test lifts
  have hi := point_injective g D.residue.2 (periodTest_residue c q A φ m).1
  let y (k : Fin ((m.len + 1) * l)) :=
    D.lift.x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have hy (i : Fin (m.len + 1)) (j : Fin l) :
      y (finProdFinEquiv (i,j)) = D.lift.x i j := by
    simp only [y, Equiv.symm_apply_apply]
  have hgy (k : Fin ((m.len + 1) * l)) :
      g.hom.map.right.hom.toRingHom (y k) = periodPolynomial c Dₘ (MvPolynomial.X k) := by
    obtain ⟨⟨i,j⟩, rfl⟩ := (finProdFinEquiv (m := m.len + 1) (n := l)).surjective k
    rw [hy]
    exact hg i j
  obtain ⟨f, hfg, hf⟩ := chart_section c Dₘ A φ D.test.obj (small_target c D)
    g.hom hi y (fun _ => D.lift.delta _ _) hgy
  let u : test ⟶ D.test := ⟨f, section_pointed g hi f hfg⟩
  have hu (i j) : u.hom.map.right.hom.toRingHom ((lifts).x i j) = D.lift.x i j :=
    (hf (finProdFinEquiv (i,j))).trans (hy i j)
  have hgu : g ≫ u = 𝟙 D.test := by
    refine (D.universal D.test D.lift).unique ?_ (fun _ _ => Prism.Hom.id_apply _ _)
    intro i j
    exact (Prism.Hom.comp_apply u.hom.map.right.hom g.hom.map.right.hom _).trans
      ((congrArg u.hom.map.right.hom.toRingHom (hg i j)).trans (hu i j))
  exact ⟨⟨u, g, Functor.Elements.Hom.ext hfg, hgu⟩, hu, hg⟩

end Comparison

section Nerve
local notation "t₁" => present c q A φ
local notation "rings" => CategoryTheory.Functor.comp (QTest.forget b) (underAlgebras (QBase.P b))
variable [d : SmallEnvelopes (.period c) A (present c q A φ)]

private def pointIso (m : SimplexCategory) :
    periodTest c q A φ m ≅ (d.env m).test :=
  (block_comparison c q A φ m (d.env m)).choose

private theorem pointIso_apply (m : SimplexCategory) (i j) :
    (pointIso c q A φ m).hom.hom.map.right.hom.toRingHom ((blockLifts c q A φ m).x i j) =
      (d.env m).lift.x i j :=
  (block_comparison c q A φ m (d.env m)).choose_spec.1 i j

private theorem pointIso_natural {m n : SimplexCategory} (u : m ⟶ n) :
    periodChartMap c _ _ A A φ φ ((cech q).map u) ≫ (pointIso c q A φ n).hom.hom =
      (pointIso c q A φ m).hom.hom ≫ (SmallEnvelopes.operator b A t₁ u).hom := by
  let D := (cech q).obj m
  let D' := (cech q).obj n
  let f := periodChartMap c D D' A A φ φ ((cech q).map u)
  let g := (SmallEnvelopes.operator b A t₁ u).hom
  apply chart_ext c D A φ _ (small_target c (d.env n))
  intro z
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m := m.len + 1) (n := l)).surjective z
  have h : f.map.right.hom.toRingHom ((blockLifts c q A φ m).x i j) =
      (blockLifts c q A φ n).x (u.toOrderHom i) j := by
    refine (periodChartMap_apply c A (D := D) (D' := D') (A' := A) φ φ ((cech q).map u)
      (MvPolynomial.X (finProdFinEquiv (i,j)))).trans (congrArg (periodPolynomial c D') ?_)
    exact (RingHom.congr_fun (Hab.blockPresentationMap_toRingHom V u.toOrderHom)
      (MvPolynomial.X (finProdFinEquiv (i,j)))).trans
      ((MvPolynomial.rename_X _ _).trans (congrArg MvPolynomial.X (by
        simp only [ToricPresentation.blockIndex, Equiv.symm_apply_apply])))
  let a := (pointIso c q A φ m).hom.hom.map.right.hom
  let a' := (pointIso c q A φ n).hom.hom.map.right.hom
  exact ((Prism.Hom.comp_apply a' f.map.right.hom _).trans
    ((congrArg a'.toRingHom h).trans (pointIso_apply c q A φ n _ _))).trans
    ((Prism.Hom.comp_apply g.map.right.hom a _).trans
      ((congrArg g.map.right.hom.toRingHom (pointIso_apply c q A φ m i j)).trans
        (SmallEnvelopes.operator_apply b A t₁ u i j))).symm

private def chartRingIso (D : Chart) (ψ : red(D.R) ≃+* A.obj) :
    E(D) ≅ (rings).obj (periodChartTest c D A ψ) where
  hom := QTest.overHom (A := E(D)) (B := (rings).obj (periodChartTest c D A ψ))
    (RingHom.id E(D)) (fun _ => rfl)
  inv := QTest.overHom (A := (rings).obj (periodChartTest c D A ψ)) (B := E(D))
    (RingHom.id E(D)) (fun _ => rfl)
  hom_inv_id := by apply CommAlgCat.hom_ext; apply AlgHom.toRingHom_injective; rfl
  inv_hom_id := by apply CommAlgCat.hom_ext; apply AlgHom.toRingHom_injective; rfl

private theorem map_square {C E : Type*} [Category* C] [Category* E] (F : C ⥤ E)
    {T U T' U' : C} {X Y : E} {g : X ⟶ Y} {i : X ⟶ F.obj T} {j : Y ⟶ F.obj U}
    {u : T ⟶ U} {v : T' ⟶ U'} {a : T ⟶ T'} {d : U ⟶ U'}
    (hg : g ≫ j = i ≫ F.map u) (hu : u ≫ d = a ≫ v) :
    g ≫ j ≫ F.map d = (i ≫ F.map a) ≫ F.map v := by
  rw [← Category.assoc, hg, Category.assoc, ← F.map_comp, hu, F.map_comp, Category.assoc]

private theorem algebra_ext {K : Type} [CommRing K] {X Y : CommAlgCat.{0} K}
    {f g : X ⟶ Y} (he : f.hom.toRingHom = g.hom.toRingHom) : f = g :=
  CommAlgCat.hom_ext (AlgHom.toRingHom_injective he)

private theorem chartRingIso_natural {D D' : Chart}
    (ψ : red(D.R) ≃+* A.obj) (ψ' : red(D'.R) ≃+* A.obj) (u : D ⟶ D') :
    (period p c.C c.ε c.roots).map u ≫ (chartRingIso c A D' ψ').hom =
      (chartRingIso c A D ψ).hom ≫ (rings).map (periodChartMap c D D' A A ψ ψ' u) := by
  apply algebra_ext
  exact (periodChartMap_algebra c A (D := D) (D' := D') (A' := A) ψ ψ' u).symm

private def ringIso (m : SimplexCategory) :
    (period p c.C c.ε c.roots).obj ((cech q).obj m) ≅ (smallNerve b A t₁).obj m :=
  chartRingIso c A ((cech q).obj m) φ ≪≫
    (Functor.Elements.π ((qPoints b).obj (op A)) ⋙ rings).mapIso (pointIso c q A φ m)

/-- Paper: Complete I.3.5.3.1, p. 102. The completed Taylor and q-PD
nerves agree on every simplex operator for the given small envelopes. -/
def periodNerveIso : cech q ⋙ period p c.C c.ε c.roots ≅ smallNerve b A t₁ :=
  NatIso.ofComponents (ringIso c q A φ) (by
    intro m n u
    have h := chartRingIso_natural c A (D := (cech q).obj m) (D' := (cech q).obj n)
      φ φ ((cech q).map u)
    exact map_square rings h (pointIso_natural c q A φ u))

end Nerve

section Regularity
open RingTheory.Sequence
open scoped Pointwise

variable {D : Type} [CommRing D]

/-- If a power of x lies in (p,y), then y too is regular modulo p. -/
private theorem regular_of_power {t x y : D} (hr : IsWeaklyRegular D [t,x])
    {k : ℕ} (h : x ^ k ∈ Ideal.span {t,y}) : IsWeaklyRegular D [t,y] := by
  obtain ⟨u, v, he⟩ := Ideal.mem_span_pair.mp h
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff] at hr ⊢
  refine ⟨hr.1, ?_⟩
  have hp := hr.2.pow k
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem, ← Submodule.ideal_span_singleton_smul,
    Ideal.smul_eq_mul, Ideal.mul_top] at hp ⊢
  intro z hz
  apply hp
  rw [smul_eq_mul, ← he, add_mul, mul_assoc v]
  exact Ideal.add_mem _ (Ideal.mem_span_singleton.mpr
    (dvd_mul_of_dvd_left (dvd_mul_left t u) z)) (Ideal.mul_mem_left _ _ hz)

/-- Paper: Complete I.3.5.3.1, p. 102. Multiplication by μ on the
Taylor block after the completed period extension is injective. -/
theorem periodBlock_mu_regular (D : Chart) : IsSMulRegular E(D) μ₀ := by
  obtain ⟨h₁,h₂⟩ := topologies_agree p.val c.C c.ε c.roots
  obtain ⟨ha,hb⟩ := cofinal_map p.val _ _ h₁ h₂ ι(D)
  have hr := regular_of_power (periodBlock_regular c D) (hb (Ideal.pow_mem_pow
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) p.val))
  have : IsAdicComplete (Ideal.span {(p.val : E(D)), ι(D) ξ₀}) E(D) :=
    (period_qPD p c.C c.ε D.setup c.roots D.equations.finite).1
  have hm := ((divisionBound_second hr).cofinal ha hb).regular
  intro x y hxy
  apply hm.left
  exact (Algebra.smul_def μ₀ x).symm.trans (hxy.trans (Algebra.smul_def μ₀ y))

open PeriodChart

private theorem transport {K : QBase p} {Z : SmoothZ} {m : SimplexCategory}
    {t : QPresentation K Z} (D : SmallEnvelope K Z t m)
    {T : ((qPoints K).obj (op Z)).Elements} (e : T ≅ D.test) (r : K.ring)
    (h : IsSMulRegular (algebra T) r) : IsSMulRegular (algebra D.test) r := by
  have inj : Function.Injective (onRings e.inv) := by
    refine Function.LeftInverse.injective (g := onRings e.hom) ?_
    intro x
    rw [← onRings_comp_apply, e.inv_hom_id]
    exact Prism.Hom.id_apply D.test.obj.U.right.obj.prism x
  intro x y he
  apply inj
  apply h
  exact (map_smul (onRings e.inv) r x).symm.trans
    ((congrArg (onRings e.inv) he).trans (map_smul (onRings e.inv) r y))

/-- Paper: Complete I.3.5.3.1, p. 102. For the given regular equations
the result holds on every representative of the small q-PD nerve. -/
theorem smallEnvelope_regular (m : SimplexCategory)
    (D : SmallEnvelope b A (present c q A φ) m) :
    IsSMulRegular (algebra D.test) (show (b).ring from μ₀) := by
  obtain ⟨e,_,_⟩ := block_comparison c q A φ m D
  apply transport D e
  let L := (ToricNerve.cech q).obj m
  have hs (x : algebra (periodTest c q A φ m)) :
      (show (b).ring from μ₀) • x = μ₀ • (show E(L) from x) := by
    rw [Algebra.smul_def, Algebra.smul_def]
    rfl
  intro x y hxy
  exact periodBlock_mu_regular c L ((hs x).symm.trans (hxy.trans (hs y)))

end Regularity
end Masullo.Complete.EInfinity.BEPeriods
