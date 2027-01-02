module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.BlockPoint
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.BlockEnvelopeExistence_Imports

/-!
# Existence of the small envelopes on the labelled period blocks

Complete, Theorem I.3.5.3.1, p. 102 (1:thm:s2-period, lines 7923–7954), and
BS, Lemma 16.10(2), p. 110, with Remark 16.16, pp. 112–113.

The completed period block represents δ-constant lifts among all pointed
q-PD tests. A receiving residue T/J may have p-torsion and need not be
separated, so J itself need not be closed. We first apply the completed
fraction adjunction to the closed ideal φ⁻¹([p]q) of T, which contains J.
Applying the same adjunction to the period block and the closure of
H ∩ f⁻¹(J) shows that H is contained in H ∩ f⁻¹(J) modulo p. Derived
completeness of T/J then gives the equation of points on the whole ring.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Opposite TauCeti
open Masullo.ADII Masullo.ADII.Scholze ToricNerve PeriodEnvelope DeltaRing QCrys
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Algebra

variable {n : ℕ} [Fact n.Prime] {T : Type} [CommRing T] [DeltaRing n T]

/-- The topology of (n,x) is that of (n,φ(x)). -/
private theorem complete_of_frobenius {x d : T} (hd : DeltaRing.frobenius n T x = d)
    (hc : IsAdicComplete (Ideal.span {(n : T), d}) T) :
    IsAdicComplete (Ideal.span {(n : T), x}) T := by
  let I := Ideal.span {(n : T), d}
  let J := Ideal.span {(n : T), x}
  have hn : 0 < n := (Fact.out : n.Prime).pos
  rw [DeltaRing.frobenius_apply] at hd
  have hp : (n : T) ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hp' : (n : T) ∈ J := Ideal.subset_span (Set.mem_insert _ _)
  have hx : x ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hji : J ≤ I.radical := by
    rw [show J = Ideal.span {(n : T), x} from rfl, Ideal.span_le, Set.pair_subset_iff]
    refine ⟨Ideal.le_radical hp, n, ?_⟩
    rw [eq_sub_of_add_eq hd]
    exact I.sub_mem (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) (I.mul_mem_right _ hp)
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hji
    (Submodule.fg_span ((Set.finite_singleton _).insert _))
  refine IsAdicComplete.of_pow_le_of_pow_le (I := I) hm ((pow_one I).le.trans ?_)
  rw [show I = Ideal.span {(n : T), d} from rfl, Ideal.span_le, Set.pair_subset_iff]
  refine ⟨hp', ?_⟩
  rw [← hd]
  exact J.add_mem (J.pow_mem_of_mem hx _ hn) (J.mul_mem_right _ hp')

/-- The Frobenius preimage of a separated prism ideal is closed for the
topology of the untwisted generator. -/
private theorem preimage_close {x q : T} (hd : DeltaRing.frobenius n T x = qInteger q n)
    (L : Ideal T) (hL : L = Ideal.span {qInteger q n})
    (hs : IsHausdorff (Ideal.span {(n : T ⧸ L)}) (T ⧸ L)) :
    close (Ideal.span {(n : T), x}) (frobeniusPreimageIdeal n q) =
      frobeniusPreimageIdeal n q := by
  refine le_antisymm (fun z hz => ?_) (le_close _ _)
  rw [mem_frobeniusPreimageIdeal, ← Ideal.mem_span_singleton, ← hL]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply IsHausdorff.eq_zero_of_forall_pow_dvd (n : T ⧸ L)
  intro m
  obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.mp (Ideal.mem_iInf.mp hz m)
  rw [mem_frobeniusPreimageIdeal, ← Ideal.mem_span_singleton, ← hL] at ha
  let g := (Ideal.Quotient.mk L).comp (DeltaRing.frobenius n T)
  have hg : (Ideal.span {(n : T), x}).map g = Ideal.span {(n : T ⧸ L)} := by
    have h0 : g x = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [hd, hL]
      exact Ideal.mem_span_singleton_self _
    rw [Ideal.map_span, Set.image_pair, map_natCast, h0, Set.pair_comm, Ideal.span_insert_zero]
  change (n : T ⧸ L) ^ m ∣ g (a + w)
  rw [map_add, show g a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add,
    ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← hg, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem g hw

/-- Two ring maps to a derived complete quotient agree if every element is
congruent modulo n to one on which they agree. No cancellation of n in the
quotient is needed. -/
private theorem hom_ext_mod {E : Type} [CommRing E] {J : Ideal T}
    (hc : IsDerivedComplete (Ideal.span {(n : T)}) (T ⧸ J)) (F G : E →+* T ⧸ J)
    (H : ∀ x, ∃ e z, x = e + (n : E) * z ∧ F e = G e) : F = G := by
  let k (x : E) := F x - G x
  have hb := hc.bijective (Ideal.mem_span_singleton_self _)
  have hk (x : E) : ∃ (_ : T ⧸ J) (z : E), k x = (0 : T ⧸ J) + (n : T) • k z := by
    obtain ⟨e, z, rfl, he⟩ := H x
    refine ⟨0, z, ?_⟩
    dsimp only [k]
    rw [map_add, map_add, he, add_sub_add_left_eq_sub, map_mul, map_mul, map_natCast,
      map_natCast, ← mul_sub, zero_add, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  apply RingHom.ext
  intro x
  obtain ⟨z, hz⟩ := mem_range_of_telescope_approx hb.surjective hb.injective
    (0 : (T ⧸ J) →+ T ⧸ J) (fun _ => (smul_zero _).symm) k hk x
  exact sub_eq_zero.mp hz.symm

/-- Restrict a target pair to the part of its ideal landing in a second
γ-stable ideal, and then close. The receiving ideal is not assumed closed. -/
private theorem target_restrict {D : Type} [CommRing D] [DeltaRing n D] {q x : D}
    {H : Ideal D} (ht : IsTarget n q x H)
    (hb : DivisionBound (Ideal.span {(n : D), x}) (qInteger q n))
    (f : D →+* T) (hf : IsDeltaMap n f) {J : Ideal T}
    (hr : IsRegular (qInteger (f q) n)) (hJ : ∀ z ∈ J, gamma n (f q) z ∈ J) :
    IsTarget n q x (close (Ideal.span {(n : D), x}) (H ⊓ J.comap f)) := by
  have := ht.1
  have hm : H ⊓ J.comap f ≤ gammaIdeal hb.regular (H ⊓ J.comap f) := by
    rintro z ⟨hz, hzJ⟩
    refine (mem_gammaIdeal hb.regular).mpr ⟨⟨hz, hzJ⟩, ht.2.2.2.1 hz, ht.2.2.2.2 z hz, ?_⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, ← (map_gamma hf rfl hr (ht.2.2.2.1 hz)).2]
    exact hJ _ hzJ
  have hc := gamma_close (show (n : D) ∈ Ideal.span {(n : D), x} from
    Ideal.subset_span (Set.mem_insert _ _)) hb hm
  exact ⟨ht.1, close_close _ _, ht.2.2.1,
    hc.trans (gammaIdeal_le_frobeniusPreimageIdeal _ _),
    fun _ hz => ((mem_gammaIdeal hb.regular).mp (hc hz)).2.2⟩

end Algebra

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

local instance existenceNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit

local instance existenceComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

variable [PeriodPair c]

section Receiving

/-- On every receiving test the untwisted generator has Frobenius [p]q. -/
private theorem test_frobenius (T : QTest b) :
    DeltaRing.frobenius p.val T.U.right.obj.carrier (T.U.hom.hom.toRingHom ξ₀) =
      qInteger (T.U.hom.hom.toRingHom (b).q) p.val := by
  refine (T.U.hom.hom.map_frobenius _).symm.trans
    ((congrArg T.U.hom.hom.toRingHom ?_).trans
      (map_qInteger T.U.hom.hom.toRingHom (b).q p.val))
  change DeltaRing.frobenius p.val W _ = _
  rw [frobenius_wittVector]
  exact (period_qInteger p.val c.C c.ε c.roots).symm

private theorem test_xi (T : QTest b) : T.U.hom.hom.toRingHom ξ₀ ∈ T.J := by
  rw [← period_xi_eq c]
  exact T.over (Ideal.mem_span_singleton_self _)

/-- Intermediate step for BS Lemma 16.10(2), p. 110. For any receiving test, with no
separation or torsion condition on its residue, the full Frobenius preimage
of the prism ideal is an admissible closed ideal for the completed fraction
adjunction of Complete I.3.5.3.1. Boundedness gives the two completeness
assertions. -/
theorem receiving_target (T : QTest b) :
    IsTarget p.val (T.U.hom.hom.toRingHom (b).q) (T.U.hom.hom.toRingHom ξ₀)
      (frobeniusPreimageIdeal p.val (T.U.hom.hom.toRingHom (b).q)) := by
  let o : T.U.right.obj.prism.Orientation := ⟨_, T.pair.prismIdeal⟩
  have hc := Masullo.ADIV.PrimeComparison.boundedPrism_complete
    T.U.right.obj.prism T.U.right.property o
  rw [T.pair.prismIdeal, ← Ideal.span_union, Set.singleton_union] at hc
  have hr := Masullo.ADIV.PrimeComparison.boundedPrism_residue_complete
    T.U.right.obj.prism T.U.right.property o
  exact ⟨complete_of_frobenius (test_frobenius c T) hc,
    preimage_close (test_frobenius c T) _ T.pair.prismIdeal hr.toIsHausdorff,
    T.pair.regular, le_rfl, fun _ hx => TaylorCrystal.Relative.gamma_preimage T.pair.delta_q hx⟩

/-- The residue of any receiving test is derived p-complete. It can have
p-torsion and can fail to be classically separated. -/
theorem receiving_residue_complete (T : QTest b) :
    IsDerivedComplete (Ideal.span {(p.val : T.U.right.obj.carrier)})
      (T.U.right.obj.carrier ⧸ T.J) := by
  have he := T.pair.idealComplete.quotient_range T.pair.ringComplete T.J.subtype
  rw [Submodule.range_subtype] at he
  exact he.of_le ((Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.subset_span (Set.mem_insert _ _)))

end Receiving

section Polynomial

variable (D : Chart) {T : Type} [CommRing T]

local notation "q₀" => algebraMap S P[D] Polynomial.X

private theorem poly_ext {f g : P[D] →+* T} (hq : f q₀ = g q₀)
    (hx : ∀ j, f (MvPolynomial.X j) = g (MvPolynomial.X j)) : f = g :=
  MvPolynomial.ringHom_ext' (Polynomial.ringHom_ext' (Subsingleton.elim _ _) hq) hx

private theorem poly_closure :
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

private theorem poly_delta [DeltaRing p.val T] (f : P[D] →+* T)
    (hq : delta p.val (f q₀) = 0) (hx : ∀ j, delta p.val (f (MvPolynomial.X j)) = 0) :
    letI := D.setup.toAmbient.deltaRing p
    IsDeltaMap p.val f := by
  let := D.setup.toAmbient.deltaRing p
  have hzero (z : P[D]) (hz : D.setup.lambda.adams p.val z = z ^ p.val) :
      delta p.val z = 0 := by
    rw [← (D.setup.toAmbient.prime_regular p).left.mul_left_eq_zero_iff,
      ← DeltaRing.frobenius_sub_pow, D.setup.toAmbient.frobenius_deltaRing, hz, sub_self]
  apply isDeltaMap_of_closure_eq_top (poly_closure D)
  rintro z (rfl | ⟨j, rfl⟩)
  · rw [hzero _ (D.setup.adams_q _ p.property.ne_zero), map_zero, hq]
  · rw [hzero _ (D.pres.toric p j), map_zero, hx j]

private theorem poly_h {a : W →+* T} {f : P[D] →+* T} (hq : f q₀ = a (b).q) :
    f (algebraMap S P[D] h) = a μ₀ := by
  change f (algebraMap S P[D] (Polynomial.X - 1)) = a ((WittVector.teichmuller p.val c.ε : W) - 1)
  rw [map_sub, map_one, map_sub, map_one, hq, map_sub, map_one]
  rfl

private theorem period_q : periodPolynomial c D q₀ = ι(D) (b).q := by
  have hh : periodPolynomial c D (algebraMap S P[D] (Polynomial.X - 1)) =
      ι(D) ((WittVector.teichmuller p.val c.ε : W) - 1) :=
    (period_scalars p c.C c.ε D.setup c.roots).2.2.2
  rw [map_sub, map_one, map_sub, map_one, map_sub, map_one] at hh
  exact sub_left_inj.mp hh

private theorem period_equation (s : D.setup.indices) :
    periodPolynomial c D (D.setup.x s) ∈ periodIdeal c D := by
  have hs : D.setup.x s ∈ D.setup.toPresentation.J := by
    rw [Presentation.J, ← D.setup.generates]
    exact Ideal.subset_span (Set.mem_range_self s)
  exact period_carries p c.C c.ε D.setup c.roots D.equations.finite (Ideal.mem_sup_left hs)

end Polynomial

section Chart

attribute [local instance] periodBlockDelta

variable (D : Chart)
local notation "q₀" => algebraMap S P[D] Polynomial.X

section Map

variable {T : Type} [CommRing T] [DeltaRing p.val T]

/-- The completed fraction adjunction in the coordinates of a chart, for
any admissible closed ideal. -/
private theorem chart_ring (a : W →+* T) (ha : IsDeltaMap p.val a) (K : Ideal T)
    (ht : IsTarget p.val (a (b).q) (a ξ₀) K) (z : P[D] →+* T) (hq : z q₀ = a (b).q)
    (hx : ∀ j, delta p.val (z (MvPolynomial.X j)) = 0) (hξ : a ξ₀ ∈ K)
    (he : ∀ s, z (D.setup.x s) ∈ K) :
    ∃! f : E(D) →+* T, IsDeltaMap p.val f ∧ f.comp ι(D) = a ∧
      f.comp (periodPolynomial c D) = z ∧ periodIdeal c D ≤ K.comap f := by
  have ha' : @IsDeltaMap p.val W _ _ _ (periodDeltaRing p.val c.C) _ a := by
    rw [period_delta_eq c]
    exact ha
  have hq0 : delta p.val (a (b).q) = 0 :=
    (ha.map_delta _).symm.trans ((congrArg a (b).pair.delta_q).trans (map_zero a))
  exact period_presentation_universal p c.C c.ε D.setup c.roots D.equations.finite a z K ht ha'
    (poly_delta D z (hq.symm ▸ hq0) hx) (poly_h c D hq) hξ he

private theorem period_target_block :
    IsTarget p.val (ι(D) (b).q) (ι(D) ξ₀) (periodIdeal c D) :=
  period_qPD p c.C c.ε D.setup c.roots D.equations.finite

private theorem period_bound :
    DivisionBound (Ideal.span {(p.val : E(D)), ι(D) ξ₀}) (qInteger (ι(D) (b).q) p.val) := by
  rw [← periodBlock_qInteger c D, ← (periodBlock_scalar_delta c D).map_frobenius]
  refine denominator_bound p D.setup ξ₀ (periodPadicBase p.val c.C c.ε c.roots)
    (padicBase_flat p c.C c.ε c.roots) ?_ _ (natCast_dvd_frobenius_sub_pow ξ₀)
  exact ⟨_, (periodPadicBase_X p.val c.C c.ε c.roots).trans (xi_spec p.val c.C c.ε c.roots).symm⟩

/-- Intermediate step for Complete Theorem I.3.5.3.1, p. 102, and BS Lemma
16.10(2), p. 110. Suppose a δ-map out of the period block sends ξ and the
equations into a γ-stable ideal J. Modulo p every element of the period
ideal is then represented by one which lands in J. Here J need not be closed. -/
theorem periodIdeal_approx (f : E(D) →+* T) (hf : IsDeltaMap p.val f) {J : Ideal T}
    (hr : IsRegular (qInteger (f (ι(D) (b).q)) p.val))
    (hJ : ∀ z ∈ J, gamma p.val (f (ι(D) (b).q)) z ∈ J) (hξ : f (ι(D) ξ₀) ∈ J)
    (he : ∀ s, f (periodPolynomial c D (D.setup.x s)) ∈ J) {x : E(D)}
    (hx : x ∈ periodIdeal c D) :
    ∃ a z, x = a + (p.val : E(D)) * z ∧ a ∈ periodIdeal c D ∧ f a ∈ J := by
  let I := Ideal.span {(p.val : E(D)), ι(D) ξ₀}
  let M := periodIdeal c D ⊓ J.comap f
  have ht := period_target_block c D
  have hK := target_restrict ht (period_bound c D) f hf hr hJ
  have hM : close I M ≤ periodIdeal c D :=
    (iInf_mono fun n => sup_le_sup_right inf_le_left (I ^ n)).trans ht.2.1.le
  have hξM : ι(D) ξ₀ ∈ M := ⟨periodIdeal_xi c D, hξ⟩
  -- By uniqueness for the original ideal, the map obtained for the closure is the identity.
  obtain ⟨g, ⟨gd, ga, gz, gK⟩, _⟩ := chart_ring c D ι(D) (periodBlock_scalar_delta c D) _ hK
    (periodPolynomial c D) (period_q c D) (periodPolynomial_delta_X c D) (le_close _ _ hξM)
    (fun s => le_close _ _ ⟨period_equation c D s, he s⟩)
  have hg : g = RingHom.id E(D) :=
    (chart_ring c D ι(D) (periodBlock_scalar_delta c D) _ ht
      (periodPolynomial c D) (period_q c D) (periodPolynomial_delta_X c D) (periodIdeal_xi c D)
      (period_equation c D)).unique ⟨gd, ga, gz, gK.trans (Ideal.comap_mono hM)⟩
      ⟨isDeltaMap_id _ _, RingHom.id_comp _, RingHom.id_comp _, le_rfl⟩
  have hx' : x ∈ close I M := by
    have h := gK hx
    rwa [hg] at h
  obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.mp (Ideal.mem_iInf.mp hx' 1)
  rw [pow_one] at hw
  obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp hw
  have hmv := M.add_mem hm (M.mul_mem_left v hξM)
  exact ⟨m + v * ι(D) ξ₀, u, by ring, hmv.1, hmv.2⟩

end Map

end Chart

section Pointed

attribute [local instance] periodBlockDelta

variable {R : Type} [CommRing R] [Algebra S R] {l : ℕ} {V : ToricPresentation l R}
    (q : Equations V) (A : SmoothZ) (φ : red(R) ≃+* A.obj) (m : SimplexCategory)

local notation "Dₘ" => Functor.obj (cech q) m
local notation "test" => periodTest c q A φ m
local notation "lifts" => blockLifts c q A φ m
local notation "Pts" => Functor.Elements (Functor.obj (qPoints b) (op A))
local notation "pt(" X ")" => qPointHom (QBase.period c) (R := A) (E := Functor.Elements.obj X) (Functor.Elements.val X)

/-- Before completion, the coordinates and the coefficients give every
element of the point. -/
private theorem ordinary_lift (t : (b).V ⊗[ℤ] A.obj)
    (B : Subring E(Dₘ)) (hB : ∀ w, ι(Dₘ) w ∈ B)
    (hX : ∀ j, (lifts).x 0 j ∈ B) :
    ∃ e ∈ B, Ideal.Quotient.mk (periodIdeal c Dₘ) e = pt(test)
      (AdicCompletion.of (Ideal.span {(p.val : (b).V ⊗[ℤ] A.obj)}) ((b).V ⊗[ℤ] A.obj) t) := by
  let i : (b).V ⊗[ℤ] A.obj →ₐ[(b).V] (qTarget b).obj A :=
    IsScalarTower.toAlgHom (b).V ((b).V ⊗[ℤ] A.obj)
      (AdicCompletion (Ideal.span {(p.val : (b).V ⊗[ℤ] A.obj)}) ((b).V ⊗[ℤ] A.obj))
  let g : (b).V ⊗[ℤ] A.obj →ₐ[(b).V] QTest.residue b (test).obj := (pt(test)).comp i
  obtain ⟨z, rfl⟩ := (present c q A φ).onto t
  change ∃ e ∈ B, Ideal.Quotient.mk (periodIdeal c Dₘ) e = g ((present c q A φ).π z)
  induction z using MvPolynomial.induction_on with
  | C v =>
    obtain ⟨w, rfl⟩ := (b).onto v
    refine ⟨ι(Dₘ) w, hB w, ?_⟩
    refine ((test).obj.scalar_reduce w).symm.trans ?_
    exact ((g.comp (present c q A φ).π).commutes _).symm
  | add x y hx hy =>
    obtain ⟨u, hu, hu'⟩ := hx
    obtain ⟨v, hv, hv'⟩ := hy
    refine ⟨u + v, B.add_mem hu hv, ?_⟩
    rw [map_add, hu', hv', map_add, map_add]
    rfl
  | mul_X x j hx =>
    obtain ⟨u, hu, hu'⟩ := hx
    let r : E(Dₘ) := (lifts).x 0 j
    refine ⟨u * r, B.mul_mem hu (hX j), ?_⟩
    rw [map_mul, hu', map_mul, map_mul]
    exact congrArg (g ((present c q A φ).π x) * ·) ((lifts).reduce 0 j)

/-- The point of an arbitrary test, composed with the inverse of the
universal point, is the map out of the period block required modulo J. -/
private theorem residue_map (X : Pts) (y : QLifts b A (present c q A φ) m X) :
    ∃ G : E(Dₘ) →+* X.obj.U.right.obj.carrier ⧸ X.obj.J,
      (∀ x s, Ideal.Quotient.mk (periodIdeal c Dₘ) x = pt(test) s → G x = pt(X) s) ∧
      (∀ w, G (ι(Dₘ) w) = Ideal.Quotient.mk X.obj.J (X.obj.U.hom.hom.toRingHom w)) ∧
      (∀ i j, G ((lifts).x i j) = Ideal.Quotient.mk X.obj.J (y.x i j)) ∧
      ∀ x ∈ periodIdeal c Dₘ, G x = 0 := by
  let e : (qTarget b).obj A ≃+* E(Dₘ) ⧸ periodIdeal c Dₘ :=
    RingEquiv.ofBijective (pt(test)).toRingHom (periodTest_residue c q A φ m)
  let G : E(Dₘ) →+* X.obj.U.right.obj.carrier ⧸ X.obj.J :=
    (pt(X)).toRingHom.comp (e.symm.toRingHom.comp (Ideal.Quotient.mk (periodIdeal c Dₘ)))
  have hG (x s) (h : Ideal.Quotient.mk (periodIdeal c Dₘ) x = pt(test) s) : G x = pt(X) s :=
    congrArg (pt(X)) (e.symm_apply_eq.mpr h)
  refine ⟨G, hG, fun w => ?_, fun i j => ?_, fun x hx => ?_⟩
  · refine (hG _ (algebraMap (b).V _ ((b).reduce w)) ?_).trans ?_
    · exact ((test).obj.scalar_reduce w).symm.trans ((pt(test)).commutes _).symm
    · exact ((pt(X)).commutes _).trans (X.obj.scalar_reduce w)
  · exact (hG _ _ ((lifts).reduce i j)).trans (y.reduce i j).symm
  · refine (hG x 0 ?_).trans (map_zero (pt(X)))
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr hx).trans (map_zero (pt(test))).symm

/-- A map with the given values on coordinates which is known only to
respect the Frobenius preimage already respects the original ideal and
point, on the full completed algebra. -/
private theorem residue_unique (X : Pts) (y : QLifts b A (present c q A φ) m X)
    (G : E(Dₘ) →+* X.obj.U.right.obj.carrier ⧸ X.obj.J)
    (hG : ∀ w, G (ι(Dₘ) w) = Ideal.Quotient.mk X.obj.J (X.obj.U.hom.hom.toRingHom w))
    (hX : ∀ i j, G ((lifts).x i j) = Ideal.Quotient.mk X.obj.J (y.x i j))
    (hH : ∀ x ∈ periodIdeal c Dₘ, G x = 0)
    (f : E(Dₘ) →+* X.obj.U.right.obj.carrier) (fd : IsDeltaMap p.val f)
    (fa : f.comp ι(Dₘ) = X.obj.U.hom.hom.toRingHom)
    (fx : ∀ i j, f ((lifts).x i j) = y.x i j)
    (fe : ∀ s, f (periodPolynomial c Dₘ ((Dₘ).setup.x s)) ∈ X.obj.J) :
    (Ideal.Quotient.mk X.obj.J).comp f = G := by
  have fa' (w) : f (ι(Dₘ) w) = X.obj.U.hom.hom.toRingHom w := RingHom.congr_fun fa w
  apply hom_ext_mod (receiving_residue_complete c X.obj)
  intro x
  obtain ⟨s, hs⟩ := (periodTest_residue c q A φ m).2 (Ideal.Quotient.mk (periodIdeal c Dₘ) x)
  obtain ⟨t, ht⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (I := Ideal.span {(p.val : (b).V ⊗[ℤ] A.obj)}) (Submodule.fg_span_singleton _) 1 s
  rw [pow_one, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.mem_span_singleton] at ht
  obtain ⟨s', hs'⟩ := ht
  obtain ⟨x', hx'⟩ := Ideal.Quotient.mk_surjective (I := periodIdeal c Dₘ) (pt(test) s')
  obtain ⟨e, he, he'⟩ := ordinary_lift c q A φ m t
    (RingHom.eqLocus ((Ideal.Quotient.mk X.obj.J).comp f) G)
    (fun w => (congrArg (Ideal.Quotient.mk X.obj.J) (fa' w)).trans (hG w).symm)
    (fun j => (congrArg (Ideal.Quotient.mk X.obj.J) (fx 0 j)).trans (hX 0 j).symm)
  have hr : x - (e + (p.val : E(Dₘ)) * x') ∈ periodIdeal c Dₘ := by
    apply Ideal.Quotient.eq.mp
    rw [map_add, map_mul, map_natCast, he', hx', ← hs, sub_eq_iff_eq_add'.mp hs']
    exact (map_add (pt(test)) _ _).trans (congrArg (_ + ·)
      ((map_mul (pt(test)) _ _).trans (congrArg (· * _) (map_natCast (pt(test)) p.val))))
  have hq : f (ι(Dₘ) (b).q) = X.obj.U.hom.hom.toRingHom (b).q := fa' _
  obtain ⟨a, z, ha, haH, haJ⟩ := periodIdeal_approx c Dₘ f fd (J := X.obj.J)
    (hq.symm ▸ X.obj.pair.regular) (hq.symm ▸ X.obj.pair.gamma_mem)
    ((fa' ξ₀).symm ▸ test_xi c X.obj) fe hr
  refine ⟨e + a, x' + z, ?_, ?_⟩
  · rw [sub_eq_iff_eq_add'.mp ha]
    ring
  · rw [map_add, map_add, hH a haH, show _ = G e from he]
    exact congrArg (G e + ·) (Ideal.Quotient.eq_zero_iff_mem.mpr haJ)

/-- Bundle a δ-map over the base which respects the q-PD ideals. -/
private def testArrow (T U : QTest b) (f : T.U.right.obj.carrier →+* U.U.right.obj.carrier)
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

private theorem testArrow_ext {T U : QTest b} {f g : T ⟶ U}
    (he : f.map.right.hom.toRingHom = g.map.right.hom.toRingHom) : f = g := by
  apply QTest.Hom.ext
  apply Under.UnderMorphism.ext
  apply ObjectProperty.hom_ext
  exact Prism.Hom.ext he

private theorem testArrow_over {T U : QTest b} (f : T ⟶ U) :
    f.map.right.hom.toRingHom.comp T.U.hom.hom.toRingHom = U.U.hom.hom.toRingHom :=
  (Prism.Hom.comp_toRingHom f.map.right.hom T.U.hom.hom).symm.trans
    (congrArg (fun g : (b).P ⟶ U.U.right => g.hom.toRingHom) (Under.w f.map))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102, BS Lemma 16.10(2), p. 110,
and Remark 16.16, pp. 112–113. The labelled period block with its toric
variables represents compatible δ-constant lifts on all pointed q-PD tests.
The point is an equation on the completed tensor. The receiving residue is
arbitrary, in particular p-torsion and failure of separation are allowed. -/
theorem periodTest_universal (X : Pts) (y : QLifts b A (present c q A φ) m X) :
    ∃! f : test ⟶ X, ∀ i j, f.hom.map.right.hom.toRingHom ((lifts).x i j) = y.x i j := by
  obtain ⟨G, hG, hs, hX, hH⟩ := residue_map c q A φ m X y
  let a := X.obj.U.hom.hom.toRingHom
  let z : P[Dₘ] →+* X.obj.U.right.obj.carrier := MvPolynomial.eval₂Hom
    (Polynomial.eval₂RingHom (Int.castRingHom _) (a (b).q))
    (fun k => y.x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
  have hq : z (algebraMap S P[Dₘ] Polynomial.X) = a (b).q :=
    (MvPolynomial.eval₂Hom_C _ _ Polynomial.X).trans (Polynomial.eval₂_X _ _)
  have hz (i j) : z (MvPolynomial.X (finProdFinEquiv (i,j))) = y.x i j := by
    refine (MvPolynomial.eval₂Hom_X' _ _ _).trans ?_
    rw [Equiv.symm_apply_apply]
  have hd (k) : delta p.val (z (MvPolynomial.X k)) = 0 := by
    obtain ⟨⟨i,j⟩, rfl⟩ := (finProdFinEquiv (m := m.len + 1) (n := l)).surjective k
    rw [hz]
    exact y.delta i j
  have hc : (Ideal.Quotient.mk X.obj.J).comp z = G.comp (periodPolynomial c Dₘ) := by
    apply poly_ext
    · exact (congrArg (Ideal.Quotient.mk X.obj.J) hq).trans
        ((hs (b).q).symm.trans (congrArg G (period_q c Dₘ)).symm)
    · intro k
      obtain ⟨⟨i,j⟩, rfl⟩ := (finProdFinEquiv (m := m.len + 1) (n := l)).surjective k
      exact (congrArg (Ideal.Quotient.mk X.obj.J) (hz i j)).trans (hX i j).symm
  have he (s) : z ((Dₘ).setup.x s) ∈ X.obj.J :=
    Ideal.Quotient.eq_zero_iff_mem.mp ((RingHom.congr_fun hc _).trans
      (hH _ (period_equation c Dₘ s)))
  obtain ⟨f, ⟨fd, fa, fz, _⟩, uniq⟩ := chart_ring c Dₘ a X.obj.U.hom.hom.isDeltaMap _
    (receiving_target c X.obj) z hq hd (X.obj.pair.frobenius (test_xi c X.obj))
    (fun s => X.obj.pair.frobenius (he s))
  have fx (i j) : f ((lifts).x i j) = y.x i j := (RingHom.congr_fun fz _).trans (hz i j)
  have hf := residue_unique c q A φ m X y G hs hX hH f fd fa fx
    (fun s => (RingHom.congr_fun fz _).symm ▸ he s)
  have hf' (x) : Ideal.Quotient.mk X.obj.J (f x) = G x := RingHom.congr_fun hf x
  let u : (test).obj ⟶ X.obj := testArrow c _ _ f fd fa
    (fun x hx => Ideal.mem_comap.mpr
      (Ideal.Quotient.eq_zero_iff_mem.mp ((hf' x).trans (hH x hx))))
  have hu : ((qPoints b).obj (op A)).map u (test).val = X.val := by
    change (_ : (qTarget b).obj A ⟶ (QTest.residues b).obj X.obj) = _
    apply ConcreteCategory.hom_ext
    intro s
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (I := periodIdeal c Dₘ) (pt(test) s)
    change QTest.modJ b u (pt(test) s) = pt(X) s
    rw [← hx]
    exact (QTest.modJ_mk b u x).trans ((hf' x).trans (hG x s hx))
  refine ⟨⟨u, hu⟩, fx, fun g hg => Functor.Elements.Hom.ext (testArrow_ext c ?_)⟩
  refine uniq _ ⟨g.hom.map.right.hom.isDeltaMap, testArrow_over c g.hom, ?_,
    g.hom.ideal_le.trans (Ideal.comap_mono X.obj.pair.frobenius)⟩
  apply poly_ext
  · refine Eq.trans ?_ hq.symm
    exact (congrArg g.hom.map.right.hom.toRingHom (period_q c Dₘ)).trans
      (RingHom.congr_fun (testArrow_over c g.hom) (b).q)
  · intro k
    obtain ⟨⟨i,j⟩, rfl⟩ := (finProdFinEquiv (m := m.len + 1) (n := l)).surjective k
    exact (hg i j).trans (hz i j).symm

end Pointed

section Existence

variable {R : Type} [CommRing R] [Algebra S R] {l : ℕ} {V : ToricPresentation l R}
    (q : Equations V) (A : SmoothZ) (φ : red(R) ≃+* A.obj) (m : SimplexCategory)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102, and BS Remark 16.16,
pp. 112–113. The completed period block is itself the small q-PD envelope
of the labelled presentation, in every simplicial degree. -/
@[expose] def periodEnvelope : SmallEnvelope b A (present c q A φ) m :=
  ⟨periodTest c q A φ m, periodTest_residue c q A φ m, blockLifts c q A φ m,
    periodTest_universal c q A φ m⟩

/-- Paper: BS Remark 16.16, p. 113. The whole family for a labelled period
presentation, with the actual toric variables as distinguished lifts. -/
@[expose, instance_reducible] def periodEnvelopes : SmallEnvelopes b A (present c q A φ) where
  env := periodEnvelope c q A φ

/-- Paper: BS Lemma 16.10(2), p. 110. Existence in degree zero for the
actual period base and toric presentation. -/
theorem nonempty_smallEnvelope_zero :
    Nonempty (SmallEnvelope b A (present c q A φ) ⟨0⟩) :=
  ⟨periodEnvelope c q A φ ⟨0⟩⟩

end Existence

end Masullo.Foundations.PrismaticSite
