module

public import Masullo.Foundations.PrismaticSite.QCrystalline
public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope
import TauCeti.RingTheory.AdicCompletion.Pi

/-!
# The period base and the local fraction adjunction

Complete I.3.5.3.1, pp. 101–102, and BS Lemma 16.10, p. 110.
The two constructions of the coefficient map use the same Witt Frobenius.
The completed adjunction below is for maps of pairs over a fixed base map.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Masullo.ADII Masullo.ADII.Scholze
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)

local instance periodNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit

local instance periodComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The structure map on the BS
base is the very power series specialization used in the period tensors. -/
theorem period_structure :
    (QBase.period c).ι.hom.toRingHom = periodPadicBase p.val c.C c.ε c.roots :=
  periodPadicBase_unique p.val c.C c.ε c.roots _ (QBase.period c).parameter

/-- Paper: BS Notation 17.1, p. 117. The period specialization is flat. -/
theorem period_flat : (periodPadicBase p.val c.C c.ε c.roots).Flat :=
  PeriodEnvelope.padicBase_flat p c.C c.ε c.roots

/-- Flatness for the actual structure arrow of the site. -/
theorem period_structure_flat : (QBase.period c).ι.hom.toRingHom.Flat := by
  rw [period_structure]
  exact period_flat c

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The q-PD generator, before
the Frobenius twist, is the quotient used in the completion ideal. -/
theorem period_xi_eq : c.ξ = xi p.val c.C c.ε c.roots :=
  (WittVector.frobeniusEquiv p.val (PreTilt (valuationRing c.C) p.val)).symm_apply_eq.mpr
    (period_qInteger p.val c.C c.ε c.roots)

/-- The δ-structure used in the completed tensor agrees with the Witt
structure on the site, by p-regularity and the Frobenius formula. -/
theorem period_delta_eq :
    periodDeltaRing p.val c.C = (inferInstance : DeltaRing p.val W) := by
  apply DeltaRing.ext_of_frobenius (period_p_regular p.val c.C)
  intro x
  rw [period_frobenius, frobenius_wittVector]
  exact congrFun (WittVector.frobeniusEquiv_apply _ _) x

/-- Paper: BMS1 Definition 9.1, p. 69. The factor controlling change of
décalage under Frobenius on the period base is the q-integer. -/
theorem period_phi_mu :
    WittVector.frobenius (mu p.val c.C c.ε) =
      QCrys.qInteger (WittVector.teichmuller p.val c.ε : W) p.val * mu p.val c.C c.ε := by
  let e := WittVector.frobeniusEquiv p.val (PreTilt (valuationRing c.C) p.val)
  have h := congrArg e (xi_spec p.val c.C c.ε c.roots)
  rw [map_mul, RingEquiv.apply_symm_apply] at h
  rw [period_qInteger p.val c.C c.ε c.roots]
  exact h.symm

/-- The décalage parameter is regular. The primitive root condition
rules out the specialization ε = 1. -/
theorem periodMu_regular : IsRegular (mu p.val c.C c.ε) := by
  have hv : (NormedField.valuation (K := c.C)).Integers (valuationRing c.C) :=
    Valuation.integer.integers (NormedField.valuation (K := c.C))
  have : IsDomain (PreTilt (valuationRing c.C) p.val) := PreTilt.isDomain c.C _ _ hv p.val
  apply isRegular_iff_ne_zero.mpr
  intro h
  have he := congrArg (fun w : W => w.coeff 0) (sub_eq_zero.mp h)
  simp only [WittVector.one_coeff_zero] at he
  have hε : c.ε = 1 := he
  exact c.roots.2 (by rw [hε, map_one, map_one])

/-- The base is simultaneously a q-PD test and an admissible
coefficient target for the classical adjunction. -/
theorem periodPair_target :
    IsQPD (QBase.period c).P (QBase.period c).q (QBase.period c).H ∧
    PeriodEnvelope.IsTarget p.val (WittVector.teichmuller p.val c.ε : W)
      (xi p.val c.C c.ε c.roots) (Ideal.span {xi p.val c.C c.ε c.roots}) := by
  refine ⟨(QBase.period c).pair, ?_⟩
  have ht := PeriodEnvelope.period_target p c.C c.ε c.roots
  exact Eq.mp (congrArg (fun δ : DeltaRing p.val W =>
    @PeriodEnvelope.IsTarget W _ p.val _ δ (WittVector.teichmuller p.val c.ε)
      (xi p.val c.C c.ε c.roots) (Ideal.span {xi p.val c.C c.ε c.roots})) (period_delta_eq c)) ht

section SiteTarget
open DeltaRing PeriodEnvelope

private theorem test_closed {T : Type} [CommRing T] (n : ℕ) (K : Ideal T) (x : T)
    (hx : x ∈ K) (h : IsHausdorff (Ideal.span {(n : T ⧸ K)}) (T ⧸ K)) :
    close (Ideal.span {(n : T), x}) K = K := by
  refine le_antisymm (fun z hz => Ideal.Quotient.eq_zero_iff_mem.mp ?_) (le_close _ _)
  apply IsHausdorff.eq_zero_of_forall_pow_dvd (n : T ⧸ K)
  intro m
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (Ideal.mem_iInf.mp hz m)
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add,
    ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  have hm : Ideal.map (Ideal.Quotient.mk K) (Ideal.span {(n : T), x}) =
      Ideal.span {(n : T ⧸ K)} := by
    rw [Ideal.map_span, Set.image_pair, map_natCast, Ideal.Quotient.eq_zero_iff_mem.mpr hx,
      Set.pair_comm, Ideal.span_insert_zero]
  rw [← hm, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hb

private theorem test_complete {T : Type} [CommRing T] [DeltaRing p.val T] (x d : T)
    (hd : DeltaRing.frobenius p.val T x = d)
    (hc : TauCeti.IsDerivedComplete (Ideal.span {(p.val : T), d}) T)
    (hh : IsHausdorff (Ideal.span {(p.val : T), d}) T) :
    IsAdicComplete (Ideal.span {(p.val : T), x}) T := by
  let I := Ideal.span {(p.val : T), d}
  let J := Ideal.span {(p.val : T), x}
  have : IsAdicComplete I T :=
    (TauCeti.isAdicComplete_iff_isDerivedComplete_and_isHausdorff
      (Submodule.fg_span ((Set.finite_singleton _).insert _))).mpr ⟨hc, hh⟩
  rw [DeltaRing.frobenius_apply] at hd
  have hp : (p.val : T) ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hji : J ≤ I.radical := by
    rw [show J = Ideal.span {(p.val : T), x} from rfl, Ideal.span_le, Set.pair_subset_iff]
    refine ⟨Ideal.le_radical hp, p.val, ?_⟩
    rw [eq_sub_of_add_eq hd]
    exact I.sub_mem (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) (I.mul_mem_right _ hp)
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hji
    (Submodule.fg_span ((Set.finite_singleton _).insert _))
  refine IsAdicComplete.of_pow_le_of_pow_le (I := I) hm ((pow_one I).le.trans ?_)
  rw [show I = Ideal.span {(p.val : T), d} from rfl, Ideal.span_le, Set.pair_subset_iff]
  have hp' : (p.val : T) ∈ J := Ideal.subset_span (Set.mem_insert _ _)
  refine ⟨hp', ?_⟩
  rw [← hd]
  have hx : x ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  exact J.add_mem (J.pow_mem_of_mem hx _ p.property.pos) (J.mul_mem_right _ hp')

/-- Paper: BS Lemma 16.10, p. 110. A test on the period site is a
target of the completed Part I adjunction when the test is separated
for (p,[p]q) and its residue is p-adically separated. The comparison
of the two adic topologies uses φ(ξ) = [p]q. -/
theorem siteTarget (T : QTest (.period c))
    (hh : IsHausdorff (Ideal.span {(p.val : T.U.right.obj.carrier),
      QCrys.qInteger (T.U.hom.hom.toRingHom (QBase.period c).q) p.val}) T.U.right.obj.carrier)
    (hr : IsHausdorff (Ideal.span {(p.val : T.U.right.obj.carrier ⧸ T.J)})
      (T.U.right.obj.carrier ⧸ T.J)) :
    IsTarget p.val (T.U.hom.hom.toRingHom (QBase.period c).q)
      (T.U.hom.hom.toRingHom (xi p.val c.C c.ε c.roots)) T.J := by
  have hx : T.U.hom.hom.toRingHom (xi p.val c.C c.ε c.roots) ∈ T.J := by
    rw [← period_xi_eq]
    exact T.over (Ideal.mem_span_singleton_self _)
  refine ⟨test_complete (p := p) _ _ ?_ T.pair.ringComplete hh, test_closed _ _ _ hx hr,
    T.pair.regular, T.pair.frobenius, T.pair.gamma_mem⟩
  refine (T.U.hom.hom.map_frobenius _).symm.trans
    ((congrArg T.U.hom.hom.toRingHom ?_).trans
      (QCrys.map_qInteger T.U.hom.hom.toRingHom (QBase.period c).q p.val))
  change DeltaRing.frobenius p.val W _ = _
  rw [frobenius_wittVector]
  exact (period_qInteger p.val c.C c.ε c.roots).symm

end SiteTarget

section Pairs

open DeltaRing PeriodEnvelope

variable {A B D T : Type*} [CommRing A] [CommRing B] [CommRing D] [CommRing T]
  {r : ℕ} [DeltaRing r B] [DeltaRing r D] [DeltaRing r T]

/-- δ-maps carrying the indicated ideal into the target ideal, over a
fixed coefficient map. Continuity for the extended base ideals is automatic. -/
@[expose] def pairMaps (r : ℕ) [DeltaRing r B] [DeltaRing r T]
    (l : A →+* B) (J : Ideal B) (a : A →+* T) (K : Ideal T) : Set (B →+* T) :=
  {f | IsDeltaMap r f ∧ f.comp l = a ∧ J ≤ K.comap f}

variable {l : A →+* B} {l' : A →+* D} {J : Ideal B} {J' : Ideal D}
  {a : A →+* T} {K : Ideal T} {i : B →+* D}

/-- Restrict along the map from the ambient pair to the envelope. -/
@[expose] def restrictPair (hi : IsDeltaMap r i) (hl : i.comp l = l')
    (hj : J ≤ J'.comap i) (f : pairMaps r l' J' a K) : pairMaps r l J a K :=
  ⟨f.val.comp i, f.property.1.comp hi,
    by rw [RingHom.comp_assoc, hl, f.property.2.1], fun _ hx => f.property.2.2 (hj hx)⟩

private theorem restrict_bijective (hi : IsDeltaMap r i) (hl : i.comp l = l')
    (hj : J ≤ J'.comap i)
    (h : ∀ b ∈ pairMaps r l J a K, ∃! f : D →+* T,
      IsDeltaMap r f ∧ f.comp i = b ∧ J' ≤ K.comap f) :
    Function.Bijective (restrictPair (a := a) (K := K) hi hl hj) := by
  constructor
  · intro f g e
    apply Subtype.ext
    exact (h _ (restrictPair hi hl hj g).property).unique
      ⟨f.property.1, congrArg Subtype.val e, f.property.2.2⟩
      ⟨g.property.1, rfl, g.property.2.2⟩
  · intro b
    obtain ⟨f, ⟨hf, he, hk⟩, _⟩ := h _ b.property
    exact ⟨⟨f, hf, by rw [← hl, ← RingHom.comp_assoc, he, b.property.2.1], hk⟩, Subtype.ext he⟩

end Pairs

section Period

open DeltaRing PeriodEnvelope
attribute [local instance] periodDeltaRing

variable {P R : Type} [CommRing P] [CommRing R] [Algebra (Polynomial ℤ) P]
  [Algebra (Polynomial ℤ) R] (V : Setup P R)

local notation "P₀" => CommAlgCat.of P P
local notation "E" => CommAlgCat.of P (V.E p)
local notation "β" => periodPadicBase p.val c.C c.ε c.roots
local notation "ξ" => xi p.val c.C c.ε c.roots
local notation "uε" => (WittVector.teichmuller p.val c.ε : W)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. For the actual period
fraction algebra on a finite setup, restriction to the completed ambient
tensor induces a bijection on maps of pairs. This is the local adjunction
of BS Lemma 16.10(2) for the classically complete, closed targets of Part I. -/
theorem fraction_universal (hfin : V.indices.Finite)
    {T : Type*} [CommRing T] [DeltaRing p.val T] (a : W →+* T) (K : Ideal T)
    (ht : IsTarget p.val (a uε) (a ξ) K) :
    letI := DeltaRing.qDeRham p.val
    letI := V.toAmbient.deltaRing p
    letI := primeCompletionDelta p P₀
    letI := primeCompletionDelta p E
    letI := (β).toAlgebra
    letI := (ambientBase p P).toAlgebra
    letI := (factorBase p V).toAlgebra
    letI := tensorDelta (PowerSeries ℤ_[p.val]) p.val ξ (primeCompletion p P₀)
      (periodPadicBase_isDeltaMap p.val c.C c.ε c.roots) (ambientBase_delta p V.toAmbient)
    letI := tensorDelta (PowerSeries ℤ_[p.val]) p.val ξ (primeCompletion p E)
      (periodPadicBase_isDeltaMap p.val c.C c.ε c.roots) (factorBase_delta p V)
    let hu := period_ambient p c.C c.ε V c.roots hfin
    Function.Bijective (restrictPair (a := a) (K := K) hu.1 hu.2.1 hu.2.2.2) := by
  let := DeltaRing.qDeRham p.val
  let := V.toAmbient.deltaRing p
  let := primeCompletionDelta p P₀
  let := primeCompletionDelta p E
  let := (β).toAlgebra
  let := (ambientBase p P).toAlgebra
  let := (factorBase p V).toAlgebra
  let := tensorDelta (PowerSeries ℤ_[p.val]) p.val ξ (primeCompletion p P₀)
    (periodPadicBase_isDeltaMap p.val c.C c.ε c.roots) (ambientBase_delta p V.toAmbient)
  let := tensorDelta (PowerSeries ℤ_[p.val]) p.val ξ (primeCompletion p E)
    (periodPadicBase_isDeltaMap p.val c.C c.ε c.roots) (factorBase_delta p V)
  intro hu
  refine restrict_bijective hu.1 hu.2.1 hu.2.2.2 ?_
  intro b hb
  refine period_completed_universal p c.C c.ε V c.roots hfin K b hb.1 hb.2.2 ?_
  rw [← hb.2.1] at ht
  exact ht

end Period

end Masullo.Foundations.PrismaticSite
