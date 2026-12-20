module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.JetsExact
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Coproduct
import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_Diagonal_Imports

/-! # The ordinary diagonal on a triple of completed frames

Complete, I.3.5.7.3, p. 113. Work with a bounded evaluation on the
ordinary diagonal and compare using uniqueness on the double envelope.
-/

noncomputable section
namespace Masullo.ADII.Scholze.PComplete
open TauCeti MixedTest MixedFrameJets
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime]

local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

private theorem pow_mem (T : PDTest p) {z : T.B} (hz : z ∈ T.J) :
    z ^ p ∈ I(T) := by
  have hp : (p : T.B) ∈ I(T) := Ideal.subset_span (Set.mem_insert ..)
  have hq : QCrys.qInteger T.q p ∈ I(T) := by
    let π := Ideal.Quotient.mk (I(T))
    have he : π T.q = 1 := by
      rw [← sub_eq_zero, ← map_one π, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [← Ideal.Quotient.eq_zero_iff_mem, QCrys.map_qInteger, he,
      QCrys.qInteger_one_left, ← map_natCast π]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  have he : DeltaRing.frobenius p T.B z ∈ I(T) :=
    (Ideal.span_singleton_le_iff_mem _).mpr hq
      (Ideal.mem_span_singleton.mpr (QCrys.mem_frobeniusPreimageIdeal.mp (T.pre hz)))
  rw [DeltaRing.frobenius_apply] at he
  exact (Submodule.add_mem_iff_left _ (Ideal.mul_mem_right _ _ hp)).mp he

/-- Changing the distinguished parameter inside the same PD ideal preserves
completeness and closedness. The two parameters need not agree. -/
public theorem complete_over {B : Type} [CommRing B] (T : PDTest p) (e : B ≃+* T.B)
    (J : Ideal B) (he : J = T.J.comap e.toRingHom) {h : B} (hh : h ∈ J) :
    IsAdicComplete (Ideal.span {(p : B),h}) B ∧
      (⨅ n : ℕ, J ⊔ Ideal.span {(p : B),h} ^ n) = J := by
  let K := Ideal.span {(p : B),h}
  have hK : (K.map e.toRingHom) ^ (1+p) ≤ I(T) := by
    unfold K
    rw [Ideal.map_span,Set.image_pair,map_natCast]
    refine (Ideal.span_pair_pow_add_le_span_pow_pair _ _ 1 p).trans ?_
    rw [pow_one,Ideal.span_le,Set.pair_subset_iff]
    exact ⟨Ideal.subset_span (Set.mem_insert ..), pow_mem T (show h ∈ T.J.comap e.toRingHom from he ▸ hh)⟩
  refine ⟨?_,le_antisymm ?_ (le_iInf fun _ => le_sup_left)⟩
  · have := T.complete
    apply (IsAdicComplete.congr_ringEquiv K e).mp
    have hfg : (K.map e.toRingHom).FG :=
      Ideal.FG.map (Submodule.fg_span (Set.toFinite {(p : B),h})) _
    have := IsAdicComplete.of_fg_le (M := T.B) hfg.pow hK
    exact IsAdicComplete.of_pow (I := K.map e.toRingHom) (by omega : 1+p ≠ 0)
  intro x hx
  rw [he,Ideal.mem_comap,← T.closed]
  apply Ideal.mem_iInf.mpr
  intro n
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (Ideal.mem_iInf.mp hx ((1+p)*n))
  rw [map_add]
  refine Submodule.mem_sup.mpr ⟨_,show y ∈ T.J.comap e.toRingHom from he ▸ hy,_,?_,rfl⟩
  have hm := Ideal.mem_map_of_mem e.toRingHom hz
  rw [Ideal.map_pow,pow_mul] at hm
  exact Ideal.pow_right_mono hK _ hm

section Diagonal

variable {R : Type} [CommRing R] {d e k m : ℕ} {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
local notation "S" => Polynomial ℤ
local notation "Ah" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "pI(" B ")" => Ideal.span {(p : B)}
local notation "Rp" => AdicCompletion (pI(R)) R
local notation "rat" => Localization.Away (p : Rp)
local notation "L" => AdjoinRoot ((Polynomial.X : Polynomial Rp) ^ m)
local notation "K" => AdjoinRoot ((Polynomial.X : Polynomial rat) ^ m)
local notation "ι" => diagonalInclusion p R m
local notation "Q" => algebraMap S Ah Polynomial.X

/-- The integral truncation is a complete Noetherian lattice. -/
public theorem lattice_complete (F : ZFrame d R) :
    IsNoetherianRing L ∧ IsAdicComplete (pI(L)) L := by
  let : Algebra (MvPolynomial (Fin d) ℤ) R := F.x.toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) ℤ) R := F.etale
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin d) ℤ) R
  have : IsNoetherianRing Rp :=
    (completion_noetherian _ (pI(R)) inferInstance (Submodule.fg_span_singleton _)).1
  have := MixedTest.complete_p p R
  have : Module.Finite Rp L := (Polynomial.monic_X_pow (R := Rp) m).finite_quotient
  have hc : IsAdicComplete ((pI(Rp)).map (algebraMap Rp L)) L :=
    (IsAdicComplete.map_algebraMap_iff (pI(Rp)) L).mpr
      (IsAdicComplete.of_finite (pI(Rp)) L)
  rw [Ideal.map_span,Set.image_singleton,map_natCast] at hc
  exact ⟨inferInstance,hc⟩

private theorem inverted_p : IsUnit (p : K) := by
  have hp : IsUnit (p : rat) := by
    rw [← map_natCast (algebraMap Rp rat)]
    exact IsLocalization.Away.algebraMap_isUnit _
  rw [← map_natCast (AdjoinRoot.of ((Polynomial.X : Polynomial rat) ^ m))]
  exact hp.map _

/-- A single bounded evaluation of a triple into the ordinary diagonal
realizes the prescribed integral specialization on all three legs. -/
public theorem joint_diagonal (E : MixedTriple F G H p) (r : Ah →+* L)
    (hr : (r Q - 1) ^ m = 0) :
    ∃ g : E.test.B →+* K, g.comp E.left = (ι).comp r ∧ g.comp E.middle = (ι).comp r ∧
      g.comp E.right = (ι).comp r ∧ ∃ N : ℕ, ∀ z, ∃ y, (p : K) ^ N * g z = ι y := by
  obtain ⟨_,_⟩ := lattice_complete (p := p) (m := m) F
  obtain ⟨g,ha,hb,hc,hd⟩ := E.evaluate_nilpotent r hr
  have hp : IsUnit (ι (p : L)) := by rw [map_natCast]; exact inverted_p
  let t : Localization.Away (p : L) →+* K := IsLocalization.Away.lift _ hp
  have ht : t.comp (algebraMap L (Localization.Away (p : L))) = ι :=
    IsLocalization.Away.lift_comp _ hp
  refine ⟨t.comp g,?_,?_,?_,2*(m-1),fun z => ?_⟩
  · rw [RingHom.comp_assoc,ha,← RingHom.comp_assoc,ht]
  · rw [RingHom.comp_assoc,hb,← RingHom.comp_assoc,ht]
  · rw [RingHom.comp_assoc,hc,← RingHom.comp_assoc,ht]
  obtain ⟨y,hy⟩ := hd z
  refine ⟨y,?_⟩
  rw [RingHom.comp_apply,← RingHom.congr_fun ht,RingHom.comp_apply,← hy,map_mul,map_pow,map_natCast]

/-- Equality on the two formal legs suffices for bounded evaluations with
nilpotent parameter, even if the denominator bounds are different. -/
public theorem diagonal_ext (A : MixedTest F G p) (f g : A.test.B →+* K)
    (ha : f.comp A.left = g.comp A.left) (hb : f.comp A.right = g.comp A.right)
    (hn : IsNilpotent (f A.test.q - 1))
    (hf : ∃ N : ℕ, ∀ z, ∃ y, (p : K) ^ N * f z = ι y)
    (hg : ∃ N : ℕ, ∀ z, ∃ y, (p : K) ^ N * g z = ι y) : f = g := by
  obtain ⟨_,_⟩ := lattice_complete (p := p) (m := m) F
  obtain ⟨N,hN⟩ := hf
  obtain ⟨M,hM⟩ := hg
  let := (ι).toAlgebra
  exact A.bounded_ext («L» := L) inverted_p
    (by rw [← A.endpoints.first]; exact RingHom.congr_fun ha _) hn
    (fun x => RingHom.congr_fun ha _) (fun x => RingHom.congr_fun hb _) hN hM

/-- Continuity yields a denominator bound after ordinary diagonal restriction. -/
public theorem evaluation_bound {n : ℕ} {d : Fin n → ℕ} {F : (i : Fin n) → ZFrame (d i) R}
    (E : Envelope p F) (hm : 1 ≤ m) :
    ∃ N : ℕ, ∀ z, ∃ y, (p : K) ^ N * toDiagonal p n R m (evaluate E 0 m hm z) = ι y := by
  obtain ⟨N,hN⟩ := (isContinuous_def E _).mp (evaluation_continuous E 0 m hm) 0
  refine ⟨N,fun z => ?_⟩
  obtain ⟨y,hy⟩ := hN ((p : E.test.B)^N * z) (Ideal.mul_mem_right _ _
    (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert ..)) _))
  rw [map_mul,map_pow,map_natCast] at hy
  rw [pow_zero,one_mul] at hy
  refine ⟨parameterMap (diagonalCoefficients p n R) (le_refl m) y,?_⟩
  rw [← map_natCast (toDiagonal p n R m),← map_pow,← map_mul,hy]
  exact RingHom.congr_fun (toDiagonal_lattice (p := p) (n := n) (R := R) m) y

end Diagonal

end Masullo.ADII.Scholze.PComplete
