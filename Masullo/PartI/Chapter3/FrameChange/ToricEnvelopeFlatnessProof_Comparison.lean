module

public import Masullo.Foundations.PrismaticSite.QCrystallineBase
import Masullo.PartI.Chapter3.FrameChange.ToricEnvelopeFlatnessProof_Comparison_Imports

/-!
# A flat q-PD comparison pair for a prescribed evaluation

Choose the intersection of the Frobenius preimage with the inverse image
of the receiving ideal. This gives a q-PD pair in which the prescribed
coordinates are admissible, and the evaluation is automatically a pair map.
-/

noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChEnvelope

open TauCeti DeltaRing Masullo.Foundations.PrismaticSite
open TensorProduct

section Ideals

variable {D E : Type} [CommRing D] [CommRing E] {K : Ideal D}

private theorem quotient_complete {J : Ideal E} {I : Ideal E}
    (he : IsDerivedComplete I E) (hj : IsDerivedComplete I J) :
    IsDerivedComplete I (E ⧸ J) := by
  have h := hj.quotient_range he J.subtype
  rwa [Submodule.range_subtype] at h

private theorem comap_complete {J : Ideal E} (g : D →+* E)
    (hd : IsDerivedComplete K D) (he : IsDerivedComplete (K.map g) (E ⧸ J)) :
    IsDerivedComplete K (J.comap g) := by
  let := g.toAlgebra
  have hh : IsDerivedComplete K (E ⧸ J) := IsDerivedComplete.of_map (S := E) he
  let f := (J.mkQ.restrictScalars D).comp (Algebra.linearMap D E)
  have hf : f.ker = J.comap g := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero J)
  exact hf ▸ hd.ker hh f

private theorem inf_complete {I J : Ideal D} (hd : IsDerivedComplete K D)
    (hi : IsDerivedComplete K I) (hj : IsDerivedComplete K J) :
    IsDerivedComplete K ↥(I ⊓ J) := by
  let f := J.mkQ.comp I.subtype
  let e : f.ker ≃ₗ[D] ↥(I ⊓ J) :=
    { toFun := fun x => ⟨x.val.val, x.val.property, (Submodule.Quotient.mk_eq_zero J).mp x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, (Submodule.Quotient.mk_eq_zero J).mpr x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (hi.ker (quotient_complete hd hj) f).of_linearEquiv e

variable {p : ℕ} [Fact p.Prime] [DeltaRing p D] [DeltaRing p E]

open scoped Pointwise in
private theorem preimage_complete (q : D) (hd : IsDerivedComplete K D) (hp : (p : D) ∈ K) :
    IsDerivedComplete K (QCrys.frobeniusPreimageIdeal p q) := by
  have hm : K.map (DeltaRing.frobenius p D) ≤ K := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    rw [Ideal.mem_comap, DeltaRing.frobenius_apply]
    exact K.add_mem (K.pow_mem_of_mem hz _ (Fact.out : p.Prime).pos) (K.mul_mem_right _ hp)
  have h := (hd.of_le hm).quotSMulTop (QCrys.qInteger q p)
  change IsDerivedComplete (K.map (DeltaRing.frobenius p D))
    (D ⧸ (QCrys.qInteger q p • (⊤ : Submodule D D))) at h
  rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top] at h
  have he : QCrys.frobeniusPreimageIdeal p q =
      (Ideal.span {QCrys.qInteger q p}).comap (DeltaRing.frobenius p D) := by
    ext x
    rw [QCrys.mem_frobeniusPreimageIdeal, Ideal.mem_comap, Ideal.mem_span_singleton]
  rw [he]
  exact comap_complete _ hd h

private theorem gamma_comap (q : D) (g : D →+* E) (hg : IsDeltaMap p g)
    (hr : IsRegular (QCrys.qInteger (g q) p)) {x : D}
    (hx : x ∈ QCrys.frobeniusPreimageIdeal p q) :
    g (QCrys.gamma p q x) = QCrys.gamma p (g q) (g x) := by
  apply Eq.symm
  apply QCrys.gamma_eq_of_mul_eq hr
  have h := congrArg g (QCrys.pAnalog_mul_gamma hx)
  rwa [map_mul, QCrys.map_qInteger, map_add, hg.map_delta, hg.map_frobenius] at h

end Ideals

section Pair

variable {A D E : Type} [CommRing A] [CommRing D] [CommRing E] [Algebra A D]
    {p : ℕ} [Fact p.Prime]
local notation "Q(" q ")" => QCrys.qInteger q p
local notation "K(" q ")" => Ideal.span {Nat.cast p, Q(q)}
local notation "H(" q ")" => Ideal.span {q - 1}
local notation "J(" q ")" => (Ideal.span {Nat.cast p} ⊔ H(q))
local notation "ι" => algebraMap A D

private theorem enlarge {I L : Ideal A} (h : I ≤ L)
    (hf : Module.Flat (A ⧸ I) ((A ⧸ I) ⊗[A] D)) :
    Module.Flat (A ⧸ L) ((A ⧸ L) ⊗[A] D) := by
  let := (Ideal.Quotient.factor h).toAlgebra
  have : IsScalarTower A (A ⧸ I) (A ⧸ L) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Module.Flat.of_linearEquiv
    (AlgebraTensorModule.cancelBaseChange A (A ⧸ I) (A ⧸ L) (A ⧸ L) D).symm

/-- Paper: BS Lemma 16.5(2), p. 107. For complete flatness, the
derived test modulo I suffices for every ideal containing a power of I.
The Tor groups vanish by the power filtration, and degree zero is flat by
scalar extension from that power. -/
public theorem completelyFlat_of_pow_le {I L : Ideal A} (h : ∃ k : ℕ, I ^ k ≤ L)
    (hf : IsCompletelyFlatModule A I (ModuleCat.of A D)) :
    IsCompletelyFlatModule A L (ModuleCat.of A D) := by
  obtain ⟨k,hk⟩ := h
  have hl : I ^ (k + 1) ≤ L := (Ideal.pow_le_pow_right (Nat.le_succ k)).trans hk
  constructor
  · refine tor_vanish_of_completelyFlat_of_pow_annihilates _ _ (k + 1) (Nat.succ_pos _) hf ?_
    refine eq_bot_iff.mpr (Submodule.smul_le.mpr fun a ha x _ => ?_)
    change a • (x : A ⧸ L) = 0
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hl ha), zero_mul]
  · exact enlarge hl (flat_quotient_pow_of_completelyFlat _ (k + 1) (Nat.succ_pos _) hf)

private theorem fibre_regular (q : A) (hp : IsLeftRegular (p : A ⧸ H(q)))
    (hle : K(q) ≤ J(q)) (hk : ∃ k : ℕ, J(q) ^ k ≤ K(q))
    [IsAdicComplete K(q) D]
    (hf : ∀ n : ℕ, 1 ≤ n → Module.Flat (A ⧸ K(q) ^ n) ((A ⧸ K(q) ^ n) ⊗[A] D)) :
    IsLeftRegular (p : D ⧸ H(ι q)) := by
  have : Module.Finite A ↥(H(q)) := Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton _)
  obtain ⟨k,hk⟩ := hk
  have : IsAdicComplete J(q) D :=
    IsAdicComplete.of_pow_le_of_pow_le hk ((pow_one _).le.trans hle)
  have h := regular_of_flat_reductions (D := D)
    (fun n hn => enlarge (Ideal.pow_right_mono hle n) (hf n hn)) hp
  rwa [Ideal.map_span, Set.image_singleton, map_sub, map_one] at h

variable [DeltaRing p A] [DeltaRing p D] [DeltaRing p E]

private theorem new_prism (P : Prism p A) (hb : P.IsBounded) (q : A)
    (hi : P.ideal = Ideal.span {Q(q)}) (hd : IsDeltaMap p ι) [IsAdicComplete K(q) D]
    (hf : ∀ n : ℕ, 1 ≤ n → Module.Flat (A ⧸ K(q) ^ n) ((A ⧸ K(q) ^ n) ⊗[A] D)) :
    (∃ P' : Prism p D, P'.IsBounded ∧ P'.ideal = Ideal.span {Q(ι q)}) ∧
      IsCompletelyFlatModule A K(q) (ModuleCat.of A D) := by
  have he : K(q) = Ideal.span {(p : A)} ⊔ P.ideal := by rw [hi, Ideal.span_insert]
  have : IsAdicComplete (Ideal.span {(p : A)} ⊔ P.ideal) D := he ▸ ‹IsAdicComplete K(q) D›
  rw [he] at hf ⊢
  obtain ⟨⟨P',hb',hi'⟩,hf'⟩ := prism_of_flat_reductions P hb hd hf
  rw [hi, Ideal.map_span, Set.image_singleton, QCrys.map_qInteger] at hi'
  exact ⟨⟨P',hb',hi'⟩,hf'⟩

private theorem comparison_pair (P : Prism p D) (hb : P.IsBounded)
    (q : D) (hq : delta p q = 0) (hi : P.ideal = Ideal.span {Q(q)})
    (hp : IsLeftRegular (p : D ⧸ H(q)))
    (ht : finiteCompleteTor D K(q) (ModuleCat.of D (D ⧸ H(q))))
    (g : D →+* E) (gd : IsDeltaMap p g) (J : Ideal E)
    (hr : IsRegular (Q(g q))) (hc : IsDerivedComplete K(g q) E)
    (hj : IsDerivedComplete K(g q) J) (hm : g q - 1 ∈ J)
    (hg : ∀ x ∈ J, QCrys.gamma p (g q) x ∈ J) :
    IsQPD (⟨PrismCat.of P,hb⟩ : BP p) q (QCrys.frobeniusPreimageIdeal p q ⊓ J.comap g) := by
  have hd := P.isDerivedComplete
  rw [hi, ← Ideal.span_insert] at hd
  have hmap : (K(q)).map g = K(g q) := by
    rw [Ideal.map_span, Set.image_pair, map_natCast, QCrys.map_qInteger]
  have hco : IsDerivedComplete K(q) (J.comap g) :=
    comap_complete g hd (by rw [hmap]; exact quotient_complete hc hj)
  refine ⟨hq, ⟨QCrys.sub_one_mem_frobeniusPreimageIdeal hq, ?_⟩, hi,
    Prism.Orientation.isRegular (P := P) ⟨_,hi⟩, hd,
    inf_complete hd (preimage_complete q hd (Ideal.subset_span (Set.mem_insert ..))) hco,
    inf_le_left, ?_, hp, ht⟩
  · change g (q - 1) ∈ J
    rw [map_sub, map_one]
    exact hm
  · intro x hx
    refine ⟨TaylorCrystal.Relative.gamma_preimage hq hx.1, ?_⟩
    change g (QCrys.gamma p q x) ∈ J
    rw [gamma_comap q g gd hr hx.1]
    exact hg _ hx.2

end Pair

section Comparison

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {X Y : BP.{0} p}
local notation "A" => X.obj.carrier
local notation "E" => Y.obj.carrier
local notation "K(" q ")" => Ideal.span {(p : A), QCrys.qInteger q p}

/-- Paper: Complete I.3.5.7.3, p. 113, and BS Lemma 16.10(1), p. 110.
Factor a prescribed evaluation through a completely flat q-PD pair carrying
rank-one lifts. The comparison pair need not be universal. -/
public theorem flat_comparison {q : A} {I : Ideal A} {J : Ideal E} (b : A →+* E)
    (hx : IsQPD X q I) (he : IsQPD Y (b q) J)
    (hb : IsDeltaMap p b) (bi : I ≤ J.comap b)
    (a : Fin d → A) (x : Fin d → E)
    (xt : ∀ i, delta p (x i) = 0) (xm : ∀ i, x i - b (a i) ∈ J)
    (hle : K(q) ≤ Ideal.span {(p : A), q - 1})
    (hk : ∃ n : ℕ, Ideal.span {(p : A), q - 1} ^ n ≤ K(q))
    [IsAdicComplete ((K(q)).map b) E] :
    ∃ (Z : BP.{0} p) (L : Ideal Z.obj.carrier) (f : A →+* Z.obj.carrier)
      (g : Z.obj.carrier →+* E) (y : Fin d → Z.obj.carrier),
      IsQPD Z (f q) L ∧ IsDeltaMap p f ∧ I ≤ L.comap f ∧ IsDeltaMap p g ∧ L ≤ J.comap g ∧
      g.comp f = b ∧ (∀ i, g (y i) = x i) ∧ (∀ i, delta p (y i) = 0) ∧
      (∀ i, y i - f (a i) ∈ L) ∧
      (letI := f.toAlgebra
       IsCompletelyFlatModule A K(q) (ModuleCat.of A Z.obj.carrier)) := by
  have kp : (p : A) ∈ K(q) := Ideal.subset_span (Set.mem_insert ..)
  obtain ⟨D,_,_,_,g,y,hd,gd,gc,gy,yd,ym,compl,flat⟩ :=
    toric_presentation q hx.delta_q a b hb x xt (fun i => he.frobenius (xm i))
      K(q) (Submodule.fg_span (Set.toFinite _)) kp hk
  let f := algebraMap A D
  obtain ⟨⟨P,hP,hi⟩,hf⟩ := new_prism X.obj.prism X.property q hx.prismIdeal hd flat
  have hj : Ideal.span {(p : A), q - 1} = Ideal.span {(p : A)} ⊔ Ideal.span {q - 1} :=
    Ideal.span_insert _ _
  rw [hj] at hle hk
  have hp := fibre_regular (D := D) q hx.pRegular hle hk flat
  have ht := finiteTor_of_flat (q-1) p kp hle hx.pRegular
    (by rw [map_sub,map_one]; exact hp) hf hx.tor
  rw [Ideal.map_span, Set.image_pair, map_natCast, QCrys.map_qInteger, map_sub, map_one] at ht
  have hq : delta p (algebraMap A D q) = 0 := by rw [← hd.map_delta, hx.delta_q, map_zero]
  have he' : IsQPD Y (g (f q)) J := by
    rw [show g (f q) = b q from RingHom.congr_fun gc q]
    exact he
  have hh := comparison_pair P hP (f q) hq hi hp ht g gd J he'.regular he'.ringComplete
    he'.idealComplete he'.sub_one he'.gamma_mem
  have hf' : letI := f.toAlgebra
             IsCompletelyFlatModule A K(q) (ModuleCat.of A D) := by
    exact (show (inferInstance : Algebra A D) = f.toAlgebra from toAlgebra_algebraMap.symm) ▸ hf
  refine ⟨⟨PrismCat.of P,hP⟩,_,f,g,y,hh,hd,?_,gd,inf_le_right,gc,gy,yd,?_,hf'⟩
  · intro z hz
    refine ⟨?_, ?_⟩
    · change algebraMap A D z ∈ QCrys.frobeniusPreimageIdeal p (algebraMap A D q)
      rw [QCrys.mem_frobeniusPreimageIdeal, ← hd.map_frobenius, ← QCrys.map_qInteger]
      exact map_dvd f (QCrys.mem_frobeniusPreimageIdeal.mp (hx.frobenius hz))
    · change g (algebraMap A D z) ∈ J
      rw [← RingHom.comp_apply, gc]
      exact bi hz
  · intro i
    refine ⟨ym i, ?_⟩
    change g (y i - algebraMap A D (a i)) ∈ J
    rw [map_sub, gy, ← RingHom.comp_apply, gc]
    exact xm i

end Comparison

end Masullo.ADII.Scholze.PComplete.ChEnvelope
