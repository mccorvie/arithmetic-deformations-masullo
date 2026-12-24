module

public import Masullo.Foundations.PrismaticSite.SmallEnvelopesProof_Ring
import Masullo.Foundations.PrismaticSite.SmallEnvelopesProof_Residue_Imports

/-!
# The residue of the toric q-PD envelope

Evaluate the universal algebra in the classical completed divided power
polynomials over A/(q−1), and send the divided variables to zero. Every
evaluation in a q-PD pair has this same reduction. This includes evaluation
in the universal ring with its maximal ideal of admissible elements, so the
kernel lies in the Frobenius preimage. Cancellation of p in the prescribed
residue then gives γ-stability of the kernel.

The classical reduction adapts private arguments from
`ChToricSmallEnvelope_Special` and `ChToricSmallEnvelope_Classical`.
-/

noncomputable section
namespace Masullo.Foundations.PrismaticSite.Toric

open TauCeti DeltaRing Masullo.ADII.Scholze.PComplete.ChEnvelope

variable {p : ℕ} [Fact p.Prime] {d : ℕ}
local notation "pI(" A ")" => Ideal.span {(p : A)}
local notation "bar(" B "," q ")" => B ⧸ Ideal.span {q - 1}
local notation "r(" q ")" => Ideal.Quotient.mk (Ideal.span {q - 1})

section Classical

variable {B : Type} [CommRing B] [DeltaRing p B] {q : B}

private theorem red_one (q : B) : r(q) q = 1 :=
  (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).trans (map_one _)

private theorem bar_delta (hq : delta p q = 0) :
    ∃ _ : DeltaRing p (bar(B,q)), IsDeltaMap p r(q) := by
  have hs : ∀ z ∈ Ideal.span {q - 1}, delta p z ∈ Ideal.span {q - 1} := by
    apply forall_delta_mem_span_iff.mpr
    rintro _ ⟨⟩
    have h : delta p (q-1+1) = 0 := by rw [sub_add_cancel, hq]
    rw [delta_add, delta_one, add_zero] at h
    rw [eq_neg_of_add_eq_zero_left h]
    exact neg_mem (addCorrection_mem_of_mem_left 1 (Ideal.mem_span_singleton_self _))
  exact ⟨DeltaRing.quotient _ hs, isDeltaMap_quotient_mk hs⟩

open scoped Pointwise in
private theorem bar_complete (q : B) (hc : IsDerivedComplete (pI(B)) B)
    (hp : IsLeftRegular (p : bar(B,q))) : IsAdicComplete (pI(bar(B,q))) (bar(B,q)) := by
  have hd := hc.quotSMulTop (q - 1)
  change IsDerivedComplete (pI(B)) (B ⧸ ((q - 1) • (⊤ : Submodule B B))) at hd
  rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top] at hd
  have hs : IsSMulRegular (bar(B,q)) (p : B) := by
    intro x y h
    apply hp
    simpa only [Nat.cast_smul_eq_nsmul,nsmul_eq_mul] using h
  have ha := (isAdicComplete_iff_isDerivedComplete_and_isHausdorff
    (Submodule.fg_span_singleton _)).mpr ⟨hd,hd.isHausdorff_span_singleton_of_isSMulRegular hs⟩
  have hm := (IsAdicComplete.map_algebraMap_iff (S := bar(B,q)) _ _).mpr ha
  rw [Ideal.map_span,Set.image_singleton,map_natCast] at hm
  exact hm

private theorem gamma_red {x : B} (hx : x ∈ QCrys.frobeniusPreimageIdeal p q) :
    (p : bar(B,q)) * r(q) (QCrys.gamma p q x) = r(q) x ^ p := by
  have h := congrArg r(q) (QCrys.pAnalog_mul_gamma hx)
  rw [DeltaRing.frobenius_apply, map_mul, map_add, QCrys.map_qInteger, red_one,
    QCrys.qInteger_one_left, mul_add, map_add, map_pow, map_mul, map_natCast] at h
  exact add_right_cancel h

variable {Y : BP.{0} p}
local notation "E" => Y.obj.carrier

private theorem special_complete {u : E} {J : Ideal E} (h : IsQPD Y u J) :
    IsAdicComplete (pI(bar(E,u))) (bar(E,u)) :=
  bar_complete u (h.ringComplete.of_le
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Set.mem_insert ..)))) h.pRegular

private theorem special_closed {u : E} {J : Ideal E} (h : IsQPD Y u J)
    (j : (bar(E,u)) →+* E ⧸ J) (hj : ∀ x, j (r(u) x) = Ideal.Quotient.mk J x) :
    PowerClosed p (RingHom.ker j) := by
  intro z hz
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [RingHom.mem_ker, hj, Ideal.Quotient.eq_zero_iff_mem] at hz
  refine ⟨r(u) (QCrys.gamma p u x), ?_, gamma_red (h.frobenius hz)⟩
  rw [RingHom.mem_ker, hj, Ideal.Quotient.eq_zero_iff_mem]
  exact h.gamma_mem _ hz

end Classical

section Divided

variable {A D E : Type} [CommRing A] [CommRing D] [CommRing E]
local notation "C" => AdicCompletion (pI(PDPoly A d)) (PDPoly A d)
local notation "ι" => inc p (PDPoly A d)
local notation "c" => RingHom.comp ι (algebraMap A (PDPoly A d))
local notation "ε(" i ")" => ι (PDPoly.X A d i)

-- A receiving residue may have p-torsion and need not be separated.
-- Derived completeness kills the p-divisible image of the difference.
private theorem residue_ext {J : Ideal E} (hc : IsDerivedComplete (pI(E)) (E ⧸ J))
    (f g : C →+* E ⧸ J) (he : ∀ z, f (ι z) = g (ι z)) : f = g := by
  let h (x : C) := f x - g x
  have hb := hc.bijective (Ideal.mem_span_singleton_self _)
  have H (x : C) : ∃ (_ : E ⧸ J) (y : C), h x = (0 : E ⧸ J) + (p : E) • h y := by
    obtain ⟨z,hz⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
      (Submodule.fg_span_singleton _) 1 x
    rw [pow_one, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.mem_span_singleton] at hz
    obtain ⟨y,hy⟩ := hz
    have hx : x = (p : C) * y + ι z := sub_eq_iff_eq_add.mp hy
    refine ⟨0,y,?_⟩
    dsimp only [h]
    rw [hx, map_add, map_add, he, add_sub_add_right_eq_sub, map_mul, map_mul, map_natCast,
      map_natCast, ← mul_sub, zero_add, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  apply RingHom.ext
  intro x
  obtain ⟨z,hz⟩ := mem_range_of_telescope_approx hb.surjective hb.injective
    (0 : (E ⧸ J) →+ E ⧸ J) (fun _ => (smul_zero _).symm) h H x
  exact sub_eq_zero.mp hz.symm

variable [DeltaRing p A] [DeltaRing p D]

-- To check Frobenius commutation, it suffices to check constants and
-- the translated rank-one coordinates. Factorial cancellation gives
-- agreement on all divided monomials.
private theorem linear_delta [DeltaRing p C] [IsAdicComplete (pI(D)) D]
    (hp : IsRegular (p : D)) (f : C →+* D)
    (hc : DeltaRing.IsDeltaMap p c)
    (hb : DeltaRing.IsDeltaMap p (f.comp c)) (a : Fin d → A)
    (ht : ∀ i, DeltaRing.delta p (ε(i) + c (a i)) = 0)
    (hu : ∀ i, DeltaRing.delta p (f (ε(i) + c (a i))) = 0) :
    DeltaRing.IsDeltaMap p f := by
  let L := f.comp (DeltaRing.frobenius p C)
  let H := (DeltaRing.frobenius p D).comp f
  have h (b) : L (c b) = H (c b) := by
    have e : L.comp c = H.comp c := by
      dsimp only [L,H]
      rw [RingHom.comp_assoc,← hc.comp_frobenius,← RingHom.comp_assoc,hb.comp_frobenius]
      rfl
    exact RingHom.congr_fun e b
  apply (DeltaRing.isDeltaMap_iff_comp_frobenius hp _).mpr
  apply completed_pd_ext hp.left L H h
  intro i
  have he : L (ε(i) + c (a i)) = H (ε(i) + c (a i)) := by
    change f (DeltaRing.frobenius p C (ε(i) + c (a i))) =
      DeltaRing.frobenius p D (f (ε(i) + c (a i)))
    rw [DeltaRing.frobenius_apply_of_delta_eq_zero (ht i),map_pow,
      DeltaRing.frobenius_apply_of_delta_eq_zero (hu i)]
  rw [map_add,map_add,h] at he
  exact add_right_cancel he

private theorem zero_section (hp : IsRegular (p : A)) [IsAdicComplete (pI(A)) A] :
    ∃ s : C →+* A, (∀ a, s (c a) = a) ∧ (∀ i, s (ε(i)) = 0) ∧
      ∀ z ∈ PDPoly.augIdeal A d, s (ι z) = 0 := by
  have h0 : PowerClosed p (⊥ : Ideal A) := by
    intro x hx
    rw [Ideal.mem_bot] at hx
    exact ⟨0,zero_mem _,by rw [hx,mul_zero,zero_pow (Fact.out : p.Prime).ne_zero]⟩
  obtain ⟨f,fc,fx,fi⟩ := pd_lift hp.left (RingHom.id A) h0 (fun _ : Fin d => 0)
    (fun _ => zero_mem _)
  obtain ⟨s,hs⟩ := complete_lift p f
  exact ⟨s,fun a => (hs _).trans (fc a),fun i => (hs _).trans (fx i),
    fun z hz => (hs _).trans (Ideal.mem_bot.mp (fi hz))⟩

private theorem pd_evaluation [DeltaRing p C] [IsAdicComplete (pI(D)) D]
    (hp : IsRegular (p : D)) (a : Fin d → A)
    (hc : IsDeltaMap p c) (ht : ∀ i, delta p (ε(i) + c (a i)) = 0)
    (s : C →+* A) (sc : ∀ a, s (c a) = a) (sz : ∀ z ∈ PDPoly.augIdeal A d, s (ι z) = 0)
    {J : Ideal E} (hj : IsDerivedComplete (pI(E)) (E ⧸ J))
    (j : D →+* E ⧸ J) (hl : PowerClosed p (RingHom.ker j))
    (b : A →+* D) (hb : IsDeltaMap p b) (x : Fin d → D)
    (hx : ∀ i, delta p (x i) = 0) (hm : ∀ i, x i - b (a i) ∈ RingHom.ker j) :
    ∃ v : C →+* D, IsDeltaMap p v ∧ v.comp c = b ∧
      (∀ i, v (ε(i) + c (a i)) = x i) ∧ j.comp v = (j.comp b).comp s := by
  obtain ⟨l,lc,lx,li⟩ := pd_lift hp.left b hl _ hm
  obtain ⟨v,hv⟩ := complete_lift p l
  have vc : v.comp c = b := RingHom.ext fun a => (hv _).trans (lc _)
  have vc' (a) : v (c a) = b a := RingHom.congr_fun vc a
  have vt (i) : v (ε(i) + c (a i)) = x i := by
    rw [map_add, vc', hv, lx, sub_add_cancel]
  refine ⟨v, linear_delta hp v hc (vc.symm ▸ hb) a ht (fun i => by rw [vt, hx]), vc, vt, ?_⟩
  apply residue_ext hj
  intro z
  obtain ⟨a,ha⟩ := pd_decompose z
  have he : ι z = ι (z - algebraMap A _ a) + c a := by
    rw [map_sub, RingHom.comp_apply, sub_add_cancel]
  have hz : j (l (z - algebraMap A _ a)) = 0 := li ha
  rw [he, RingHom.comp_apply j v, RingHom.comp_apply (j.comp b) s, map_add v, hv, map_add j, hz,
    vc', map_add s, sz _ ha, sc, zero_add, zero_add, RingHom.comp_apply]

-- Package the classical model without referring to the ambient test.
-- The final equation is an identity in the actual receiving residue.
private theorem classical_target (hp : IsRegular (p : A)) [IsAdicComplete (pI(A)) A]
    (a : Fin d → A) :
    ∃ (P : Type) (_ : CommRing P) (_ : DeltaRing p P)
      (k : A →+* P) (y : Fin d → P) (s : P →+* A),
      IsRegular (p : P) ∧ IsAdicComplete (pI(P)) P ∧ IsDeltaMap p k ∧
      (∀ i, delta p (y i) = 0) ∧ (∀ b, s (k b) = b) ∧ (∀ i, s (y i) = a i) ∧
      PowerClosed p (RingHom.ker s) ∧
      ∀ {D E : Type} [CommRing D] [CommRing E] [DeltaRing p D] {J : Ideal E},
      IsRegular (p : D) → IsAdicComplete (pI(D)) D → IsDerivedComplete (pI(E)) (E ⧸ J) →
      ∀ (j : D →+* E ⧸ J), PowerClosed p (RingHom.ker j) →
      ∀ (b : A →+* D) (x : Fin d → D), IsDeltaMap p b → (∀ i, delta p (x i) = 0) →
      (∀ i, x i - b (a i) ∈ RingHom.ker j) →
      ∃ v : P →+* D, IsDeltaMap p v ∧ v.comp k = b ∧
        (∀ i, v (y i) = x i) ∧ j.comp v = (j.comp b).comp s := by
  have h0 : PowerClosed p (RingHom.ker (RingHom.id A)) := by
    intro x hx
    have h : x = 0 := hx
    exact ⟨0,zero_mem _,by rw [h,mul_zero,zero_pow (Fact.out : p.Prime).ne_zero]⟩
  obtain ⟨δ,s,sc,sx,hs,hc,ht⟩ := pd_target hp a (RingHom.id A) h0 hp.left
  obtain ⟨s',sc',sx',sz⟩ := zero_section (d := d) hp
  have he : s' = s := completed_pd_ext hp.left s' s
    (fun z => (sc' z).trans (sc z).symm) (fun i => (sx' i).trans (sx i).symm)
  subst s'
  refine ⟨C, inferInstance, δ, c, fun i => ε(i) + c (a i), s, pd_regular hp d,
    pd_complete p d A, ⟨hc⟩, ht, sc, fun i => ?_, hs, ?_⟩
  · rw [map_add, sx, sc, zero_add]
  intro D E _ _ _ J hr hD hJ j hl b x hb hx hm
  exact pd_evaluation hr a ⟨hc⟩ ht s sc sz hJ j hl b hb x hx hm

end Divided

section Reduction

variable {A U : Type} [CommRing A] [CommRing U] [DeltaRing p A] [DeltaRing p U]
    {q : A} {a : Fin d → A} {f : A →+* U} {t : Fin d → U}
local notation "B" => (bar(A,q))

private theorem eval_one (univ : Universal p q a f t)
    {D : Type} [CommRing D] [DeltaRing p D] (hp : IsRegular (p : D))
    (hd : IsAdicComplete (pI(D)) D) (b : A →+* D) (hb : IsDeltaMap p b)
    (hq : b q = 1) (x : Fin d → D) (hx : ∀ i, delta p (x i) = 0)
    (hm : ∀ i, (p : D) ∣ (x i - b (a i)) ^ p) :
    ∃! u : U →+* D, IsDeltaMap p u ∧ u.comp f = b ∧ ∀ i, u (t i) = x i := by
  apply univ b x hb _ _ hx
  · intro i
    rw [QCrys.mem_frobeniusPreimageIdeal, hq, QCrys.qInteger_one_left,
      DeltaRing.frobenius_apply]
    exact dvd_add (hm i) (dvd_mul_right ..)
  · rwa [hq, QCrys.qInteger_one_left]
  · rwa [hq, QCrys.qInteger_one_left, Set.pair_eq_singleton]

variable {Y : BP.{0} p}
local notation "E" => Y.obj.carrier

private theorem residue_complete {u : E} {J : Ideal E} (h : IsQPD Y u J) :
    IsDerivedComplete (pI(E)) (E ⧸ J) := by
  have he := h.idealComplete.quotient_range h.ringComplete J.subtype
  rw [Submodule.range_subtype] at he
  exact he.of_le ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Set.mem_insert ..)))

private theorem special_eval (univ : Universal p q a f t) (b : A →+* E)
    (hb : IsDeltaMap p b) {J : Ideal E} (h : IsQPD Y (b q) J)
    (u : U →+* E) (ud : IsDeltaMap p u)
    (hm : ∀ i, u (t i) - b (a i) ∈ J)
    (ht : ∀ i, delta p (t i) = 0) [DeltaRing p B] (hr : IsDeltaMap p r(q)) :
    ∃ (_ : DeltaRing p (bar(E,b q))) (l : B →+* (bar(E,b q)))
      (j : (bar(E,b q)) →+* E ⧸ J),
      IsDeltaMap p r(b q) ∧
      IsDeltaMap p l ∧ l.comp r(q) = r(b q).comp b ∧
      (∀ z, j (r(b q) z) = Ideal.Quotient.mk J z) ∧ PowerClosed p (RingHom.ker j) ∧
      (∀ i, r(b q) (u (t i)) - l (r(q) (a i)) ∈ RingHom.ker j) ∧
      (∀ i, delta p (r(b q) (u (t i))) = 0) ∧
      ∃! v : U →+* (bar(E,b q)), IsDeltaMap p v ∧ v.comp f = l.comp r(q) ∧
        ∀ i, v (t i) = r(b q) (u (t i)) := by
  obtain ⟨δ,hd⟩ := bar_delta h.delta_q
  let l := Ideal.quotientMap (I := Ideal.span {q - 1}) (Ideal.span {b q - 1}) b (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_sub, map_one]
    exact Ideal.mem_span_singleton_self _)
  have hl : IsDeltaMap p l := (hr.comp_iff_of_surjective Ideal.Quotient.mk_surjective).mp
    (hd.comp hb)
  let j := Ideal.Quotient.factor ((Ideal.span_singleton_le_iff_mem _).mpr h.sub_one)
  have hj := special_closed h j (fun _ => rfl)
  have hv (i) : r(b q) (u (t i)) - l (r(q) (a i)) ∈ RingHom.ker j := by
    change r(b q) (u (t i)) - r(b q) (b (a i)) ∈ _
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hm i)
  have hx (i) : delta p (r(b q) (u (t i))) = 0 := by
    rw [← hd.map_delta, ← ud.map_delta, ht, map_zero, map_zero]
  refine ⟨δ,l,j,hd,hl,rfl,fun _ => rfl,hj,hv,hx,?_⟩
  apply eval_one univ (isLeftRegular_iff_isRegular.mp h.pRegular) (special_complete h)
    _ (hl.comp hr) (red_one (b q)) _ hx
  intro i
  obtain ⟨y,_,hy⟩ := hj _ (hv i)
  exact ⟨y,hy.symm⟩

-- Pass through the same classical target for every receiving evaluation.
-- Uniqueness determines the map into E/(q−1) before we reduce modulo J.
private theorem specialization (univ : Universal p q a f t)
    (hq : delta p q = 0) (hp : IsRegular (p : B)) [IsAdicComplete (pI(B)) B]
    (ht : ∀ i, delta p (t i) = 0) :
    ∃ g : U →+* B, g.comp f = r(q) ∧ (∀ i, g (t i) = r(q) (a i)) ∧
      ∀ {Y : BP.{0} p} (b : A →+* Y.obj.carrier) {J : Ideal Y.obj.carrier},
      IsDeltaMap p b → IsQPD Y (b q) J →
      ∀ u : U →+* Y.obj.carrier, IsDeltaMap p u → u.comp f = b →
      (∀ i, u (t i) - b (a i) ∈ J) →
      ∀ z w, g z = r(q) w → u z - b w ∈ J := by
  obtain ⟨δ,hr⟩ := bar_delta hq
  obtain ⟨P,_,_,k,y,s,hrP,hP,hk,hy,sc,sy,hs,eval⟩ :=
    classical_target hp (fun i => r(q) (a i))
  have one : (k.comp r(q)) q = 1 := by rw [RingHom.comp_apply, red_one, map_one]
  have hm (i) : (p : P) ∣ (y i - (k.comp r(q)) (a i)) ^ p := by
    have hz : y i - (k.comp r(q)) (a i) ∈ RingHom.ker s := by
      rw [RingHom.mem_ker, map_sub, RingHom.comp_apply, sc, sy, sub_self]
    obtain ⟨z,_,hz'⟩ := hs _ hz
    exact ⟨z,hz'.symm⟩
  obtain ⟨g,⟨gd,gc,gy⟩,_⟩ := eval_one univ hrP hP _ (hk.comp hr) one y hy hm
  refine ⟨s.comp g, ?_, fun i => (congrArg s (gy i)).trans (sy i), ?_⟩
  · rw [RingHom.comp_assoc, gc]
    exact RingHom.ext fun z => sc _
  intro Y b J hb h u ud uf hu z w hw
  obtain ⟨_,l,j,hd,hl,lc,hj,hL,hm',hx,uniq⟩ :=
    special_eval univ b hb h u ud hu ht hr
  obtain ⟨v,vd,vc,vy,vj⟩ := eval (isLeftRegular_iff_isRegular.mp h.pRegular)
    (special_complete h) (residue_complete h) j hL l _ hl hx hm'
  have e : v.comp g = r(b q).comp u := by
    apply uniq.unique
    · refine ⟨vd.comp gd, ?_, fun i => (congrArg v (gy i)).trans (vy i)⟩
      rw [RingHom.comp_assoc, gc, ← RingHom.comp_assoc, vc]
    · exact ⟨hd.comp ud, by rw [RingHom.comp_assoc, uf, lc], fun _ => rfl⟩
  apply Ideal.Quotient.eq.mp
  rw [← hj, ← hj]
  have ev : v (g z) = r(b q) (u z) := RingHom.congr_fun e _
  have el : l (r(q) w) = r(b q) (b w) := RingHom.congr_fun lc _
  rw [← ev, ← el]
  exact (RingHom.congr_fun vj (g z)).trans (congrArg (j.comp l) hw)

end Reduction

section Kernel

variable {X Z : BP.{0} p} {V : Type} [CommRing V]
local notation "A" => X.obj.carrier
local notation "D" => Z.obj.carrier
local notation "K(" q ")" => Ideal.span {Nat.cast p, QCrys.qInteger q p}

private theorem kernel_pair {q : D} (h : IsQPD Z q (QCrys.frobeniusPreimageIdeal p q))
    (g : D →+* V) (hq : g q = 1) (hp : IsLeftRegular (p : V))
    [IsAdicComplete (pI(V)) V] (hk : RingHom.ker g ≤ QCrys.frobeniusPreimageIdeal p q) :
    IsQPD Z q (RingHom.ker g) := by
  refine ⟨h.delta_q, ?_, h.prismIdeal, h.regular, h.ringComplete, ?_, hk, ?_, h.pRegular, h.tor⟩
  · rw [RingHom.mem_ker, map_sub, hq, map_one, sub_self]
  · let := g.toAlgebra
    have : IsAdicComplete K(q) V := by
      apply (IsAdicComplete.map_algebraMap_iff (S := V) _ _).mp
      rw [show algebraMap D V = g from rfl, Ideal.map_span, Set.image_pair,
        map_natCast, QCrys.map_qInteger, hq, QCrys.qInteger_one_left, Set.pair_eq_singleton]
      infer_instance
    exact h.ringComplete.ker IsDerivedComplete.of_isAdicComplete (Algebra.linearMap D V)
  · intro x hx
    have he := congrArg g (QCrys.pAnalog_mul_gamma (hk hx))
    rw [DeltaRing.frobenius_apply, map_mul, map_add, QCrys.map_qInteger, hq,
      QCrys.qInteger_one_left, mul_add, map_add, map_pow, map_mul, map_natCast,
      RingHom.mem_ker.mp hx, zero_pow (Fact.out : p.Prime).ne_zero] at he
    exact hp ((add_right_cancel he).trans (mul_zero _).symm)

/-- Paper: BS Lemma 16.10(2), p. 110. Over a q-PD base with prescribed
p-regular complete quotient, the augmentation onto that quotient gives
the universal toric algebra its q-PD ideal. Every compatible evaluation
preserves this ideal, even with p-torsion in the receiving residue. -/
public theorem exists_pair {q : A} {I : Ideal A} (h : IsQPD X q I)
    (π : A →+* V) (hπ : RingHom.ker π = I) (hp : IsLeftRegular (p : V))
    [IsAdicComplete (pI(V)) V] (a : Fin d → A) :
    ∃ (Z : BP.{0} p) (f : A →+* Z.obj.carrier) (t : Fin d → Z.obj.carrier)
      (g : Z.obj.carrier →+* V), IsQPD Z (f q) (RingHom.ker g) ∧ IsDeltaMap p f ∧
      g.comp f = π ∧ (∀ i, delta p (t i) = 0) ∧ (∀ i, g (t i) = π (a i)) ∧
      ∀ {Y : BP.{0} p} (b : A →+* Y.obj.carrier) {J : Ideal Y.obj.carrier},
      IsDeltaMap p b → IsQPD Y (b q) J → I ≤ J.comap b →
      ∀ x : Fin d → Y.obj.carrier, (∀ i, delta p (x i) = 0) →
      (∀ i, x i - b (a i) ∈ J) →
      ∃! u : Z.obj.carrier →+* Y.obj.carrier, IsDeltaMap p u ∧ u.comp f = b ∧
        RingHom.ker g ≤ J.comap u ∧ ∀ i, u (t i) = x i := by
  obtain ⟨Z,f,t,hZ,fd,univ,ht,hm⟩ := exists_ring h a
  have := special_complete h
  obtain ⟨g,gc,gt,compat⟩ := specialization univ h.delta_q
    (isLeftRegular_iff_isRegular.mp h.pRegular) ht
  have hq : π q = 1 := by
    rw [← sub_eq_zero, ← map_one π, ← map_sub, ← RingHom.mem_ker, hπ]
    exact h.sub_one
  let l := Ideal.Quotient.lift (Ideal.span {q - 1}) π
    (by
      change Ideal.span {q - 1} ≤ RingHom.ker π
      rw [hπ, Ideal.span_singleton_le_iff_mem]
      exact h.sub_one)
  let G := l.comp g
  have Gc : G.comp f = π := by rw [RingHom.comp_assoc, gc]; rfl
  have Gi {Y : BP.{0} p} (b : A →+* Y.obj.carrier) {J : Ideal Y.obj.carrier}
      (bd : IsDeltaMap p b) (hY : IsQPD Y (b q) J) (bi : I ≤ J.comap b)
      (u : Z.obj.carrier →+* Y.obj.carrier) (ud : IsDeltaMap p u) (uc : u.comp f = b)
      (um : ∀ i, u (t i) - b (a i) ∈ J) : RingHom.ker G ≤ J.comap u := by
    intro z hz
    obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective (g z)
    have hw' : w ∈ I := by
      rw [← hπ, RingHom.mem_ker]
      change l (r(q) w) = 0
      rw [hw]
      exact hz
    have hs := J.add_mem (compat b bd hY u ud uc um z w hw.symm) (show b w ∈ J from bi hw')
    rw [sub_add_cancel] at hs
    exact hs
  have fi : I ≤ (QCrys.frobeniusPreimageIdeal p (f q)).comap f := by
    intro z hz
    rw [Ideal.mem_comap, QCrys.mem_frobeniusPreimageIdeal, ← fd.map_frobenius,
      ← QCrys.map_qInteger]
    exact map_dvd f (QCrys.mem_frobeniusPreimageIdeal.mp (h.frobenius hz))
  have hG := kernel_pair hZ G ((RingHom.congr_fun Gc q).trans hq) hp
    (Gi f fd hZ fi (RingHom.id _) ⟨fun _ => rfl⟩ rfl hm)
  refine ⟨Z,f,t,G,hG,fd,Gc,ht,fun i => congrArg l (gt i),?_⟩
  intro Y b J bd hY bi x hx xm
  obtain ⟨u,⟨ud,uc,ux⟩,uniq⟩ := univ b x bd hY.regular (complete hY) hx
    (fun i => hY.frobenius (xm i))
  refine ⟨u,⟨ud,uc,Gi b bd hY bi u ud uc (fun i => ?_),ux⟩,?_⟩
  · rw [ux]
    exact xm i
  rintro w ⟨wd,wc,_,wx⟩
  exact uniq w ⟨wd,wc,wx⟩

end Kernel

end Masullo.Foundations.PrismaticSite.Toric
