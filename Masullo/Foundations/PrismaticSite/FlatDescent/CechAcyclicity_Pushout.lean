module

public import Masullo.Foundations.PrismaticSite.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Masullo.Foundations.PrismaticSite.FlatDescent.CechAcyclicity_Pushout_Imports

/-!
# Completed pushouts and their finite reductions

For the Čech complex in BS Corollary 3.12 we need the pushout in bounded prisms
and a compatible ring pushout at every finite level. Construct both from the
ordinary delta tensor product. Faithful flatness after reduction and the bounded
torsion criterion give complete faithful flatness of the base change.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace PrismReduction

section Completeness

open TauCeti

variable {R : Type u} [CommRing R]

private theorem separated_intersection (K : Ideal R) (hc : IsDerivedComplete K R) :
    IsDerivedComplete K ↥(⨅ n : ℕ, K ^ n) := by
  have hq (n : ℕ) : IsDerivedComplete K (R ⧸ K ^ n) := by
    apply IsDerivedComplete.of_pow_smul_eq_bot (k := n)
    refine eq_bot_iff.mpr (Submodule.smul_le.mpr ?_)
    intro r hr x _
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]
    exact Submodule.zero_mem _
  have h := hc.ker (IsDerivedComplete.pi hq) (LinearMap.pi fun n => (K ^ n).mkQ)
  rwa [LinearMap.ker_pi, show (fun n : ℕ => (K ^ n).mkQ.ker) = (fun n => K ^ n)
    from funext fun n => Submodule.ker_mkQ _] at h

/-- Multiplication by a finite projective ideal commutes with intersections. -/
private theorem mem_mul_iInf (I : Ideal R) [Module.Finite R I] [Module.Projective R I]
    (J : ℕ → Ideal R) {x : R} (hx : ∀ n, x ∈ I * J n) :
    x ∈ I * (⨅ n, J n) := by
  let y : I := ⟨x, Ideal.mul_le_left (hx 0)⟩
  obtain ⟨m, f, g, _, _, e⟩ := Module.Finite.exists_comp_eq_id_of_projective R I
  have h (i : Fin m) : g y i ∈ ⨅ n, J n := by
    refine (Submodule.mem_iInf _).mpr fun n => ?_
    have hy : y ∈ J n • (⊤ : Submodule R I) := by
      rw [Ideal.smul_top_eq_comap_mul]
      exact hx n
    have h' : g y i ∈ J n • (⊤ : Ideal R) :=
      Submodule.smul_top_le_comap_smul_top (J n) ((LinearMap.proj i).comp g) hy
    rwa [smul_eq_mul, Ideal.mul_top] at h'
  have he : (f (g y) : R) = x := congrArg Subtype.val (LinearMap.congr_fun e y)
  rw [← he]
  have decomp : g y = ∑ i, g y i • Pi.single i (1 : R) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [decomp, map_sum, Submodule.coe_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [map_smul, Submodule.coe_smul_of_tower, smul_eq_mul, mul_comm (g y i)]
  exact Ideal.mul_mem_mul (Submodule.coe_mem _) (h i)

/-- Bounded torsion on the residue ring makes the induced topology on the Cartier ideal
agree with its module topology, with a uniform loss of precision. -/
private theorem prism_intersection {p : ℕ} [Fact p.Prime] [DeltaRing p R]
    (Q : Prism p R) (hb : Q.IsBounded) :
    let K := Ideal.span {(p : R)} ⊔ Q.ideal
    (⨅ n : ℕ, K ^ n) ≤ Q.ideal * (⨅ n : ℕ, K ^ n) := by
  intro K x hx
  let I := Q.ideal
  let q := Ideal.Quotient.mk I
  have hq : K.map q = Ideal.span {(p : R ⧸ I)} := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast,
      Ideal.map_quotient_self, sup_bot_eq]
  have hx' (n : ℕ) := ((Submodule.mem_iInf _).mp hx) n
  have hxi : x ∈ I := by
    have := residue_complete Q hb
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply IsHausdorff.haus this.toIsHausdorff
    intro n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← hq, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem q (hx' n)
  obtain ⟨c, hc⟩ := Q.isBounded_iff.mp hb
  refine mem_mul_iInf Q.ideal (fun n => K ^ n) fun n => ?_
  rw [mul_comm]
  refine boundedCartier_induced_estimate (p : R) Q.ideal c ?_ n x hxi (hx' _)
  intro y a hy
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_mul, map_pow, map_natCast]
  apply hc _ ⟨a, ?_⟩
  simpa only [map_mul, map_pow, map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hy

/-- Paper: BS Lemma 3.7(1), p. 30. Classical completeness for an arbitrary bounded prism. -/
public theorem prism_complete {p : ℕ} [Fact p.Prime] [DeltaRing p R]
    (Q : Prism p R) (hb : Q.IsBounded) :
    IsAdicComplete (Ideal.span {(p : R)} ⊔ Q.ideal) R := by
  let K := Ideal.span {(p : R)} ⊔ Q.ideal
  let J := ⨅ n : ℕ, K ^ n
  have fg : Q.ideal.FG := Module.Finite.iff_fg.mp inferInstance
  have hJ := separated_intersection K Q.isDerivedComplete
  have hmul : Q.ideal • (⊤ : Submodule R J) = ⊤ := by
    rw [Ideal.smul_top_eq_comap_mul, mul_comm, le_antisymm Ideal.mul_le_right
      (prism_intersection Q hb), Submodule.comap_subtype_self]
  have hs : Subsingleton J := (hJ.of_le le_sup_right).subsingleton_of_smul_top_eq_top fg hmul
  refine (isAdicComplete_iff_isDerivedComplete_and_isHausdorff
    ((Submodule.fg_span_singleton _).sup fg)).mpr ⟨Q.isDerivedComplete, ⟨fun x hx => ?_⟩⟩
  have hx' : x ∈ J := (Submodule.mem_iInf _).mpr fun n => by
    simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hx n
  exact congrArg Subtype.val (hs.elim (⟨x, hx'⟩ : J) 0)

end Completeness

section Reductions

variable {p : ℕ} [Fact p.Prime] {A B : BP.{u} p}

/-- The ideal of definition of a bounded prism. -/
@[expose] public def prismIdeal (A : BP.{u} p) : Ideal A.obj.carrier :=
  Ideal.span {(p : A.obj.carrier)} ⊔ A.obj.prism.ideal

/-- A prism map extends the ideal of definition to the one on its target. -/
public theorem prismIdeal_map (a : A ⟶ B) :
    (prismIdeal A).map a.hom.toRingHom = prismIdeal B := by
  unfold prismIdeal
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast, a.hom.map_ideal_eq]

/-- The ring map on the quotients by the `e`-th powers of the ideals of definition. -/
@[expose] public def reductionMap (e : ℕ) (a : A ⟶ B) :
    (A.obj.carrier ⧸ prismIdeal A ^ e) →+* (B.obj.carrier ⧸ prismIdeal B ^ e) :=
  Ideal.quotientMap _ a.hom.toRingHom (Ideal.map_le_iff_le_comap.mp (by
    rw [Ideal.map_pow, prismIdeal_map]))

private theorem quotient_ff {R S : Type u} [CommRing R] [CommRing S] (a : R →+* S)
    (I : Ideal R) (e : ℕ) (he : 1 ≤ e) (J : Ideal S) (h : (I ^ e).map a = J)
    (ha : IsCompletelyFaithfullyFlatModule R I
      ((ModuleCat.restrictScalars a).obj (ModuleCat.of S S))) :
    (Ideal.quotientMap J a (Ideal.map_le_iff_le_comap.mp h.le)).FaithfullyFlat := by
  subst J
  let := a.toAlgebra
  change (algebraMap (R ⧸ I ^ e) (S ⧸ (I ^ e).map (algebraMap R S))).FaithfullyFlat
  rw [RingHom.faithfullyFlat_algebraMap_iff]
  have := faithfullyFlat_quotient_pow_of_completelyFaithfullyFlat (ModuleCat.of R S) e he ha
  exact Module.FaithfullyFlat.of_linearEquiv _ _
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S (I ^ e)).toLinearEquiv

/-- Complete faithful flatness gives ordinary faithful flatness at every positive level. -/
public theorem reductionMap_faithfullyFlat (a : A ⟶ B) (ha : IsFaithfullyFlat a.hom)
    (e : ℕ) (he : 1 ≤ e) : (reductionMap e a).FaithfullyFlat :=
  quotient_ff a.hom.toRingHom (prismIdeal A) e he (prismIdeal B ^ e)
    (by rw [Ideal.map_pow, prismIdeal_map]) ha

/-- The functor reducing the underlying rings of bounded prisms at level `e`. -/
@[expose] public def reduceRings (p : ℕ) [Fact p.Prime] (e : ℕ) :
    BP.{u} p ⥤ CommRingCat.{u} where
  obj T := CommRingCat.of (T.obj.carrier ⧸ prismIdeal T ^ e)
  map a := CommRingCat.ofHom (reductionMap e a)
  map_id T := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    exact RingHom.ext fun x => congrArg (Ideal.Quotient.mk _) (TauCeti.Prism.Hom.id_apply _ x)
  map_comp a b := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    exact RingHom.ext fun x =>
      congrArg (Ideal.Quotient.mk _) (TauCeti.Prism.Hom.comp_apply b.hom a.hom x)

end Reductions

section RingSquares

open CommRingCat

variable {R B C D : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing D]

private theorem quotient_square {f : R →+* B} {g : R →+* C}
    {b : B →+* D} {c : C →+* D}
    (h : IsPushout (ofHom f) (ofHom g) (ofHom b) (ofHom c))
    {I : Ideal R} {J : Ideal B} {K : Ideal C} {L : Ideal D}
    (hf : I.map f = J) (hg : I.map g = K) (hb : J.map b = L) (hc : K.map c = L) :
    IsPushout (ofHom (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp hf.le)))
      (ofHom (Ideal.quotientMap K g (Ideal.map_le_iff_le_comap.mp hg.le)))
      (ofHom (Ideal.quotientMap L b (Ideal.map_le_iff_le_comap.mp hb.le)))
      (ofHom (Ideal.quotientMap L c (Ideal.map_le_iff_le_comap.mp hc.le))) := by
  let f' := ofHom (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp hf.le))
  let g' := ofHom (Ideal.quotientMap K g (Ideal.map_le_iff_le_comap.mp hg.le))
  let b' := ofHom (Ideal.quotientMap L b (Ideal.map_le_iff_le_comap.mp hb.le))
  let c' := ofHom (Ideal.quotientMap L c (Ideal.map_le_iff_le_comap.mp hc.le))
  have hw : f' ≫ b' = g' ≫ c' := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    exact congrArg ((Ideal.Quotient.mk L).comp ·) (congrArg CommRingCat.Hom.hom h.w)
  let u := ofHom (Ideal.Quotient.mk J)
  let v := ofHom (Ideal.Quotient.mk K)
  let w := ofHom (Ideal.Quotient.mk L)
  have cond (s : PushoutCocone f' g') :
      ofHom f ≫ u ≫ s.inl = ofHom g ≫ v ≫ s.inr :=
    congrArg (ofHom (Ideal.Quotient.mk I) ≫ ·) s.condition
  let d (s : PushoutCocone f' g') := h.desc _ _ (cond s)
  have hd (s : PushoutCocone f' g') : L ≤ RingHom.ker (d s).hom := by
    rw [← hb, Ideal.map_le_iff_le_comap]
    intro x hx
    have he : (d s).hom (b x) = s.inl.hom (Ideal.Quotient.mk J x) :=
      congrArg (fun k => CommRingCat.Hom.hom k x) (h.inl_desc _ _ (cond s))
    exact RingHom.mem_ker.mpr (he.trans (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]))
  let l (s : PushoutCocone f' g') := ofHom (Ideal.Quotient.lift L (d s).hom (hd s))
  have hl (s) : b' ≫ l s = s.inl :=
    CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext
      (congrArg CommRingCat.Hom.hom (h.inl_desc _ _ (cond s))))
  have hr (s) : c' ≫ l s = s.inr :=
    CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext
      (congrArg CommRingCat.Hom.hom (h.inr_desc _ _ (cond s))))
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk hw l hl hr ?_⟩⟩
  intro s m hm hn
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  have h₁ : w ≫ m = w ≫ l s :=
    h.hom_ext (congrArg (u ≫ ·) (hm.trans (hl s).symm))
      (congrArg (v ≫ ·) (hn.trans (hr s).symm))
  exact congrArg CommRingCat.Hom.hom h₁

/-- Completion does not change the finite reductions of a tensor square. -/
private theorem completion_square {f : R →+* B} {g : R →+* C}
    {b : B →+* D} {c : C →+* D}
    (h : IsPushout (ofHom f) (ofHom g) (ofHom b) (ofHom c))
    {I : Ideal R} {J : Ideal B} {K : Ideal C} {L : Ideal D}
    (hf : I.map f = J) (hg : I.map g = K) (hb : J.map b = L) (hc : K.map c = L)
    (fg : L.FG) (e : ℕ) :
    let t := algebraMap D (AdicCompletion L D)
    ∀ (M : Ideal (AdicCompletion L D)), ∀ hM : L.map t = M,
    IsPushout (ofHom (Ideal.quotientMap (J ^ e) f (I := I ^ e)
        (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow, hf]))))
      (ofHom (Ideal.quotientMap (K ^ e) g (I := I ^ e)
        (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow, hg]))))
      (ofHom (Ideal.quotientMap (M ^ e) (t.comp b) (I := J ^ e)
        (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow, ← Ideal.map_map, hb, hM]))))
      (ofHom (Ideal.quotientMap (M ^ e) (t.comp c) (I := K ^ e)
        (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow, ← Ideal.map_map, hc, hM])))) := by
  intro t M hM
  subst M
  let M := L.map t
  let w := Ideal.quotientMap (M ^ e) t (I := L ^ e)
    (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]))
  have hw : Function.Bijective w := AdicCompletion.quotientMap_algebraMap_bijective fg e
  have q := quotient_square h (I := I ^ e) (J := J ^ e) (K := K ^ e) (L := L ^ e)
    (by rw [Ideal.map_pow, hf]) (by rw [Ideal.map_pow, hg])
    (by rw [Ideal.map_pow, hb]) (by rw [Ideal.map_pow, hc])
  refine q.of_iso (.refl _) (.refl _) (.refl _) (RingEquiv.ofBijective w hw).toCommRingCatIso
    (by simp) (by simp) ?_ ?_
  · exact CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext rfl)
  · exact CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext rfl)

end RingSquares

section Delta

open TauCeti TauCeti.DeltaRing

variable {p : ℕ} [Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
  [DeltaRing p R] [DeltaRing p S]

/-- The prism axioms and boundedness for a complete delta algebra flat at each
finite precision. -/
private theorem prism_of_reductions (Q : Prism p R) (hq : Q.IsBounded)
    (f : R →+* S) (hf : IsDeltaMap p f)
    (K : Ideal R) (hk : K = Ideal.span {(p : R)} ⊔ Q.ideal)
    (L : Ideal S) (hl : K.map f = L) [IsAdicComplete L S]
    (hflat : ∀ e : ℕ, 1 ≤ e →
      (Ideal.quotientMap (L ^ e) f (I := K ^ e)
        (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow, hl]))).Flat) :
    ∃ T : Prism p S, T.IsBounded ∧ T.ideal = Q.ideal.map f := by
  let := f.toAlgebra
  obtain ⟨c, hc⟩ := Q.isBounded_iff.mp hq
  have h (x : R) (a : ℕ) (hx : (p : R) ^ a * x ∈ Q.ideal) :
      (p : R) ^ c * x ∈ Q.ideal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, map_pow, map_natCast]
    apply hc _ ⟨a, ?_⟩
    simpa only [map_mul, map_pow, map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hx
  obtain ⟨hinv, hbound⟩ :=
    boundedCartier_of_flat_reductions _ _ _ h K hk L hl hflat
  have hd : IsDerivedComplete (Ideal.span {(p : S)} ⊔ Q.ideal.map f) S := by
    have hL := hl
    rw [hk, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast] at hL
    rw [hL]
    exact IsDerivedComplete.of_isAdicComplete
  have hp := Ideal.mem_map_of_mem f Q.natCast_mem_sup
  rw [map_natCast, Ideal.map_sup, Ideal.map_map, hf.comp_frobenius, ← Ideal.map_map] at hp
  let T : Prism p S := ⟨Q.ideal.map f, hinv, hd, hp⟩
  refine ⟨T, T.isBounded_iff.mpr ⟨c, ?_⟩, rfl⟩
  rintro x ⟨a, hx⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hb : ∀ (n : ℕ), (p : S ⧸ T.ideal) ^ n * Ideal.Quotient.mk T.ideal x = 0 ↔
      (algebraMap R S (p : R)) ^ n * x ∈ Q.ideal.map f := by
    intro n
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, map_natCast, map_natCast]
  exact (hb c).mpr (hbound x a ((hb a).mp hx))

/-- A map out of the completion commutes with delta if its restriction does.
Approximate to one extra power before applying delta. -/
private theorem delta_lift {I : Ideal R} {J : Ideal S}
    (fg : I.FG) (hp : (p : R) ∈ I) (hp' : (p : S) ∈ J)
    [IsAdicComplete J S] (f : R →+* S) (hf : IsDeltaMap p f) (h : I.map f ≤ J) :
    letI := adicCompletion hp
    IsDeltaMap p (AdicCompletion.liftOfComplete f h) := by
  let := adicCompletion hp
  let t := algebraMap R (AdicCompletion I R)
  let g := AdicCompletion.liftOfComplete f h
  let L := I.map t
  have hL : (p : AdicCompletion I R) ∈ L := by
    simpa only [map_natCast] using Ideal.mem_map_of_mem t hp
  have hg (n : ℕ) {x y : AdicCompletion I R} (hx : x - y ∈ L ^ n) :
      g x - g y ∈ J ^ n := by
    rw [← map_sub]
    have h' : L.map g ≤ J := Ideal.map_le_iff_le_comap.mpr
      (AdicCompletion.map_le_comap_liftOfComplete f h)
    exact (Ideal.map_le_iff_le_comap.mp (show (L ^ n).map g ≤ J ^ n by
      rw [Ideal.map_pow]; exact pow_le_pow_left' h' n)) hx
  have ht : IsDeltaMap p t := ⟨fun r => (delta_adicCompletion_algebraMap hp r).symm⟩
  have hgt (r : R) : g (t r) = f r := AdicCompletion.liftOfComplete_algebraMap f h r
  refine ⟨fun x => (IsHausdorff.eq_iff_smodEq (I := J)).mpr fun n => ?_⟩
  obtain ⟨r, hr⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow fg (n + 1) x
  rw [Ideal.map_pow] at hr
  have hd : g (delta p (t r)) = delta p (g (t r)) := by
    rw [← ht.map_delta, hgt, hgt, hf.map_delta]
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have h₁ := hg n (delta_sub_delta_mem_pow hL hr)
  rw [hd] at h₁
  have h₂ := (J ^ n).sub_mem h₁ (delta_sub_delta_mem_pow hp' (hg _ hr))
  rw [sub_sub_sub_cancel_right] at h₂
  exact h₂

end Delta

section Model

open TauCeti TauCeti.DeltaRing

variable {p : ℕ} [Fact p.Prime] {A B C D : BP.{u} p}

private theorem bp_ext {f g : A ⟶ B} (h : f.hom.toRingHom = g.hom.toRingHom) :
    f = g :=
  ObjectProperty.hom_ext _ (PrismCat.hom_ext h)

private theorem bp_comp (a : A ⟶ B) (b : B ⟶ D) :
    (a ≫ b).hom.toRingHom = b.hom.toRingHom.comp a.hom.toRingHom :=
  PrismCat.comp_toRingHom _ _

private theorem reduced_ext {E : BP.{u} p} {a : A ⟶ B} {g : A ⟶ C}
    {i : B ⟶ E} {j : C ⟶ E}
    (h : ∀ e, IsPushout ((reduceRings p e).map a) ((reduceRings p e).map g)
      ((reduceRings p e).map i) ((reduceRings p e).map j))
    {k l : E ⟶ D} (h₁ : i ≫ k = i ≫ l) (h₂ : j ≫ k = j ≫ l) : k = l := by
  have : IsAdicComplete (prismIdeal D) D.obj.carrier := prism_complete D.obj.prism D.property
  apply bp_ext
  apply RingHom.ext
  intro x
  refine (IsHausdorff.eq_iff_smodEq (I := prismIdeal D)).mpr fun e => ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq]
  have he : (reduceRings p e).map k = (reduceRings p e).map l :=
    (h e).hom_ext (by rw [← Functor.map_comp, h₁, Functor.map_comp])
      (by rw [← Functor.map_comp, h₂, Functor.map_comp])
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he)
    (Ideal.Quotient.mk (prismIdeal E ^ e) x)

/-- Complete a delta tensor product and verify the two universal properties. -/
private theorem complete_tensor {a : A ⟶ B} {g : A ⟶ C} (ha : IsFaithfullyFlat a.hom)
    {T : Type u} [CommRing T] [DeltaRing p T] (u : B.obj.carrier →+* T)
    (v : C.obj.carrier →+* T)
    (hT : IsPushout (CommRingCat.ofHom a.hom.toRingHom) (CommRingCat.ofHom g.hom.toRingHom)
      (CommRingCat.ofHom u) (CommRingCat.ofHom v))
    (hu : IsDeltaMap p u) (hv : IsDeltaMap p v)
    (desc : ∀ {D : BP.{u} p} (b : B ⟶ D) (c : C ⟶ D), a ≫ b = g ≫ c →
      ∃ w : T →+* D.obj.carrier, IsDeltaMap p w ∧
        w.comp u = b.hom.toRingHom ∧ w.comp v = c.hom.toRingHom) :
    ∃ (E : BP.{u} p) (i : B ⟶ E) (j : C ⟶ E),
      IsPushout a g i j ∧ IsFaithfullyFlat j.hom ∧
      ∀ e, IsPushout ((reduceRings p e).map a) ((reduceRings p e).map g)
        ((reduceRings p e).map i) ((reduceRings p e).map j) := by
  let L := (prismIdeal C).map v
  have hcomm : u.comp a.hom.toRingHom = v.comp g.hom.toRingHom :=
    congrArg CommRingCat.Hom.hom hT.w
  have hi : B.obj.prism.ideal.map u = C.obj.prism.ideal.map v := by
    rw [← a.hom.map_ideal_eq, ← g.hom.map_ideal_eq, Ideal.map_map, Ideal.map_map, hcomm]
  have hL : (prismIdeal B).map u = L := by
    unfold L
    rw [← prismIdeal_map a, ← prismIdeal_map g, Ideal.map_map, Ideal.map_map, hcomm]
  have hfg : L.FG := Ideal.FG.map (I := prismIdeal C) ((Submodule.fg_span_singleton _).sup
    (show C.obj.prism.ideal.FG from Module.Finite.iff_fg.mp inferInstance)) v
  have hp : (p : T) ∈ L := by
    simpa only [map_natCast] using Ideal.mem_map_of_mem v
      (show (p : C.obj.carrier) ∈ prismIdeal C from
        Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  let := adicCompletion hp
  let t := algebraMap T (AdicCompletion L T)
  let M := L.map t
  have ht : IsDeltaMap p t := ⟨fun x => (delta_adicCompletion_algebraMap hp x).symm⟩
  have hM : (prismIdeal C).map (t.comp v) = M := (Ideal.map_map v t).symm
  have : IsAdicComplete M (AdicCompletion L T) :=
    (IsAdicComplete.map_algebraMap_iff L _).mpr (AdicCompletion.isAdicComplete hfg)
  have hff (m : ℕ) (hm : 1 ≤ m) :
      (Ideal.quotientMap (M ^ m) (t.comp v) (I := prismIdeal C ^ m)
        (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow, hM]))).FaithfullyFlat := by
    let P : MorphismProperty CommRingCat.{u} :=
      RingHom.toMorphismProperty fun f => f.FaithfullyFlat
    have : P.IsStableUnderCobaseChange := by
      unfold P
      rw [RingHom.isStableUnderCobaseChange_toMorphismProperty_iff]
      exact RingHom.FaithfullyFlat.isStableUnderBaseChange
    exact MorphismProperty.of_isPushout (P := P) (completion_square hT (prismIdeal_map a)
      (prismIdeal_map g) hL rfl hfg m M rfl).flip
      (show P (CommRingCat.ofHom (reductionMap m a)) from reductionMap_faithfullyFlat a ha m hm)
  obtain ⟨Q, hQ, hI⟩ := prism_of_reductions C.obj.prism C.property (t.comp v)
    (ht.comp hv) (prismIdeal C) rfl M hM (fun m hm => (hff m hm).flat)
  let E : BP.{u} p := ⟨PrismCat.of Q, hQ⟩
  let i : B ⟶ E := ObjectProperty.homMk (Prism.Hom.mk (P := B.obj.prism) (Q := Q)
    (t.comp u) (ht.comp hu) (by rw [hI, ← Ideal.map_map, hi, Ideal.map_map]))
  let j : C ⟶ E := ObjectProperty.homMk (Prism.Hom.mk (P := C.obj.prism) (Q := Q)
    (t.comp v) (ht.comp hv) hI.ge)
  have hsq : a ≫ i = g ≫ j := by
    apply bp_ext
    rw [bp_comp, bp_comp]
    exact congrArg (t.comp ·) hcomm
  have hME : M = prismIdeal E := hM.symm.trans (prismIdeal_map j)
  have hr (e) : IsPushout ((reduceRings p e).map a) ((reduceRings p e).map g)
      ((reduceRings p e).map i) ((reduceRings p e).map j) :=
    completion_square hT (prismIdeal_map a) (prismIdeal_map g) hL rfl hfg e _ hME
  refine ⟨E, i, j, ?_, isFaithfullyFlat_of_quotient_powers j.hom C.property hQ
    (prismIdeal C) rfl M hM hff, hr⟩
  have lift {D : BP.{u} p} (b : B ⟶ D) (c : C ⟶ D) (h : a ≫ b = g ≫ c) :
      ∃ k : E ⟶ D, i ≫ k = b ∧ j ≫ k = c := by
    obtain ⟨w, hw, hwu, hwv⟩ := desc b c h
    have hd : IsAdicComplete (prismIdeal D) D.obj.carrier := prism_complete D.obj.prism D.property
    have hle : L.map w ≤ prismIdeal D := by
      unfold L
      rw [Ideal.map_map, hwv, prismIdeal_map]
    let l := AdicCompletion.liftOfComplete w hle
    have hl : IsDeltaMap p l := delta_lift (J := prismIdeal D) hfg hp
      (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) w hw hle
    have hlt : l.comp t = w := RingHom.ext (AdicCompletion.liftOfComplete_algebraMap w hle)
    have hlv : l.comp (t.comp v) = c.hom.toRingHom := by rw [← RingHom.comp_assoc, hlt, hwv]
    let k : E ⟶ D := ObjectProperty.homMk (Prism.Hom.mk (P := Q) (Q := D.obj.prism)
      l hl (by rw [hI, Ideal.map_map, hlv, c.hom.map_ideal_eq]))
    have hki : i ≫ k = b := by
      apply bp_ext
      rw [bp_comp]
      change l.comp (t.comp u) = _
      rw [← RingHom.comp_assoc, hlt, hwu]
    have hkj : j ≫ k = c := bp_ext ((bp_comp j k).trans hlv)
    exact ⟨k, hki, hkj⟩
  choose l hl hr' using fun s : PushoutCocone a g => lift s.inl s.inr s.condition
  refine ⟨⟨hsq⟩, ⟨PushoutCocone.IsColimit.mk hsq l hl hr' ?_⟩⟩
  intro s k hk hk'
  exact reduced_ext hr (hk.trans (hl s).symm) (hk'.trans (hr' s).symm)

/-- Paper: BS Corollary 3.12, p. 33, proof. A pushout along a faithfully flat map
exists, the base change is faithfully flat, and reducing the square at any level
gives a pushout of ordinary commutative rings. -/
public theorem exists_completedPushout_reductions (a : A ⟶ B) (g : A ⟶ C)
    (ha : IsFaithfullyFlat a.hom) :
    ∃ (E : BP.{u} p) (i : B ⟶ E) (j : C ⟶ E),
      IsPushout a g i j ∧ IsFaithfullyFlat j.hom ∧
      ∀ e, IsPushout ((reduceRings p e).map a) ((reduceRings p e).map g)
        ((reduceRings p e).map i) ((reduceRings p e).map j) := by
  let R := A.obj.carrier
  let S := B.obj.carrier
  let W := C.obj.carrier
  let := a.hom.toRingHom.toAlgebra
  let := g.hom.toRingHom.toAlgebra
  have hu : IsDeltaMap p (algebraMap R S) := a.hom.isDeltaMap
  have hv : IsDeltaMap p (algebraMap R W) := g.hom.isDeltaMap
  let := tensorProduct p hu hv
  refine complete_tensor (g := g) ha _ _ (CommRingCat.isPushout_tensorProduct R S W)
    (isDeltaMap_includeLeft_tensorProduct hu hv)
    (isDeltaMap_includeRight_tensorProduct hu hv) ?_
  intro D b c h
  let := (a ≫ b).hom.toRingHom.toAlgebra
  let u : S →ₐ[R] D.obj.carrier :=
    { b.hom.toRingHom with
      commutes' := fun x => DFunLike.congr_fun (bp_comp a b).symm x }
  let v : W →ₐ[R] D.obj.carrier :=
    { c.hom.toRingHom with
      commutes' := fun x => DFunLike.congr_fun ((bp_comp g c).symm.trans
        (congrArg (fun z : A ⟶ D => z.hom.toRingHom) h.symm)) x }
  refine ⟨(Algebra.TensorProduct.productMap u v).toRingHom,
    isDeltaMap_productMap hu hv b.hom.isDeltaMap c.hom.isDeltaMap, ?_, ?_⟩
  · apply RingHom.ext
    intro x
    change Algebra.TensorProduct.productMap u v (x ⊗ₜ[R] 1) = u x
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  · apply RingHom.ext
    intro x
    change Algebra.TensorProduct.productMap u v (1 ⊗ₜ[R] x) = v x
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]

end Model

end PrismReduction

end Masullo.Foundations.PrismaticSite

end
