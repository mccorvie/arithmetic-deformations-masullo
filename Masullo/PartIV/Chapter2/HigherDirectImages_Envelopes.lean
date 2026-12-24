module

public import Masullo.PartIV.Chapter2.FixedVectorRank
import Masullo.PartIV.Chapter2.HigherDirectImages_Envelopes_Imports

/-! Complete III.4.4.3.1, p. 339, as used in IV.2.5.3.
Local disc, completed Adams envelopes, Frobenius and substitution on a single row. -/

noncomputable section

namespace Masullo.PartIV.Shtukas.DirectImage.Disc
open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct
open AlgebraicGeometry Opposite Masullo.ADII.Scholze Masullo.ADII.Higher
open AdicCompletion

section
variable {R B : Type} [CommRing R] [CommRing B]
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
/-- Completeness descends to a finitely generated subideal. -/
public theorem complete_smaller (I J : Ideal R) (h : I ≤ J) (hI : I.FG) (hc : IsAdicComplete J R) :
    IsAdicComplete I R := by
  have hJ := (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective R J R).1 hc
  have hI' : IsDerivedCompleteModule I (ModuleCat.of R R) := fun r hr => hJ r (h hr)
  have hp := of_surjective_iff.mp
    ((isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective R I R).2 hI hI')
  exact { toIsPrecomplete := hp, toIsHausdorff := IsHausdorff.of_le h }

variable {H : Type} [Field H] [NumberField H] (w : HeightOneSpectrum (𝓞 H))
local notation "V" => w.adicCompletionIntegers H
local notation "D" => PowerSeries V
local notation "S" => PowerSeries (𝓞 H)
local notation "m" => IsLocalRing.maximalIdeal V
local notation "M" => Ideal.comap PowerSeries.constantCoeff (IsLocalRing.maximalIdeal V)

private theorem wh : idealWH w = w.asIdeal.comap PowerSeries.constantCoeff := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap]
      intro x hx
      simpa using hx
    · rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,PowerSeries.constantCoeff_X]
      exact Ideal.zero_mem _
  · intro f hf
    let a := PowerSeries.C (PowerSeries.constantCoeff f)
    have ha : a ∈ w.asIdeal.map PowerSeries.C := Ideal.mem_map_of_mem _ hf
    have hb : f - a ∈ Ideal.span {PowerSeries.X} := by
      rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
      simp only [a,map_sub,PowerSeries.constantCoeff_C,sub_self]
    exact sub_add_cancel f a ▸ (idealWH w).add_mem (Ideal.mem_sup_right hb) (Ideal.mem_sup_left ha)

private theorem local_mem (n : ℕ) (s : S) : localDiscMap w s ∈ M ^ n ↔ s ∈ (idealWH w)^n := by
  rw [wh, PowerSeries.mem_comap_constantCoeff_pow_iff,PowerSeries.mem_comap_constantCoeff_pow_iff]
  apply forall_congr'
  intro k
  rw [localDiscMap,PowerSeries.coeff_map, ← w.under_maximalIdeal_pow_adicCompletionIntegers (K := H)]
  rfl

private theorem local_approx (n : ℕ) (z : D) : ∃ s, localDiscMap w s - z ∈ M ^ n := by
  choose a ha using fun k =>
    w.exists_algebraMap_sub_mem_maximalIdeal_pow (K := H) (PowerSeries.coeff k z) (n-k)
  refine ⟨PowerSeries.mk a, (PowerSeries.mem_comap_constantCoeff_pow_iff _).mpr ?_⟩
  intro k
  rw [map_sub, localDiscMap, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  exact ha k

/-- Extend scalars from the global disc to the completed local disc. -/
public theorem exists_disc (g : S →+* R) :
    let I := (idealWH w).map g
    ∃ u : D →+* AdicCompletion I R,
      ∀ s, u (localDiscMap w s) = of I R (g s) := by
  intro I
  choose a ha using local_approx w
  have hd (n : ℕ) (x y : S) (h : localDiscMap w x - localDiscMap w y ∈ M ^ n) :
      Ideal.Quotient.mk (I^n) (g x) = Ideal.Quotient.mk (I^n) (g y) := by
    rw [← map_sub,local_mem] at h
    rw [Ideal.Quotient.eq,← map_sub, show I^n = ((idealWH w)^n).map g from (Ideal.map_pow _ _ _).symm]
    exact Ideal.mem_map_of_mem g h
  let v (n : ℕ) : D →+* R ⧸ I^n :=
    { toFun := fun x => Ideal.Quotient.mk (I^n) (g (a n x))
      map_one' := by
        refine (hd n _ 1 ?_).trans (by rw [map_one,map_one])
        rw [map_one]; exact ha _ _
      map_mul' := by
        intro x y
        refine (hd n _ (a n x * a n y) ?_).trans (by rw [map_mul,map_mul])
        rw [map_mul]
        exact Ideal.Quotient.eq.mp ((Ideal.Quotient.eq.mpr (ha n (x*y))).trans
          (by rw [map_mul,map_mul,Ideal.Quotient.eq.mpr (ha n x), Ideal.Quotient.eq.mpr (ha n y)]))
      map_zero' := by
        refine (hd n _ 0 ?_).trans (by rw [_root_.map_zero,_root_.map_zero])
        rw [_root_.map_zero]; exact ha _ _
      map_add' := by
        intro x y
        refine (hd n _ (a n x + a n y) ?_).trans (by rw [map_add,map_add])
        rw [map_add]
        exact Ideal.Quotient.eq.mp ((Ideal.Quotient.eq.mpr (ha n (x+y))).trans
          (by rw [map_add,map_add,Ideal.Quotient.eq.mpr (ha n x), Ideal.Quotient.eq.mpr (ha n y)])) }
  have hc {l n : ℕ} (h : l ≤ n) : (Ideal.Quotient.factorPow I h).comp (v n) = v l := by
    apply RingHom.ext
    intro z
    exact hd l (a n z) (a l z) (Ideal.Quotient.eq.mp
      ((Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right h (ha n z))).trans
        (Ideal.Quotient.eq.mpr (ha l z)).symm))
  refine ⟨liftRingHom I v hc,fun s => ext_evalₐ fun n => ?_⟩
  refine (evalₐ_liftRingHom I v hc n _).trans ?_
  rw [evalₐ_of]
  exact hd n _ _ (ha _ _)

private theorem map_wh : (idealWH w).map (localDiscMap w) = M := by
  rw [idealWH,Ideal.map_sup,Ideal.map_map,Ideal.map_span,Set.image_singleton,
    show localDiscMap w PowerSeries.X = PowerSeries.X from PowerSeries.map_X _]
  have he : (localDiscMap w).comp PowerSeries.C =
      PowerSeries.C.comp (algebraMap (𝓞 H) V) := RingHom.ext (fun z => PowerSeries.map_C (algebraMap (𝓞 H) V) z)
  rw [he,← Ideal.map_map, w.map_asIdeal_adicCompletionIntegers]
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap]
      intro x hx
      simpa using hx
    · rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,PowerSeries.constantCoeff_X]
      exact Ideal.zero_mem _
  · intro f hf
    let a := PowerSeries.C (PowerSeries.constantCoeff f)
    have ha : a ∈ Ideal.map PowerSeries.C m := Ideal.mem_map_of_mem _ hf
    have hb : f - a ∈ Ideal.span {PowerSeries.X} := by
      rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
      simp only [a,map_sub,PowerSeries.constantCoeff_C,sub_self]
    exact Submodule.mem_sup.mpr ⟨a,ha,f-a,hb,add_sub_cancel _ _⟩

/-- The extension is complete for the maximal ideal of the local disc. -/
public theorem complete_disc (g : S →+* R) (u : D →+* AdicCompletion ((idealWH w).map g) R)
    (hu : ∀ s, u (localDiscMap w s) = of ((idealWH w).map g) R (g s)) :
    IsAdicComplete ((M).map u) (AdicCompletion ((idealWH w).map g) R) := by
  let I := (idealWH w).map g
  have he : u.comp (localDiscMap w) = (algebraMap R (AdicCompletion I R)).comp g :=
    RingHom.ext hu
  rw [← map_wh w, Ideal.map_map, he, ← Ideal.map_map, IsAdicComplete.map_algebraMap_iff]
  exact AdicCompletion.isAdicComplete (Ideal.FG.map (IsNoetherian.noetherian _) g)

private theorem dvr_flat (f : V →+* B)
    (hu : ∃ r : V, r ∈ m ∧ IsSMulRegular B (f r)) : f.Flat := by
  let := f.toAlgebra
  suffices Module.IsTorsionFree V B from
    (RingHom.flat_algebraMap_iff (R := V) («S» := B)).mpr inferInstance
  obtain ⟨t,ht,hr⟩ := hu
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro r b hb
  by_cases h : r = 0
  · exact Or.inl h
  obtain ⟨n,hn⟩ := exists_maximalIdeal_pow_eq_of_principal V
    (IsPrincipalIdealRing.principal _) (Ideal.span {r}) (by rwa [Ne, Ideal.span_singleton_eq_bot])
  have ht' : t^n ∈ Ideal.span {r} := hn.symm ▸ Ideal.pow_mem_pow ht _
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp ht'
  change f r * b = 0 at hb
  right
  apply (show IsLeftRegular (f t) from hr).pow n
  dsimp only
  rw [mul_zero,← map_pow,ha,map_mul,mul_right_comm,hb,zero_mul]

open scoped Pointwise in
/-- Flatness modulo a principal ideal, expressed using the quotient by scalar multiples. -/
public theorem flatReduction {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (x : R) [Module.Flat (R ⧸ Ideal.span {x}) (T ⧸ (Ideal.span {x}).map (algebraMap R T))] :
    Module.Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x T) := by
  apply Module.Flat.of_linearEquiv («M» := T ⧸ (Ideal.span {x}).map (algebraMap R T))
  apply LinearEquiv.extendScalarsOfSurjective (R := R) («S» := R ⧸ Ideal.span {x})
    Ideal.Quotient.mk_surjective
  let J := (Ideal.span {x}).map (algebraMap R T)
  have he : x • (⊤ : Submodule R T) = J.restrictScalars R :=
    (Submodule.ideal_span_singleton_smul x ⊤).symm.trans (Ideal.smul_top_eq_map _)
  exact (Submodule.quotEquivOfEq _ _ he).trans (Submodule.Quotient.restrictScalarsEquiv R J)

private theorem flat_of_special (u : D →+* R)
    (hc : IsAdicComplete ((M).map u) R) (hx : IsSMulRegular R (u PowerSeries.X))
    (q : R →+* B) (hq : Function.Surjective q)
    (he : RingHom.ker q = Ideal.span {u PowerSeries.X})
    (hr : ∃ r : V, r ∈ m ∧ IsSMulRegular B (q (u (PowerSeries.C r)))) :
    u.Flat := by
  let := u.toAlgebra
  let I : Ideal D := Ideal.span {PowerSeries.X}
  let J := I.map (algebraMap D R)
  have hJI : J = Ideal.span {u PowerSeries.X} := by
    rw [show J = (Ideal.span {PowerSeries.X}).map u from rfl, Ideal.map_span,Set.image_singleton]
  have hI : I ≤ M := by
    rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,PowerSeries.constantCoeff_X]
    exact Ideal.zero_mem _
  have hJ : IsAdicComplete I R :=
    (IsAdicComplete.map_algebraMap_iff («S» := R) I R).mp
      (complete_smaller J _ (Ideal.map_mono hI) (Ideal.FG.map (IsNoetherian.noetherian _) u) hc)
  let e := (PowerSeries.quotientSpanXAlgEquiv V V).toRingEquiv
  let d := (Ideal.quotEquivOfEq (hJI.trans he.symm)).trans (q.quotientKerEquivOfSurjective hq)
  let l := d.toRingHom.comp (algebraMap (D ⧸ I) (R ⧸ J))
  let f := l.comp e.symm.toRingHom
  have hf : f.Flat := by
    obtain ⟨r,hr,ht⟩ := hr
    refine dvr_flat w f ⟨r,hr,?_⟩
    have hk : e.symm r = Ideal.Quotient.mk I (PowerSeries.C r) := by
      apply e.injective
      exact (e.apply_symm_apply r).trans
        ((PowerSeries.quotientSpanXAlgEquiv_mk (A := V) (PowerSeries.C r)).trans
          (PowerSeries.constantCoeff_C r)).symm
    change IsSMulRegular B (d (algebraMap (D ⧸ I) (R ⧸ J) (e.symm r)))
    rw [hk,Ideal.Quotient.algebraMap_quotient_map_quotient]
    exact ht
  have hflat : Module.Flat (D ⧸ I) (R ⧸ J) := by
    rw [← RingHom.flat_algebraMap_iff,
        ← RingHom.Flat.comp_iff_of_bijective_left (g := d.toRingHom) d.bijective]
    have he' : l = f.comp e.toRingHom :=
      RingHom.ext fun a => (congrArg l (e.symm_apply_apply a)).symm
    change l.Flat
    rw [he']
    exact (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective).comp hf
  have ht : IsSMulRegular R (PowerSeries.X : D) := (isSMulRegular_algebraMap_iff R).mp hx
  have := flatReduction (T := R) (PowerSeries.X : D)
  exact (RingHom.flat_algebraMap_iff (R := D) («S» := R)).mpr
    (Module.Flat.of_flat_quotSMulTop_of_isAdicComplete ht)

/-- Choose a principal power of the prime of the coefficient ring. -/
public theorem class_gen :
    ∃ b : 𝓞 H, b ≠ 0 ∧ algebraMap (𝓞 H) V b ∈ m ∧
      ∃ n : ℕ, w.asIdeal ^ n = Ideal.span {b} := by
  have h := ClassGroup.isPrincipal_pow_card w.asIdeal
  obtain ⟨b,hb⟩ := Submodule.IsPrincipal.principal _
    (self := h)
  have hp : 0 < Nat.card (ClassGroup (𝓞 H)) := Nat.card_pos
  refine ⟨b,fun e => pow_ne_zero _ w.ne_bot (hb.trans (Ideal.span_singleton_eq_bot.mpr e)), ?_,_, hb⟩
  have hi : b ∈ w.asIdeal ^ Nat.card (ClassGroup (𝓞 H)) :=
    hb.symm ▸ Ideal.mem_span_singleton_self b
  rw [← w.map_asIdeal_adicCompletionIntegers (K := H)]
  exact Ideal.mem_map_of_mem _ (Ideal.pow_le_self hp.ne' hi)

/-- A regular generator of an ideal power stays regular on completion. -/
public theorem reg_complete (I : Ideal R) (a : R) (n : ℕ) (hn : I ^ n = Ideal.span {a})
    (ha : IsSMulRegular R a) : IsSMulRegular (AdicCompletion I R) (of I R a) := by
  intro x y he
  obtain ⟨z,hz⟩ := mk_surjective I R (x-y)
  have h : of I R a * mk I R z = 0 := by
    rw [hz,mul_sub,sub_eq_zero]
    exact he
  apply sub_eq_zero.mp
  rw [← hz]
  apply ext_evalₐ
  intro j
  have hj := congrArg (evalₐ I (n+j)) h
  rw [map_mul,evalₐ_of,evalₐ_mk,← map_mul,_root_.map_zero,Ideal.Quotient.eq_zero_iff_mem,
    pow_add,hn,Ideal.mem_span_singleton_mul] at hj
  obtain ⟨b,hb,hb'⟩ := hj
  have h1 : b = z.val (n+j) := ha hb'
  rw [evalₐ_mk,_root_.map_zero,← Ideal.mk_eq_mk I (Nat.le_add_left j n) z,← h1]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hb

/-- Flatness over the disc from the regular parameter and the special fibre. -/
public theorem adic_flat [Algebra (𝓞 H) B] (u : D →+* R)
    (hc : IsAdicComplete ((M).map u) R) (hx : IsSMulRegular R (u PowerSeries.X))
    (q : R →+* AdicCompletion (w.asIdeal.map (algebraMap (𝓞 H) B)) B) (hq : Function.Surjective q)
    (he : RingHom.ker q = Ideal.span {u PowerSeries.X})
    (hb : ∀ b : 𝓞 H, q (u (PowerSeries.C (algebraMap (𝓞 H) V b))) =
      of (w.asIdeal.map (algebraMap (𝓞 H) B)) B (algebraMap (𝓞 H) B b))
    (hr : ∀ b : 𝓞 H, b ≠ 0 → IsSMulRegular B (algebraMap (𝓞 H) B b)) :
    u.Flat := by
  apply flat_of_special w u hc hx q hq he
  obtain ⟨b,hb',hm,n,hn⟩ := class_gen w
  refine ⟨_,hm,?_⟩
  rw [hb]
  refine reg_complete _ _ n ?_ (hr b hb')
  rw [← Ideal.map_pow,hn,Ideal.map_span,Set.image_singleton]

/-- The ideal of completion of the prism lies in the maximal ideal of the disc. -/
public theorem span_le {F : Type} [Field F] [NumberField F] [Algebra F H] {g : Ground F H}
    {c : CoherentGenerators g} (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    Ideal.span {(PowerSeries.C ((canonicalLocalGround g hw).intMap
        (canonicalLocalUniformizer v)) : D), G.localDivisionFactor v w 1} ≤ M := by
  have he : (G.localDivisionFactor v w 1).constantCoeff =
      algebraMap (𝓞 H) V (c.pi v) := by
    rw [IntegralModel.localDivisionFactor, IntegralModel.divisionFactor, pow_zero]
    change (localDiscMap w (G.firstDivisionFactor v)).constantCoeff = _
    rw [localDiscMap, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, G.firstDivisionFactor_constantCoeff v]
  rw [Ideal.span_le]
  intro y hy
  rcases (Set.mem_insert_iff.mp hy) with h|h
  · rw [h,SetLike.mem_coe,Ideal.mem_comap,PowerSeries.constantCoeff_C]
    exact (localUniformizer_irreducible (canonicalLocalGround g hw) _
      (canonicalLocalUniformizer_irreducible v)).not_isUnit
  · rw [Set.mem_singleton_iff] at h
    rw [h,SetLike.mem_coe,Ideal.mem_comap,he]
    exact (primeGenerator_uniformizer c hw).not_isUnit

end
end Masullo.PartIV.Shtukas.DirectImage.Disc

namespace Masullo.PartIV.Shtukas.DirectImage.Adic
open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct
open AlgebraicGeometry Opposite Masullo.ADII.Scholze Masullo.ADII.Higher
open AdicCompletion

section
variable {R B : Type} [CommRing R] [CommRing B]
private theorem extend (I : Ideal R) (J : Ideal B) (f : R →+* B) (hle : I.map f ≤ J) :
    ∃ u : AdicCompletion I R →+* AdicCompletion J B,
      (∀ x : AdicCauchySequence I R, ∀ n,
        evalₐ J n (u (mk I R x)) = Ideal.Quotient.mk (J^n) (f (x.val n))) ∧
      (∀ z, u (of I R z) = of J B (f z)) := by
  have hh (n : ℕ) : I ^ n ≤ (J^n).comap f := by
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
    exact Ideal.pow_right_mono hle _
  let v (n) := (Ideal.quotientMap (J^n) f (hh n)).comp (evalₐ I n).toRingHom
  have hv (x : AdicCauchySequence I R) (n : ℕ) :
      v n (mk I R x) = Ideal.Quotient.mk (J^n) (f (x.val n)) := by
    simp only [v,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,evalₐ_mk,
      Ideal.quotientMap_mk]
  have hc {m n : ℕ} (h : m ≤ n) : (Ideal.Quotient.factorPow J h).comp (v n) = v m := by
    ext z
    obtain ⟨x,rfl⟩ := mk_surjective I R z
    rw [RingHom.comp_apply,hv,hv]
    exact congrArg (Ideal.quotientMap (J^m) f (hh m)) (Ideal.mk_eq_mk I h x)
  refine ⟨liftRingHom J v hc, fun x n => (evalₐ_liftRingHom J v hc n _).trans (hv x n), ?_⟩
  intro z
  apply ext_evalₐ
  intro n
  refine (evalₐ_liftRingHom J v hc n _).trans ?_
  simp only [v,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    evalₐ_of,Ideal.quotientMap_mk]

private theorem sequence (I : Ideal R) (z : ℕ → R)
    (hz : ∀ n, z (n+1) - z n ∈ I ^ n) :
    ∃ x : AdicCauchySequence I R, x.val = z := by
  refine ⟨AdicCauchySequence.mk I R z ?_,rfl⟩
  intro n
  apply SModEq.sub_mem.mpr
  change z n - z (n+1) ∈ (I ^ n * ⊤ : Ideal R)
  rw [Ideal.mul_top]
  rw [← neg_sub]; exact (I^n).neg_mem (hz n)

private theorem surj (I : Ideal R) (J : Ideal B) (f : R →+* B) (hf : Function.Surjective f)
    (hJ : I.map f = J)
    (u : AdicCompletion I R →+* AdicCompletion J B)
    (hu : ∀ x : AdicCauchySequence I R, ∀ n,
        evalₐ J n (u (mk I R x)) = Ideal.Quotient.mk (J^n) (f (x.val n))) :
    Function.Surjective u := by
  intro b
  obtain ⟨x,rfl⟩ := mk_surjective J B b
  have h (n : ℕ) : ∃ r ∈ I ^ n, f r = x.val (n+1) - x.val n := by
    rw [← Ideal.mem_map_iff_of_surjective f hf, Ideal.map_pow, hJ, ← Ideal.Quotient.eq]
    exact Ideal.mk_eq_mk J n.le_succ x
  choose r hr he using h
  obtain ⟨a,ha⟩ := hf (x.val 0)
  let z (n) := a + ∑ j ∈ Finset.range n, r j
  have hz (n) : z (n+1) = z n + r n := by simp only [z, Finset.sum_range_succ,add_assoc]
  obtain ⟨y,hy⟩ := sequence I z (fun n => by rw [hz,add_sub_cancel_left]; exact hr n)
  refine ⟨mk I R y, ext_evalₐ ?_⟩
  intro n
  rw [hu,evalₐ_mk,hy]
  apply congrArg
  induction n with
  | zero => simpa only [z,Finset.range_zero,Finset.sum_empty,add_zero] using ha
  | succ n ih =>
    rw [hz,map_add,he,ih,add_sub_cancel]

private theorem kernel (I : Ideal R) (J : Ideal B) (f : R →+* B) (hf : Function.Surjective f)
    (hJ : I.map f = J) (t : R) (ht : RingHom.ker f = Ideal.span {t})
    (k : ℕ → ℕ) (hk : StrictMono k)
    (hc : ∀ n z, t * z ∈ I ^ k n → z ∈ I^n)
    (u : AdicCompletion I R →+* AdicCompletion J B)
    (hu : ∀ x : AdicCauchySequence I R, ∀ n,
        evalₐ J n (u (mk I R x)) = Ideal.Quotient.mk (J^n) (f (x.val n)))
    (ho : ∀ z, u (of I R z) = of J B (f z)) :
    RingHom.ker u = Ideal.span {of I R t} := by
  apply le_antisymm
  · intro z hz
    obtain ⟨x,rfl⟩ := mk_surjective I R z
    rw [RingHom.mem_ker] at hz
    have hd (n : ℕ) : ∃ r, x.val n - t * r ∈ I^n := by
      have h : f (x.val n) ∈ (I^n).map f := by
        rw [Ideal.map_pow,hJ,← Ideal.Quotient.eq_zero_iff_mem, ← hu, hz, _root_.map_zero]
      obtain ⟨a,ha,hf'⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp h
      have h' : x.val n - a ∈ RingHom.ker f := by
        rw [RingHom.mem_ker,map_sub,hf',sub_self]
      rw [ht,Ideal.mem_span_singleton] at h'
      obtain ⟨r,hr⟩ := h'
      exact ⟨r, by rwa [← hr,sub_sub_cancel]⟩
    choose w hw using hd
    have hh (m n : ℕ) (hm : m ≤ n) :
        Ideal.Quotient.mk (I^m) (t * w n) = Ideal.Quotient.mk (I^m) (x.val m) :=
      (Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right hm (hw n))).symm.trans
        (Ideal.mk_eq_mk I hm x)
    obtain ⟨y,hy⟩ := sequence I (fun n => w (k n)) (fun n => by
      apply hc
      rw [mul_sub,← Ideal.Quotient.eq,hh _ _ (hk.monotone n.le_succ),hh _ _ le_rfl])
    rw [Ideal.mem_span_singleton]
    refine ⟨mk I R y,ext_evalₐ ?_⟩
    intro n
    rw [map_mul,evalₐ_of,evalₐ_mk,evalₐ_mk,hy,← map_mul]
    exact (hh _ _ (hk.id_le n)).symm
  · rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,ho,
      show f t = 0 from RingHom.mem_ker.mp (ht.symm ▸ Ideal.mem_span_singleton_self t),_root_.map_zero]

private theorem pow_sup (J T : Ideal R) (n : ℕ) :
    (J ⊔ T)^(n+1) ≤ J^(n+1) ⊔ T * (J ⊔ T)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' _ (n+1),Ideal.sup_mul,pow_succ' J (n+1)]
    refine sup_le ((Ideal.mul_mono (le_refl J) ih).trans ?_) le_sup_right
    rw [Ideal.mul_sup, mul_left_comm J T, pow_succ' (J ⊔ T) n]
    exact sup_le_sup le_rfl (Ideal.mul_mono le_rfl (Ideal.mul_mono le_sup_left le_rfl))

private theorem regular (I : Ideal R) (t : R)
    (k : ℕ → ℕ) (hk : StrictMono k)
    (hc : ∀ n z, t * z ∈ I ^ k n → z ∈ I^n) :
    IsSMulRegular (AdicCompletion I R) (of I R t) := by
  intro a b he
  obtain ⟨x,hx⟩ := mk_surjective I R (a-b)
  have hz : of I R t * mk I R x = 0 := by
    rw [hx,mul_sub,sub_eq_zero]
    exact he
  apply sub_eq_zero.mp
  rw [← hx]
  apply ext_evalₐ
  intro n
  have h := congrArg (evalₐ I (k n)) hz
  rw [map_mul,evalₐ_of,evalₐ_mk,← map_mul,_root_.map_zero,Ideal.Quotient.eq_zero_iff_mem] at h
  rw [evalₐ_mk,_root_.map_zero,← Ideal.mk_eq_mk I (show n ≤ k n from hk.id_le n) x]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hc n _ h)

private theorem cancel (J : Ideal R) (t : R) (f : R →+* B) (ht : RingHom.ker f = Ideal.span {t})
    (hr : IsSMulRegular R t) (m n : ℕ) (hm : n < m)
    (r : R) (hj : J ^ m = Ideal.span {r}) (hf : IsSMulRegular B (f r)) :
    ∀ z, t * z ∈ (J ⊔ Ideal.span {t}) ^ m → z ∈ (J ⊔ Ideal.span {t})^n := by
  intro z hz
  have hl : (J ⊔ Ideal.span {t})^m ≤ J^m ⊔ Ideal.span {t} * (J ⊔ Ideal.span {t})^n := by
    cases m with
    | zero => omega
    | succ m =>
      exact (pow_sup J (Ideal.span {t}) m).trans
        (sup_le_sup le_rfl (Ideal.mul_mono le_rfl (Ideal.pow_le_pow_right (by omega : n ≤ m))))
  rw [hj] at hl
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp (hl hz)
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp ha
  obtain ⟨y,hy,rfl⟩ := Ideal.mem_span_singleton_mul.mp hb
  have h0 : f t = 0 := RingHom.mem_ker.mp (ht.symm ▸ Ideal.mem_span_singleton_self t)
  have h1 := congrArg f he
  rw [map_add,map_mul,map_mul,map_mul,h0,zero_mul,zero_mul,add_zero] at h1
  have h2 : c ∈ RingHom.ker f := RingHom.mem_ker.mpr (hf (h1.trans (mul_zero _).symm))
  rw [ht,Ideal.mem_span_singleton] at h2
  obtain ⟨d,rfl⟩ := h2
  rw [mul_left_comm,← mul_add] at he
  have h3 : r*d + y = z := hr he
  rw [← h3]
  refine Submodule.add_mem _ ?_ hy
  have hu : J^m ≤ (J ⊔ Ideal.span {t})^n :=
    (Ideal.pow_le_pow_right hm.le).trans (Ideal.pow_right_mono le_sup_left _)
  rw [hj] at hu
  exact hu (Ideal.mem_span_singleton.mpr ⟨d,rfl⟩)

variable {H : Type} [Field H] [NumberField H]
private theorem completed (w : HeightOneSpectrum (𝓞 H)) (t : R) (g : 𝓞 H →+* R)
    (f : R →+* B) (hf : Function.Surjective f)
    (ht : RingHom.ker f = Ideal.span {t})
    (hr : IsSMulRegular R t)
    (hb : ∀ r : 𝓞 H, r ≠ 0 → IsSMulRegular B (f (g r))) :
    let I := w.asIdeal.map g ⊔ Ideal.span {t}
    let J := w.asIdeal.map (f.comp g)
    IsSMulRegular (AdicCompletion I R) (of I R t) ∧
    ∃ u : AdicCompletion I R →+* AdicCompletion J B, Function.Surjective u ∧
      RingHom.ker u = Ideal.span {of I R t} ∧ (∀ z, u (of I R z) = of J B (f z)) := by
  intro I J
  have h0 : f t = 0 := RingHom.mem_ker.mp (ht.symm ▸ Ideal.mem_span_singleton_self t)
  have hJ : I.map f = J := by
    simp only [I,J,Ideal.map_sup,Ideal.map_map, Ideal.map_span,Set.image_singleton,h0,
      Ideal.span_singleton_eq_bot.mpr rfl,sup_bot_eq]
  let N := Nat.card (ClassGroup (𝓞 H))
  have hp : 0 < N := Nat.card_pos
  let k (n : ℕ) := N * (n+1)
  have hk : StrictMono k := fun i j hij =>
    Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hij) hp
  have hc (n : ℕ) (z : R) (hz : t * z ∈ I ^ k n) : z ∈ I ^ n := by
    have hi : n < k n := Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ hp)
    have h : (w.asIdeal ^ k n).IsPrincipal := by
      rw [show k n = (n+1) * N from mul_comm _ _, pow_mul]
      exact ClassGroup.isPrincipal_pow_card _
    obtain ⟨a,ha⟩ := Submodule.IsPrincipal.principal (w.asIdeal ^ k n)
    have ha' : a ≠ 0 := by
      intro hzero
      apply pow_ne_zero (k n) w.ne_bot
      exact ha.trans (Ideal.span_singleton_eq_bot.mpr hzero)
    have hpow : w.asIdeal.map g ^ k n = Ideal.span {g a} := by
      rw [← Ideal.map_pow,ha,Ideal.map_span,Set.image_singleton]
    exact cancel _ _ f ht hr _ _ hi _ hpow (hb _ ha') z hz
  obtain ⟨u,hu,ho⟩ := extend I J f hJ.le
  exact ⟨regular I t k hk hc,u,surj I J f hf hJ u hu, kernel I J f hf hJ t ht k hk hc u hu ho,ho⟩

private theorem envelope {A C : Type} [CommRing A] [CommRing C] [Algebra (PowerSeries (𝓞 H)) A]
    [Algebra (𝓞 H) C]
    (w : HeightOneSpectrum (𝓞 H))
    (f : A →+* C) (hf : Function.Surjective f)
    (hb : ∀ b, f (algebraMap (PowerSeries (𝓞 H)) A (PowerSeries.C b)) = algebraMap (𝓞 H) C b)
    (ht : RingHom.ker f = Ideal.span {algebraMap (PowerSeries (𝓞 H)) A PowerSeries.X})
    (hr : IsSMulRegular A (algebraMap (PowerSeries (𝓞 H)) A PowerSeries.X))
    (hc : ∀ r : 𝓞 H, r ≠ 0 → IsSMulRegular C (algebraMap (𝓞 H) C r)) :
    let I := (idealWH w).map (algebraMap (PowerSeries (𝓞 H)) A)
    let J := w.asIdeal.map (algebraMap (𝓞 H) C)
    let t := of I A (algebraMap (PowerSeries (𝓞 H)) A PowerSeries.X)
    IsSMulRegular (AdicCompletion I A) t ∧
    ∃ u : AdicCompletion I A →+* AdicCompletion J C, Function.Surjective u ∧
      RingHom.ker u = Ideal.span {t} ∧ (∀ z, u (of I A z) = of J C (f z)) := by
  let g := (algebraMap (PowerSeries (𝓞 H)) A).comp PowerSeries.C
  have hg : f.comp g = algebraMap (𝓞 H) C := RingHom.ext hb
  have h := completed w _ g f hf ht hr (fun r hr => by
    rw [← RingHom.comp_apply, hg]
    exact hc r hr)
  dsimp only at h ⊢
  rw [hg] at h
  rw [idealWH,Ideal.map_sup,Ideal.map_map,Ideal.map_span,Set.image_singleton]
  exact h
end
section
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable {ι : Type}
local notation "S" => PowerSeries (𝓞 H)
local notation "P" => MvPolynomial ι S
local notation "Ad" K:arg => adamsEnvelope G K
local notation "PD" K:arg => ramifiedPDEnvelope G (specialFibreIdeal K)
private theorem lift_pd (K : Ideal P)
    (hi : Function.Injective (specialFibreToRat G K))
    (hs : Set.range (specialFibreToRat G K) = (PD K : Set _)) :
    ∃ f : (Ad K) →+* (PD K), Function.Surjective f ∧
      RingHom.ker f = Ideal.span {algebraMap S (Ad K) PowerSeries.X} ∧
      ∀ p : P, f (algebraMap P (Ad K) p) =
        algebraMap (specialFibrePoly H ι) (PD K) (toSpecialFibrePoly H ι p) := by
  let q := toSpecialFibreEnvelope G K
  let u := specialFibreToRat G K
  let f : (Ad K) →+* (PD K) := (u.comp q).codRestrict (PD K).toSubring (fun z => by
    change u (q z) ∈ (PD K : Set _)
    rw [← hs]
    exact ⟨_,rfl⟩)
  refine ⟨f,?_,?_,?_⟩
  · intro z
    have hz : z.val ∈ Set.range u := hs.symm ▸ z.property
    obtain ⟨b,hb⟩ := hz
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a,Subtype.ext hb⟩
  · ext z
    rw [RingHom.mem_ker,Subtype.ext_iff]
    change u (q z) = 0 ↔ _
    rw [← _root_.map_zero u,hi.eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  · intro p
    apply Subtype.ext
    exact (congrArg u (RingHom.congr_fun (polyToSpecialFibreEnvelope_comp G K) p).symm).trans
      (RingHom.congr_fun (specialFibreToRat_comp G K) (toSpecialFibrePoly H ι p))

/-- Nonzero integers of the base act regularly on the ramified divided power envelope. -/
public theorem reg_pd (K : Ideal P) (r : 𝓞 H) (hr : r ≠ 0) :
    IsSMulRegular (PD K) (algebraMap (𝓞 H) (PD K) r) := by
  let A := TensorProduct (𝓞 H) (specialFibrePoly H ι) H
  let t : H →ₐ[𝓞 H] A := Algebra.TensorProduct.includeRight
  have h : algebraMap (𝓞 H) H r ≠ 0 := fun h =>
    hr ((FaithfulSMul.algebraMap_injective (𝓞 H) H) (h.trans (_root_.map_zero _).symm))
  have hu := (isUnit_iff_ne_zero.mpr h).map t
  rw [t.commutes] at hu
  intro z y hz
  exact Subtype.ext (hu.mul_right_inj.mp (congrArg Subtype.val hz))

open scoped nonZeroDivisors in
private theorem reg_h (K : Ideal P) : IsSMulRegular (Ad K) (algebraMap S (Ad K) PowerSeries.X) := by
  have h : IsRegular (algebraMap P (Localization (allDenoms G ι)) (MvPolynomial.C PowerSeries.X)) := by
    rw [isRegular_iff_mem_nonZeroDivisors]
    exact IsLocalization.map_nonZeroDivisors_le (allDenoms G ι) _
      ⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr (MvPolynomial.C_ne_zero.mpr PowerSeries.X_ne_zero), rfl⟩
  intro x y hxy
  exact Subtype.ext (h.left (congrArg Subtype.val hxy))

/-- Reduction of a completed Adams envelope to the completed divided power envelope. -/
public theorem completed_pd (w : HeightOneSpectrum (𝓞 H)) (K : Ideal P)
    (hi : Function.Injective (specialFibreToRat G K))
    (hs : Set.range (specialFibreToRat G K) = (PD K : Set _)) :
    let I := (idealWH w).map (algebraMap S (Ad K))
    let J := w.asIdeal.map (algebraMap (𝓞 H) (PD K))
    let t := of I (Ad K) (algebraMap S (Ad K) PowerSeries.X)
    IsSMulRegular (AdicCompletion I (Ad K)) t ∧
    ∃ u : AdicCompletion I (Ad K) →+* AdicCompletion J (PD K), Function.Surjective u ∧
      RingHom.ker u = Ideal.span {t} ∧ (∀ p : P, u (of I (Ad K) (algebraMap P (Ad K) p)) =
        of J (PD K) (algebraMap (specialFibrePoly H ι) (PD K) (toSpecialFibrePoly H ι p))) := by
  intro I J t
  obtain ⟨f,hf,ht,hp⟩ := lift_pd G K hi hs
  have hb (r : 𝓞 H) : f (algebraMap S (Ad K) (PowerSeries.C r)) = algebraMap (𝓞 H) (PD K) r :=
    hp (MvPolynomial.C (PowerSeries.C r))
  obtain ⟨h,u,hu,he,ho⟩ := envelope w f hf hb ht (reg_h G K) (reg_pd G K)
  refine ⟨h,u,hu,he,fun p => ?_⟩
  rw [ho,hp]

end
end Masullo.PartIV.Shtukas.DirectImage.Adic

namespace Masullo.PartIV.Shtukas.DirectImage.Lift
open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct
open AlgebraicGeometry Opposite Masullo.ADII.Scholze Masullo.ADII.Higher
open AdicCompletion

open Limits
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable {ι : Type}
local notation "S" => PowerSeries (𝓞 H)
local notation "P" => MvPolynomial ι S
local notation "Pr" v:arg K:arg => primeEnvelope G v K
local notation "Ad" K:arg => adamsEnvelope G K

private theorem stable (v : HeightOneSpectrum (𝓞 F)) (K : Ideal P)
    (z : primeEnvelope G v K) :
    locFrobenius G v ι z.val ∈ primeEnvelope G v K := by
  have hδ : dividedFrobenius G v ι z.val ∈ primeEnvelope G v K := by
    have h' (y : Localization (primeDenoms G v ι)) (h : y ∈ primeEnvelope G v K) :
        dividedFrobenius G v ι y ∈ primeEnvelope G v K := by
      rw [primeEnvelope, Algebra.mem_sInf] at h ⊢
      exact fun E he => he.2 y (h E he)
    exact h' _ z.property
  have h := (existsUnique_dividedFrobenius G v ι z.val).exists.choose_spec
  rw [← sub_add_cancel (locFrobenius G v ι z.val) (z.val ^ v.asIdeal.absNorm), ← h]
  exact (primeEnvelope G v K).add_mem
    ((primeEnvelope G v K).mul_mem ((primeEnvelope G v K).algebraMap_mem
      (algebraMap (𝓞 H) P (c.pi v))) hδ)
    ((primeEnvelope G v K).pow_mem z.property _)

private theorem supported (v : HeightOneSpectrum (𝓞 F)) (K : Ideal P) :
    ∃ l : (Pr v K) →+* (Ad K), ∀ p : P,
      l (algebraMap P (Pr v K) p) = algebraMap P (Ad K) (polyFrobenius G v ι p) := by
  let l := (includePrimeLoc G v ι).toRingHom.comp
    ((locFrobenius G v ι).comp (primeEnvelope G v K).val.toRingHom)
  have hl (z : Pr v K) : l z ∈ (Ad K).toSubring :=
    Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨v,_,stable G v K z,rfl⟩)
  refine ⟨l.codRestrict (Ad K).toSubring hl,fun p => Subtype.ext ?_⟩
  have h : locFrobenius G v ι (algebraMap P (Localization (primeDenoms G v ι)) p) =
      algebraMap P _ (polyFrobenius G v ι p) :=
    IsLocalization.map_eq (primeDenoms_stable G v ι) p
  exact (congrArg (includePrimeLoc G v ι) h).trans (AlgHom.commutes _ _)

private theorem for_all {A : Type} [CommRing A] (K : Ideal P) (f : P →+* A)
    (l : ∀ v, ∃ u : (Pr v K) →+* A, ∀ p, u (algebraMap P (Pr v K) p) = f p) :
    ∃ u : (Ad K) →+* A, ∀ p, u (algebraMap P (Ad K) p) = f p := by
  choose u hu using l
  let := f.toAlgebra
  let T := fun v : HeightOneSpectrum (𝓞 F) => CommAlgCat.of P (Pr v K)
  let e := adamsEnvelopeTensorComparison G K
  have : IsIso e := adamsEnvelope_tensor_iso G K
  let d : ∐ T ⟶ CommAlgCat.of P A :=
    Sigma.desc (fun v => CommAlgCat.ofHom { __ := u v, commutes' := hu v })
  let j := (inv e ≫ d).hom
  exact ⟨j.toRingHom, j.commutes⟩

private theorem away {R A : Type} [CommRing R] [CommRing A] (M : Submonoid R)
    (E : Subalgebra R (Localization M)) (a : R →+* A)
    (h : ∀ s : M, IsUnit (a s.val)) :
    ∃ f : E →+* A, ∀ r, f (algebraMap R E r) = a r := by
  let f : Localization M →+* A := IsLocalization.lift (g := a) h
  exact ⟨f.comp E.val.toRingHom, fun r =>
    (IsLocalization.lift_eq («S» := Localization M) h r)⟩

private theorem exists_uncompleted {A : Type} [CommRing A] (K : Ideal P) (v : HeightOneSpectrum (𝓞 F))
    (i : (Ad K) →+* A)
    (hs : ∀ u, u ≠ v → ∀ s : primeDenoms G u ι,
      IsUnit (i (algebraMap P (Ad K) (polyFrobenius G v ι s.val)))) :
    ∃ f : (Ad K) →+* A, ∀ p : P,
      f (algebraMap P (Ad K) p) = i (algebraMap P (Ad K) (polyFrobenius G v ι p)) := by
  let a := i.comp ((algebraMap P (Ad K)).comp (polyFrobenius G v ι))
  apply for_all G K a
  intro u
  by_cases he : u = v
  · subst u
    obtain ⟨l,hl⟩ := supported G v K
    exact ⟨i.comp l, fun p => congrArg i (hl p)⟩
  · exact away (primeDenoms G u ι) (Pr u K) a (hs u he)

variable (x : PlaceIndex F H)
local notation "D" => PowerSeries (HeightOneSpectrum.adicCompletionIntegers H (PlaceIndex.w x))
local notation "V" => HeightOneSpectrum.adicCompletionIntegers H (PlaceIndex.w x)

private theorem d_span (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    Ideal.span {(G.divisionFactor v (j + 1)).constantCoeff} =
      v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) := by
  rw [G.divisionFactor_constantCoeff]
  let f := (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ j)).toAlgHom
  have hf : f.toRingHom.comp (algebraMap (𝓞 F) (𝓞 H)) = algebraMap (𝓞 F) (𝓞 H) :=
    RingHom.ext f.commutes
  change Ideal.span {f.toRingHom (c.pi v)} = _
  simpa only [Ideal.map_span, Set.image_singleton, Ideal.map_map, hf] using
    congrArg (Ideal.map f.toRingHom) (c.generates v)

private theorem unit (u : HeightOneSpectrum (𝓞 F)) (hu : u ≠ x.v) (j : ℕ) :
    IsUnit (localDiscMap x.w (G.divisionFactor u (j+1))) := by
  rw [PowerSeries.isUnit_iff_constantCoeff,localDiscMap,PowerSeries.constantCoeff_map]
  by_contra ht
  have h : (G.divisionFactor u (j+1)).constantCoeff ∈ x.w.asIdeal := by
    have h₀ := x.w.under_maximalIdeal_pow_adicCompletionIntegers (K := H) 1
    rw [pow_one,pow_one] at h₀
    rw [← h₀]
    exact ht
  rw [← Ideal.span_singleton_le_iff_mem, d_span G, Ideal.map_le_iff_le_comap] at h
  let := x.liesOver
  have h' : u.asIdeal ≤ x.v.asIdeal := by
    rw [Ideal.LiesOver.over («P» := x.w.asIdeal) (p := x.v.asIdeal)]
    exact h
  exact hu (HeightOneSpectrum.ext (u.isMaximal.eq_of_le x.v.isPrime.ne_top h'))

private theorem exists_phi {A : Type} [CommRing A] (K : Ideal P)
    (i : (Ad K) →+* A) (b : D →+* A)
    (hb : ∀ s : S, i (algebraMap S (Ad K) s) = b (localDiscMap x.w s)) :
    ∃ f : (Ad K) →+* A, ∀ p : P,
      f (algebraMap P (Ad K) p) = i (algebraMap P (Ad K) (polyFrobenius G x.v ι p)) := by
  apply exists_uncompleted G K x.v i
  intro u hu s
  let a := i.comp ((algebraMap P (Ad K)).comp (polyFrobenius G x.v ι))
  change IsUnit (a s.val)
  suffices primeDenoms G u ι ≤ (IsUnit.submonoid A).comap a from this s.property
  rw [primeDenoms, Submonoid.closure_le]
  rintro _ ⟨j,rfl⟩
  let z := G.divisionFactor u (j+1)
  have h : a (MvPolynomial.C z) = b (G.localFrobenius (canonicalLocalGround g x.liesOver)
      (localDiscMap x.w z)) := by
    dsimp only [a, RingHom.comp_apply, polyFrobenius]
    rw [MvPolynomial.eval₂Hom_C,RingHom.comp_apply]
    exact (hb _).trans (congrArg b (RingHom.congr_fun
      (G.localDiscMap_comp_globalFrobenius (canonicalLocalGround g x.liesOver)) z))
  change IsUnit (a (MvPolynomial.C z))
  rw [h]
  exact ((unit G x u hu j).map _).map _

section
variable {R B : Type} [CommRing R] [CommRing B]
/-- Extend a continuous homomorphism to a map out of the adic completion. -/
public theorem extend (I : Ideal R) (J : Ideal B) [IsAdicComplete J B]
    (f : R →+* B) (hle : I.map f ≤ J) :
    ∃ u : AdicCompletion I R →+* B, ∀ z, u (of I R z) = f z := by
  have hh (n : ℕ) : I ^ n ≤ (J^n).comap f := by
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
    exact Ideal.pow_right_mono hle _
  let v (n) := (Ideal.quotientMap (J^n) f (hh n)).comp (evalₐ I n).toRingHom
  have hv (x : AdicCauchySequence I R) (n : ℕ) :
      v n (mk I R x) = Ideal.Quotient.mk (J^n) (f (x.val n)) := by
    simp only [v,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,evalₐ_mk,
      Ideal.quotientMap_mk]
  have hc {m n : ℕ} (h : m ≤ n) : (Ideal.Quotient.factorPow J h).comp (v n) = v m := by
    ext z
    obtain ⟨x,rfl⟩ := mk_surjective I R z
    rw [RingHom.comp_apply,hv,hv]
    exact congrArg (Ideal.quotientMap (J^m) f (hh m)) (Ideal.mk_eq_mk I h x)
  refine ⟨IsAdicComplete.liftRingHom J v hc,fun z => ?_⟩
  apply (IsHausdorff.eq_iff_smodEq («I» := J)).mpr
  intro n
  rw [SModEq.sub_mem,show J ^ n • (⊤ : Submodule B B) = J ^ n from Ideal.mul_top _,← Ideal.Quotient.eq]
  refine (IsAdicComplete.mk_liftRingHom J v hc n _).trans ?_
  simp only [v,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    evalₐ_of,Ideal.quotientMap_mk]

/-- Approximate an element of the completion modulo an arbitrary ideal power. -/
public theorem approx (I : Ideal R) (hI : I.FG) (x : AdicCompletion I R) (n : ℕ) :
    ∃ z, x - of I R z ∈ (I.map (algebraMap R (AdicCompletion I R)))^n := by
  obtain ⟨z,hz⟩ := (I^n • (⊤ : Submodule R R)).mkQ_surjective (eval I R n x)
  refine ⟨z,?_⟩
  rw [← Ideal.map_pow]
  change x - of I R z ∈ (Ideal.map _ _).restrictScalars R
  rw [← Ideal.smul_top_eq_map, pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker,map_sub,eval_of,hz,sub_self]
end

section
variable {B : Type} [CommRing B]

private theorem div_pow (t h : B) (hr : IsSMulRegular B h) (hd : ∀ z, h ∣ t * z → h ∣ z)
    (n : ℕ) (z : B) (hz : h^n ∣ t * z) : h^n ∣ z := by
  induction n generalizing z with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    rw [pow_succ'] at hz ⊢
    obtain ⟨y,rfl⟩ := hd z ((dvd_mul_right h _).trans hz)
    rw [mul_left_comm] at hz
    exact mul_dvd_mul_left _ (ih _ ((show IsLeftRegular h from hr).dvd_cancel_left.mp hz))

private theorem closed (t h : B) (hr : IsSMulRegular B h) (hd : ∀ z, h ∣ t * z → h ∣ z)
    (hc : IsAdicComplete (Ideal.span {h}) B) (z : B)
    (hz : ∀ n : ℕ, z ∈ Ideal.span {t} ⊔ Ideal.span {h^n}) : t ∣ z := by
  let I := Ideal.span {h}
  have he (n : ℕ) : ∃ y, z - t*y ∈ I ^ n := by
    obtain ⟨a,ha,b,hb,h⟩ := Submodule.mem_sup.mp (hz n)
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp ha
    refine ⟨y,?_⟩
    rw [← h,add_sub_cancel_left,Ideal.span_singleton_pow]
    exact hb
  choose y hy using he
  have hC {l n : ℕ} (hm : l ≤ n) : y l ≡ y n [SMOD (I ^ l • ⊤ : Submodule B B)] := by
    rw [SModEq.sub_mem,show I^l • (⊤ : Submodule B B) = I^l from Ideal.mul_top _,
      Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    apply div_pow t h hr hd
    rw [← Ideal.mem_span_singleton,← Ideal.span_singleton_pow, mul_sub,← sub_sub_sub_cancel_left _ _ z]
    exact (I^l).sub_mem (Ideal.pow_le_pow_right hm (hy n)) (hy l)
  obtain ⟨a,ha⟩ := IsPrecomplete.prec (I := I) inferInstance @hC
  refine ⟨a,(IsHausdorff.eq_iff_smodEq (I := I)).mpr ?_⟩
  intro n
  have hu := SModEq.sub_mem.mp (ha n)
  apply SModEq.sub_mem.mpr
  rw [show I^n • (⊤ : Submodule B B) = I^n from Ideal.mul_top _] at hu ⊢
  have hh := (I^n).add_mem (hy n) ((I^n).mul_mem_left t hu)
  rwa [mul_sub,sub_add_sub_cancel] at hh

private theorem cancel_h (t h : B) (hr : IsSMulRegular B h) (hd : ∀ z, h ∣ t*z → h ∣ z) :
    IsSMulRegular (B ⧸ Ideal.span {t}) (Ideal.Quotient.mk (Ideal.span {t}) h) := by
  change IsLeftRegular (Ideal.Quotient.mk (Ideal.span {t}) h)
  intro x y he
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  dsimp only at he
  rw [← map_mul,← map_mul,Ideal.Quotient.eq,← mul_sub,Ideal.mem_span_singleton] at he
  obtain ⟨z,hz⟩ := he
  obtain ⟨r,rfl⟩ := hd z ⟨_,hz.symm⟩
  rw [mul_left_comm] at hz
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨r,hr hz⟩)
end

section
variable {A B : Type} [CommRing A] [CommRing B]

private theorem away_ext (K : Ideal P) (f g : (Ad K) →+* A) (n : ℕ)
    (he : ∀ p, f (algebraMap P (Ad K) p) = g (algebraMap P (Ad K) p)^n)
    (hd : ∀ s : allDenoms G ι, IsLeftRegular (g (algebraMap P (Ad K) s.val))) :
    ∀ z, f z = g z ^ n := by
  intro z
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (allDenoms G ι) z.val
  have h : z * algebraMap P (Ad K) s.val = algebraMap P (Ad K) a := Subtype.ext hs
  apply (hd s).pow n
  dsimp only
  rw [mul_comm, ← he, ← map_mul, h, he, he, ← mul_pow, ← map_mul, mul_comm, h]

private theorem dense (I : Ideal A) (J : Ideal B) (hI : I.FG) [IsHausdorff J B]
    (f g : AdicCompletion I A →+* B)
    (hf : (I.map (algebraMap A _)).map f ≤ J)
    (hg : (I.map (algebraMap A _)).map g ≤ J)
    (he : ∀ z, f (of I A z) = g (of I A z)) : f = g := by
  apply RingHom.ext
  intro x
  apply (IsHausdorff.eq_iff_smodEq («I» := J)).mpr
  intro n
  rw [SModEq.sub_mem,show J ^ n • (⊤ : Submodule B B) = J ^ n from Ideal.mul_top _,← Ideal.Quotient.eq]
  obtain ⟨z,hz⟩ := approx I hI x n
  have ha (l : AdicCompletion I A →+* B) (hl : (I.map (algebraMap A _)).map l ≤ J) :
      Ideal.Quotient.mk (J^n) (l x) = Ideal.Quotient.mk (J^n) (l (of I A z)) := by
    rw [Ideal.Quotient.eq, ← map_sub]
    have h : (I.map (algebraMap A (AdicCompletion I A)))^n ≤ (J^n).comap l := by
      rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
      exact Ideal.pow_right_mono hl n
    exact h hz
  rw [ha f hf,ha g hg,he]

private theorem lift_powers (t h : A) (J : Ideal A)
    (hd : ∀ n : ℕ, J^(1+n) ≤ Ideal.span {t} ⊔ Ideal.span {h^n})
    (hc : IsAdicComplete (Ideal.span {h}) A)
    (hr : IsSMulRegular A h) (ht : ∀ z, h ∣ t*z → h ∣ z)
    (φ : A →+* A) (hφ : J.map φ ≤ J) (q : ℕ)
    (he : ∀ x (n : ℕ), ∃ z, x-z ∈ J^n ∧ φ z - z^q ∈ Ideal.span {t}) :
    ∀ x, φ x - x^q ∈ Ideal.span {t} := by
  intro x
  rw [Ideal.mem_span_singleton]
  apply closed t h hr ht hc
  intro n
  obtain ⟨z,hz,hh⟩ := he x (1+n)
  have h1 : φ x - φ z ∈ J^(1+n) := by
    rw [← map_sub]
    have hh : J ^ (1+n) ≤ (J^(1+n)).comap φ := by
      rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
      exact Ideal.pow_right_mono hφ _
    exact hh hz
  have h2 : z^q - x^q ∈ J^(1+n) := by
    rw [← Ideal.Quotient.eq,map_pow,map_pow,Ideal.Quotient.eq.mpr hz]
  have h3 := (Ideal.span {t} ⊔ Ideal.span {h^n}).add_mem (hd n h1)
    ((Ideal.span {t} ⊔ Ideal.span {h^n}).add_mem (Ideal.mem_sup_left hh) (hd n h2))
  rwa [sub_add_sub_cancel,sub_add_sub_cancel] at h3

local notation "π" => LocalGround.intMap (canonicalLocalGround g (PlaceIndex.liesOver x))
        (canonicalLocalUniformizer (PlaceIndex.v x))
private theorem d_mod (j : ℕ) :
    PowerSeries.C π ∣ G.localDivisionFactor x.v x.w (j+1) -
      (PowerSeries.X : D) ^ (x.v.asIdeal.absNorm ^ j * (x.v.asIdeal.absNorm-1)) := by
  rw [PowerSeries.C_dvd_iff_map_mk_eq_zero, map_sub,
      G.localDivisionFactor_mod_uniformizer (canonicalLocalGround g x.liesOver)
        _ (canonicalLocalUniformizer_irreducible x.v),map_pow,PowerSeries.map_X,sub_self]
end

section
variable {B : Type} [CommRing B]
local notation "π" => LocalGround.intMap (canonicalLocalGround g (PlaceIndex.liesOver x))
        (canonicalLocalUniformizer (PlaceIndex.v x))
private theorem denom (j : P →+* B)
    (h : ∀ u k, IsLeftRegular (j (MvPolynomial.C (G.divisionFactor u (k+1))))) :
    ∀ s : allDenoms G ι, IsLeftRegular (j s.val) := by
  let L : Submonoid P :=
    { carrier := {p | IsLeftRegular (j p)}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change IsLeftRegular (j (a*b))
        rw [map_mul]
        exact IsLeftRegular.mul ha hb }
  suffices allDenoms G ι ≤ L from fun s => this s.property
  apply iSup_le
  intro u
  apply Submonoid.closure_le.mpr
  rintro _ ⟨k,rfl⟩
  exact h u k

private theorem congr (K : Ideal P) (b : D →+* B) (i f : (Ad K) →+* B)
    (hb : ∀ s, i (algebraMap S (Ad K) s) = b (localDiscMap x.w s))
    (hh : IsSMulRegular B (b PowerSeries.X))
    (hd : ∀ z, b PowerSeries.X ∣ b (PowerSeries.C π)*z → b PowerSeries.X ∣ z)
    (hf : ∀ p : P, f (algebraMap P (Ad K) p) =
      i (algebraMap P (Ad K) (polyFrobenius G x.v ι p))) :
    ∀ z, f z - i z ^ x.v.asIdeal.absNorm ∈ Ideal.span {b (PowerSeries.C π)} := by
  let r := b (PowerSeries.C π)
  let L := Ideal.span {r}
  let q := Ideal.Quotient.mk L
  let j := i.comp (algebraMap P (Ad K))
  have hq (p) : q (i (algebraMap P (Ad K) (polyFrobenius G x.v ι p))) =
      q (j p)^x.v.asIdeal.absNorm := by
    have h0 : algebraMap (𝓞 H) V (c.pi x.v) ∈ Ideal.span {π} := by
      rw [localUniformizer_span_eq_maximalIdeal (canonicalLocalGround g x.liesOver)
        _ (canonicalLocalUniformizer_irreducible _)]
      exact (primeGenerator_uniformizer c x.liesOver).not_isUnit
    have h := polyFrobenius_frobenius G x.v ι p
    rw [IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 H) P, ← Ideal.map_map, ← c.generates,
      Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at h
    change q (j _) = q (j p)^_
    rw [← map_pow,Ideal.Quotient.eq,← map_pow,← map_sub,Ideal.mem_span_singleton]
    apply Dvd.dvd.trans _ (map_dvd j h)
    change r ∣ i (algebraMap S (Ad K) (PowerSeries.C (c.pi x.v)))
    rw [hb,localDiscMap,PowerSeries.map_C]
    exact map_dvd b (map_dvd PowerSeries.C (Ideal.mem_span_singleton.mp h0))
  have h1 (u k) : IsLeftRegular ((q.comp j) (MvPolynomial.C (G.divisionFactor u (k+1)))) := by
    change IsLeftRegular (q (i (algebraMap S (Ad K) (G.divisionFactor u (k+1)))))
    rw [hb]
    by_cases hu : u = x.v
    · subst u
      obtain ⟨n, hn⟩ : ∃ n : ℕ, q (b (G.localDivisionFactor x.v x.w (k+1))) =
          q (b PowerSeries.X) ^ n := by
        refine ⟨x.v.asIdeal.absNorm ^ k * (x.v.asIdeal.absNorm-1), ?_⟩
        rw [← map_pow,Ideal.Quotient.eq,← map_pow,← map_sub,Ideal.mem_span_singleton]
        exact map_dvd b (d_mod G x k)
      change IsLeftRegular (q (b (G.localDivisionFactor x.v x.w (k+1))))
      rw [hn]
      exact (show IsLeftRegular (q (b PowerSeries.X)) from cancel_h r _ hh hd).pow n
    · exact (((unit G x u hu k).map b).map q).isRegular.left
  have h2 := away_ext G K (q.comp f) (q.comp i) x.v.asIdeal.absNorm
    (fun p => by rw [RingHom.comp_apply,hf]; exact hq p) (denom G _ h1)
  intro z
  rw [← Ideal.Quotient.eq, map_pow]
  exact h2 z
end

section
local notation "π" => LocalGround.intMap (canonicalLocalGround g (PlaceIndex.liesOver x))
        (canonicalLocalUniformizer (PlaceIndex.v x))
local notation "M" => Ideal.comap (PowerSeries.constantCoeff (R := V)) (IsLocalRing.maximalIdeal V)
local notation "φ" => IntegralModel.localFrobenius G (canonicalLocalGround g (PlaceIndex.liesOver x))
local notation "I" K:arg => Ideal.map (algebraMap S (Ad K)) (idealWH (PlaceIndex.w x))
local notation "Hat" K:arg => AdicCompletion (I K) (Ad K)
local notation "i" K:arg => algebraMap (Ad K) (Hat K)
local notation "j" K:arg => RingHom.comp (i K) (algebraMap (MvPolynomial _ S) (Ad K))

private theorem max_eq : M = Ideal.span {PowerSeries.C π} ⊔ Ideal.span {PowerSeries.X} := by
  have h : IsLocalRing.maximalIdeal V = Ideal.span {π} :=
    (localUniformizer_span_eq_maximalIdeal (canonicalLocalGround g x.liesOver) _
      (canonicalLocalUniformizer_irreducible _)).symm
  have hh := Disc.map_wh x.w
  rw [idealWH,Ideal.map_sup,Ideal.map_map,Ideal.map_span,Set.image_singleton,
    show localDiscMap x.w PowerSeries.X = PowerSeries.X from PowerSeries.map_X _] at hh
  have he : (localDiscMap x.w).comp PowerSeries.C =
      PowerSeries.C.comp (algebraMap (𝓞 H) V) :=
    RingHom.ext (fun z => PowerSeries.map_C (algebraMap (𝓞 H) V) z)
  rw [he,← Ideal.map_map, x.w.map_asIdeal_adicCompletionIntegers] at hh
  rw [← hh, h,Ideal.map_span,Set.image_singleton]

/-- The local Frobenius preserves the maximal ideal of the disc. -/
public theorem phi_max : (M).map φ ≤ M := by
  rw [max_eq (g := g) x,Ideal.map_sup,Ideal.map_span,Ideal.map_span,
    Set.image_singleton,Set.image_singleton]
  apply sup_le
  · apply le_sup_of_le_left
    rw [Ideal.span_singleton_le_span_singleton,G.localFrobenius_C]
    apply map_dvd
    rw [← Ideal.mem_span_singleton,localUniformizer_span_eq_maximalIdeal _ _
      (canonicalLocalUniformizer_irreducible _)]
    exact (MulEquiv.irreducible_iff _).mpr (localUniformizer_irreducible _ _
      (canonicalLocalUniformizer_irreducible _)) |>.not_isUnit
  · apply le_sup_of_le_right
    rw [Ideal.span_singleton_le_span_singleton,G.localFrobenius_X,← G.X_mul_firstDivisionFactor,
      map_mul,localDiscMap, PowerSeries.map_X]
    exact dvd_mul_right _ _

private theorem base_ext {B : Type} [CommRing B] (J : Ideal B) [IsHausdorff J B]
    (f l : D →+* B) (hf : (M).map f ≤ J) (hl : (M).map l ≤ J)
    (he : ∀ z, f (localDiscMap x.w z) = l (localDiscMap x.w z)) :
    ∀ z, f z = l z := by
  intro z
  apply (IsHausdorff.eq_iff_smodEq («I» := J)).mpr
  intro n
  rw [SModEq.sub_mem,show J ^ n • (⊤ : Submodule B B) = J ^ n from Ideal.mul_top _,← Ideal.Quotient.eq]
  obtain ⟨s,hs⟩ := Disc.local_approx x.w n z
  have h (k : D →+* B) (hk : (M).map k ≤ J) :
      Ideal.Quotient.mk (J^n) (k (localDiscMap x.w s)) = Ideal.Quotient.mk (J^n) (k z) := by
    rw [Ideal.Quotient.eq,← map_sub]
    have h' : M ^ n ≤ (J^n).comap k := by
      rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
      exact Ideal.pow_right_mono hk n
    exact h' hs
  rw [← h _ hf,← h _ hl,he]

private theorem map_i (K : Ideal P) (b : D →+* Hat K)
    (hb : ∀ s, (i K) (algebraMap S (Ad K) s) = b (localDiscMap x.w s)) :
    (I K).map (i K) = (M).map b := by
  have h : (i K).comp (algebraMap S (Ad K)) = b.comp (localDiscMap x.w) := RingHom.ext hb
  rw [Ideal.map_map,h,← Ideal.map_map,Disc.map_wh]

private theorem le_on_base {B : Type} [CommRing B] (J : Ideal B)
    (K : Ideal P) (f : (Ad K) →+* B) (l : D →+* B) (hl : (M).map l ≤ J)
    (he : ∀ s, f (algebraMap S (Ad K) s) = l (localDiscMap x.w s)) :
    (I K).map f ≤ J := by
  have h : f.comp (algebraMap S (Ad K)) = l.comp (localDiscMap x.w) := RingHom.ext he
  rw [Ideal.map_map,h,← Ideal.map_map,Disc.map_wh]
  exact hl

/-- Division factors remain regular in a flat algebra over the local disc. -/
public theorem reg_d {B : Type} [CommRing B] (b : D →+* B) (hb : b.Flat)
    (u : HeightOneSpectrum (𝓞 F)) (k : ℕ) :
    IsLeftRegular (b (localDiscMap x.w (G.divisionFactor u (k+1)))) := by
  by_cases hu : u = x.v
  · subst u
    let := b.toAlgebra
    have : Module.Flat D B := (RingHom.flat_algebraMap_iff (R := D) («S» := B)).mp hb
    have hn : G.localDivisionFactor x.v x.w (k+1) ≠ 0 := by
      intro hz
      have hinj : Function.Injective (localDiscMap x.w) :=
        PowerSeries.map_injective _ (FaithfulSMul.algebraMap_injective _ _)
      have h0 : G.divisionFactor x.v (k+1) = 0 :=
        hinj (hz.trans (_root_.map_zero _).symm)
      have he := d_span G x.v k
      rw [h0,_root_.map_zero,Ideal.span_singleton_zero] at he
      exact Ideal.map_ne_bot_of_ne_bot x.v.ne_bot he.symm
    exact (isSMulRegular_algebraMap_iff B).mpr (IsSMulRegular.of_ne_zero hn)
  exact ((unit G x u hu k).map b).isRegular.left

/-- The Frobenius lift on a completed envelope satisfies the residue power congruence. -/
public theorem phi (K : Ideal P) (b : D →+* Hat K)
    (hb : ∀ s, (i K) (algebraMap S (Ad K) s) = b (localDiscMap x.w s))
    (hc : IsAdicComplete ((M).map b) (Hat K))
    (h₀ : IsAdicComplete (Ideal.span {b PowerSeries.X}) (Hat K))
    (hh : IsSMulRegular (Hat K) (b PowerSeries.X))
    (hd : ∀ z, b PowerSeries.X ∣ b (PowerSeries.C π)*z → b PowerSeries.X ∣ z) :
    ∃ F : (Hat K) →+* (Hat K),
      (∀ p, F ((j K) p) = (j K) (polyFrobenius G x.v ι p)) ∧
      (∀ d, F (b d) = b (φ d)) ∧
      (∀ z, F z - z ^ x.v.asIdeal.absNorm ∈ Ideal.span {b (PowerSeries.C π)}) := by
  let J := (M).map b
  obtain ⟨f,hf⟩ := exists_phi G x K (i K) b hb
  have h1 : (M).map (b.comp φ) ≤ J := by
    rw [← Ideal.map_map]
    exact Ideal.map_mono (phi_max G x)
  have h2 (s : S) : f (algebraMap S (Ad K) s) = b (φ (localDiscMap x.w s)) := by
    have h := hf (MvPolynomial.C s)
    rw [polyFrobenius,MvPolynomial.eval₂Hom_C,RingHom.comp_apply] at h
    exact h.trans ((hb _).trans (congrArg b (RingHom.congr_fun
      (G.localDiscMap_comp_globalFrobenius (canonicalLocalGround g x.liesOver)) s)))
  have h3 : (I K).map f ≤ J := le_on_base G x J K f (b.comp φ) h1 h2
  obtain ⟨F,hF⟩ := extend (I K) J f h3
  have hm := map_i G x K b hb
  have hφ : J.map F ≤ J := by
    change ((M).map b).map F ≤ J
    have eq : F.comp (i K) = f := RingHom.ext hF
    rw [← hm,Ideal.map_map,eq]
    exact h3
  refine ⟨F,fun p => (hF _).trans (hf p),?_,?_⟩
  · apply base_ext x J (F.comp b) (b.comp φ) _ h1
    · intro s
      rw [RingHom.comp_apply,← hb]
      exact (hF _).trans (h2 s)
    · rw [← Ideal.map_map]
      exact hφ
  · have hJ : J = Ideal.span {b (PowerSeries.C π)} ⊔ Ideal.span {b PowerSeries.X} := by
      simp only [J,max_eq (g := g) x,Ideal.map_sup,Ideal.map_span,Set.image_singleton]
    apply lift_powers _ _ J _ h₀ hh hd F hφ
    · intro z n
      obtain ⟨r,hr⟩ := approx (I K) (Ideal.FG.map (IsNoetherian.noetherian _) _) z n
      rw [hm] at hr
      exact ⟨_,hr,by rw [hF]; exact congr G x K b (i K) f hb hh hd hf r⟩
    · intro n
      rw [hJ]
      simpa only [pow_one, Ideal.span_singleton_pow] using
        (Ideal.sup_pow_add_le_pow_sup_pow («I» := Ideal.span {b (PowerSeries.C π)})
          (J := Ideal.span {b PowerSeries.X}) (n := 1) (m := n))

/-- A substitution of variables respecting the two ideals extends to the completions. -/
public theorem rename {κ : Type} (K : Ideal P) (L : Ideal (MvPolynomial κ S)) (r : ι → κ)
    (hKL : K.map (MvPolynomial.rename r).toRingHom ≤ L)
    (b : D →+* Hat K) (c' : D →+* Hat L)
    (hb : ∀ s, (i K) (algebraMap S (Ad K) s) = b (localDiscMap x.w s))
    (hc : ∀ s, (i L) (algebraMap S (Ad L) s) = c' (localDiscMap x.w s))
    (hC : IsAdicComplete ((M).map c') (Hat L)) :
    ∃ F : (Hat K) →+* (Hat L),
      (∀ p, F ((j K) p) = (j L) (MvPolynomial.rename r p)) ∧ (∀ d, F (b d) = c' d) := by
  let J := (M).map c'
  let f := (i L).comp (LTCrystals.envelopeMap G r hKL)
  have hf (p) : f (algebraMap P (Ad K) p) = (j L) (MvPolynomial.rename r p) := by
    dsimp only [f, RingHom.comp_apply]
    rw [LTCrystals.envelopeMap_algebraMap]
  have h2 (s : S) : f (algebraMap S (Ad K) s) = c' (localDiscMap x.w s) := by
    have h := hf (MvPolynomial.C s)
    rw [MvPolynomial.rename_C] at h
    exact h.trans (hc s)
  have h3 : (I K).map f ≤ J := le_on_base G x J K f c' le_rfl h2
  obtain ⟨F,hF⟩ := extend (I K) J f h3
  have hm := map_i G x K b hb
  have hφ : ((M).map b).map F ≤ J := by
    have eq : F.comp (i K) = f := RingHom.ext hF
    rw [← hm,Ideal.map_map,eq]
    exact h3
  refine ⟨F,fun p => (hF _).trans (hf p),?_⟩
  apply base_ext x J (F.comp b) c' _ le_rfl
  · intro s
    rw [RingHom.comp_apply,← hb]
    exact (hF _).trans (h2 s)
  · rw [← Ideal.map_map]
    exact hφ

/-- Uniqueness on completed envelopes for linear extensions of polynomial maps. -/
public theorem ext_h {B : Type} [CommRing B] (K : Ideal P) (b : D →+* Hat K)
    (hb : ∀ s, (i K) (algebraMap S (Ad K) s) = b (localDiscMap x.w s))
    (c' : D →+* B) (hC : IsAdicComplete ((M).map c') B)
    (hreg : ∀ u k, IsLeftRegular (c' (localDiscMap x.w (G.divisionFactor u (k+1)))))
    (f l : (Hat K) →+* B)
    (hf : ∀ s, f (b s) = c' s) (hl : ∀ s, l (b s) = c' s)
    (he : ∀ p : P, f ((j K) p) = l ((j K) p)) : f = l := by
  have cont (v : (Hat K) →+* B) (hv : ∀ s, v (b s) = c' s) :
      ((I K).map (i K)).map v ≤ (M).map c' := by
    rw [map_i G x K b hb, Ideal.map_map,show v.comp b = c' from RingHom.ext hv]
  apply dense (I K) ((M).map c') (Ideal.FG.map (IsNoetherian.noetherian _) _)
    f l (cont _ hf) (cont _ hl)
  have hh (u k) : IsLeftRegular ((l.comp (RingHom.comp (i K) (algebraMap P (Ad K)))) (MvPolynomial.C (G.divisionFactor u (k+1)))) := by
    change IsLeftRegular (l ((i K) (algebraMap S (Ad K) (G.divisionFactor u (k+1)))))
    rw [hb,hl]
    exact hreg u k
  intro z
  exact (away_ext G K (f.comp (i K)) (l.comp (i K)) 1
    (fun p => (he p).trans (pow_one _).symm) (denom G _ hh) z).trans (pow_one _)

/-- Uniqueness on completed envelopes for Frobenius-semilinear extensions. -/
public theorem ext_phi {B : Type} [CommRing B] (K : Ideal P) (b : D →+* Hat K)
    (hb : ∀ s, (i K) (algebraMap S (Ad K) s) = b (localDiscMap x.w s))
    (c' : D →+* B) (hC : IsAdicComplete ((M).map (c'.comp φ)) B) (hflat : c'.Flat)
    (f l : (Hat K) →+* B)
    (hf : ∀ s, f (b s) = c' (φ s)) (hl : ∀ s, l (b s) = c' (φ s))
    (he : ∀ p : P, f ((j K) p) = l ((j K) p)) : f = l := by
  refine ext_h G x K b hb (c'.comp φ) hC ?_ f l hf hl he
  intro u k
  by_cases hu : u = x.v
  · subst u
    change IsLeftRegular (c' (φ (G.localDivisionFactor x.v x.w (k+1))))
    rw [G.localFrobenius_divisionFactor_succ]
    exact reg_d G x c' hflat x.v (k+1)
  exact ((unit G x u hu k).map (c'.comp φ)).isRegular.left
end

end Masullo.PartIV.Shtukas.DirectImage.Lift
