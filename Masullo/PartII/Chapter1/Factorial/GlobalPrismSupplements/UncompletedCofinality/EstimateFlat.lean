module

public import Mathlib.RingTheory.Smooth.StandardSmooth
public import StacksFrontier.AlgebraicGeometry.Crystalline.DividedPowerEnvelope.SmoothFlat
import Masullo.GeneralBases.PDPoly
import Mathlib.RingTheory.DividedPowers.RatAlgebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Algebra.GroupWithZero.Action.Regular
public import TauCeti.RingTheory.DividedPowers.PDFiltration
import StacksFrontier.RingTheory.DividedPowers.Polynomial.SetIndexedReindex
import StacksFrontier.RingTheory.Flat.QuotientMap
import TauCeti.RingTheory.DividedPowers.DPMorphism

/-! Complete, Part II, Chapter 1.

Flatness and torsion-freeness inputs for the proof of Lemma II.1.3.3.1 and Lemma II.1.4.3.1,
pp. 145–150: on a smooth presentation over a torsion-free base with the zero divided power ideal,
the quotients of the divided power envelope by its divided power filtration are flat over `ℤ`, the
quotients of the polynomial ring by powers of the kernel are `ℤ`-torsion-free, and
ring maps out of the envelope into a torsion-free ring are determined on the image of the
polynomial ring.
-/

public section
noncomputable section
namespace Masullo.ADIV.AllOrders

open CategoryTheory Crystalline
open scoped TensorProduct Pointwise

universe u

section Trunc
open DividedPowers

private theorem p28ii143_hom_ext_pd {K : DividedPowerRing.{u}} {B : Type u} [CommRing B] {i : K →+* B}
    {J : Ideal B} {hJ : K.ideal.map i ≤ J}
    (Q : DividedPowerEnvelope K i J hJ) {T : DividedPowerRing.{u}}
    (f g : DPMorphism Q.object.dividedPowers T.dividedPowers)
    (h : f.toRingHom.comp Q.algebraMap.toRingHom = g.toRingHom.comp Q.algebraMap.toRingHom) :
    f = g := by
  apply envelopeHom_ext Q T f g _ h
  apply DPMorphism.ext
  funext x
  change f.toRingHom (Q.structureMap.toRingHom x) = g.toRingHom (Q.structureMap.toRingHom x)
  rw [← Q.algebraMap_comp]
  exact RingHom.congr_fun h (i x)

private theorem p28ii143_flat_saturated {B : Type*} [CommRing B] (J : Ideal B)
    (h : ∀ (k : ℕ), k ≠ 0 → ∀ x : B, k • x ∈ J → x ∈ J) :
    Module.Flat ℤ (B ⧸ J) := by
  have : HasUniqueDiv (B ⧸ J) := hasUniqueDiv_iff_isSMulRegular.mpr fun k hk => by
    apply IsSMulRegular.of_right_eq_zero_of_smul
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h k hk x
      (Ideal.Quotient.eq_zero_iff_mem.mp ((map_nsmul (Ideal.Quotient.mk J) k x).trans hz)))
  infer_instance

private theorem p28ii143_saturated_of_flat {B : Type*} [CommRing B] (J : Ideal B)
    (hf : Module.Flat ℤ (B ⧸ J)) (k : ℕ) (hk : k ≠ 0) (x : B) (hx : k • x ∈ J) : x ∈ J := by
  have := Module.isTorsionFree_int_iff_hasUniqueDiv.mp (Module.Flat.isTorsionFree (R := ℤ) (M := B ⧸ J))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (nsmul_eq_zero_iff_right hk).mp
  rw [← map_nsmul, Ideal.Quotient.eq_zero_iff_mem]
  exact hx

private theorem p28ii143_polynomial_saturated {K : Type*} [CommRing K] [IsAddTorsionFree K] (d n k : ℕ)
    (hk : k ≠ 0) (b : PDPoly K d) (hb : k • b ∈ (PDPoly.gamma K d).pdFiltration n) :
    b ∈ (PDPoly.gamma K d).pdFiltration n := by
  have coeff (y : PDPoly K d) : y ∈ (PDPoly.gamma K d).pdFiltration n ↔
      ∀ a : Fin d →₀ ℕ, a.degree < n → (PDPoly.basis K d).repr y a = 0 := by
    have e := congrArg (fun W : Submodule K (PDPoly K d) => y ∈ W)
      (PDPoly.pdFiltration_eq_span K d n)
    refine (Iff.of_eq e).trans ((PDPoly.basis K d).mem_span_image.trans
      (Finsupp.support_subset_iff.trans ?_))
    simp only [Set.mem_ofPred_eq, not_le]
  apply (coeff b).mpr
  intro a ha
  apply (nsmul_eq_zero_iff_right hk).mp
  simpa only [map_nsmul, Finsupp.smul_apply] using (coeff _).mp hb a ha

private theorem p28ii143_eq_filtration_of_ideal {B : Type*} [CommRing B] [IsAddTorsionFree B]
    {I J : Ideal B} (h : I = J) (γ : DividedPowers I) (δ : DividedPowers J) :
    γ.pdFiltration = δ.pdFiltration := by
  subst J
  congr 1
  apply γ.ext δ
  intro n x hx
  apply eq_of_nsmul_eq_nsmul_of_addCommute (Nat.factorial_ne_zero n) (AddCommute.all _ _)
  simp only [nsmul_eq_mul, factorial_mul_dpow_eq_pow _ hx]

-- Reindex the polynomial model by Fin d so the divided monomial basis applies.
private theorem p28ii143_model_flat {K : DividedPowerRing.{u}} [IsAddTorsionFree K] (hK : K.ideal = ⊥) (d n : ℕ) :
    let Q := polynomialModelEnvelopeX (A := K) (ULift.{u} (Fin d))
    Module.Flat ℤ (Q.object ⧸ Q.object.dividedPowers.pdFiltration n) := by
  let W := ULift.{u} (Fin d)
  let e := setIndexedDividedPowerPolynomialReindexEquiv K (Equiv.ulift : W ≃ Fin d)
  let γ := setIndexedDividedPowerPolynomialDividedPowers K W
  let δ := setIndexedDividedPowerPolynomialDividedPowers K (Fin d)
  have he := (setIndexedDividedPowerPolynomialReindexEquiv_isDPMorphism K
    (Equiv.ulift : W ≃ Fin d)).map_pdFiltration_le n
  have hi := (setIndexedDividedPowerPolynomialReindexEquiv_symm_isDPMorphism K
    (Equiv.ulift : W ≃ Fin d)).map_pdFiltration_le n
  have hJ : dividedPowerPolynomialIdeal K.ideal (Fin d) = PDPoly.augIdeal K d := by
    rw [dividedPowerPolynomialIdeal, hK, Ideal.map_bot, ← Ideal.zero_eq_bot, zero_add]
    refine (positiveIdeal_eq_span_variableMonomials K (Fin d)).trans ?_
    refine Eq.trans ?_ (PDPoly.augIdeal_eq_span K d).symm
    apply congrArg (Ideal.span (α := PDPoly K d))
    ext x
    simp only [Set.mem_ofPred_eq, Nat.pos_iff_ne_zero, PDPoly.dpow_X]
    rfl
  have : IsAddTorsionFree (PDPoly K d) := (PDPoly.basis K d).isAddTorsionFree
  have heq := p28ii143_eq_filtration_of_ideal (B := PDPoly K d) hJ δ (PDPoly.gamma K d)
  apply p28ii143_flat_saturated (γ.pdFiltration n)
  intro k hk x hx
  have hx' : k • e x ∈ δ.pdFiltration n := (map_nsmul e k x) ▸
    Ideal.map_le_iff_le_comap.mp he hx
  have hm : e x ∈ δ.pdFiltration n := by
    have hm (y : PDPoly K d) := congrArg (fun t : ℕ → Ideal (PDPoly K d) => y ∈ t n) heq
    exact (hm _).mpr (p28ii143_polynomial_saturated d n k hk _ ((hm _).mp hx'))
  exact (e.symm_apply_apply x) ▸ Ideal.map_le_iff_le_comap.mp hi hm

-- Over the zero base PD ideal the image of the equations generates the PD ideal.
private theorem p28ii143_ideal_minimal {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {B : Type u} [CommRing B] {i : K →+* B} {J : Ideal B} {hle : K.ideal.map i ≤ J}
    (Q : DividedPowerEnvelope K i J hle) {H : Ideal Q.object}
    (hH : IsSubDPIdeal Q.object.dividedPowers H) (hJ : J.map Q.algebraMap.toRingHom ≤ H) :
    Q.object.ideal ≤ H := by
  classical
  let T := DividedPowerRing.of Q.object H (hH.dividedPowers Q.object.dividedPowers)
  let base : DPMorphism K.dividedPowers T.dividedPowers := .mk'
    (IsDPMorphism.on_span K.dividedPowers T.dividedPowers (hK.trans Ideal.span_empty.symm)
      (f := Q.structureMap.toRingHom) (fun _ h => h.elim) (fun _ h => h.elim))
  let t := IdealPair.Hom.ofRingHom (I := J) (J := T.ideal) Q.algebraMap.toRingHom hJ
  let v := (Q.homEquiv T base).symm ⟨t, IdealPair.Hom.ext_toRingHom _ _ Q.algebraMap_comp⟩
  have hv : v.val.toRingHom.comp Q.algebraMap.toRingHom = Q.algebraMap.toRingHom := by
    exact congrArg IdealPair.Hom.toRingHom ((Q.homEquiv_apply T base v).symm.trans
      (congrArg Subtype.val ((Q.homEquiv T base).apply_symm_apply _)))
  let incl : DPMorphism T.dividedPowers Q.object.dividedPowers := .mk' (hH.isDPMorphism _)
  have he : incl.comp v.val = DPMorphism.id _ := p28ii143_hom_ext_pd Q _ _ hv
  intro x hx
  have hx' := v.val.ideal_comp (Ideal.mem_map_of_mem v.val.toRingHom hx)
  have h : v.val.toRingHom x = x := RingHom.congr_fun (congrArg DPMorphism.toRingHom he) x
  exact h ▸ hx'

private theorem p28ii143_base_change_filtration {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {B B' : Type u} [CommRing B] [CommRing B'] [Algebra B B']
    {i : K →+* B} {i' : K →+* B'} {J : Ideal B} {J' : Ideal B'}
    {hle : K.ideal.map i ≤ J} {hle' : K.ideal.map i' ≤ J'}
    (Q : DividedPowerEnvelope K i J hle) (Q' : DividedPowerEnvelope K i' J' hle')
    (hc : i' = (algebraMap B B').comp i) (hj : J' = J.map (algebraMap B B')) (n : ℕ) :
    (Q.object.dividedPowers.pdFiltration n).map (envelopeAlgebraMapHom Q Q' hc hj.ge).toRingHom =
      Q'.object.dividedPowers.pdFiltration n := by
  let g := envelopeAlgebraMapHom Q Q' hc hj.ge
  apply g.isDPMorphism.map_pdFiltration_eq
  apply le_antisymm g.ideal_comp
  apply p28ii143_ideal_minimal hK Q' (isSubDPIdeal_map g.isDPMorphism)
  have he : Q'.algebraMap.toRingHom.comp (algebraMap B B') = g.toRingHom.comp Q.algebraMap.toRingHom :=
    (RingHom.ext (envelopeAlgebraMapHom_algebraMap Q Q' hc hj.ge)).symm
  refine (congrArg (Ideal.map Q'.algebraMap.toRingHom) hj).le.trans ?_
  rw [Ideal.map_map, he, ← Ideal.map_map]
  exact Ideal.map_mono Q.algebraMap.ideal_comp

-- The flat coordinate map induces a flat map on envelopes, then on truncations.
private theorem p28ii143_local_quotient_flat {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥) [IsAddTorsionFree K]
    {B : Type u} [CommRing B] [Algebra K B] {d : ℕ} (t : ULift.{u} (Fin d) → B)
    (ht : (MvPolynomial.aeval t : MvPolynomial _ K →ₐ[K] B).toRingHom.Flat)
    {J : Ideal B} (hj : J = K.ideal.map (algebraMap K B) ⊔ Ideal.span (Set.range t))
    {hle : K.ideal.map (algebraMap K B) ≤ J} (Q : DividedPowerEnvelope K (algebraMap K B) J hle)
    (n : ℕ) : Module.Flat ℤ (Q.object ⧸ Q.object.dividedPowers.pdFiltration n) := by
  let W := ULift.{u} (Fin d)
  let B₁ := MvPolynomial W K
  let : Algebra B₁ B := (MvPolynomial.aeval t).toRingHom.toAlgebra
  have : IsScalarTower K B₁ B := IsScalarTower.of_algebraMap_eq fun a => ((MvPolynomial.aeval t).commutes a).symm
  have : Module.Flat B₁ B := ht
  let Q₁ := polynomialModelEnvelopeX (A := K) W
  have hi := IsScalarTower.algebraMap_eq K B₁ B
  have hJJ := map_polynomialModelIdeal_aeval t hj
  let g := envelopeAlgebraMapHom Q₁ Q hi hJJ.ge
  let : Algebra B₁ Q₁.object := Q₁.algebraMap.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := exists_envelope_tensor_equiv_of_flat Q₁ Q hi hJJ
  have hcomp : e.toRingHom.comp (algebraMap Q₁.object (Q₁.object ⊗[B₁] B)) = g.toRingHom := by
    ext x
    change e (x ⊗ₜ[B₁] 1) = g.toRingHom x
    rw [he, map_one, mul_one]
  have hg : g.toRingHom.Flat := hcomp ▸ (RingHom.flat_algebraMap_iff.mpr
    (inferInstance : Module.Flat Q₁.object (Q₁.object ⊗[B₁] B))).comp (RingHom.Flat.of_bijective e.bijective)
  let I := Q₁.object.dividedPowers.pdFiltration n
  have heq := p28ii143_base_change_filtration hK Q₁ Q hi hJJ n
  rw [← heq]
  let j := Ideal.quotientMap (I.map g.toRingHom) g.toRingHom Ideal.le_comap_map
  have h : (algebraMap ℤ (Q₁.object ⧸ I)).Flat := RingHom.flat_algebraMap_iff.mpr (p28ii143_model_flat hK d n)
  apply RingHom.flat_algebraMap_iff.mp
  exact (Subsingleton.elim (j.comp (algebraMap ℤ _)) (algebraMap ℤ _)) ▸
    h.comp (RingHom.flat_quotientMap g.toRingHom hg I)

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. On a flat-coordinate cover the quotient of the ordinary divided power envelope (over the zero divided power ideal of a torsion-free base) by the nth step of its divided power filtration is flat over ℤ. -/
theorem pdFiltration_quotient_flat {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥) [IsAddTorsionFree K]
    {B : Type u} [CommRing B] [Algebra K B] {J : Ideal B} {hle : K.ideal.map (algebraMap K B) ≤ J}
    (Q : DividedPowerEnvelope K (algebraMap K B) J hle) (hc : HasLocalFlatCoordinates (A := K) J)
    (n : ℕ) : Module.Flat ℤ (Q.object ⧸ Q.object.dividedPowers.pdFiltration n) := by
  let I := Q.object.dividedPowers.pdFiltration n
  apply p28ii143_flat_saturated I
  intro k hk x hx
  apply Submodule.mem_of_span_eq_top_of_smul_pow_mem I
    (Q.algebraMap.toRingHom '' (flatCoordinateElements (A := K) J ∪ (J : Set B)))
    (by rw [← Ideal.map_span, span_flatCoordinateElements_union_eq_top hc, Ideal.map_top])
  rintro ⟨_, b, hb, rfl⟩
  rcases hb with ⟨c, t, ht, hj⟩ | hb
  · let B' := Localization.Away b
    let Q' := dividedPowerEnvelope K (algebraMap K B') (J.map (algebraMap B B'))
      (map_algebraMap_localization_le hle b)
    let g := envelopeMapOfAlgebra le_rfl Q Q'
    let : Algebra Q.object Q'.object := g.toRingHom.toAlgebra
    have := isLocalization_away_envelopeMapOfAlgebra b rfl Q Q'
    obtain ⟨hf, hr⟩ := exists_ulift_coordinates t ht
    have hflat := p28ii143_local_quotient_flat hK (t ∘ ULift.down) hf (by rwa [hr]) Q' n
    have hmap : I.map (algebraMap Q.object Q'.object) = Q'.object.dividedPowers.pdFiltration n :=
      p28ii143_base_change_filtration hK Q Q' (IsScalarTower.algebraMap_eq K B B') rfl n
    have hx' : algebraMap Q.object Q'.object x ∈ I.map (algebraMap Q.object Q'.object) := by
      rw [hmap]
      apply p28ii143_saturated_of_flat _ hflat k hk
      rw [← map_nsmul, ← hmap]
      exact Ideal.mem_map_of_mem _ hx
    obtain ⟨_, ⟨j, rfl⟩, hh⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff
        (Submonoid.powers (Q.algebraMap.toRingHom b)) Q'.object I x).mp hx'
    exact ⟨j, hh⟩
  · exact ⟨n, I.mul_mem_right x (Q.object.dividedPowers.pow_le_pdFiltration n
      (Ideal.pow_mem_pow (Q.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hb)) n))⟩


end Trunc

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. Universal property of a divided power envelope: a ring map `b` out of the presented ring into a divided power ring, compatible with the base, extends to a divided power morphism from the envelope. -/
theorem envelopeHom_exists {R₀ : DividedPowerRing.{u}} {B : Type u} [CommRing B]
    {g : R₀ →+* B} {L : Ideal B} {hL : R₀.ideal.map g ≤ L}
    (E : DividedPowerEnvelope R₀ g L hL) (T : DividedPowerRing.{u}) (b : B →+* T)
    (hb : L.map b ≤ T.ideal)
    (ha : R₀.dividedPowers.IsDPMorphism T.dividedPowers (b.comp g)) :
    ∃ k : E.object →+* T, k.comp E.algebraMap.toRingHom = b ∧
      E.object.dividedPowers.IsDPMorphism T.dividedPowers k := by
  let a := DividedPowers.DPMorphism.mk' ha
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom g hL) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom b hb, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (E.homEquiv T a).symm t
  refine ⟨q.val.toRingHom, ?_, q.val.isDPMorphism⟩
  have h := congrArg Subtype.val ((E.homEquiv T a).apply_symm_apply t)
  rw [E.homEquiv_apply] at h
  exact congrArg IdealPair.Hom.toRingHom h

private theorem p28ii143_envelope_hom_ext {R₀ : DividedPowerRing.{u}} {B : Type u} [CommRing B]
    {g : R₀ →+* B} {L : Ideal B} {hL : R₀.ideal.map g ≤ L}
    (E : DividedPowerEnvelope R₀ g L hL) (T : DividedPowerRing.{u})
    {k k' : E.object →+* T}
    (hk : E.object.dividedPowers.IsDPMorphism T.dividedPowers k)
    (hk' : E.object.dividedPowers.IsDPMorphism T.dividedPowers k')
    (h : k.comp E.algebraMap.toRingHom = k'.comp E.algebraMap.toRingHom) : k = k' := by
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext E T (.mk' hk) (.mk' hk') ?_ h)
  have hcomp : k.comp E.structureMap.toRingHom = k'.comp E.structureMap.toRingHom := by
    rw [← E.algebraMap_comp, ← RingHom.comp_assoc, ← RingHom.comp_assoc, h]
  apply DividedPowers.DPMorphism.ext
  funext x
  exact DFunLike.congr_fun hcomp x

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. Every ring map out of the zero divided power ring is a divided power morphism. -/
theorem isDPMorphism_botDPRing {R₀ : Type u} [CommRing R₀] (T : DividedPowerRing.{u})
    (h : (botDPRing R₀) →+* T) :
    (botDPRing R₀).dividedPowers.IsDPMorphism T.dividedPowers h := by
  refine ⟨?_, ?_⟩
  · exact (Ideal.map_bot (f := h)).le.trans bot_le
  · intro n x hx
    have hx0 : x = 0 := Ideal.mem_bot.mp hx
    subst hx0
    by_cases hn : n = 0
    · subst hn
      rw [(botDPRing R₀).dividedPowers.dpow_zero (Ideal.zero_mem _), map_one,
        map_zero, T.dividedPowers.dpow_zero (Ideal.zero_mem _)]
    · rw [(botDPRing R₀).dividedPowers.dpow_eval_zero hn, map_zero,
        T.dividedPowers.dpow_eval_zero hn]

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. Two ring maps from the ordinary divided power envelope of a polynomial presentation over the zero divided power ideal into an additively torsion-free ring that agree on the presented ring coincide. -/
theorem dpEnvelope_hom_ext_of_isAddTorsionFree
    {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B]
    {g : (botDPRing R₀) →+* B} {L : Ideal B} {hL : (botDPRing R₀).ideal.map g ≤ L}
    (E : DividedPowerEnvelope (botDPRing R₀) g L hL)
    {T : Type u} [CommRing T] [IsAddTorsionFree T]
    {f₁ f₂ : E.object →+* T}
    (h : f₁.comp E.algebraMap.toRingHom = f₂.comp E.algebraMap.toRingHom) : f₁ = f₂ := by
  let S : Subring E.object := RingHom.eqLocus f₁ f₂
  let I_S : Ideal S := E.object.ideal.comap S.subtype
  have hdp_mem : ∀ (n : ℕ) (x : S), E.object.dividedPowers.dpow n x.val ∈ S := by
    intro n x
    by_cases hx : x.val ∈ E.object.ideal
    · change f₁ (E.object.dividedPowers.dpow n x.val) = f₂ (E.object.dividedPowers.dpow n x.val)
      have hmul : n.factorial • f₁ (E.object.dividedPowers.dpow n x.val) =
          n.factorial • f₂ (E.object.dividedPowers.dpow n x.val) := by
        rw [← map_nsmul, ← map_nsmul, nsmul_eq_mul,
          E.object.dividedPowers.factorial_mul_dpow_eq_pow hx, map_pow, map_pow]
        exact congrArg (· ^ n) x.property
      apply sub_eq_zero.mp
      apply (nsmul_eq_zero_iff_right (Nat.factorial_ne_zero n)).mp
      rw [smul_sub, sub_eq_zero]
      exact hmul
    · rw [E.object.dividedPowers.dpow_null hx]
      exact S.zero_mem
  let δ : DividedPowers I_S :=
    { dpow := fun n x => ⟨E.object.dividedPowers.dpow n x.val, hdp_mem n x⟩
      dpow_null := fun {n x} hx => Subtype.ext (E.object.dividedPowers.dpow_null hx)
      dpow_zero := fun {x} hx => Subtype.ext (E.object.dividedPowers.dpow_zero hx)
      dpow_one := fun {x} hx => Subtype.ext (E.object.dividedPowers.dpow_one hx)
      dpow_mem := fun {n x} hn hx => E.object.dividedPowers.dpow_mem hn hx
      dpow_add := fun {n x y} hx hy => Subtype.ext (by
        change E.object.dividedPowers.dpow n (x.val + y.val) =
          S.subtype (∑ k ∈ Finset.HasAntidiagonal.antidiagonal n,
            (⟨E.object.dividedPowers.dpow k.1 x.val, hdp_mem k.1 x⟩ *
             ⟨E.object.dividedPowers.dpow k.2 y.val, hdp_mem k.2 y⟩ : S))
        rw [map_sum]
        exact E.object.dividedPowers.dpow_add hx hy)
      dpow_mul := fun {n a x} hx => Subtype.ext (E.object.dividedPowers.dpow_mul hx)
      mul_dpow := fun {m n x} hx => Subtype.ext (by
        have h := E.object.dividedPowers.mul_dpow (m := m) (n := n) (x := x.val) hx
        exact h)
      dpow_comp := fun {m n x} hn hx => Subtype.ext (by
        have h := E.object.dividedPowers.dpow_comp (m := m) (n := n) (x := x.val) hn hx
        exact h) }
  let S_dp : DividedPowerRing.{u} := .of S I_S δ
  have hsub_dp : S_dp.dividedPowers.IsDPMorphism E.object.dividedPowers S.subtype :=
    ⟨Ideal.map_comap_le, fun {_} _ _ => rfl⟩
  let bS : B →+* S_dp :=
    E.algebraMap.toRingHom.codRestrict S (fun x => RingHom.congr_fun h x)
  have hbS : L.map bS ≤ S_dp.ideal := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact E.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hx)
  obtain ⟨s, hs_comp, hs_dp⟩ := envelopeHom_exists E S_dp bS hbS (isDPMorphism_botDPRing S_dp _)
  have hcomp_dp : E.object.dividedPowers.IsDPMorphism E.object.dividedPowers (S.subtype.comp s) :=
    ⟨by
        rw [← Ideal.map_map]
        exact (Ideal.map_mono hs_dp.1).trans hsub_dp.1,
     fun {n} x hx => by
        exact (hsub_dp.2 (s x) (hs_dp.1 (Ideal.mem_map_of_mem s hx))).trans
          (congrArg S.subtype (hs_dp.2 x hx))⟩
  have hid_dp : E.object.dividedPowers.IsDPMorphism E.object.dividedPowers (RingHom.id E.object) :=
    ⟨by rw [Ideal.map_id], fun {_} _ _ => rfl⟩
  have hid : S.subtype.comp s = RingHom.id E.object := by
    apply p28ii143_envelope_hom_ext E E.object hcomp_dp hid_dp
    rw [RingHom.comp_assoc, hs_comp, RingHom.id_comp]
    ext x
    rfl
  ext y
  have hy : y = (s y).val := (RingHom.congr_fun hid y).symm
  rw [hy]
  exact (s y).property

private theorem p28ii143_isAddTorsionFree_of_flat {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [IsAddTorsionFree R] [Module.Flat R S] : IsAddTorsionFree S := by
  have hdiv : HasUniqueDiv S := hasUniqueDiv_iff_isSMulRegular.mpr fun n hn => by
    have hl : IsLeftRegular (n : R) := fun x y hxy => by
      apply sub_eq_zero.mp
      apply (nsmul_eq_zero_iff_right hn).mp
      rw [smul_sub, nsmul_eq_mul, nsmul_eq_mul, sub_eq_zero]
      exact hxy
    have hreg : IsRegular (n : R) :=
      ⟨hl, fun x y hxy => hl (by
        dsimp only at hxy ⊢
        rw [mul_comm (n : R) x, mul_comm (n : R) y]
        exact hxy)⟩
    have hsmul := Module.Flat.isSMulRegular_of_isRegular (M := S) hreg
    intro x y hxy
    apply hsmul
    change (n : R) • x = (n : R) • y
    rw [Algebra.smul_def, map_natCast, Algebra.smul_def, map_natCast,
      ← nsmul_eq_mul, ← nsmul_eq_mul]
    exact hxy
  infer_instance

private theorem p28ii143_isLocalization_away_quotient {B : Type u} [CommRing B] (J : Ideal B) (g : B) :
    letI : Algebra (B ⧸ J) (Localization.Away g ⧸ J.map (algebraMap B (Localization.Away g))) :=
      (Ideal.quotientMap _ (algebraMap B (Localization.Away g)) Ideal.le_comap_map).toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk J g)
      (Localization.Away g ⧸ J.map (algebraMap B (Localization.Away g))) := by
  let φ : (B ⧸ J) →+* (Localization.Away g ⧸ J.map (algebraMap B (Localization.Away g))) :=
    Ideal.quotientMap _ (algebraMap B (Localization.Away g)) Ideal.le_comap_map
  let _ : Algebra (B ⧸ J) (Localization.Away g ⧸ J.map (algebraMap B (Localization.Away g))) :=
    φ.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    have hg : IsUnit (algebraMap B (Localization.Away g) g) := IsLocalization.Away.algebraMap_isUnit g
    have hpow : IsUnit (algebraMap B (Localization.Away g) (g ^ k)) := by
      rw [map_pow]
      exact hg.pow k
    have hmap : φ (Ideal.Quotient.mk J g ^ k) =
        Ideal.Quotient.mk _ (algebraMap B (Localization.Away g) (g ^ k)) := by
      rw [← map_pow, Ideal.quotientMap_mk]
    change IsUnit (φ (Ideal.Quotient.mk J g ^ k))
    rw [hmap]
    exact hpow.map _
  · intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨b, ⟨s, k, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers g) z
    refine ⟨⟨Ideal.Quotient.mk J b, ⟨Ideal.Quotient.mk J g ^ k, k, rfl⟩⟩, ?_⟩
    change Ideal.Quotient.mk _ z * φ (Ideal.Quotient.mk J g ^ k) = φ (Ideal.Quotient.mk J b)
    rw [← map_pow, Ideal.quotientMap_mk, Ideal.quotientMap_mk, ← map_mul, hz]
  · intro x₁ x₂ h
    obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
    obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
    change Ideal.Quotient.mk _ (algebraMap B (Localization.Away g) b₁) =
      Ideal.Quotient.mk _ (algebraMap B (Localization.Away g) b₂) at h
    have hsub : algebraMap B (Localization.Away g) (b₁ - b₂) ∈
        J.map (algebraMap B (Localization.Away g)) := by
      rw [map_sub]
      exact Ideal.Quotient.eq.mp h
    obtain ⟨⟨⟨j, hj⟩, ⟨s, hs⟩⟩, hjs⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g) (Localization.Away g)).mp hsub
    have hjs' : algebraMap B (Localization.Away g) ((b₁ - b₂) * s) =
        algebraMap B (Localization.Away g) j := by
      rw [map_mul]
      exact hjs
    obtain ⟨⟨t, ht⟩, hts⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers g)
      (S := Localization.Away g) hjs'
    obtain ⟨k₁, rfl⟩ := hs
    obtain ⟨k₂, rfl⟩ := ht
    refine ⟨⟨Ideal.Quotient.mk J g ^ (k₂ + k₁), k₂ + k₁, rfl⟩, ?_⟩
    change Ideal.Quotient.mk J g ^ (k₂ + k₁) * Ideal.Quotient.mk J b₁ =
      Ideal.Quotient.mk J g ^ (k₂ + k₁) * Ideal.Quotient.mk J b₂
    rw [← map_pow, ← map_mul, ← map_mul]
    apply Ideal.Quotient.eq.mpr
    rw [← mul_sub, pow_add, mul_assoc]
    have hmem : g ^ k₂ * j ∈ J := J.mul_mem_left _ hj
    have hts' : g ^ k₂ * ((b₁ - b₂) * g ^ k₁) = g ^ k₂ * j := hts
    rw [mul_comm (b₁ - b₂) (g ^ k₁), ← mul_assoc] at hts'
    rw [← mul_assoc, hts']
    exact hmem

private theorem p28ii143_mvPolynomial_quotient_pow_free (R₀ : Type u) [CommRing R₀] (c r : ℕ) :
    Module.Free R₀ (MvPolynomial (Fin c) R₀ ⧸
      (Ideal.span (Set.range (MvPolynomial.X : Fin c → MvPolynomial (Fin c) R₀))) ^ r) := by
  let P := MvPolynomial (Fin c) R₀
  let I : Ideal P := Ideal.span (Set.range MvPolynomial.X)
  let deg : (Fin c →₀ ℕ) → ℕ := fun d => d.sum fun _ k => k
  let D := {d : Fin c →₀ ℕ // deg d < r}
  have hcoeff_add : ∀ (p q : P) (d : Fin c →₀ ℕ), (p + q).coeff d = p.coeff d + q.coeff d :=
    fun p q d => by rw [AddMonoidAlgebra.coeff_add]; rfl
  have hcoeff_zero : ∀ d : Fin c →₀ ℕ, (0 : P).coeff d = 0 :=
    fun d => by rw [AddMonoidAlgebra.coeff_zero]; rfl
  have hmem_iff : ∀ p : P, p ∈ I ^ r ↔ ∀ d : Fin c →₀ ℕ, deg d < r → p.coeff d = 0 := by
    intro p
    constructor
    · intro hp
      have hsub : ∀ k, I ^ k ≤
          { carrier := {q : P | ∀ d, deg d < k → q.coeff d = 0}
            add_mem' := fun ha hb d hd => by rw [hcoeff_add, ha d hd, hb d hd, add_zero]
            zero_mem' := fun d _ => hcoeff_zero d
            smul_mem' := fun q₁ q₂ hq₂ d hd => by
              classical
              rw [smul_eq_mul, MvPolynomial.coeff_mul]
              apply Finset.sum_eq_zero
              rintro ⟨d₁, d₂⟩ h12
              rw [Finset.HasAntidiagonal.mem_antidiagonal] at h12
              have hdeg2 : deg d₂ < k := by
                have hadd : deg d₁ + deg d₂ = deg d := by
                  simp only [deg, ← h12]
                  exact (Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)).symm
                omega
              rw [hq₂ d₂ hdeg2, mul_zero] } := by
        intro k
        induction k with
        | zero =>
          intro q _ d hd
          omega
        | succ k ih =>
          rw [pow_succ']
          refine Ideal.mul_le.mpr ?_
          intro a ha b hb d hd
          have ha' : a ∈ I := ha
          refine Submodule.span_induction (p := fun a _ =>
              ∀ d, deg d < k + 1 → (a * b).coeff d = 0) ?_ ?_ ?_ ?_ ha' d hd
          · rintro _ ⟨i, rfl⟩ d hd
            classical
            by_cases hi : 1 ≤ d i
            · have hsum : Finsupp.single i 1 + (d - Finsupp.single i 1) = d := by
                ext j
                by_cases hj : j = i
                · subst hj
                  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
                  omega
                · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj,
                    Nat.sub_zero, zero_add]
              rw [← hsum, MvPolynomial.coeff_X_mul]
              apply ih hb
              have hdeg : deg (d - Finsupp.single i 1) + 1 = deg d := by
                calc deg (d - Finsupp.single i 1) + 1
                    = deg (Finsupp.single i 1) + deg (d - Finsupp.single i 1) := by
                        simp only [deg, Finsupp.sum_single_index]; omega
                  _ = deg (Finsupp.single i 1 + (d - Finsupp.single i 1)) := by
                        simp only [deg]
                        exact (Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)).symm
                  _ = deg d := by rw [hsum]
              omega
            · rw [MvPolynomial.coeff_mul]
              apply Finset.sum_eq_zero
              rintro ⟨d₁, d₂⟩ h12
              rw [Finset.HasAntidiagonal.mem_antidiagonal] at h12
              have hne : d₁ ≠ Finsupp.single i 1 := by
                intro heq
                have hi1 : d₁ i = 1 := by rw [heq, Finsupp.single_eq_same]
                have hdi : d i = d₁ i + d₂ i := by rw [← h12, Finsupp.add_apply]
                omega
              simp only [MvPolynomial.coeff_X, hne.symm, ↓reduceIte, zero_mul]
          · intro d _; rw [zero_mul, hcoeff_zero]
          · intro a₁ a₂ _ _ h1 h2 d hd
            rw [add_mul, hcoeff_add, h1 d hd, h2 d hd, add_zero]
          · intro q a₁ _ h1 d hd
            classical
            rw [smul_eq_mul, mul_assoc, MvPolynomial.coeff_mul]
            apply Finset.sum_eq_zero
            rintro ⟨d₁, d₂⟩ h12
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at h12
            have hdeg2 : deg d₂ < k + 1 := by
              have hadd : deg d₁ + deg d₂ = deg d := by
                simp only [deg, ← h12]
                exact (Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)).symm
              omega
            rw [h1 d₂ hdeg2, mul_zero]
      exact hsub r hp
    · intro hp
      rw [MvPolynomial.as_sum p]
      apply Submodule.sum_mem
      intro d hd
      have hge : r ≤ deg d := by
        by_contra hlt
        exact (MvPolynomial.mem_support_iff.mp hd) (hp d (Nat.lt_of_not_ge hlt))
      rw [MvPolynomial.monomial_eq]
      apply Ideal.mul_mem_left
      have hprod : (∏ i ∈ d.support, (MvPolynomial.X i : P) ^ d i) ∈ I ^ deg d := by
        have h1 : (∏ i ∈ d.support, (MvPolynomial.X i : P) ^ d i) ∈
            ∏ i ∈ d.support, I ^ d i :=
          Ideal.prod_mem_prod fun i _ =>
            Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _
        rwa [Finset.prod_pow_eq_pow_sum] at h1
      exact Ideal.pow_le_pow_right hge hprod
  let π : P →ₗ[R₀] (D →₀ R₀) :=
    { toFun := fun p => Finsupp.subtypeDomain (fun d => deg d < r)
        (Finsupp.filter (fun d => deg d < r) p.coeff)
      map_add' := fun p₁ p₂ => by
        ext ⟨d, hd⟩
        change (if deg d < r then (p₁ + p₂).coeff d else 0) =
          (if deg d < r then p₁.coeff d else 0) + (if deg d < r then p₂.coeff d else 0)
        simp only [hd, ↓reduceIte, hcoeff_add]
      map_smul' := fun s p => by
        ext ⟨d, hd⟩
        change (if deg d < r then (s • p).coeff d else 0) =
          s * (if deg d < r then p.coeff d else 0)
        simp only [hd, ↓reduceIte]
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul] }
  have hπ_apply : ∀ (p : P) (d : D), π p d = p.coeff d.val := fun p d => by
    change (if deg d.val < r then p.coeff d.val else 0) = p.coeff d.val
    simp only [d.property, ↓reduceIte]
  have hker : LinearMap.ker π = (I ^ r).restrictScalars R₀ := by
    ext p
    rw [LinearMap.mem_ker]
    change π p = 0 ↔ p ∈ I ^ r
    rw [hmem_iff]
    constructor
    · intro hp d hd
      have h0 := DFunLike.congr_fun hp ⟨d, hd⟩
      rwa [hπ_apply] at h0
    · intro hp
      ext ⟨d, hd⟩
      rw [hπ_apply]
      exact hp d hd
  have hsurj : Function.Surjective π := by
    intro f
    refine ⟨∑ d ∈ f.support, MvPolynomial.monomial d.val (f d), ?_⟩
    ext d'
    rw [hπ_apply]
    classical
    have hsum_coeff : ∀ (s : Finset D),
        (∑ d ∈ s, MvPolynomial.monomial d.val (f d)).coeff d'.val =
        ∑ d ∈ s, (MvPolynomial.monomial d.val (f d)).coeff d'.val := by
      intro s
      induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty, hcoeff_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hcoeff_add, ih]
    rw [hsum_coeff]
    simp only [MvPolynomial.coeff_monomial, Subtype.val_inj]
    rw [Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hmem).symm
  let e : (P ⧸ (I ^ r).restrictScalars R₀) ≃ₗ[R₀] (D →₀ R₀) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective π hsurj)
  exact Module.Free.of_equiv e.symm

/-- Paper: Complete Lemma II.1.4.3.1, p. 150. A torsion-free ring injects into its rationalization ℚ ⊗ K. -/
theorem rational_includeRight_injective (K : Type u) [CommRing K] [IsAddTorsionFree K] :
    Function.Injective (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := K)) := by
  let _ : Algebra K (TensorProduct ℤ ℚ K) := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid K (Submonoid.pos ℤ)
  have _ : IsLocalization M (TensorProduct ℤ ℚ K) := IsLocalization.tensorRight _ _
  refine IsLocalization.injective (TensorProduct ℤ ℚ K) (M := M) ?_
  rintro _ ⟨n, hn, rfl⟩
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (ne_of_gt hn)).mp (by
    simpa only [zsmul_eq_mul, eq_intCast, mul_comm, mul_zero] using hx)
/-- Paper: Complete Lemma II.1.4.3.1, p. 150. Over a torsion-free base with zero divided power ideal, for an ideal with local flat coordinates the quotient of the polynomial ring by any power of the ideal is ℤ-torsion-free (the ordinary conormal filtration argument). -/
theorem quotient_pow_isAddTorsionFree {R₀ : DividedPowerRing.{u}}
    [IsAddTorsionFree R₀] (hK : R₀.ideal = ⊥) {ι : Type u} (K₀' : Ideal (MvPolynomial ι R₀))
    (hloc : Crystalline.HasLocalFlatCoordinates (A := R₀) K₀') (r : ℕ) :
    IsAddTorsionFree (MvPolynomial ι R₀ ⧸ K₀' ^ r) := by
  let P₀ := MvPolynomial ι R₀
  let Q := P₀ ⧸ K₀' ^ r
  have hflat : (algebraMap R₀ Q).Flat := by
    refine RingHom.OfLocalizationSpanTarget.ofIsLocalization
      RingHom.Flat.ofLocalizationSpanTarget RingHom.Flat.respectsIso
      (algebraMap R₀ Q)
      ((Ideal.Quotient.mk (K₀' ^ r)) ''
        (Crystalline.flatCoordinateElements (A := R₀) K₀' ∪ (K₀' : Set P₀)))
      (by
        rw [← Ideal.map_span, Crystalline.span_flatCoordinateElements_union_eq_top hloc,
          Ideal.map_top]) ?_
    rintro ⟨_, g, hg, rfl⟩
    rcases hg with ⟨c, t, ht, htJ⟩ | hgJ
    · let B' := Localization.Away g
      let Q' := B' ⧸ (K₀' ^ r).map (algebraMap P₀ B')
      let φ : Q →+* Q' := Ideal.quotientMap _ (algebraMap P₀ B') Ideal.le_comap_map
      let _ : Algebra Q Q' := φ.toAlgebra
      refine ⟨Q', inferInstance, inferInstance, p28ii143_isLocalization_away_quotient (K₀' ^ r) g, ?_⟩
      let R := MvPolynomial (Fin c) R₀
      let I_R : Ideal R := (Ideal.span (Set.range (MvPolynomial.X : Fin c → R))) ^ r
      let _ : Algebra R B' := (MvPolynomial.aeval t).toRingHom.toAlgebra
      have _ : IsScalarTower R₀ R B' := IsScalarTower.of_algebraMap_eq fun _ => by
        change algebraMap R₀ B' _ = MvPolynomial.aeval t (MvPolynomial.C _)
        rw [MvPolynomial.aeval_C]
      have hmapI : I_R.map (algebraMap R B') = (K₀' ^ r).map (algebraMap P₀ B') := by
        rw [Ideal.map_pow, Ideal.map_pow]
        congr 1
        rw [htJ, hK, Ideal.map_bot, bot_sup_eq,
          Ideal.map_span, ← Set.range_comp]
        congr 1
        ext y
        simp only [Set.mem_range, Function.comp_apply]
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨i, (MvPolynomial.aeval_X t i).symm⟩
        · rintro ⟨i, rfl⟩
          exact ⟨i, MvPolynomial.aeval_X t i⟩
      let e1 : Q' ≃ₐ[B'] (B' ⧸ I_R.map (algebraMap R B')) :=
        Ideal.quotientEquivAlgOfEq B' hmapI.symm
      let e2 : (B' ⧸ I_R.map (algebraMap R B')) ≃ₐ[B'] TensorProduct R B' (R ⧸ I_R) :=
        Algebra.TensorProduct.quotIdealMapEquivTensorQuot B' I_R
      let e : Q' ≃+* TensorProduct R B' (R ⧸ I_R) := (e1.trans e2).toRingEquiv
      have hflat1 : (algebraMap R₀ (R ⧸ I_R)).Flat := by
        rw [RingHom.flat_algebraMap_iff]
        have _ := p28ii143_mvPolynomial_quotient_pow_free R₀ c r
        exact Module.Flat.of_free
      have hflat2 : (Algebra.TensorProduct.includeRight (R := R) (A := B') (B := R ⧸ I_R)).toRingHom.Flat := by
        have _ : Module.Flat R B' := RingHom.flat_algebraMap_iff.mp ht
        have h1 : (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R ⧸ I_R) (B := B')).toRingHom.Flat := by
          let _ : Algebra (R ⧸ I_R) (TensorProduct R (R ⧸ I_R) B') :=
            Algebra.TensorProduct.leftAlgebra
          change (algebraMap (R ⧸ I_R) (TensorProduct R (R ⧸ I_R) B')).Flat
          rw [RingHom.flat_algebraMap_iff]
          infer_instance
        have h2 : (Algebra.TensorProduct.includeRight (R := R) (A := B') (B := R ⧸ I_R)).toRingHom =
            (Algebra.TensorProduct.comm R (R ⧸ I_R) B').toRingHom.comp
              (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R ⧸ I_R) (B := B')).toRingHom :=
          RingHom.ext fun _ => rfl
        rw [h2]
        exact RingHom.Flat.comp h1
          (RingHom.Flat.of_bijective (Algebra.TensorProduct.comm R (R ⧸ I_R) B').bijective)
      have hcomp : e.toRingHom.comp ((algebraMap Q Q').comp (algebraMap R₀ Q)) =
          (Algebra.TensorProduct.includeRight (R := R) (A := B') (B := R ⧸ I_R)).toRingHom.comp
            (algebraMap R₀ (R ⧸ I_R)) := by
        ext x
        change (e2 (e1 (Ideal.Quotient.mk _ (algebraMap R₀ B' x)))) =
          (1 : B') ⊗ₜ[R] algebraMap R₀ (R ⧸ I_R) x
        have h1 : e1 (Ideal.Quotient.mk _ (algebraMap R₀ B' x)) =
            Ideal.Quotient.mk _ (algebraMap R B' (algebraMap R₀ R x)) := by
          rw [← IsScalarTower.algebraMap_apply R₀ R B']
          rfl
        rw [h1]
        change Algebra.TensorProduct.quotIdealMapEquivTensorQuot B' I_R
          (Ideal.Quotient.mk _ (algebraMap R B' (algebraMap R₀ R x))) = _
        rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk]
        have hsm : algebraMap R B' (algebraMap R₀ R x) = (algebraMap R₀ R x) • (1 : B') := by
          rw [Algebra.smul_def, mul_one]
        rw [hsm, TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          ← IsScalarTower.algebraMap_apply R₀ R (R ⧸ I_R)]
      have hflat_tot := RingHom.Flat.comp hflat1 hflat2
      rw [← hcomp] at hflat_tot
      have he_inv : (algebraMap Q Q').comp (algebraMap R₀ Q) =
          e.symm.toRingHom.comp (e.toRingHom.comp ((algebraMap Q Q').comp (algebraMap R₀ Q))) := by
        ext x
        exact (e.symm_apply_apply _).symm
      rw [he_inv]
      exact RingHom.Flat.comp hflat_tot (RingHom.Flat.of_bijective e.symm.bijective)
    · refine ⟨Localization.Away (Ideal.Quotient.mk (K₀' ^ r) g), inferInstance, inferInstance,
        inferInstance, ?_⟩
      have hnil : (Ideal.Quotient.mk (K₀' ^ r) g) ^ r = 0 := by
        rw [← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hgJ r)
      have _ : Subsingleton (Localization.Away (Ideal.Quotient.mk (K₀' ^ r) g)) :=
        IsLocalization.subsingleton
          (M := Submonoid.powers (Ideal.Quotient.mk (K₀' ^ r) g)) ⟨r, hnil⟩
      rw [← IsScalarTower.algebraMap_eq R₀ Q (Localization.Away (Ideal.Quotient.mk (K₀' ^ r) g)),
        RingHom.flat_algebraMap_iff]
      exact Module.Flat.of_free
  have _ : Module.Flat R₀ Q := RingHom.flat_algebraMap_iff.mp hflat
  exact p28ii143_isAddTorsionFree_of_flat (R := R₀) (S := Q)



end Masullo.ADIV.AllOrders
