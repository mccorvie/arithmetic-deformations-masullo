module

public import Masullo.AppendixA.Envelopes.ExactLayers
import Masullo.AppendixA.CoordinateChange.FlagFaceMaps_Reduction_Imports

/-! Complete, Appendix A, Propositions A.3.3.20 and A.3.6.11.

Specialization of an inclusion over a common quotient. Write the classical
target envelope in translated PD variables over the source envelope, and use
the joint factorial series of Part I to integrate in each new direction.
Polynomial identities extend to mixed symbols by clearing scalar denominators,
then to all coefficients by continuity at the diagonal precisions. -/

noncomputable section
namespace Masullo.ADI.FaceReduction
open CategoryTheory Crystalline Masullo.ADII.Affine.ClassicalCech
open Masullo.ADII (h jacksonPolynomial qInt jacksonShift)
open scoped Classical Pointwise TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section Torsion

variable {R : Type} [CommRing R] [Algebra S R] (T : PolynomialPresentation R)
local notation "P" => P[T.vars]

private theorem torsionFree : IsAddTorsionFree T.data.classicalEnvelope.object := by
  let V : ADII.Presentation P R :=
    { toAmbient := T.data.toAmbient
      indSmooth := ObjectProperty.le_ind (fun A : CommAlgCat S => Algebra.Smooth S A) _
        (inferInstance : Algebra.Smooth S P)
      smooth := T.data.smooth
      ε := T.data.ε
      onto := T.data.onto }
  obtain ⟨ι, hi, -⟩ := ADII.local_integral_fiber_embedding V ⟨T.vars, ⟨AlgEquiv.refl⟩⟩
  have ht : IsAddTorsionFree V.C := by
    constructor
    intro n hn x y _ hxy
    apply hi
    apply smul_right_injective _ (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)
    simpa only [Nat.cast_smul_eq_nsmul, map_nsmul] using congrArg ι hxy
  let E (I : Ideal P) := ordinaryEnvelope (botDPRing (P ⧸ I)) (RingHom.id _)
    ((RingHom.ker T.data.ε.toRingHom).map (Ideal.Quotient.mk I))
    ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le)
  suffices eq : ADII.level (algebraMap P P (algebraMap S P h)) 1 = hIdeal P by
    change IsAddTorsionFree (E (hIdeal P)).object
    rw [← eq]
    exact ht
  rw [ADII.level, pow_one, Algebra.algebraMap_self_apply]
  rfl

private theorem completion_torsionFree (D : DividedPowerRing.{0}) [IsAddTorsionFree D] :
    IsAddTorsionFree (pdCompletion D) := by
  let F := pdSystem D.dividedPowers
  constructor
  intro n hn x y _ hxy
  have hr : Function.Injective ((n : D) * ·) := by
    intro a b hab
    apply eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
    simpa only [nsmul_eq_mul] using hab
  let G : System D := ⟨D.dividedPowers.pdFiltration, D.dividedPowers.pdFiltration_antitone⟩
  apply F.regular (n : D) hr (G.factorial_shrinks n (Nat.pos_of_ne_zero hn))
  rw [map_natCast]
  exact (nsmul_eq_mul n x).symm.trans (hxy.trans (nsmul_eq_mul n y))

end Torsion

section Fibre

variable {R : Type} [CommRing R] [Algebra S R] (T : PolynomialPresentation R)
local notation "P" => P[T.vars]
local notation "E" => T.data.classicalEnvelope
local notation "D" => T.data.classicalEnvelope.object

private def red : P →+* D :=
  (E).algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal P))

private theorem red_h : red T (MvPolynomial.C h) = 0 := by
  have hh : MvPolynomial.C h ∈ hIdeal P := Ideal.subset_span (Set.mem_singleton _)
  exact (congrArg (E).algebraMap.toRingHom (Ideal.Quotient.eq_zero_iff_mem.mpr hh)).trans
    (map_zero _)

private theorem red_mem {x : P} (hx : T.data.ε x = 0) : red T x ∈ (D).ideal :=
  (E).algebraMap.ideal_comp (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr hx)))

private theorem extend (B : DividedPowerRing.{0}) (p : P →+* B)
    (hh : p (MvPolynomial.C h) = 0) (hp : ∀ x, T.data.ε x = 0 → p x ∈ B.ideal) :
    ∃ f : D ⟶ B, ∀ x, f (red T x) = p x := by
  have hk : hIdeal P ≤ RingHom.ker p := (Ideal.span_singleton_le_iff_mem _).mpr hh
  let q := Ideal.Quotient.lift (hIdeal P) p hk
  have hq : ((RingHom.ker T.data.ε.toRingHom).map (Ideal.Quotient.mk (hIdeal P))).map q ≤ B.ideal := by
    rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
    exact fun x hx ↦ hp x (RingHom.mem_ker.mp hx)
  obtain ⟨f, hf⟩ := exists_lift (E) B q hq
  exact ⟨f, fun x ↦ RingHom.congr_fun hf (Ideal.Quotient.mk _ x)⟩

private theorem extend_ext {B : DividedPowerRing.{0}} (f g : D ⟶ B)
    (he : ∀ x, f (red T x) = g (red T x)) : f = g := by
  apply lift_ext (E) B
  apply RingHom.ext
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact he x

end Fibre

section Translation

variable {n m k : ℕ} (v : Fin n ↪ Fin m)

private theorem var_cases (w : Fin k ≃ {i : Fin m // i ∉ Set.range v}) (i : Fin m) : (∃ j, v j = i) ∨ ∃ j, (w j).val = i := by
  by_cases hi : i ∈ Set.range v
  · exact Or.inl hi
  obtain ⟨j, hj⟩ := w.surjective ⟨i, hi⟩
  exact Or.inr ⟨j, congrArg Subtype.val hj⟩

private theorem poly_ext (w : Fin k ≃ {i : Fin m // i ∉ Set.range v}) {B : Type} [CommRing B] (f g : P[m] →+* B)
    (he : ∀ x, f (MvPolynomial.rename v x) = g (MvPolynomial.rename v x))
    (hw : ∀ i, f (MvPolynomial.X (w i).val) = g (MvPolynomial.X (w i).val)) : f = g := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simpa only [MvPolynomial.rename_C] using he (MvPolynomial.C a)
  · intro i
    rcases var_cases v w i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simpa only [MvPolynomial.rename_X] using he (MvPolynomial.X j)
    · exact hw j

/-- Substitute a lift of the augmentation plus a fresh variable. -/
private theorem shift (w : Fin k ≃ {i : Fin m // i ∉ Set.range v}) (B : DividedPowerRing.{0}) (c : P[n] →+* B)
    (p : P[m] →ₐ[S] P[n]) (hp : ∀ x, p (MvPolynomial.rename v x) = x)
    (z : Fin k → B) (hz : ∀ j, z j ∈ B.ideal) :
    ∃ f : P[m] →+* B, (∀ x, f (MvPolynomial.rename v x) = c x) ∧
      (∀ j, f (MvPolynomial.X (w j).val) = c (p (MvPolynomial.X (w j).val)) + z j) ∧
      ∀ x, c (p x) ∈ B.ideal → f x ∈ B.ideal := by
  let b := c.comp p.toRingHom
  let f := MvPolynomial.eval₂Hom (b.comp MvPolynomial.C)
    (fun i ↦ b (MvPolynomial.X i) + if hi : i ∈ Set.range v then 0 else z (w.symm ⟨i, hi⟩))
  have ht : f.comp (MvPolynomial.rename v).toRingHom = c := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change f (MvPolynomial.rename v (MvPolynomial.C a)) = _
      rw [MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C]
      exact congrArg c ((congrArg p (MvPolynomial.rename_C v a)).symm.trans (hp _))
    · intro j
      change f (MvPolynomial.rename v (MvPolynomial.X j)) = _
      rw [MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X', dite_eq_left (Set.mem_range_self j),
        add_zero]
      exact congrArg c ((congrArg p (MvPolynomial.rename_X v j)).symm.trans (hp _))
  have hw (j : Fin k) : f (MvPolynomial.X (w j).val) = b (MvPolynomial.X (w j).val) + z j := by
    rw [MvPolynomial.eval₂Hom_X', dite_eq_right (w j).property]
    congr 2
    exact w.symm_apply_apply j
  refine ⟨f, RingHom.congr_fun ht, hw, fun x hx ↦ ?_⟩
  let q := Ideal.Quotient.mk B.ideal
  have e : q.comp f = q.comp b := by
    apply poly_ext v w
    · intro y
      change q (f (MvPolynomial.rename v y)) = q (c (p (MvPolynomial.rename v y)))
      rw [hp, show f (MvPolynomial.rename v y) = c y from RingHom.congr_fun ht y]
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply, hw, map_add,
        show q (z i) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hz i), add_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    ((RingHom.congr_fun e x).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hx))

end Translation

section Relative
open Column

variable {R Q : Type} [CommRing R] [Algebra S R] [CommRing Q] [Algebra S Q]
  (T : PolynomialPresentation R) (U : PolynomialPresentation Q) (v : Fin T.vars ↪ Fin U.vars)
  {k : ℕ}
local notation "inc" => MvPolynomial.rename v (R := S)
local notation "D" => T.data.classicalEnvelope.object
local notation "B" => U.data.classicalEnvelope.object
local notation "W" => polynomialPD D k
local notation "c" => polynomialCoeff D k

/-- Lift the new variables through the old augmentation, fixing the old variables. -/
private theorem retract (e : R ≃ₐ[S] Q) (he : ∀ x, U.data.ε (inc x) = e (T.data.ε x)) :
    ∃ p : P[U.vars] →ₐ[S] P[T.vars], (∀ x, p (inc x) = x) ∧
      ∀ x, U.data.ε (inc (p x)) = U.data.ε x := by
  let a (i : Fin U.vars) : P[T.vars] :=
    if hi : i ∈ Set.range v then MvPolynomial.X (Classical.choose hi)
    else Classical.choose (T.data.onto (e.symm (U.data.ε (MvPolynomial.X i))))
  have ha (j : Fin T.vars) : a (v j) = MvPolynomial.X j :=
    (dite_eq_left (Set.mem_range_self j)).trans
      (congrArg MvPolynomial.X (v.injective (Classical.choose_spec (Set.mem_range_self j))))
  let p : P[U.vars] →ₐ[S] P[T.vars] := MvPolynomial.aeval a
  have hp : p.comp inc = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.aeval_X, ha, AlgHom.id_apply]
  have hε : (U.data.ε.comp inc).comp p = U.data.ε := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.comp_apply]
    by_cases hi : i ∈ Set.range v
    · obtain ⟨j, rfl⟩ := hi
      rw [ha, MvPolynomial.rename_X]
    · rw [he, show a i = _ from dite_eq_right hi, Classical.choose_spec (T.data.onto _),
        e.apply_symm_apply]
  exact ⟨p, AlgHom.congr_fun hp, AlgHom.congr_fun hε⟩

/-- Paper: Complete (A.3.3.43), p. 481. Translate the new variables and use the
two universal properties. The old PD ideal is retained in the joint PD ideal. -/
private theorem relativeIso (w : Fin k ≃ {i : Fin U.vars // i ∉ Set.range v})
    (e : R ≃ₐ[S] Q) (he : ∀ x, U.data.ε (inc x) = e (T.data.ε x)) :
    ∃ (φ : B ≅ W) (b : Fin k → D),
      (∀ x, φ.hom (red U (inc x)) = c (red T x)) ∧
      ∀ j, φ.hom (red U (MvPolynomial.X (w j).val)) =
        c (b j) + (show W from PDPoly.X D k j) := by
  obtain ⟨p, hp, hε⟩ := retract T U v e he
  let Y (j : Fin k) := MvPolynomial.X (w j).val (R := S)
  let b (j : Fin k) := red T (p (Y j))
  let z (j : Fin k) := red U (Y j) - red U (inc (p (Y j)))
  have hz (j : Fin k) : z j ∈ (B).ideal := by
    dsimp only [z]
    rw [← map_sub]
    exact red_mem U (by rw [map_sub, hε, sub_self])
  obtain ⟨q, hq, hqY, hqI⟩ := shift v w W ((c).toRingHom.comp (red T)) p hp
    (PDPoly.X D k) (polynomial_X_mem D k)
  have hqh : q (MvPolynomial.C h) = 0 := by
    rw [← MvPolynomial.rename_C v, hq, RingHom.comp_apply, red_h, map_zero]
  have hq' (x) (hx : U.data.ε x = 0) : q x ∈ (W).ideal := by
    apply hqI
    apply (c).ideal_comp
    apply Ideal.mem_map_of_mem
    apply red_mem T
    exact e.injective (by rw [← he, hε, hx, map_zero])
  obtain ⟨f, hf⟩ := extend U W q hqh hq'
  have hfT (x) : f (red U (inc x)) = c (red T x) := (hf _).trans (hq _)
  have hfY (j) : f (red U (Y j)) = c (b j) + (show W from PDPoly.X D k j) := (hf _).trans (hqY _)
  have hh : ((red U).comp (inc).toRingHom) (MvPolynomial.C h) = 0 := by
    change red U (inc (MvPolynomial.C h)) = 0
    rw [MvPolynomial.rename_C, red_h]
  obtain ⟨u, hu⟩ := extend T B ((red U).comp (inc).toRingHom) hh
    (fun x hx ↦ red_mem U (x := inc x) (by rw [he, hx, map_zero]))
  obtain ⟨g, hg, hgX⟩ := (polynomialPD_lift D k B u (fun j ↦ ⟨z j, hz j⟩)).exists
  have hgT (x) : g (c (red T x)) = red U (inc x) :=
    (ConcreteCategory.congr_hom hg _).trans (hu x)
  have huf : u ≫ f = c := by
    apply extend_ext T
    intro x
    exact (congrArg f.toRingHom (hu x)).trans (hfT x)
  have hfg : f ≫ g = 𝟙 B := by
    apply extend_ext U
    suffices eq : g.toRingHom.comp (f.toRingHom.comp (red U)) = red U from RingHom.congr_fun eq
    apply poly_ext v w
    · exact fun x ↦ (congrArg g.toRingHom (hfT x)).trans (hgT x)
    · intro j
      refine (congrArg g.toRingHom (hfY j)).trans ?_
      rw [map_add]
      exact (congrArg₂ (· + ·) (hgT (p (Y j))) (hgX j)).trans (add_sub_cancel ..)
  have hgf : g ≫ f = 𝟙 W := by
    apply (polynomialPD_lift D k W c (fun j ↦ ⟨PDPoly.X D k j, polynomial_X_mem D k j⟩)).unique
    · refine ⟨by rw [← Category.assoc, hg, huf], fun j ↦ ?_⟩
      refine (congrArg f.toRingHom (hgX j)).trans ?_
      change f.toRingHom (red U (Y j) - red U (inc (p (Y j)))) = PDPoly.X D k j
      rw [map_sub]
      exact (congrArg₂ (· - ·) (hfY j) (hfT (p (Y j)))).trans (add_sub_cancel_left ..)
    · exact ⟨Category.comp_id _, fun _ ↦ rfl⟩
  exact ⟨⟨f, g, hfg, hgf⟩, b, hfT, hfY⟩

end Relative

section Specialization
variable {R : Type} [CommRing R] [Algebra S R] (T : PolynomialPresentation R)
local notation "P" => P[T.vars]
local notation "M" => T.data.completedModule
local notation "D" => T.data.classicalEnvelope.object
local notation "G" => pdSystem T.data.classicalEnvelope.object.dividedPowers

/-- Projection to the special fibre in any chosen classical PD coordinates.
The diagonal residue formula gives continuity at every factorial precision. -/
private theorem specialize (hr : T.data.RegularEquations) {B : DividedPowerRing.{0}}
    (φ : D ≅ B) :
    ∃ s : M →+ pdCompletion B, Function.Surjective s ∧
      (∀ x, s x = 0 ↔ ∃ y, x = h • y) ∧
      (∀ n, ∃ m, ∀ x : M, x.val m = 0 → (s x).val n = 0) ∧
      ∀ p, s (T.coeff p) = toPDCompletion B (φ.hom (red T p)) := by
  let hM := algebraMap S P h • (⊤ : Submodule P M)
  let : Algebra P (G).limit := ((G).of.comp (red T)).toAlgebra
  obtain ⟨e, ⟨he, hev⟩, _⟩ := T.completed_specialization_equiv hr
  let s := e.toLinearMap.comp hM.mkQ
  let ψ : pdCompletion D ≃+* pdCompletion B := Column.underlyingEquiv (pdCompletionFunctor.mapIso φ)
  have hm (a : P) (x : M) : s (a • x) = (G).of (red T a) * s x :=
    (map_smul s a x).trans (Algebra.smul_def a (s x))
  refine ⟨ψ.toRingHom.toAddMonoidHom.comp s.toAddMonoidHom,
    ψ.surjective.comp (e.surjective.comp hM.mkQ_surjective), ?_, ?_, ?_⟩
  · intro x
    change ψ (e (hM.mkQ x)) = 0 ↔ _
    refine ψ.map_eq_zero_iff.trans (e.map_eq_zero_iff.trans ?_)
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hx
      obtain ⟨y, _, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
      exact ⟨y, hy.symm.trans (algebraMap_smul P h y)⟩
    · rintro ⟨y, rfl⟩
      rw [← algebraMap_smul P h y]
      exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  · intro n
    refine ⟨n, fun x hx ↦ ?_⟩
    have h1 : (s x).val (n+1) = 0 :=
      (hev x n 0 (by rw [hx, map_zero, map_zero])).trans (by rw [Finsupp.sum_zero_index, map_zero])
    have h0 : (s x).val n = 0 := by
      rw [← (G).compat (s x) (Nat.le_succ n), h1, map_zero]
    change (ψ (s x)).val n = 0
    have e0 : (ψ (s x)).val n = (ψ 0).val n :=
      liftPD_preserves_order (φ.hom ≫ toPDCompletion B) n (s x) 0 h0
    rw [e0, map_zero]
    rfl
  · intro p
    suffices ep : s (T.coeff p) = (G).of (red T p) from
      (congrArg ψ ep).trans (liftPD_apply_of (φ.hom ≫ toPDCompletion B) _)
    change s (T.data.toCompleted (p • T.data.generator _)) = _
    rw [map_smul, hm]
    have heq (i : Fin T.data.arity) : red T (T.data.equation i) ∈ (D).ideal := by
      apply red_mem T
      change T.data.equation i ∈ RingHom.ker T.data.ε.toRingHom
      rw [← T.data.generates]
      exact Ideal.subset_span (Set.mem_range_self i)
    change _ * e (hM.mkQ _) = _
    rw [he]
    simp only [red] at heq
    simp only [DividedPowers.dpow_zero _ (heq _), Finset.prod_const_one, map_one, mul_one]

end Specialization

section Density

private theorem qInt_mod (k : ℕ) : h ∣ qInt k - (k : S) := by
  rw [Masullo.ADII.qInt_eq_sum]
  have : ((k : ℕ) : S) = ∑ i ∈ Finset.range k, (1 : S) := by simp
  rw [this, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_
  have := sub_dvd_pow_sub_pow (Polynomial.X : S) 1 i
  rwa [one_pow] at this

section
variable {B : Type} [CommRing B] [Algebra S B]

private theorem denom (hdvd : ∀ k : ℕ, h ∣ qInt k - (k : S)) {u : B} (hu : u ∈ scalarDenoms B) :
    ∃ a : S, algebraMap S B a = u ∧ ∃ n : ℕ, 0 < n ∧ h ∣ a - n := by
  rw [scalarDenoms] at hu
  induction hu using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact ⟨_, rfl, m + 1, Nat.succ_pos m, hdvd _⟩
  | one =>
    exact ⟨1, map_one _, 1, Nat.one_pos, by rw [Nat.cast_one, sub_self]; exact dvd_zero _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl, n₁, hn₁, c₁, hc₁⟩ := hx
    obtain ⟨b, rfl, n₂, hn₂, c₂, hc₂⟩ := hy
    refine ⟨a * b, map_mul _ _ _, n₁ * n₂, Nat.mul_pos hn₁ hn₂, a * c₂ + n₂ * c₁, ?_⟩
    rw [Nat.cast_mul]
    linear_combination a * hc₂ + (n₂ : S) * hc₁

end

section
variable {R : Type} [CommRing R] [Algebra S R] (T : PolynomialPresentation R)
local notation "Pol" => MvPolynomial (Fin T.vars) S
local notation "M" => T.data.completedModule

/-- Clear denominators by a scalar whose reduction is a positive integer. -/
private theorem clear_mixed (hdvd : ∀ k : ℕ, h ∣ qInt k - (k : S)) (z : T.data.mixedSpan) :
    ∃ (a : S) (n : ℕ) (p : Pol), 0 < n ∧ h ∣ a - n ∧
      a • T.data.toCompleted z = T.coeff p := by
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.mk'_surjective (scalarDenoms Pol) z.val
  obtain ⟨a, ha, n, hn, hc⟩ := denom hdvd s.property
  refine ⟨a, n, p, hn, hc, ?_⟩
  rw [← algebraMap_smul Pol a, ha, ← map_smul, PolynomialPresentation.coeff]
  apply congrArg T.data.toCompleted
  apply Subtype.ext
  rw [Submodule.coe_smul, Submodule.coe_smul, show ((T.data.generator (fun _ ↦ 0) : T.data.mixedSpan) :
      Localization (scalarDenoms Pol)) = T.data.mixed (fun _ ↦ 0) from rfl, T.data.mixed_zero,
    Algebra.smul_def, Algebra.smul_def, mul_one]
  exact (congrArg (fun x ↦ algebraMap Pol (Localization (scalarDenoms Pol)) s.val * x) hs.symm).trans
    (IsLocalization.mk'_spec' _ p s)

private theorem reduced_smul {V W : Type} [AddCommGroup V] [Module S V] [AddCommGroup W]
    (ρ : V →+ W) (hk : ∀ x, ρ (h • x) = 0)
    {a : S} {n : ℕ} (ha : h ∣ a - n) (x : V) : ρ (a • x) = n • ρ x := by
  obtain ⟨b, hb⟩ := ha
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul S, ← sub_eq_zero, ← map_sub, ← sub_smul, hb,
    mul_smul]
  exact hk _

private theorem approx (x : M) (n : ℕ) :
    ∃ z : T.data.mixedSpan, (x - T.data.toCompleted z).val n = 0 := by
  obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (x.val n)
  refine ⟨z, ?_⟩
  change x.val n - (T.data.level (n+1) (n+1)).mkQ z = 0
  exact sub_eq_zero.mpr hz.symm

private theorem val_lower (x : M) {n k : ℕ} (hnk : n ≤ k) (hx : x.val k = 0) :
    x.val n = 0 := by
  induction k, hnk using Nat.le_induction with
  | base => exact hx
  | succ k _ ih =>
    have he : Submodule.factor (T.data.level_anti (Nat.succ_le_succ (Nat.le_succ k))
        (Nat.succ_le_succ (Nat.le_succ k))) (x.val (k+1)) = x.val k := x.2 k
    exact ih (by rw [← he, hx, map_zero])

/-- On a torsion-free factorial completion, continuous additive maps killing h
are determined by polynomial coefficients. Clear the scalar denominator first,
then approximate at a common diagonal precision. -/
private theorem polynomial_ext {D : DividedPowerRing.{0}} [IsAddTorsionFree (pdCompletion D)]
    (f g : M →+ pdCompletion D)
    (hf : ∀ n, ∃ m, ∀ x : M, x.val m = 0 → (f x).val n = 0)
    (hg : ∀ n, ∃ m, ∀ x : M, x.val m = 0 → (g x).val n = 0)
    (fh : ∀ x : M, f (h • x) = 0) (gh : ∀ x : M, g (h • x) = 0)
    (hp : ∀ p, f (T.coeff p) = g (T.coeff p)) : f = g := by
  have he (z : T.data.mixedSpan) : f (T.data.toCompleted z) = g (T.data.toCompleted z) := by
    obtain ⟨a, n, p, hn, ha, eq⟩ := clear_mixed T qInt_mod z
    apply eq_of_nsmul_eq_nsmul_of_addCommute hn.ne' (AddCommute.all _ _)
    rw [← reduced_smul f fh ha, ← reduced_smul g gh ha, eq, hp]
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  funext n
  obtain ⟨k, hk⟩ := hf n
  obtain ⟨l, hl⟩ := hg n
  obtain ⟨z, hz⟩ := approx T x (max k l)
  have ef := hk _ (val_lower T _ (le_max_left _ _) hz)
  have eg := hl _ (val_lower T _ (le_max_right _ _) hz)
  rw [map_sub, he] at ef
  rw [map_sub] at eg
  exact (sub_eq_zero.mp ef).trans (sub_eq_zero.mp eg).symm

end

end Density

/- The following lowering calculation is the polynomial calculation of
`ComparisonSections_Normal`, now with arbitrary old coefficients. -/
section Lowering
open PDPoly
variable {A : Type} [CommRing A] {k : ℕ}
local notation "E" => Fin k →₀ ℕ
local notation "W" => PDPoly A k
local notation "B" => PDPoly.basis A k

private def raiseIndex (i : Fin k) : (E) ↪ (E) :=
  ⟨fun a => a + Finsupp.single i 1, add_left_injective _⟩

private theorem index_cases (i : Fin k) (a : E) :
    a i = 0 ∨ ∃ b, raiseIndex i b = a := by
  by_cases h : a i = 0
  · exact Or.inl h
  · exact Or.inr ⟨a - Finsupp.single i 1, tsub_add_cancel_of_le
      (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h))⟩

private def lower (i : Fin k) : W →ₗ[A] W :=
  (B).repr.symm.toLinearMap.comp
    ((Finsupp.lcomapDomain (raiseIndex i) (raiseIndex i).injective).comp (B).repr.toLinearMap)

private theorem lower_coeff (i : Fin k) (p : W) (a : E) :
    (B).repr (lower i p) a = (B).repr p (raiseIndex i a) := by
  simp only [lower, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply]

private theorem lower_basis_zero (i : Fin k) (a : E) (ha : a i = 0) :
    lower i (B a) = 0 := by
  apply (B).ext_elem_iff.mpr
  intro b
  have h : a ≠ raiseIndex i b := by
    rintro rfl
    change (b + Finsupp.single i 1 : E) i = 0 at ha
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.add_one_ne_zero] at ha
  rw [lower_coeff, Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right h,
    map_zero, Finsupp.zero_apply]

private theorem lower_basis_succ (i : Fin k) (b : E) :
    lower i (B (raiseIndex i b)) = B b := by
  apply (B).ext_elem_iff.mpr
  intro a
  simp only [lower_coeff, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply,
    Finsupp.single_apply, (raiseIndex i).injective.eq_iff]

private theorem basis_mul_var (a : E) (j : Fin k) :
    B a * X A k j = (a j + 1) • B (raiseIndex j a) := by
  have hx : B (Finsupp.single j 1) = X A k j := by
    rw [basis_apply, Finset.prod_eq_single j]
    · rw [Finsupp.single_eq_same, (gamma A k).dpow_one (X_mem_augIdeal _ _ _)]
    · intro l _ hl
      rw [Finsupp.single_eq_of_ne hl, (gamma A k).dpow_zero (X_mem_augIdeal _ _ _)]
    · exact fun h ↦ (h (Finset.mem_univ j)).elim
  rw [← hx, basis_mul, Finset.prod_eq_single j]
  · rw [Finsupp.single_eq_same, Nat.choose_succ_self_right, nsmul_eq_mul]
    rfl
  · intro l _ hl
    rw [Finsupp.single_eq_of_ne hl, add_zero, Nat.choose_self, Nat.cast_one]
  · exact fun h ↦ (h (Finset.mem_univ j)).elim

private theorem lower_basis_mul (i j : Fin k) (a : E) :
    lower i (B a * X A k j) = lower i (B a) * X A k j + if j = i then B a else 0 := by
  rw [basis_mul_var, map_nsmul]
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl, lower_basis_succ, add_smul, one_smul]
    rcases index_cases i a with ha | ⟨b, rfl⟩
    · rw [ha, zero_smul, lower_basis_zero _ _ ha, zero_mul]
    · rw [lower_basis_succ, basis_mul_var]
      have he : raiseIndex i b i = b i + 1 := by
        change (b + Finsupp.single i 1 : E) i = _
        rw [Finsupp.add_apply, Finsupp.single_eq_same]
      rw [he]
  · rw [ite_eq_right h, add_zero]
    rcases index_cases i a with ha | ⟨b, rfl⟩
    · have hz : raiseIndex j a i = 0 := by
        change (a + Finsupp.single j 1 : E) i = _
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm h), ha, add_zero]
      rw [lower_basis_zero _ _ hz, smul_zero, lower_basis_zero _ _ ha, zero_mul]
    · have he : raiseIndex j (raiseIndex i b) = raiseIndex i (raiseIndex j b) :=
        add_right_comm b (Finsupp.single i 1) (Finsupp.single j 1)
      have hj : raiseIndex i b j = b j := by
        change (b + Finsupp.single i 1 : E) j = _
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne h, add_zero]
      rw [he, lower_basis_succ, lower_basis_succ, basis_mul_var, hj]

/-- Leibniz rule for multiplication by a single PD variable. This suffices
for induction on polynomials after translating the auxiliary variables. -/
private theorem lower_mul (i j : Fin k) (p : W) :
    lower i (p * X A k j) = lower i p * X A k j + if j = i then p else 0 := by
  have hp : p ∈ Submodule.span A (Set.range (B)) := by rw [Module.Basis.span_eq]; trivial
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact lower_basis_mul i j a
  | zero => simp only [zero_mul, map_zero, ite_self, add_zero]
  | add x y _ _ hx hy =>
    rw [add_mul, map_add, hx, hy, map_add, add_mul, add_add_add_comm]
    split <;> simp only [add_zero]
  | smul r x _ hx =>
    rw [smul_mul_assoc, map_smul, hx, smul_add, map_smul, smul_mul_assoc]
    split <;> simp only [smul_zero]

private theorem lower_const (i : Fin k) (r : A) :
    lower i (algebraMap A W r) = 0 := by
  have hz : B 0 = 1 := by
    rw [basis_apply]
    simp only [Finsupp.coe_zero, Pi.zero_apply, (gamma A k).dpow_zero (X_mem_augIdeal A k _),
      Finset.prod_const_one]
  rw [Algebra.algebraMap_eq_smul_one, ← hz, map_smul, lower_basis_zero _ _ rfl, smul_zero]

private theorem lower_mul_const (i : Fin k) (p : W) (r : A) :
    lower i (p * algebraMap A W r) = lower i p * algebraMap A W r := by
  rw [mul_comm p, ← Algebra.smul_def, map_smul, Algebra.smul_def, mul_comm]

end Lowering

section Jackson

open Masullo.ADII (jacksonPolynomial_X_pow jacksonPolynomial_difference jacksonPolynomial_mul qInt_eq_sum)

private theorem jackson_variable {k : ℕ} (i j : Fin k) :
    jacksonPolynomial i (MvPolynomial.X j) = if j = i then 1 else 0 := by
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl, ← pow_one (MvPolynomial.X i : P[k]), jacksonPolynomial_X_pow]
    simp only [qInt_eq_sum, Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero,
      map_one, mul_one]
  · have hm (m : Fin k →₀ ℕ) (b : S) : jacksonPolynomial i (MvPolynomial.monomial m b) =
        qInt (m i) • MvPolynomial.monomial (m - Finsupp.single i 1) b :=
      Finsupp.lsum_single S (fun d : Fin k →₀ ℕ =>
        qInt (d i) • MvPolynomial.monomial (d - Finsupp.single i 1)) m b
    rw [ite_eq_right hj, MvPolynomial.X, hm, Finsupp.single_eq_of_ne' hj, qInt_eq_sum,
      Finset.range_zero, Finset.sum_empty, zero_smul]

private theorem jackson_const {k : ℕ} (i : Fin k) (r : S) :
    jacksonPolynomial i (MvPolynomial.C r) = 0 := by
  have hc := jacksonPolynomial_X_pow i 0
  rw [pow_zero, qInt_eq_sum, Finset.range_zero, Finset.sum_empty, map_zero, zero_mul] at hc
  rw [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one, map_smul, hc, smul_zero]


variable {A : Type} [CommRing A] {k n m : ℕ} (v : Fin n ↪ Fin m)
local notation "W" => PDPoly A k

private theorem lower_subst (w : Fin k ≃ {i : Fin m // i ∉ Set.range v})
    (f : P[m] →+* W) (c : P[n] →+* A) (b : Fin k → A)
    (hh : f (MvPolynomial.C h) = 0)
    (ht : ∀ x, f (MvPolynomial.rename v x) = algebraMap A W (c x))
    (hy : ∀ j, f (MvPolynomial.X (w j).val) = algebraMap A W (b j) + PDPoly.X A k j)
    (i : Fin k) (p : P[m]) :
    lower i (f p) = f (jacksonPolynomial (w i).val p) := by
  have hm (a : W) (l : Fin m) :
      lower i (a * f (MvPolynomial.X l)) =
        lower i a * f (MvPolynomial.X l) +
        a * f (jacksonPolynomial (w i).val (MvPolynomial.X l)) := by
    rw [jackson_variable]
    rcases var_cases v w l with ⟨u, rfl⟩ | ⟨j, rfl⟩
    · have hne : v u ≠ (w i).val := fun he ↦ (w i).property ⟨_, he⟩
      rw [← MvPolynomial.rename_X, ht, ite_eq_right hne, map_zero, mul_zero, add_zero,
        lower_mul_const]
    · have he : (w j).val = (w i).val ↔ j = i :=
        Subtype.val_injective.eq_iff.trans w.injective.eq_iff
      rw [hy, mul_add, map_add, lower_mul_const, lower_mul, mul_add, add_assoc]
      simp only [he]
      split
      · rw [map_one, mul_one]
      · rw [map_zero, mul_zero]
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [jackson_const, map_zero, ← MvPolynomial.rename_C v, ht, lower_const]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p j hp =>
    have hshift : f (jacksonShift (w i).val p) = f p := by
      rw [← sub_eq_zero, ← map_sub, ← jacksonPolynomial_difference, map_mul, map_mul, hh,
        zero_mul, zero_mul]
    rw [map_mul, hm, hp, jacksonPolynomial_mul, map_add, map_mul, map_mul, hshift]

private theorem partial_coeff {R : Type} [CommRing R] [Algebra S R] (T : PolynomialPresentation R)
    (i : Fin T.vars) (p : P[T.vars]) :
    T.partialOp i (T.coeff p) = T.coeff (jacksonPolynomial i p) := by
  have hD := (T.partialOp_spec i).1
  have hv : ∀ q : P[T.vars], ((q • T.data.generator (fun _ ↦ 0) : T.data.mixedSpan) :
      Localization (scalarDenoms P[T.vars])) = algebraMap P[T.vars] (Localization (scalarDenoms P[T.vars])) q := by
    intro q
    rw [Submodule.coe_smul, show ((T.data.generator (fun _ ↦ 0) : T.data.mixedSpan) :
      Localization (scalarDenoms P[T.vars])) = T.data.mixed (fun _ ↦ 0) from rfl, T.data.mixed_zero,
      Algebra.smul_def, mul_one]
  rw [PolynomialPresentation.coeff, hD, PolynomialPresentation.coeff]
  congr 1
  apply Subtype.ext
  change localPartial i _ = _
  have hf := localPartial_fraction i p 1
  simp only [IsLocalization.mk'_one] at hf
  rw [hv, hf, hv]

end Jackson

section Series
open Column Column.Series
variable (D : DividedPowerRing.{0}) {k : ℕ}
local notation "W" => polynomialPD D k
local notation "E" => Fin k →₀ ℕ
local notation "N" => pdCompletion W

private def coeff (a : E) : N →+ pdCompletion D :=
  AddMonoidHom.mk' (fun x ↦ coefficient D x a) (fun x y ↦ coefficient_add D x y a)

private theorem coeff_ext {x y : N} (h : ∀ a, coeff D a x = coeff D a y) : x = y :=
  coefficient_injective D (funext h)

private theorem coeff_of (p : PDPoly D k) (a : E) :
    coeff D a (toPDCompletion W p) = toPDCompletion D ((PDPoly.basis D k).repr p a) :=
  coefficient_of D p a

private theorem coeff_const (r : D) (a : E) :
    coeff D a (toPDCompletion W (polynomialCoeff D k r)) =
      if a = 0 then toPDCompletion D r else 0 := by
  have hz : PDPoly.basis D k 0 = 1 := by
    rw [PDPoly.basis_apply]
    simp only [Finsupp.coe_zero, Pi.zero_apply, (PDPoly.gamma D k).dpow_zero
      (PDPoly.X_mem_augIdeal D k _), Finset.prod_const_one]
  rw [polynomialCoeff_apply, coeff_of, Algebra.algebraMap_eq_smul_one, ← hz, map_smul,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases ha : a = 0
  · rw [ha, ite_eq_left rfl, ite_eq_left rfl, smul_eq_mul, mul_one]
  · rw [ite_eq_right ha, ite_eq_right (Ne.symm ha), smul_zero]
    exact map_zero (toPDCompletion D).toRingHom

private theorem coeff_cont (a : E) (r : ℕ) (x : N)
    (hx : x.val (2 * (r + a.degree + 1)) = 0) : (coeff D a x).val r = 0 := by
  have hp : Ideal.Quotient.mk ((pdSystem (PDPoly.Mixed.jointPowers D k)).level
      (2 * (r + a.degree + 1))) (0 : PDPoly D k) = x.val (2 * (r + a.degree + 1)) :=
    (map_zero _).trans hx.symm
  exact (coefficient_val D x a r hp).trans (by rw [map_zero, Finsupp.zero_apply, map_zero])

/-- Integration in one fresh direction is a shift of the decaying coefficient
family, with zero constant in that direction. -/
private theorem integral (i : Fin k) (x : N) :
    ∃ y : N, (∀ a : E, coeff D (raiseIndex i a) y = coeff D a x) ∧
      ∀ a : E, a i = 0 → coeff D a y = 0 := by
  let c (a : E) := if ha : a ∈ Set.range (raiseIndex i) then
    coeff D (Classical.choose ha) x else 0
  have hc : Decays D c := by
    intro r
    apply ((coefficient_decays D x r).image (raiseIndex i)).subset
    intro a ha
    change factorialResidue D r (c a) ≠ 0 at ha
    dsimp only [c] at ha
    split at ha
    · next h => exact ⟨_, ha, Classical.choose_spec h⟩
    · exact (ha (factorialResidue_val D r 0 0 (map_zero _) |>.trans (map_zero _))).elim
  obtain ⟨y, hy⟩ := exists_of_decays D hc
  have H (a : E) : coeff D a y = c a := congrFun hy a
  refine ⟨y, fun a ↦ ?_, fun a ha ↦ ?_⟩
  · have h := Set.mem_range_self (f := raiseIndex i) a
    rw [H, show c (raiseIndex i a) = _ from dite_eq_left h,
      (raiseIndex i).injective (Classical.choose_spec h)]
  · have hn : a ∉ Set.range (raiseIndex i) := by
      rintro ⟨b, rfl⟩
      change (b + Finsupp.single i 1 : E) i = 0 at ha
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.add_one_ne_zero] at ha
    exact (H a).trans (dite_eq_right hn)

end Series

section Transport
open Column

variable {R Q : Type} [CommRing R] [Algebra S R] [CommRing Q] [Algebra S Q]
  (T : PolynomialPresentation R) (U : PolynomialPresentation Q)
  {D : DividedPowerRing.{0}} {k : ℕ}
local notation "N" => pdCompletion (polynomialPD D k)
local notation "E" => Fin k →₀ ℕ
local notation "M" => U.data.completedModule
local notation "M₀" => T.data.completedModule

private theorem coeff_of_cont (ρ : M →+ N)
    (hc : ∀ n, ∃ m, ∀ x : M, x.val m = 0 → (ρ x).val n = 0)
    (a : E) (r : ℕ) : ∃ m, ∀ x : M, x.val m = 0 → (coeff D a (ρ x)).val r = 0 := by
  obtain ⟨m, hm⟩ := hc (2 * (r + a.degree + 1))
  exact ⟨m, fun x hx ↦ coeff_cont D a r _ (hm x hx)⟩

/-- On every completed coefficient the inclusion is constant in the new
variables. This identifies the reduction of the actual strict map. -/
private theorem inclusion [IsAddTorsionFree (pdCompletion D)]
    (L : M₀ →ₗ[S] M) (hL : ∀ n, ∀ x : M₀, x.val n = 0 → (L x).val n = 0)
    (s : M₀ →+ pdCompletion D)
    (sk : ∀ x, s x = 0 ↔ ∃ y, x = h • y)
    (sc : ∀ n, ∃ m, ∀ x : M₀, x.val m = 0 → (s x).val n = 0)
    (ρ : M →+ N)
    (hk : ∀ x, ρ x = 0 ↔ ∃ y, x = h • y)
    (hc : ∀ n, ∃ m, ∀ x : M, x.val m = 0 → (ρ x).val n = 0)
    (hp : ∀ p a, coeff D a (ρ (L (T.coeff p))) = if a = 0 then s (T.coeff p) else 0)
    (x : M₀) (a : E) :
    coeff D a (ρ (L x)) = if a = 0 then s x else 0 := by
  let f := (coeff D a).comp (ρ.comp L.toAddMonoidHom)
  let g : M₀ →+ pdCompletion D := if a = 0 then s else 0
  have hg (y : M₀) : g y = if a = 0 then s y else 0 := by
    unfold g
    split <;> rfl
  suffices f = g from (DFunLike.congr_fun this x).trans (hg x)
  apply polynomial_ext T
  · intro n
    obtain ⟨m, hm⟩ := coeff_of_cont U ρ hc a n
    exact ⟨m, fun y hy ↦ hm _ (hL m y hy)⟩
  · intro n
    obtain ⟨m, hm⟩ := sc n
    refine ⟨m, fun y hy ↦ ?_⟩
    rw [hg]
    split
    · exact hm y hy
    · rfl
  · intro y
    change coeff D a (ρ (L (h • y))) = 0
    rw [map_smul, (hk _).mpr ⟨_, rfl⟩, map_zero]
  · intro y
    rw [hg, (sk _).mpr ⟨_, rfl⟩, ite_self]
  · exact fun p ↦ (hp p a).trans (hg _).symm

/-- The auxiliary derivative lowers the PD index on every element of the completion. -/
private theorem derivative [IsAddTorsionFree (pdCompletion D)]
    (ρ : M →+ N)
    (hk : ∀ x, ρ x = 0 ↔ ∃ y, x = h • y)
    (hc : ∀ n, ∃ m, ∀ x : M, x.val m = 0 → (ρ x).val n = 0)
    (j : Fin U.vars) (i : Fin k)
    (hp : ∀ p a, coeff D a (ρ (U.coeff (jacksonPolynomial j p))) =
      coeff D (raiseIndex i a) (ρ (U.coeff p))) (x : M) (a : E) :
    coeff D a (ρ (U.partialOp j x)) = coeff D (raiseIndex i a) (ρ x) := by
  let f := (coeff D a).comp (ρ.comp (U.partialOp j).toAddMonoidHom)
  let g := (coeff D (raiseIndex i a)).comp ρ
  suffices f = g from DFunLike.congr_fun this x
  apply polynomial_ext U
  · intro n
    obtain ⟨m, hm⟩ := coeff_of_cont U ρ hc a n
    obtain ⟨l, hl⟩ := (U.partialOp_spec j).2 m
    exact ⟨l, fun y hy ↦ hm _ (hl y hy)⟩
  · exact coeff_of_cont U ρ hc _
  · intro y
    change coeff D a (ρ (U.partialOp j (h • y))) = 0
    rw [map_smul, (hk _).mpr ⟨_, rfl⟩, map_zero]
  · intro y
    change coeff D (raiseIndex i a) (ρ (h • y)) = 0
    rw [(hk _).mpr ⟨_, rfl⟩, map_zero]
  · intro p
    change coeff D a (ρ (U.partialOp j (U.coeff p))) = _
    rw [partial_coeff]
    exact hp p a

end Transport

section Comparison
open Column

variable {R Q : Type} [CommRing R] [Algebra S R] [CommRing Q] [Algebra S Q]
  (T : PolynomialPresentation R) (U : PolynomialPresentation Q)
  (v : Fin T.vars ↪ Fin U.vars) {k : ℕ}
local notation "M" => U.data.completedModule
local notation "M₀" => T.data.completedModule
local notation "E" => Fin k →₀ ℕ

private theorem of_series (hT : T.data.RegularEquations) (hU : U.data.RegularEquations)
    (w : Fin k ≃ {i : Fin U.vars // i ∉ Set.range v})
    (L : M₀ →ₗ[S] M) (hoff : ∀ x, ∀ i ∉ Set.range v, U.partialOp i (L x) = 0)
    (f : T.complex ⟶ U.complex)
    (entry : ∀ r (x : (Fin r ↪o Fin T.vars) → M₀) (I : Fin r ↪o Fin U.vars),
      f.f r x I = ∑ J : Fin r ↪o Fin T.vars,
        (Matrix.of fun a b : Fin r ↦ if I a = v (J b) then (1 : S) else 0).det • L (x J))
    {D : DividedPowerRing.{0}}
    (s : M₀ →+ pdCompletion D) (ss : Function.Surjective s)
    (sk : ∀ x, s x = 0 ↔ ∃ y, x = h • y)
    (ρ : M →+ pdCompletion (polynomialPD D k)) (hs : Function.Surjective ρ)
    (hk : ∀ x, ρ x = 0 ↔ ∃ y, x = h • y)
    (hL : ∀ x (a : E), coeff D a (ρ (L x)) = if a = 0 then s x else 0)
    (hD : ∀ i x (a : E), coeff D a (ρ (U.partialOp (w i).val x)) =
      coeff D (raiseIndex i a) (ρ x)) :
    (∀ r, Function.Injective (f.f r)) ∧ QuasiIso f := by
  refine of_reduction T U hT hU v L hoff f entry ρ hk ?_ ?_ ?_
  · intro x hx
    have he := hL x 0
    rw [ite_eq_left rfl, hx, map_zero] at he
    exact (sk x).mp he.symm
  · intro x hx
    obtain ⟨y, hy⟩ := ss (coeff D (0 : E) (ρ x))
    refine ⟨y, coeff_ext D fun a ↦ ?_⟩
    rw [hL, hy]
    split
    · next ha => rw [ha]
    · next ha =>
      have hne : ∃ i, a i ≠ 0 := by
        by_contra! he
        exact ha (Finsupp.ext fun i ↦ he i)
      obtain ⟨i, hi⟩ := hne
      rcases index_cases i a with hz | ⟨b, rfl⟩
      · exact (hi hz).elim
      · rw [← hD, hx _ (w i).property, map_zero]
  · intro i hi x
    obtain ⟨l, hl⟩ := w.surjective ⟨i, hi⟩
    obtain rfl : (w l).val = i := congrArg Subtype.val hl
    obtain ⟨y, hy, hz⟩ := integral D l (ρ x)
    obtain ⟨z, rfl⟩ := hs y
    refine ⟨z, coeff_ext D fun a ↦ (hD l z a).trans (hy a), ?_⟩
    intro j hj hne hx
    obtain ⟨m, hm⟩ := w.surjective ⟨j, hj⟩
    obtain rfl : (w m).val = j := congrArg Subtype.val hm
    have hlm : l ≠ m := fun e ↦ hne (e ▸ rfl)
    apply coeff_ext D
    intro a
    rw [hD, map_zero]
    rcases index_cases l a with ha | ⟨b, rfl⟩
    · apply hz
      change (a + Finsupp.single m 1 : E) l = 0
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hlm, ha, add_zero]
    · have he : raiseIndex m (raiseIndex l b) = raiseIndex l (raiseIndex m b) :=
        add_right_comm b (Finsupp.single l 1) (Finsupp.single m 1)
      rw [he, hy, ← hD, hx, map_zero]

local notation "D" => T.data.classicalEnvelope.object
local notation "B" => U.data.classicalEnvelope.object
local notation "W" => polynomialPD D k
local notation "inc" => MvPolynomial.rename v (R := S)

private theorem jackson_shift (w : Fin k ≃ {i : Fin U.vars // i ∉ Set.range v})
    (φ : B ≅ W) (b : Fin k → D)
    (ht : ∀ x, φ.hom (red U (inc x)) = polynomialCoeff D k (red T x))
    (hy : ∀ j, φ.hom (red U (MvPolynomial.X (w j).val)) =
      polynomialCoeff D k (b j) + (show W from PDPoly.X D k j))
    (i : Fin k) (p : P[U.vars]) (a : E) :
    coeff D a (toPDCompletion W (φ.hom (red U (jacksonPolynomial (w i).val p)))) =
      coeff D (raiseIndex i a) (toPDCompletion W (φ.hom (red U p))) := by
  let q : P[U.vars] →+* PDPoly D k := φ.hom.toRingHom.comp (red U)
  have hq : q (MvPolynomial.C h) = 0 :=
    (congrArg φ.hom.toRingHom (red_h U)).trans (map_zero _)
  have he := lower_subst v w q (red T) b hq
    (fun x ↦ (ht x).trans (polynomialCoeff_apply D k _))
    (fun j ↦ (hy j).trans (congrArg (· + PDPoly.X D k j) (polynomialCoeff_apply D k _))) i p
  refine (coeff_of D (q (jacksonPolynomial (w i).val p)) a).trans
    (Eq.trans ?_ (coeff_of D (q p) (raiseIndex i a)).symm)
  apply congrArg (toPDCompletion D).toRingHom
  exact (congrArg (fun u ↦ (PDPoly.basis D k).repr u a) he.symm).trans (lower_coeff i (q p) a)

/-- Paper: Complete Proposition A.3.3.20, pp. 480–482 and A.3.6.11, pp. 504–505.
A strict polynomial inclusion over isomorphic augmented quotients is termwise
injective and a quasi-isomorphism. The source may have its own equations.
The completed classical coefficients in the extra variables are decaying
divided-power series over the old completed envelope. -/
public theorem comparison (hT : T.data.RegularEquations) (hU : U.data.RegularEquations)
    (e : R ≃ₐ[S] Q) (he : ∀ x, U.data.ε (inc x) = e (T.data.ε x))
    (L : M₀ →ₗ[S] M) (hL : ∀ n, ∀ x : M₀, x.val n = 0 → (L x).val n = 0)
    (hP : ∀ p, L (T.coeff p) = U.coeff (inc p))
    (hoff : ∀ x, ∀ i ∉ Set.range v, U.partialOp i (L x) = 0)
    (f : T.complex ⟶ U.complex)
    (entry : ∀ r (x : (Fin r ↪o Fin T.vars) → M₀) (I : Fin r ↪o Fin U.vars),
      f.f r x I = ∑ J : Fin r ↪o Fin T.vars,
        (Matrix.of fun a b : Fin r ↦ if I a = v (J b) then (1 : S) else 0).det • L (x J)) :
    (∀ r, Function.Injective (f.f r)) ∧ QuasiIso f := by
  let k := Fintype.card {i : Fin U.vars // i ∉ Set.range v}
  let w : Fin k ≃ {i : Fin U.vars // i ∉ Set.range v} := (Fintype.equivFin _).symm
  obtain ⟨φ, b, ht, hy⟩ := relativeIso T U v w e he
  obtain ⟨s, ss, sk, sc, sp⟩ := specialize T hT (Iso.refl _)
  obtain ⟨ρ, hs, hk, hc, hp⟩ := specialize U hU φ
  have : IsAddTorsionFree D := torsionFree T
  have : IsAddTorsionFree (pdCompletion D) := completion_torsionFree D
  refine of_series T U v hT hU w L hoff f entry s ss sk ρ hs hk
    (inclusion T U L hL s sk sc ρ hk hc ?_) (fun i ↦ derivative U ρ hk hc _ i ?_)
  · intro p a
    rw [hP, hp, ht, coeff_const, sp]
    rfl
  · intro p a
    rw [hp, hp]
    exact jackson_shift T U v w φ b ht hy i p a

end Comparison

end Masullo.ADI.FaceReduction
