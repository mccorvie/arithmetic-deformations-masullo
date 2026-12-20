module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.ReductionDefs
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction
import Masullo.GeneralBases.PDPoly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RingHom.Smooth
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedCofinality.EstimateFlat
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedCofinality
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import TauCeti.RingTheory.DividedPowers.DPMorphism

/-! Complete, Part II, Chapter 1.

Proposition II.1.4.3.3, pp. 151–152. The `I`-crystalline condition on the affine line: the
divided power envelope of the special fibre, reduction modulo `I`, and the equivalence of the
`I`-crystalline condition with cofinality for the presentation (II.1.4.3.8).
-/

public section
noncomputable section
namespace Masullo.ADIV.AllOrders

open TauCeti CategoryTheory CategoryTheory.Limits Crystalline
open scoped TensorProduct Pointwise
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u w
variable {A : Type u} [CommRing A] {G : Prism A}
namespace Presentation
variable {R : Type*} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type w} (U : Presentation G R σ)
variable (N : Normalized G) (ch : Choice)

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. Reduction modulo I identifies F/IF with the
ordinary divided power envelope of the special fibre. -/
theorem exists_reduction : Nonempty (U.Reduction N ch) :=
  exists_reduction_proved U N ch

end Presentation

/-- Paper: Complete Equation (II.1.4.3.8), p. 151. The polynomial algebra over any base is smooth
(and in particular finitely presented); this supplies the smoothness of the line presentation. -/
theorem smoothPoly (B : Type*) [CommRing B] : Algebra.Smooth B (Polynomial B) := by
  let _ : Algebra.Smooth B (MvPolynomial Unit B) := {}
  exact Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv B Unit)

section Line
variable (G)

/-- Paper: Complete Equation (II.1.4.3.8), p. 151. X and X + 1 generate the polynomial algebra
over A₀. -/
theorem line_adjoin :
    Algebra.adjoin (A ⧸ G.I) (Set.range ![(Polynomial.X : Polynomial (A ⧸ G.I)),
      Polynomial.X + 1]) = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← Polynomial.adjoin_X (R := A ⧸ G.I)]
  refine Algebra.adjoin_mono ?_
  rintro _ rfl
  exact ⟨0, rfl⟩

/-- Paper: Complete Equation (II.1.4.3.8), p. 151. The presentation A[X,T] → A₀[X] with X ↦ X and
T ↦ X + 1. -/
@[expose] def linePresentation : Presentation G (Polynomial (A ⧸ G.I)) (Fin 2) where
  finite := inferInstance
  gen := ![Polynomial.X, Polynomial.X + 1]
  adjoin := line_adjoin G
  smooth := smoothPoly _

/-- Paper: Complete Equation (II.1.4.3.8), p. 151. The two chosen generators. -/
theorem linePresentation_gen :
    (linePresentation G).gen = ![Polynomial.X, Polynomial.X + 1] := by rfl

/-- Paper: Complete Equation (II.1.4.3.8), p. 151. Evaluation of the line presentation. -/
theorem linePresentation_eval :
    (linePresentation G).eval = MvPolynomial.eval₂Hom
      ((algebraMap (A ⧸ G.I) (Polynomial (A ⧸ G.I))).comp (Ideal.Quotient.mk G.I))
      ![Polynomial.X, Polynomial.X + 1] := by rfl

/-- Paper: Complete Equation (II.1.4.3.9), p. 151. Its kernel is K = IP + (f) with f = T − X − 1. -/
theorem linePresentation_kernel_eq :
    (linePresentation G).K = G.I.map (algebraMap A (MvPolynomial (Fin 2) A)) ⊔
      Ideal.span {MvPolynomial.X 1 - MvPolynomial.X 0 - 1} := by
  apply le_antisymm
  · intro g hg
    let sA : MvPolynomial (Fin 2) A →+* Polynomial A :=
      MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.X + 1]
    let ι : Polynomial A →+* MvPolynomial (Fin 2) A :=
      Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
    have hT : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X 1 - MvPolynomial.X 0 - 1 :
        MvPolynomial (Fin 2) A)})).comp (ι.comp sA) =
        Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X 1 - MvPolynomial.X 0 - 1 :
        MvPolynomial (Fin 2) A)}) := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
      · simp [sA, ι]
      · fin_cases i
        · simp [sA, ι]
        · change (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X 1 - MvPolynomial.X 0 - 1 :
              MvPolynomial (Fin 2) A)})) (ι (sA (MvPolynomial.X 1))) =
            (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X 1 - MvPolynomial.X 0 - 1 :
              MvPolynomial (Fin 2) A)})) (MvPolynomial.X 1)
          have : (ι (sA (MvPolynomial.X 1)) : MvPolynomial (Fin 2) A) = MvPolynomial.X 0 + 1 := by
            simp [sA, ι]
          rw [this]
          symm
          rw [Ideal.Quotient.eq]
          have := Ideal.mem_span_singleton_self (MvPolynomial.X 1 - MvPolynomial.X 0 - 1 :
            MvPolynomial (Fin 2) A)
          convert this using 1
          · ring
    have hE : (linePresentation G).eval = (Polynomial.mapRingHom (Ideal.Quotient.mk G.I)).comp sA := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
      · simp [linePresentation_eval, sA]
      · fin_cases i <;> simp [linePresentation_eval, sA]
    have hg0 : (linePresentation G).eval g = 0 := hg
    rw [hE, RingHom.comp_apply] at hg0
    have hco : ∀ n, (sA g).coeff n ∈ G.I := fun n => by
      have h : ((Polynomial.mapRingHom (Ideal.Quotient.mk G.I)) (sA g)).coeff n = 0 := by
        rw [hg0]; exact Polynomial.coeff_zero n
      rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map] at h
      exact Ideal.Quotient.eq_zero_iff_mem.mp h
    have h1 : ι (sA g) ∈ G.I.map (algebraMap A (MvPolynomial (Fin 2) A)) := by
      rw [show ι (sA g) = ∑ n ∈ Finset.range ((sA g).natDegree + 1),
          MvPolynomial.C ((sA g).coeff n) * MvPolynomial.X 0 ^ n from by
        change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) (sA g) = _
        rw [Polynomial.eval₂_eq_sum_range]]
      refine Ideal.sum_mem _ fun n _ => Ideal.mul_mem_right _ _ ?_
      exact Ideal.mem_map_of_mem _ (hco n)
    have h2 : g - ι (sA g) ∈ Ideal.span {(MvPolynomial.X 1 - MvPolynomial.X 0 - 1 :
        MvPolynomial (Fin 2) A)} := by
      rw [← Ideal.Quotient.eq]
      exact (RingHom.congr_fun hT g).symm
    have : g = ι (sA g) + (g - ι (sA g)) := by ring
    rw [this]
    exact Submodule.add_mem_sup h1 h2
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change (linePresentation G).eval (algebraMap A (MvPolynomial (Fin 2) A) a) = 0
      simp [linePresentation_eval, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    · rw [Ideal.span_le]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      change (linePresentation G).eval _ = 0
      simp [linePresentation_eval]

variable (N : Normalized G) (ch : Choice)

section
variable {G}
open DividedPowers

-- Compute the scalar weight by the cyclotomic product over the divisors of each order.
private theorem ii1331_residue (N : Normalized G) (n : ℕ) (hn : 1 < n) :
    Ideal.Quotient.mk G.I (N.d n) =
      Polynomial.eval 1 (Polynomial.cyclotomic n (A ⧸ G.I)) := by
  by_cases h : IsPrimePow n
  · obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff n).mp h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have : Fact p.Prime := ⟨hp⟩
    rw [Polynomial.eval_one_cyclotomic_prime_pow]
    exact N.residue_primePow ⟨p, hp⟩ k
  · rw [N.residue_mixed n ⟨hn, h⟩, Polynomial.eval_one_cyclotomic_of_not_isPrimePow hn.ne' h]

private theorem ii1331_weight_eq (N : Normalized G) (r : ℕ) :
    N.b r = ∏ n ∈ Finset.Icc 2 r, N.d n ^ (r / n) := by rfl

private theorem ii1331_succ (N : Normalized G) (r : ℕ) :
    N.b (r + 1) =
      N.b r * ∏ n ∈ (r + 1).divisors.erase 1, N.d n := by
  have hdiv : (r + 1).divisors.erase 1 =
      (Finset.Icc 2 (r + 1)).filter (fun n => n ∣ r + 1) := by
    ext n
    rw [Finset.mem_erase, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hne, hd, _⟩
      have := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos r)
      exact ⟨⟨by omega, Nat.le_of_dvd (Nat.succ_pos r) hd⟩, hd⟩
    · rintro ⟨⟨hn, _⟩, hd⟩
      exact ⟨by omega, hd, Nat.succ_ne_zero r⟩
  have he : N.b r =
      ∏ n ∈ Finset.Icc 2 (r + 1), N.d n ^ (r / n) := by
    rw [ii1331_weight_eq N]
    refine Finset.prod_subset (Finset.Icc_subset_Icc le_rfl (Nat.le_succ r)) fun n hn hn' => ?_
    have hlt : r < n := lt_of_not_ge fun h =>
      hn' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, h⟩)
    rw [Nat.div_eq_of_lt hlt, pow_zero]
  rw [he, ii1331_weight_eq N, hdiv, Finset.prod_filter,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun n _ => ?_
  rw [Nat.succ_div, pow_add]
  split <;> simp only [pow_one, pow_zero]

private theorem ii1331_weight (N : Normalized G) (r : ℕ) :
    Ideal.Quotient.mk G.I (N.b r) = (r.factorial : A ⧸ G.I) := by
  induction r with
  | zero =>
    rw [ii1331_weight_eq N, Finset.Icc_eq_empty_of_lt (by decide : 0 < 2),
      Finset.prod_empty, map_one, Nat.factorial_zero, Nat.cast_one]
  | succ r ih =>
    rw [ii1331_succ N, map_mul, ih, map_prod, Nat.factorial_succ,
      Nat.cast_mul, mul_comm]
    congr 1
    have hp := congrArg (Polynomial.eval (1 : A ⧸ G.I))
      (Polynomial.prod_cyclotomic_eq_geom_sum (Nat.succ_pos r) (A ⧸ G.I))
    simp only [Polynomial.eval_prod, Polynomial.eval_finsetSum, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hp
    refine Eq.trans (Finset.prod_congr rfl fun n hn => ii1331_residue N n ?_) hp
    obtain ⟨hne, hdiv⟩ := Finset.mem_erase.mp hn
    exact lt_of_le_of_ne (Nat.pos_of_mem_divisors hdiv) (Ne.symm hne)

-- The universal property on each side gives maps between the envelope and
-- the divided power polynomial ring in T - X - 1 over the coefficient ring A₀[X].
private theorem ii1331_hom_ext {K : DividedPowerRing.{u}} {B : Type u} [CommRing B] {i : K →+* B}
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

private theorem ii1331_lift {K : DividedPowerRing.{u}} (hK : K.ideal = ⊥)
    {B : Type u} [CommRing B] {i : K →+* B} {J : Ideal B} {hle : K.ideal.map i ≤ J}
    (Q : DividedPowerEnvelope K i J hle) (T : DividedPowerRing.{u})
    (j : B →+* T) (hj : J.map j ≤ T.ideal) :
    ∃ v : DPMorphism Q.object.dividedPowers T.dividedPowers,
      v.toRingHom.comp Q.algebraMap.toRingHom = j := by
  let base : DPMorphism K.dividedPowers T.dividedPowers := .mk'
    (IsDPMorphism.on_span K.dividedPowers T.dividedPowers (hK.trans Ideal.span_empty.symm)
      (f := j.comp i) (fun _ h => h.elim) (fun _ h => h.elim))
  let t := IdealPair.Hom.ofRingHom (I := J) (J := T.ideal) j hj
  let v := (Q.homEquiv T base).symm ⟨t, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  exact ⟨v.val, congrArg IdealPair.Hom.toRingHom ((Q.homEquiv_apply T base v).symm.trans
    (congrArg Subtype.val ((Q.homEquiv T base).apply_symm_apply _)))⟩

private theorem ii1331_compatible {R : Type u} [CommRing R] (S : DividedPowerRing.{u})
    (f : R →+* S) : Crystalline.DividedPowerRing.IsCompatible (Crystalline.botDPRing R) S f := by
  have hbot : (Crystalline.botDPRing R).dividedPowers.IsDPMorphism S.dividedPowers f := by
    refine DividedPowers.IsDPMorphism.on_span _ _ Ideal.span_empty.symm ?_ ?_
    · exact fun _ hx ↦ (Set.notMem_empty _ hx).elim
    · intro n x hx
      exact (Set.notMem_empty x hx).elim
  have hm : (Crystalline.botDPRing R).ideal.map f = (⊥ : Ideal S) :=
    Ideal.map_bot (f := f)
  have he : S.ideal + (Crystalline.botDPRing R).ideal.map f = S.ideal :=
    (congrArg (fun I : Ideal S ↦ S.ideal + I) hm).trans (add_zero _)
  exact (by rw [he]; exact ⟨S.dividedPowers, hbot, (DividedPowers.DPMorphism.id _).isDPMorphism⟩ :
    ∃ ε : DividedPowers (S.ideal + (Crystalline.botDPRing R).ideal.map f),
      (Crystalline.botDPRing R).dividedPowers.IsDPMorphism ε f ∧
      S.dividedPowers.IsDPMorphism ε (RingHom.id S))

private theorem ii1331_eval {B : Type u} [CommRing B] (D : DividedPowerRing.{u})
    (j : B →+* D) (z : D) (hz : z ∈ D.ideal) :
    ∃ g : DPMorphism (PDPoly.gamma B 1) D.dividedPowers,
      (∀ b : B, g.toRingHom (algebraMap B (PDPoly B 1) b) = j b) ∧
      g.toRingHom (PDPoly.X B 1 0) = z := by
  let a := MvPolynomial.eval₂Hom j (fun _ : Fin 1 => z)
  let H : CompatibleTarget (botDPRing B)
      (MvPolynomial.C : B →+* MvPolynomial (Fin 1) B) (Ideal.span (Set.range MvPolynomial.X)) :=
    { object := D
      map := a
      carries := by
        rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        show a (MvPolynomial.X i) ∈ D.ideal
        simpa only [a, MvPolynomial.eval₂Hom_X'] using hz
      compat := ii1331_compatible _ _ }
  obtain ⟨g, ⟨hg, hd⟩, _⟩ := PDPoly.isCompatibleEnvelope 1 (botDPRing B) H
  refine ⟨DPMorphism.mk' hd, fun b => ?_, ?_⟩
  · exact (congrArg g (MvPolynomial.aeval_C (PDPoly.X B 1) b).symm).trans
      ((RingHom.congr_fun hg _).trans (MvPolynomial.eval₂Hom_C j (fun _ : Fin 1 => z) b))
  · exact (congrArg g (MvPolynomial.aeval_X (R := B) (PDPoly.X B 1) 0).symm).trans
      ((RingHom.congr_fun hg _).trans (MvPolynomial.eval₂Hom_X' j (fun _ : Fin 1 => z) 0))

local notation "B₀" => A ⧸ G.I
local notation "P₀" => MvPolynomial (Fin 2) B₀
local notation "Uₗ" => linePresentation G
local notation "Dₗ" => DividedPowerEnvelope.object (Presentation.pdEnvelope (linePresentation G))
local notation "f₀" => (MvPolynomial.X 1 - MvPolynomial.X 0 - 1 : P₀)

private theorem ii1331_base_kernel :
    (Uₗ).baseKernel = Ideal.span {f₀} := by
  let π : MvPolynomial (Fin 2) A →+* P₀ := MvPolynomial.map (Ideal.Quotient.mk G.I)
  have hc : (Uₗ).baseKernel.comap π = (Uₗ).K := by
    rw [Presentation.baseKernel, RingHom.comap_ker, Presentation.K]
    exact congrArg RingHom.ker (RingHom.ext fun x =>
      MvPolynomial.eval₂Hom_map_hom (Ideal.Quotient.mk G.I) (Uₗ).gen (algebraMap B₀ _) x)
  have hb : (G.I.map (algebraMap A (MvPolynomial (Fin 2) A))).map π = ⊥ := by
    rw [Ideal.map_map, eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro a ha
    simp only [Ideal.mem_comap, Ideal.mem_bot, RingHom.comp_apply, MvPolynomial.algebraMap_eq,
      π, MvPolynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  rw [← Ideal.map_comap_of_surjective π
    (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective) (Uₗ).baseKernel, hc,
    linePresentation_kernel_eq, Ideal.map_sup, hb, bot_sup_eq, Ideal.map_span, Set.image_singleton,
    map_sub, map_sub, map_one]
  simp only [π, MvPolynomial.map_X]

-- Only the composite on D is needed. Keeping the formulas on the coefficient
-- ring and the variable also lets us lift the low basis terms to polynomials.
private theorem ii1331_retract :
    ∃ (v : DPMorphism (Dₗ).dividedPowers (PDPoly.gamma (Polynomial B₀) 1))
      (g : DPMorphism (PDPoly.gamma (Polynomial B₀) 1) (Dₗ).dividedPowers),
      (∀ x, g.toRingHom (v.toRingHom x) = x) ∧
      (∀ b, g.toRingHom (algebraMap (Polynomial B₀) (PDPoly (Polynomial B₀) 1) b) ∈
        (Uₗ).pdEnvelope.algebraMap.toRingHom.range) ∧
      g.toRingHom (PDPoly.X (Polynomial B₀) 1 0) ∈ (Uₗ).pdEnvelope.algebraMap.toRingHom.range := by
  let Q := (Uₗ).pdEnvelope
  let a : P₀ →+* Q.object := Q.algebraMap.toRingHom
  let B := Polynomial B₀
  let T := DividedPowerRing.of (PDPoly B 1) (PDPoly.augIdeal B 1) (PDPoly.gamma B 1)
  let i := algebraMap B (PDPoly B 1)
  let j : B →+* Q.object := Polynomial.eval₂RingHom (a.comp MvPolynomial.C) (a (MvPolynomial.X 0))
  let y := PDPoly.X B 1 0
  let k : P₀ →+* PDPoly B 1 := MvPolynomial.eval₂Hom (i.comp Polynomial.C)
    ![i Polynomial.X, y + i Polynomial.X + 1]
  have hk : (Uₗ).baseKernel.map k ≤ T.ideal := by
    rw [ii1331_base_kernel, Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem,
      Ideal.mem_comap]
    have h : k f₀ = y := by simp [k]; ring
    rw [h]
    exact PDPoly.X_mem_augIdeal B 1 0
  obtain ⟨v, hv⟩ := ii1331_lift rfl Q T k hk
  have hf : a f₀ ∈ Q.object.ideal := by
    apply Q.algebraMap.ideal_comp
    apply Ideal.mem_map_of_mem
    rw [ii1331_base_kernel]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨g, hg, hy⟩ := ii1331_eval Q.object j (a f₀) hf
  have hgi (b : B) : g.toRingHom (i b) = j b := hg b
  have hgy : g.toRingHom y = a f₀ := hy
  have hj : j Polynomial.X = a (MvPolynomial.X 0) := Polynomial.eval₂_X _ _
  have he : g.toRingHom.comp k = a := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) fun l => ?_
    · simp only [RingHom.comp_apply, k, MvPolynomial.eval₂Hom_C, hgi]
      exact Polynomial.eval₂_C (a := b) (a.comp MvPolynomial.C) (a (MvPolynomial.X 0))
    · fin_cases l
      · simp [k]
        exact (hgi Polynomial.X).trans hj
      · have ht : g.toRingHom (y + i Polynomial.X + 1) = a (MvPolynomial.X 1) := by
          rw [map_add, map_add, map_one, hgy, hgi, hj, map_sub, map_sub, map_one]
          ring
        simp [k]
        exact ht
  have hgv : g.comp v = DPMorphism.id Q.object.dividedPowers := by
    apply ii1331_hom_ext Q
    exact (congrArg g.toRingHom.comp hv).trans he
  refine ⟨v, g, (fun x => RingHom.congr_fun (congrArg DPMorphism.toRingHom hgv) x), ?_,
    ⟨f₀, hy.symm⟩⟩
  let l : B →+* P₀ := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
  have hl : a.comp l = j := by
    refine Polynomial.ringHom_ext (fun b => ?_) ?_
    · exact (congrArg a (Polynomial.eval₂_C (a := b) MvPolynomial.C (MvPolynomial.X 0))).trans
        (Polynomial.eval₂_C (a := b) (a.comp MvPolynomial.C) (a (MvPolynomial.X 0))).symm
    · exact (congrArg a (Polynomial.eval₂_X MvPolynomial.C (MvPolynomial.X 0))).trans hj.symm
  exact fun b => ⟨l b, (RingHom.congr_fun hl b).trans (hg b).symm⟩

private theorem ii1331_flat_saturated {B : Type*} [CommRing B] (J : Ideal B)
    (h : ∀ (k : ℕ), k ≠ 0 → ∀ x : B, k • x ∈ J → x ∈ J) :
    Module.Flat ℤ (B ⧸ J) := by
  have : HasUniqueDiv (B ⧸ J) := hasUniqueDiv_iff_isSMulRegular.mpr fun k hk => by
    apply IsSMulRegular.of_right_eq_zero_of_smul
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h k hk x
      (Ideal.Quotient.eq_zero_iff_mem.mp ((map_nsmul (Ideal.Quotient.mk J) k x).trans hz)))
  infer_instance

private theorem ii1331_polynomial_saturated {K : Type*} [CommRing K] [IsAddTorsionFree K] (d n k : ℕ)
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

-- The split maps respect the PD filtration, so saturation of the degree
-- filtration on the polynomial model descends to the actual envelope.
private theorem ii1331_truncation (N : Normalized G) (r : ℕ) :
    Module.Flat ℤ (Dₗ ⧸ (Dₗ).dividedPowers.pdFiltration r) := by
  have : Module.Flat ℤ B₀ := N.flat
  have : HasUniqueDiv B₀ := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  have : IsAddTorsionFree (Polynomial B₀) := (Polynomial.basisMonomials B₀).isAddTorsionFree
  obtain ⟨v, g, h, _⟩ := ii1331_retract (G := G)
  apply ii1331_flat_saturated
  intro k hk x hx
  have hv := Ideal.map_le_iff_le_comap.mp (v.isDPMorphism.map_pdFiltration_le r) hx
  rw [Ideal.mem_comap, map_nsmul] at hv
  exact h x ▸ Ideal.map_le_iff_le_comap.mp (g.isDPMorphism.map_pdFiltration_le r)
    (ii1331_polynomial_saturated 1 r k hk _ hv)

section
variable {R : Type*} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type w} (U : Presentation G R σ)
variable (N : Normalized G) (ch : Choice)
local notation "P" => MvPolynomial σ A
local notation "F" => adams N σ ch U.K
local notation "D" => U.pdEnvelope.object
local notation "S" => Algebra.algebraMapSubmonoid P N.denoms

private theorem ii1331_scalar (ρ : U.Reduction N ch) (r : ℕ) :
    ρ.hom (algebraMap A F (N.b r)) = (r.factorial : D) := by
  rw [IsScalarTower.algebraMap_apply A P F, ρ.base, MvPolynomial.algebraMap_eq,
    MvPolynomial.map_C, ii1331_weight N, map_natCast]
  exact map_natCast U.pdEnvelope.algebraMap.toRingHom r.factorial

-- Clear a single localization denominator. It is invertible in the rational jet.
private theorem ii1331_order (ρ : U.Reduction N ch) (r : ℕ)
    (hflat : Module.Flat ℤ (D ⧸ (D).dividedPowers.pdFiltration r)) :
    (U.order N ch r).map ρ.hom ≤ (D).dividedPowers.pdFiltration r := by
  let H := (D).dividedPowers.pdFiltration r
  let B := D ⧸ H
  let q := Ideal.Quotient.mk H
  let e : B →+* ℚ ⊗[ℤ] B := Algebra.TensorProduct.includeRight.toRingHom
  have hinj : Function.Injective e := Module.Flat.tensorProduct_mk_injective ℤ B ℚ
  let a := ρ.hom.comp (algebraMap P F)
  have ha : U.K.map a ≤ (D).ideal := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    rw [Ideal.mem_comap, RingHom.comp_apply, ρ.base]
    apply U.pdEnvelope.algebraMap.ideal_comp
    apply Ideal.mem_map_of_mem
    exact (MvPolynomial.eval₂Hom_map_hom (Ideal.Quotient.mk G.I) U.gen
      (algebraMap B₀ R) x).trans hx
  have hk : U.K ^ r ≤ RingHom.ker (q.comp a) := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, ← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact (Ideal.pow_right_mono ha _).trans ((D).dividedPowers.pow_le_pdFiltration _)
  let b := Ideal.Quotient.lift _ (q.comp a) hk
  let j := (Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) b.toIntAlgHom).toRingHom
  let f := (e.comp q).comp ρ.hom
  have hf (x : P) : f (algebraMap P F x) = j (U.polyJet r x) := by rfl
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  rw [Ideal.mem_comap]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hinj
  obtain ⟨⟨y, s⟩, hy⟩ := IsLocalization.surj S (x : Localization S)
  have he : x * algebraMap P F s.val = algebraMap P F y := Subtype.ext hy
  have hz : U.tau N r x.val = 0 := hx
  have hy' : U.polyJet r y = 0 := by
    dsimp only at hy
    rw [← U.tau_algebraMap N, ← hy, map_mul, hz, zero_mul]
  have hu : IsUnit (f (algebraMap P F s.val)) := (hf s.val).symm ▸ (U.polyJet_isUnit N r s).map j
  refine Eq.trans ?_ (map_zero e).symm
  apply hu.mul_right_cancel
  exact (map_mul f x _).symm.trans ((congrArg f he).trans
    ((hf y).trans (by rw [hy', map_zero, zero_mul])))

private theorem ii1331_upper (ρ : U.Reduction N ch) (r : ℕ)
    (hflat : Module.Flat ℤ (D ⧸ (D).dividedPowers.pdFiltration r)) :
    (U.weighted N ch r).map ρ.hom ≤ U.pdLevels.level r := by
  rw [Presentation.weighted, weightedKernel, Ideal.map_mul, Ideal.map_span,
    Set.image_singleton, ii1331_scalar U N ch ρ, Presentation.pdLevels_level]
  apply Ideal.span_singleton_mul_le_iff.mpr
  intro z hz
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨z, ii1331_order U N ch ρ r hflat hz, rfl⟩

end

end

section
open DividedPowers
variable {G}

-- After multiplying by s!, the low basis terms are polynomials. The remaining
-- terms land in H by the assumed lower inclusion.
private theorem ii1331_pd_clear {B C D : Type*} [CommRing B] [CommRing C] [CommRing D]
    (a : C →+* D) (g : PDPoly B 1 →+* D) (H : Ideal D) (s : ℕ)
    (hi : ∀ b, g (algebraMap B (PDPoly B 1) b) ∈ a.range)
    (hx : g (PDPoly.X B 1 0) ∈ a.range)
    (hh : ∀ y ∈ (PDPoly.gamma B 1).pdFiltration s, (s.factorial : D) * g y ∈ H)
    (x : PDPoly B 1) : ∃ b, (s.factorial : D) * g x - a b ∈ H := by
  have hm : x ∈ Submodule.span B (Set.range (PDPoly.lineBasis B)) := by
    rw [Module.Basis.span_eq]; exact Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, rfl⟩ := hy
    rw [PDPoly.lineBasis_apply]
    by_cases h : s ≤ n
    · refine ⟨0, ?_⟩
      rw [map_zero, sub_zero]
      exact hh _ ((PDPoly.gamma B 1).dpow_mem_pdFiltration_of_le h (PDPoly.X_mem_augIdeal B 1 0))
    obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial (le_of_not_ge h)
    obtain ⟨b, hb⟩ := hx
    refine ⟨(k : C) * b ^ n, ?_⟩
    rw [hk, Nat.cast_mul, mul_comm (n.factorial : D), mul_assoc, ← map_natCast g n.factorial, ← map_mul,
      (PDPoly.gamma B 1).factorial_mul_dpow_eq_pow (PDPoly.X_mem_augIdeal B 1 0),
      map_pow, map_mul, map_natCast, map_pow, hb, sub_self]
    exact H.zero_mem
  | zero => exact ⟨0, by rw [map_zero, map_zero, mul_zero, sub_zero]; exact H.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb⟩ := hx
    obtain ⟨c, hc⟩ := hy
    refine ⟨b + c, ?_⟩
    rw [map_add, map_add, mul_add, add_sub_add_comm]
    exact H.add_mem hb hc
  | smul b x _ hx =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hi b
    refine ⟨d * c, ?_⟩
    rw [Algebra.smul_def, map_mul, map_mul, hd, mul_left_comm, ← mul_sub]
    exact H.mul_mem_left _ hc

-- Lift an approximation modulo the image of ker j. The error in the jet
-- is then a multiple of h because ker q is generated by h.
private theorem ii1331_clear_step {B C D T : Type*} [CommRing B] [CommRing C] [CommRing D]
    [CommRing T] (i : B →+* C) (q : C →+* D) (j : C →+* T) (h : B) (m : ℕ)
    (hs : Function.Surjective q) (hk : RingHom.ker q = Ideal.span {i h})
    (ha : ∀ x : D, ∃ b : B, (m : D) * x - q (i b) ∈ (RingHom.ker j).map q)
    (z : C) : ∃ b : B, ∃ w : C, (m : T) * j z = j (i b) + j (i h) * j w := by
  obtain ⟨b, hb⟩ := ha (q z)
  obtain ⟨y, hy, he⟩ := (Ideal.mem_map_iff_of_surjective q hs).mp hb
  have ht : (m : C) * z - i b - y ∈ RingHom.ker q := by
    rw [RingHom.mem_ker, map_sub, map_sub, map_mul, map_natCast, he, sub_self]
  rw [hk, Ideal.mem_span_singleton] at ht
  obtain ⟨w, hw⟩ := ht
  refine ⟨b, w, ?_⟩
  have hh := congrArg j hw
  rw [map_sub, map_sub, map_mul, map_natCast, RingHom.mem_ker.mp hy, sub_zero, map_mul] at hh
  exact sub_eq_iff_eq_add'.mp hh

private theorem ii1331_iterate {B C T : Type*} [CommRing B] [CommRing C] [CommRing T]
    (i : B →+* C) (j : C →+* T) (h : B) (m : ℕ)
    (ha : ∀ z : C, ∃ b : B, ∃ w : C, (m : T) * j z = j (i b) + j (i h) * j w)
    (r : ℕ) (z : C) :
    ∃ b : B, ∃ w : C, ((m ^ r : ℕ) : T) * j z = j (i b) + j (i h) ^ r * j w := by
  induction r generalizing z with
  | zero => exact ⟨0, z, by simp⟩
  | succ r ih =>
    obtain ⟨b, w, hw⟩ := ha z
    obtain ⟨c, y, hy⟩ := ih w
    refine ⟨((m ^ r : ℕ) : B) * b + h * c, y, ?_⟩
    rw [pow_succ m, Nat.cast_mul, mul_assoc, hw, mul_add, mul_left_comm _ (j (i h)), hy]
    simp only [map_add, map_mul, map_natCast, pow_succ]
    ring

local notation "P" => MvPolynomial (Fin 2) A
local notation "Uₗ" => linePresentation G
local notation "Dₗ" => DividedPowerEnvelope.object (Presentation.pdEnvelope (linePresentation G))
local notation "B₀" => A ⧸ G.I
local notation "P₀" => MvPolynomial (Fin 2) B₀
local notation "f" => (MvPolynomial.X 1 - MvPolynomial.X 0 - 1 : P)
variable (N : Normalized G) (ch : Choice)
local notation "F" => adams N (Fin 2) ch (Presentation.K Uₗ)
local notation "jet" r => ℚ ⊗[ℤ] (P ⧸ (Presentation.K Uₗ) ^ r)

private theorem ii1331_approx (ρ : (Uₗ).Reduction N ch) (r s : ℕ)
    (hs : (Uₗ).pdLevels.level s ≤ ((Uₗ).weighted N ch r).map ρ.hom) (x : Dₗ) :
    ∃ b : P, (s.factorial : Dₗ) * x - ρ.hom (algebraMap P F b) ∈
      ((Uₗ).order N ch r).map ρ.hom := by
  obtain ⟨v, g, hv, hi, hx⟩ := ii1331_retract (G := G)
  let a : P₀ →+* Dₗ := (Uₗ).pdEnvelope.algebraMap.toRingHom
  let H := ((Uₗ).order N ch r).map ρ.hom
  have hh (y) (hy : y ∈ (PDPoly.gamma (Polynomial B₀) 1).pdFiltration s) :
      (s.factorial : Dₗ) * g.toRingHom y ∈ H := by
    have hle : (Uₗ).weighted N ch r ≤ (Uₗ).order N ch r := Ideal.mul_le_right
    apply Ideal.map_mono hle
    apply hs
    rw [Presentation.pdLevels_level]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨_, Ideal.map_le_iff_le_comap.mp (g.isDPMorphism.map_pdFiltration_le s) hy, rfl⟩
  obtain ⟨b, hb⟩ := ii1331_pd_clear a g.toRingHom H s hi hx hh (v.toRingHom x)
  obtain ⟨c, hc⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk G.I)
    Ideal.Quotient.mk_surjective b
  refine ⟨c, ?_⟩
  rw [ρ.base, hc]
  rwa [hv] at hb

-- Iterating the approximation r times clears every jet by (s!)^r since
-- h^r vanishes in the jet. This uses only the lower inclusion at (r,s).
private theorem ii1331_clear (ρ : (Uₗ).Reduction N ch) (r s : ℕ)
    (hs : (Uₗ).pdLevels.level s ≤ ((Uₗ).weighted N ch r).map ρ.hom) (z : F) :
    ∃ b : P, ((s.factorial ^ r : ℕ) : jet r) * (Uₗ).eta N ch r z = (Uₗ).polyJet r b := by
  obtain ⟨h, hh⟩ : ∃ h : A, G.I = Ideal.span {h} := by
    rcases N.principal with hI | ⟨h, _, hI⟩
    · exact ⟨0, hI.trans Ideal.span_singleton_zero.symm⟩
    · exact ⟨h, hI⟩
  let i := algebraMap P F
  let j := (Uₗ).eta N ch r
  let b := algebraMap A P h
  have hk : RingHom.ker ρ.hom = Ideal.span {i b} := by
    refine ρ.ker.trans ((congrArg (Ideal.map (algebraMap A F)) hh).trans ?_)
    rw [Ideal.map_span, Set.image_singleton, IsScalarTower.algebraMap_apply A P F]
  have hb : j (i b) ^ r = 0 := by
    have hm : b ∈ (Uₗ).K := (Uₗ).base_le_K
      (Ideal.mem_map_of_mem _ (hh.symm ▸ Ideal.mem_span_singleton_self h))
    have he : j (i b) = (Uₗ).polyJet r b := (Uₗ).tau_algebraMap N r b
    rw [he, ← map_pow, Presentation.polyJet, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hm _), map_zero]
  obtain ⟨a, w, hw⟩ := ii1331_iterate i j b s.factorial
    (ii1331_clear_step i ρ.hom j b s.factorial ρ.surjective hk (ii1331_approx N ch ρ r s hs)) r z
  rw [hb, zero_mul, add_zero] at hw
  exact ⟨a, hw.trans ((Uₗ).tau_algebraMap N r a)⟩

-- Cancellation of integers modulo I extends to every I^r by regularity.
private theorem ii1331_mem_pow {A : Type*} [CommRing A] {I : Ideal A} [IsAddTorsionFree A]
    (htf : IsAddTorsionFree (A ⧸ I))
    (hp : I = ⊥ ∨ ∃ h : A, IsLeftRegular h ∧ I = Ideal.span {h}) (k : ℕ) {n : ℕ} (hn : n ≠ 0)
    {a : A} (ha : (n : A) * a ∈ I ^ k) : a ∈ I ^ k := by
  have h1 (b : A) (hb : (n : A) * b ∈ I) : b ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hb ⊢
    rw [map_mul, map_natCast, ← nsmul_eq_mul] at hb
    exact (nsmul_eq_zero_iff_right hn).mp hb
  rcases hp with rfl | ⟨h, hh, rfl⟩
  · rcases k with _ | k
    · rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    · rw [Ideal.bot_pow k.succ_ne_zero, Ideal.mem_bot] at ha ⊢
      rw [← nsmul_eq_mul] at ha
      exact (nsmul_eq_zero_iff_right hn).mp ha
  · induction k with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k ih =>
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp
        (Ideal.span_singleton_pow h k ▸ ih (Ideal.pow_le_pow_right k.le_succ ha))
      rw [Ideal.span_singleton_pow] at ha
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ha
      have h2 : (n : A) * b = h * c := (hh.pow k) (by
        show h ^ k * ((n : A) * b) = h ^ k * (h * c)
        rw [← mul_assoc (h ^ k) h, ← pow_succ, ← hc]; ring)
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp
        (h1 b (Ideal.mem_span_singleton.mpr ⟨c, h2⟩))
      rw [Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton.mpr ⟨d, by ring⟩

private theorem ii1331_flat_power (N : Normalized G) (r : ℕ) :
    Module.Flat ℤ (Polynomial (A ⧸ G.I ^ r)) := by
  have : IsAddTorsionFree A := N.torsionFree
  have : Module.Flat ℤ B₀ := N.flat
  have : HasUniqueDiv B₀ := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  have : Module.Flat ℤ (A ⧸ G.I ^ r) := ii1331_flat_saturated _ fun k hk x hx =>
    ii1331_mem_pow (I := G.I) (by infer_instance) N.principal r hk (by rwa [← nsmul_eq_mul])
  have : HasUniqueDiv (A ⧸ G.I ^ r) := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  have : IsAddTorsionFree (Polynomial (A ⧸ G.I ^ r)) :=
    (Polynomial.basisMonomials _).isAddTorsionFree
  infer_instance

private theorem ii1331_fraction (p : Nat.Primes) :
    ∃ z : F, algebraMap P F (MvPolynomial.C (N.d p.val)) * z =
      algebraMap P F (polyPsi G (Fin 2) p.val p.property.ne_zero f) := by
  have hf : f ∈ (Uₗ).K := by
    rw [linePresentation_kernel_eq]
    exact (le_sup_right : Ideal.span {f} ≤ _) (Ideal.mem_span_singleton_self _)
  let y := primeFraction N (Fin 2) p f
  have hy : y ∈ primeFractions N (Fin 2) p (Uₗ).K :=
    Algebra.mem_sInf.mpr fun _ h => h.1 f hf
  have hle : fractions N (Fin 2) (Uₗ).K ≤ adams N (Fin 2) ch (Uₗ).K := by
    cases ch
    · exact le_rfl
    · exact MixedOrders.le_fractions _ _ _ _ _
  let j := primeInclude N (Fin 2) p
  have hm : j y ∈ adams N (Fin 2) ch (Uₗ).K :=
    hle ((Uₗ).primeInclude_mem N p ⟨y, hy⟩)
  refine ⟨⟨j y, hm⟩, Subtype.ext ?_⟩
  have he := congrArg j (mul_primeFraction N (Fin 2) p f)
  rw [map_mul, j.commutes, j.commutes] at he
  exact he

private theorem ii1331_integral {B C T : Type*} [CommRing B] [CommRing C] [CommRing T]
    (i : B →+* C) (j : C →+* T) (q : B →+* T) (hq : ∀ b, j (i b) = q b)
    (d x b : B) (z : C) (c : ℕ) (hz : i d * z = i x) (hb : (c : T) * j z = q b) :
    q (d * b) = q ((c : B) * x) := by
  rw [map_mul, map_mul, map_natCast, ← hb, mul_left_comm, ← hq, ← map_mul, hz, hq]

private theorem ii1331_eval_jet (N : Normalized G) (r : ℕ) (x y : P)
    (h : (Uₗ).polyJet r x = (Uₗ).polyJet r y) :
    let B := A ⧸ G.I ^ r
    let a : P →+* Polynomial B := MvPolynomial.eval₂Hom
      (Polynomial.C.comp (Ideal.Quotient.mk (G.I ^ r))) ![Polynomial.X, Polynomial.X + 1]
    a x = a y := by
  intro B a
  have hk : (Uₗ).K ^ r ≤ RingHom.ker a := by
    rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow, linePresentation_kernel_eq,
      Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    have hz : a f = 0 := by simp [a]
    rw [hz, Ideal.span_singleton_zero, sup_bot_eq, ← Ideal.map_pow, ← Ideal.map_pow,
      Ideal.map_map, Ideal.map_eq_bot_iff_le_ker]
    intro b hb
    simp only [RingHom.mem_ker, RingHom.comp_apply, MvPolynomial.algebraMap_eq, a,
      MvPolynomial.eval₂Hom_C, Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
  let b := Ideal.Quotient.lift _ a hk
  let j := (Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) b.toIntAlgHom).toRingHom
  have : Module.Flat ℤ (Polynomial B) := ii1331_flat_power N r
  exact Module.Flat.tensorProduct_mk_injective ℤ (Polynomial B) ℚ (congrArg j h)

-- Apply the bound to φₚ(f)/dₚ. On T = X + 1 the numerator has linear
-- coefficient p, so dₚ divides (s!)^r p modulo I^r.
private theorem ii1331_coeff (ρ : (Uₗ).Reduction N ch) (r s : ℕ)
    (hs : (Uₗ).pdLevels.level s ≤ ((Uₗ).weighted N ch r).map ρ.hom) (p : Nat.Primes) :
    ∃ b : A, N.d p.val * b - ((s.factorial ^ r : ℕ) : A) * p.val ∈ G.I ^ r := by
  obtain ⟨z, hz⟩ := ii1331_fraction N ch p
  obtain ⟨b, hb⟩ := ii1331_clear N ch ρ r s hs z
  have he := ii1331_integral (algebraMap P F) ((Uₗ).eta N ch r) ((Uₗ).polyJet r)
    ((Uₗ).tau_algebraMap N r) (MvPolynomial.C (N.d p.val))
    (polyPsi G (Fin 2) p.val p.property.ne_zero f) b z (s.factorial ^ r) hz hb
  have ha := ii1331_eval_jet N r _ _ he
  let B := A ⧸ G.I ^ r
  let a : P →+* Polynomial B := MvPolynomial.eval₂Hom
    (Polynomial.C.comp (Ideal.Quotient.mk (G.I ^ r))) ![Polynomial.X, Polynomial.X + 1]
  let q := Ideal.Quotient.mk (G.I ^ r)
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (I := G.I ^ r) ((a b).coeff 1)
  refine ⟨w, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_sub, map_mul, map_mul, map_natCast, map_natCast, hw, sub_eq_zero]
  have ht : Polynomial.C (q (N.d p.val)) * a b = Polynomial.C (q (↑(s.factorial ^ r : ℕ))) *
      ((Polynomial.X + 1) ^ p.val - Polynomial.X ^ p.val - 1) := by
    dsimp only at ha
    simpa only [q, a, map_mul, map_sub, map_one, polyPsi_X, map_pow,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_natCast] using ha
  have hc := congrArg (fun t : Polynomial B => t.coeff 1) ht
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_one] at hc
  simpa [Polynomial.coeff_X_add_one_pow, Polynomial.coeff_X_pow, p.property.one_lt.ne, q] using hc

-- The quotient b reduces to c modulo I. For p coprime to c this makes b
-- a unit modulo (p) + I^r, where dₚ b vanishes.
private theorem ii1331_detect (N : Normalized G) (p : Nat.Primes) (r c : ℕ) (hr : 0 < r)
    (hc : ¬ p.val ∣ c) (b : A) (hb : N.d p.val * b - (c : A) * p.val ∈ G.I ^ r) :
    G.J p.val ≤ Ideal.span {(p.val : A)} ⊔ G.I ^ r := by
  let H := Ideal.span {(p.val : A)} ⊔ G.I ^ r
  let q := Ideal.Quotient.mk H
  have hp : q (p.val : A) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr ((le_sup_left : Ideal.span {(p.val : A)} ≤ H)
      (Ideal.mem_span_singleton_self _))
  have hu : IsUnit (q (c : A)) := by
    have hcop : IsCoprime (p.val : A) (c : A) := by
      simpa only [map_natCast] using
        ((p.property.coprime_iff_not_dvd.mpr hc).isCoprime.map (Int.castRingHom A))
    obtain ⟨x, y, hy⟩ := hcop.map q
    rw [hp, mul_zero, zero_add] at hy
    exact isUnit_of_mul_isUnit_right (show IsUnit (y * q (c : A)) by rw [hy]; exact isUnit_one)
  have hm : b - (c : A) ∈ G.I := by
    have : Module.Flat ℤ B₀ := N.flat
    have : HasUniqueDiv B₀ := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
    have hd : Ideal.Quotient.mk G.I (N.d p.val) = (p.val : B₀) := by
      simpa only [zero_add, pow_one] using N.residue_primePow p 0
    have he := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_self hr.ne' hb)
    rw [map_sub, map_mul, map_mul, hd, map_natCast _ p.val, mul_comm _ (p.val : B₀), ← mul_sub,
      ← nsmul_eq_mul] at he
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp he
  have hn : IsNilpotent (q (b - (c : A))) :=
    ⟨r, by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((le_sup_right : G.I ^ r ≤ H) (Ideal.pow_mem_pow hm _))⟩
  have hunit := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rw [map_sub, add_sub_cancel] at hunit
  rw [← N.generates _ p.property.one_lt, Ideal.span_singleton_le_iff_mem]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hunit.mul_right_cancel
  have he : q (N.d p.val * b - (c : A) * p.val) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr ((le_sup_right : G.I ^ r ≤ H) hb)
  rw [zero_mul]
  rwa [map_sub, map_mul, map_mul, hp, mul_zero, sub_zero] at he

end

section al303
local notation "B₀" => A ⧸ G.I
local notation "P₀" => MvPolynomial (Fin 2) (A ⧸ G.I)
local notation "Uₗ" => linePresentation G

private theorem al303_coords {K : DividedPowerRing.{u}}
    (hK : K.ideal = ⊥) {σ R : Type u} [Finite σ] [CommRing R] (k : K →+* R) (hk : k.Smooth)
    (x : σ → R) (hsur : Function.Surjective (MvPolynomial.eval₂Hom k x)) :
    HasLocalFlatCoordinates (A := K) (RingHom.ker (MvPolynomial.eval₂Hom k x)) := by
  let := k.toAlgebra
  let e := (Ideal.quotEquivOfEq hK).trans (RingEquiv.quotientBot K)
  let := (k.comp e.toRingHom).toAlgebra
  let : IsScalarTower K (K ⧸ K.ideal) R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Smooth (K ⧸ K.ideal) R := (RingHom.Smooth.of_bijective e.bijective).comp hk
  let ev : MvPolynomial σ K →ₐ[K] R := MvPolynomial.aeval x
  exact hasLocalFlatCoordinates_ker_of_smooth (A := K) ev hsur

private theorem al303_tf_transport {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (J : Ideal S) (r : ℕ) (h : IsAddTorsionFree (R ⧸ (J.comap (e : R →+* S)) ^ r)) :
    IsAddTorsionFree (S ⧸ J ^ r) := by
  have hmc : (J.comap (e : R →+* S)).map (e : R →+* S) = J :=
    Ideal.map_comap_of_surjective (e : R →+* S) e.surjective J
  have hmap : J ^ r = ((J.comap (e : R →+* S)) ^ r).map (e : R →+* S) := by
    rw [Ideal.map_pow, hmc]
  let q := Ideal.quotientEquiv ((J.comap (e : R →+* S)) ^ r) (J ^ r) e hmap
  refine ⟨fun n hn a b hab hh => ?_⟩
  apply q.symm.injective
  refine h.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) ?_
  rw [← map_nsmul, ← map_nsmul, hh]

section
variable {G} {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] (U : Presentation G R (Fin 2))

private theorem al303_eval_eq :
    U.eval = U.baseEval.comp (MvPolynomial.map (Ideal.Quotient.mk G.I)) := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
  · simp only [Presentation.eval, Presentation.baseEval, RingHom.comp_apply, MvPolynomial.map_C,
      MvPolynomial.eval₂Hom_C]
  · simp only [Presentation.eval, Presentation.baseEval, RingHom.comp_apply, MvPolynomial.map_X,
      MvPolynomial.eval₂Hom_X']

private theorem al303_baseEval_surjective : Function.Surjective U.baseEval := by
  intro y
  obtain ⟨x, hx⟩ := U.eval_surjective y
  exact ⟨MvPolynomial.map (Ideal.Quotient.mk G.I) x, by
    rw [← RingHom.comp_apply, ← al303_eval_eq]; exact hx⟩

private theorem al303_map_K :
    U.K.map (MvPolynomial.map (Ideal.Quotient.mk G.I)) = U.baseKernel := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro k hk
    change U.baseEval (MvPolynomial.map (Ideal.Quotient.mk G.I) k) = 0
    have h1 : U.eval k = 0 := hk
    rwa [al303_eval_eq, RingHom.comp_apply] at h1
  · intro y hy
    obtain ⟨k, rfl⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk G.I)
      Ideal.Quotient.mk_surjective y
    refine Ideal.mem_map_of_mem _ ?_
    change U.eval k = 0
    rw [al303_eval_eq, RingHom.comp_apply]
    exact hy

private theorem al303_map_K_pow (r : ℕ) :
    (U.K ^ r).map (MvPolynomial.map (Ideal.Quotient.mk G.I)) = U.baseKernel ^ r := by
  rw [Ideal.map_pow, al303_map_K]


private theorem al303_level_le_smul (r c s : ℕ) (hrs : r ≤ s)
    (hd : r.factorial * c ∣ s.factorial) :
    U.pdLevels.level s ≤ (c : U.pdEnvelope.object) • U.pdLevels.level r := by
  obtain ⟨k, hk⟩ := hd
  rw [Presentation.pdLevels_level, Presentation.pdLevels_level]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  have h : (c : U.pdEnvelope.object) • ((r.factorial : U.pdEnvelope.object) • y) ∈
      (c : U.pdEnvelope.object) • ((r.factorial : U.pdEnvelope.object) •
        U.pdEnvelope.object.dividedPowers.pdFiltration r) :=
    (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨_, (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨y, U.pdEnvelope.object.dividedPowers.pdFiltration_antitone hrs hy, rfl⟩, rfl⟩
  rw [hk, Nat.cast_mul, Nat.cast_mul, smul_eq_mul, mul_comm _ (k : U.pdEnvelope.object),
    mul_comm (r.factorial : U.pdEnvelope.object), mul_assoc, mul_assoc]
  exact Ideal.mul_mem_left _ _ h

section Jets
variable (N : Normalized G) (ch : Choice)

private theorem al303_K_pow_le (r : ℕ) :
    U.K ^ r ≤ (U.baseKernel ^ r).comap (MvPolynomial.map (Ideal.Quotient.mk G.I)) := by
  rw [← Ideal.map_le_iff_le_comap, al303_map_K_pow]

/-- The comparison from the rational jets of `P/K^r` to the rational jets of `P₀/K₀^r`. -/
private def al303_jetMap (r : ℕ) :
    ℚ ⊗[ℤ] (MvPolynomial (Fin 2) A ⧸ U.K ^ r) →+*
      ℚ ⊗[ℤ] (MvPolynomial (Fin 2) (A ⧸ G.I) ⧸ U.baseKernel ^ r) :=
  (Algebra.TensorProduct.map (AlgHom.id ℤ ℚ)
    (Ideal.quotientMap (U.baseKernel ^ r) (MvPolynomial.map (Ideal.Quotient.mk G.I))
      (al303_K_pow_le U r)).toIntAlgHom).toRingHom

private theorem al303_jetMap_polyJet (r : ℕ) (x : MvPolynomial (Fin 2) A) :
    al303_jetMap U r (U.polyJet r x) =
      Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)
        (Ideal.Quotient.mk (U.baseKernel ^ r) (MvPolynomial.map (Ideal.Quotient.mk G.I) x)) := by
  rfl

private theorem al303_eta_algebraMap (r : ℕ) (x : MvPolynomial (Fin 2) A) :
    U.eta N ch r (algebraMap (MvPolynomial (Fin 2) A) (adams N (Fin 2) ch U.K) x) = U.polyJet r x :=
  U.tau_algebraMap N r x

/-- Two ring maps out of the Adams algebra that agree on `P`, one of which inverts the
denominators, coincide. -/
private theorem al303_hom_ext_adams {T : Type*} [CommRing T]
    (g₁ g₂ : adams N (Fin 2) ch U.K →+* T)
    (hu : ∀ s ∈ Algebra.algebraMapSubmonoid (MvPolynomial (Fin 2) A) N.denoms,
      IsUnit (g₁ (algebraMap (MvPolynomial (Fin 2) A) (adams N (Fin 2) ch U.K) s)))
    (hP : ∀ x : MvPolynomial (Fin 2) A,
      g₁ (algebraMap (MvPolynomial (Fin 2) A) (adams N (Fin 2) ch U.K) x) =
        g₂ (algebraMap (MvPolynomial (Fin 2) A) (adams N (Fin 2) ch U.K) x)) : g₁ = g₂ := by
  refine RingHom.ext fun y => ?_
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj
    (Algebra.algebraMapSubmonoid (MvPolynomial (Fin 2) A) N.denoms) y.val
  have hF : y * algebraMap (MvPolynomial (Fin 2) A) (adams N (Fin 2) ch U.K) s.val =
      algebraMap (MvPolynomial (Fin 2) A) (adams N (Fin 2) ch U.K) a := Subtype.ext h
  have h1 : g₁ y * g₁ (algebraMap (MvPolynomial (Fin 2) A) (adams N (Fin 2) ch U.K) s.val) =
      g₁ (algebraMap (MvPolynomial (Fin 2) A) (adams N (Fin 2) ch U.K) a) := by rw [← map_mul, hF]
  have h2 : g₂ y * g₁ (algebraMap (MvPolynomial (Fin 2) A) (adams N (Fin 2) ch U.K) s.val) =
      g₂ (algebraMap (MvPolynomial (Fin 2) A) (adams N (Fin 2) ch U.K) a) := by
    rw [hP s.val, ← map_mul, hF]
  rw [hP a] at h1
  exact (hu s.val s.property).mul_left_inj.mp (h1.trans h2.symm)


private theorem al303_pdJet_exists (r : ℕ) :
    ∃ φ : U.pdEnvelope.object →+*
        ℚ ⊗[ℤ] (MvPolynomial (Fin 2) (A ⧸ G.I) ⧸ U.baseKernel ^ r),
      φ.comp U.pdEnvelope.algebraMap.toRingHom =
        Algebra.TensorProduct.includeRight.toRingHom.comp
          (Ideal.Quotient.mk (U.baseKernel ^ r)) ∧
      ∀ v ∈ U.pdEnvelope.object.dividedPowers.pdFiltration r, φ v = 0 := by
  let T := ℚ ⊗[ℤ] (MvPolynomial (Fin 2) (A ⧸ G.I) ⧸ U.baseKernel ^ r)
  let b : MvPolynomial (Fin 2) (A ⧸ G.I) →+* T :=
    Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk (U.baseKernel ^ r))
  let I_T : Ideal T := U.baseKernel.map b
  let _ : Algebra ℚ T := Algebra.TensorProduct.leftAlgebra
  let δ : DividedPowers I_T := by
    classical exact DividedPowers.RatAlgebra.dividedPowers I_T
  let T_dp : DividedPowerRing.{u} := .of T I_T δ
  obtain ⟨φ, hφ_comp, hφ_dp⟩ := envelopeHom_exists U.pdEnvelope T_dp b le_rfl
    (isDPMorphism_botDPRing T_dp _)
  refine ⟨φ, hφ_comp, ?_⟩
  intro v hv
  have hmem : φ v ∈ δ.pdFiltration r :=
    hφ_dp.map_pdFiltration_le r (Ideal.mem_map_of_mem φ hv)
  have hpow : δ.pdFiltration r = I_T ^ r := DividedPowers.pdFiltration_eq_pow δ r
  rw [hpow] at hmem
  have hbot : I_T ^ r = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    intro x hx
    rw [RingHom.mem_ker]
    change Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (Ideal.Quotient.mk (U.baseKernel ^ r) x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  rw [hbot, Ideal.mem_bot] at hmem
  exact hmem


private theorem al303_rho_scalar (ρ : U.Reduction N ch) (b : A) :
    ρ.hom (algebraMap A (adams N (Fin 2) ch U.K) b) =
      U.pdEnvelope.structureMap.toRingHom (Ideal.Quotient.mk G.I b) := by
  have h1 : algebraMap A (adams N (Fin 2) ch U.K) b =
      algebraMap (MvPolynomial (Fin 2) A) (adams N (Fin 2) ch U.K) (MvPolynomial.C b) :=
    IsScalarTower.algebraMap_apply A (MvPolynomial (Fin 2) A) _ b
  rw [h1, ρ.base, MvPolynomial.map_C]
  exact RingHom.congr_fun U.pdEnvelope.algebraMap_comp _

private theorem al303_pdJet_comm (ρ : U.Reduction N ch) (r : ℕ)
    (φ : U.pdEnvelope.object →+* ℚ ⊗[ℤ] (MvPolynomial (Fin 2) (A ⧸ G.I) ⧸ U.baseKernel ^ r))
    (hφ : φ.comp U.pdEnvelope.algebraMap.toRingHom =
      Algebra.TensorProduct.includeRight.toRingHom.comp (Ideal.Quotient.mk (U.baseKernel ^ r))) :
    (al303_jetMap U r).comp (U.eta N ch r) = φ.comp ρ.hom := by
  refine al303_hom_ext_adams U N ch _ _ ?_ ?_
  · intro s hs
    have hs' : IsUnit (U.polyJet r s) := U.polyJet_isUnit N r ⟨s, hs⟩
    rw [RingHom.comp_apply, al303_eta_algebraMap U N ch]
    exact hs'.map _
  · intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, al303_eta_algebraMap U N ch, ρ.base,
      al303_jetMap_polyJet]
    exact (RingHom.congr_fun hφ _).symm

/-- Abstract form of the correction step: modifying `c z` by the image of `a - k` lands in the
order ideal without changing the image under `ρ`. -/
private theorem al303_core {Pp F D T : Type*} [CommRing Pp] [CommRing F] [CommRing D]
    [CommRing T] (α : Pp →+* F) (ρ : F →+* D) (η : F →+* T) (pj : Pp →+* T) (ap : Pp →+* D)
    (hη : ∀ x, η (α x) = pj x) (hρ : ∀ x, ρ (α x) = ap x) (z : F) (c : ℕ) (a k : Pp)
    (ha : pj a = (c : T) * η z) (hk : pj k = 0) (hak : ap a = ap k) :
    ((c : F) * z - α (a - k)) ∈ RingHom.ker η ∧
      ρ ((c : F) * z - α (a - k)) = (c : D) * ρ z := by
  constructor
  · rw [RingHom.mem_ker, map_sub, map_mul, map_natCast, hη, map_sub, ← ha, hk, sub_zero, sub_self]
  · rw [map_sub, map_mul, map_natCast, hρ, map_sub, hak, sub_self, sub_zero]

-- Copy of `Reduction.lower_of_clearsJets` (Estimate.lean) for the line presentation: that
-- theorem is stated with the variables in the universe of the base ring, which excludes
-- `Fin 2`; the only universe-sensitive input, torsion-freeness of the quotients, is a hypothesis.
private theorem al303_lower {N : Normalized G} {ch : Choice}
    (ρ : U.Reduction N ch) (r c : ℕ) (hc : U.ClearsJets N ch r c)
    (hQtf : IsAddTorsionFree (MvPolynomial (Fin 2) (A ⧸ G.I) ⧸ U.baseKernel ^ r)) :
    (c : U.pdEnvelope.object) • U.pdLevels.level r ≤ (U.weighted N ch r).map ρ.hom := by
  obtain ⟨φ, hφc, hφk⟩ := al303_pdJet_exists U r
  have hcomm := al303_pdJet_comm U N ch ρ r φ hφc
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [Presentation.pdLevels_level] at hy
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  obtain ⟨z, hz⟩ := ρ.surjective v
  obtain ⟨a, ha⟩ := hc z
  have hq0 : al303_jetMap U r (U.polyJet r a) = 0 := by
    rw [ha, map_mul, map_natCast]
    have h2 : al303_jetMap U r (U.eta N ch r z) = φ (ρ.hom z) :=
      RingHom.congr_fun hcomm z
    rw [h2, hz, hφk v hv, mul_zero]
  rw [al303_jetMap_polyJet] at hq0
  have hmk0 : Ideal.Quotient.mk (U.baseKernel ^ r) (MvPolynomial.map (Ideal.Quotient.mk G.I) a) = 0 :=
    (map_eq_zero_iff _ (rational_includeRight_injective _)).mp hq0
  have hp_mem : MvPolynomial.map (Ideal.Quotient.mk G.I) a ∈
      (U.K ^ r).map (MvPolynomial.map (Ideal.Quotient.mk G.I)) := by
    rw [al303_map_K_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
  obtain ⟨k, hk_mem, hk_eq⟩ := (Ideal.mem_map_iff_of_surjective _
    (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective)).mp hp_mem
  have hk0 : U.polyJet r k = 0 := by
    change Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)
      (Ideal.Quotient.mk (U.K ^ r) k) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hk_mem, map_zero]
  have hak : U.pdEnvelope.algebraMap.toRingHom (MvPolynomial.map (Ideal.Quotient.mk G.I) a) =
      U.pdEnvelope.algebraMap.toRingHom (MvPolynomial.map (Ideal.Quotient.mk G.I) k) := by
    rw [hk_eq]
  obtain ⟨hw_ord, hρ_w⟩ := al303_core
    (algebraMap (MvPolynomial (Fin 2) A) (adams N (Fin 2) ch U.K)) ρ.hom (U.eta N ch r) (U.polyJet r)
    (U.pdEnvelope.algebraMap.toRingHom.comp (MvPolynomial.map (Ideal.Quotient.mk G.I)))
    (al303_eta_algebraMap U N ch r) (fun x => ρ.base x) z c a k ha hk0 hak
  have hbw : algebraMap A (adams N (Fin 2) ch U.K) (N.b r) *
      ((c : adams N (Fin 2) ch U.K) * z -
        algebraMap (MvPolynomial (Fin 2) A) (adams N (Fin 2) ch U.K) (a - k)) ∈ U.weighted N ch r :=
    Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hw_ord
  have hρ_bw : ρ.hom (algebraMap A (adams N (Fin 2) ch U.K) (N.b r) *
      ((c : adams N (Fin 2) ch U.K) * z -
        algebraMap (MvPolynomial (Fin 2) A) (adams N (Fin 2) ch U.K) (a - k))) =
      (c : U.pdEnvelope.object) • ((r.factorial : U.pdEnvelope.object) • v) := by
    rw [RingHom.map_mul, al303_rho_scalar U N ch ρ, Normalized.mk_b, hρ_w, hz]
    have hfac : U.pdEnvelope.structureMap.toRingHom (r.factorial : A ⧸ G.I) =
        (r.factorial : U.pdEnvelope.object) :=
      map_natCast U.pdEnvelope.structureMap.toRingHom r.factorial
    rw [hfac, smul_eq_mul, smul_eq_mul]
    ring
  rw [← hρ_bw]
  exact Ideal.mem_map_of_mem _ hbw
end Jets

end

private theorem al303_torsionFree (N : Normalized G) (r : ℕ) :
    IsAddTorsionFree (P₀ ⧸ (Uₗ).baseKernel ^ r) := by
  have hTF : IsAddTorsionFree B₀ := by
    have := N.flat
    have : HasUniqueDiv B₀ := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
    exact inferInstanceAs (IsAddTorsionFree B₀)
  have : IsAddTorsionFree (botDPRing B₀) := hTF
  let e : MvPolynomial (ULift.{u} (Fin 2)) B₀ ≃+* P₀ :=
    (MvPolynomial.renameEquiv B₀ Equiv.ulift).toRingEquiv
  let ev : MvPolynomial (ULift.{u} (Fin 2)) B₀ →+* Polynomial B₀ :=
    MvPolynomial.eval₂Hom (algebraMap B₀ (Polynomial B₀)) ((Uₗ).gen ∘ ULift.down)
  have hev : ev = (Uₗ).baseEval.comp (e : _ →+* _) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
    · simp [ev, e, Presentation.baseEval]
    · simp [ev, e, Presentation.baseEval]
  have hbs : Function.Surjective ev := by
    rw [hev]
    exact (al303_baseEval_surjective (Uₗ)).comp e.surjective
  have hs : (algebraMap B₀ (Polynomial B₀)).Smooth := RingHom.smooth_algebraMap.mpr (smoothPoly _)
  have : Finite (ULift.{u} (Fin 2)) := inferInstance
  have hloc : HasLocalFlatCoordinates (A := botDPRing B₀)
      (B := MvPolynomial (ULift.{u} (Fin 2)) (botDPRing B₀)) (RingHom.ker ev) :=
    al303_coords (K := botDPRing B₀) rfl (algebraMap B₀ (Polynomial B₀)) hs _ hbs
  have hQ : IsAddTorsionFree (MvPolynomial (ULift.{u} (Fin 2)) B₀ ⧸ (RingHom.ker ev) ^ r) :=
    quotient_pow_isAddTorsionFree (R₀ := botDPRing B₀) rfl _ hloc r
  have hker : RingHom.ker ev = (Uₗ).baseKernel.comap (e : _ →+* _) := by
    rw [hev, ← RingHom.comap_ker]; rfl
  rw [hker] at hQ
  exact al303_tf_transport e _ r hQ

end al303

/-- Paper: Complete Proposition II.1.4.3.3, p. 152. Cofinality for the line presentation alone
forces the I-crystalline condition: the induction on r of (II.1.4.3.10)–(II.1.4.3.11) bounds
Sᵣ by S_{r−1} together with the primes p ≤ s. -/
theorem isICrystalline_of_cofinal (ρ : (linePresentation G).Reduction N ch)
    (hρ : ρ.Cofinal) : G.IsICrystalline := by
  -- Directly bound Sᵣ by the primes ≤ s, using the jet bound from dominance
  -- in place of the inductive integrality argument after (II.1.4.3.11).
  intro r hr
  obtain ⟨s, _, hs⟩ := hρ.1 r hr
  have hsmall : {p : Nat.Primes | p.val ≤ s}.Finite :=
    (Set.finite_le_nat s).of_injOn (f := fun p : Nat.Primes => p.val)
      (fun _ hx => hx) fun _ _ _ _ he => Subtype.ext he
  refine hsmall.subset ?_
  intro p hp
  by_contra h
  have hc : ¬p.val ∣ s.factorial ^ r := fun hd =>
    h ((p.property.dvd_factorial).mp (p.property.dvd_of_dvd_pow hd))
  obtain ⟨b, hb⟩ := ii1331_coeff N ch ρ r s hs p
  exact hp (ii1331_detect N p r _ hr hc b hb)

/-- Paper: Complete Proposition II.1.4.3.3, p. 152. Conversely an I-crystalline prism gives the
cofinality, by Theorem II.1.4.3.2 applied to the two generators X and X + 1. -/
theorem cofinal_of_isICrystalline (hG : G.IsICrystalline)
    (ρ : (linePresentation G).Reduction N ch) : ρ.Cofinal := by
  refine ⟨fun r hr => ?_, fun r _ => ii1331_upper _ N ch ρ r (ii1331_truncation N r)⟩
  obtain ⟨s, hrs, hd⟩ := exists_uniform_order hG ⟨r, hr⟩
  exact ⟨s.val, hrs, (al303_level_le_smul (linePresentation G) r _ s.val hrs hd).trans
    (al303_lower (linePresentation G) ρ r _ ((linePresentation G).clearsJets_cofinalConstant N ch hG ⟨r, hr⟩)
      (al303_torsionFree G N r))⟩

/-- Paper: Complete Equation (II.1.4.3.9), p. 151, and §II.1.4.3, p. 149. The upper inclusion
ρ(Gᵣ) ⊆ r!𝒥^{[r]} holds for the actual filtrations of the line presentation, independently of
crystallinity; with it the converse of Proposition II.1.4.3.3 needs only `ρ.Dominates`. -/
theorem upper (ρ : (linePresentation G).Reduction N ch) : ρ.Dominated := by
  intro r _
  exact ii1331_upper _ N ch ρ r (ii1331_truncation N r)

/-- Paper: Complete Proposition II.1.4.3.3, p. 152. The printed converse: the I-crystalline
condition follows from the cofinality half `∀ r ≥ 1, ∃ s ≥ r, s!𝒥^{[s]} ⊆ ρ(Gᵣ)` alone, the
reverse inclusion at the same index being `upper`. -/
theorem isICrystalline_of_dominates (ρ : (linePresentation G).Reduction N ch)
    (h : ρ.Dominates) : G.IsICrystalline :=
  isICrystalline_of_cofinal G N ch ρ ⟨h, upper G N ch ρ⟩

/-- Paper: Complete Proposition II.1.4.3.3, p. 152. A normalized global prism is I-crystalline if
and only if, for the presentation (II.1.4.3.8), the ideals ρ(Gᵣ) are cofinal with the ideals
r!𝒥^{[r]}. This holds for either choice of Adams algebra. -/
theorem isICrystalline_iff (ρ : (linePresentation G).Reduction N ch) :
    G.IsICrystalline ↔ ρ.Cofinal :=
  ⟨fun hG => cofinal_of_isICrystalline G N ch hG ρ, isICrystalline_of_cofinal G N ch ρ⟩

end Line

end Masullo.ADIV.AllOrders
