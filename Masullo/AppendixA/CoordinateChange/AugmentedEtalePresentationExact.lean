module

public import Masullo.AppendixA.CoordinateChange.AffineChartFunctor
import Masullo.AppendixA.CoordinateChange.StandardEtaleComparisonExact
import Masullo.AppendixA.Envelopes.ExactLayersCompletionExact
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.CyclotomicBaseChange
import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Principal

/-! Derived restriction for the augmented étale presentation in Complete Appendix A. -/

public section
noncomputable section

namespace Masullo.ADI.FramedPresentation

open CategoryTheory CochainComplex
open scoped Classical

attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton ADII.h)
local notation "hat" => ADII.ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "red" => ModuleCat.extendScalars ADII.completedBaseAug
local notation "emb" => ComplexShape.embeddingUpNat
local notation "Lred" => DerivedExtensionScalars.totalDerivedExtensionScalars
  ADII.completedBaseAug

section

private theorem sw332_76_completion_pi {A M ι : Type} [CommRing A]
    [AddCommGroup M] [Module A M] [Fintype ι] (I : Ideal A) (hc : IsAdicComplete I M) :
    Function.Bijective (AdicCompletion.of I (ι → M)) := by
  have hM := (AdicCompletion.of_bijective_iff (I := I) (M := M)).mpr hc
  let e := AdicCompletion.piEquivOfFintype I (fun _ : ι ↦ M)
  have he (x : ι → M) (i : ι) :
      e (AdicCompletion.of I (ι → M) x) i = AdicCompletion.of I M (x i) := by
    rw [AdicCompletion.piEquivOfFintype_apply]
    exact AdicCompletion.map_of I (LinearMap.proj i : (ι → M) →ₗ[A] M) x
  constructor
  · intro x y hxy
    funext i
    apply hM.1
    rw [← he, ← he, hxy]
  · intro y
    choose x hx using fun i ↦ hM.2 (e y i)
    exact ⟨x, e.injective (funext fun i ↦ (he x i).trans (hx i))⟩

private theorem sw332_76_complete_over_base {A M : Type} [CommRing A] [Algebra S A]
    [AddCommGroup M] [Module A M] [Module S M] [IsScalarTower S A M]
    (hc : IsAdicComplete (hIdeal A) M) : IsAdicComplete Ih M := by
  have hi : Ideal.map (algebraMap S A) Ih = hIdeal A := by
    rw [hIdeal, Ideal.map_span]
    exact congrArg Ideal.span Set.image_singleton
  exact (IsAdicComplete.map_algebraMap_iff Ih M).mp (hi ▸ hc)

end

section RestrictionCoefficients

open scoped Pointwise
open Crystalline
open ADII (h)

variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ} {g : Chart S R d}
    (T : FramedPresentation g)

local notation "P" => MvPolynomial (Fin T.vars) S
local notation "U" => T.data
local notation "Q₁" => Presentation.level U 1 1
local notation "ρ₀" => Ideal.Quotient.mk (hIdeal R)
local notation "R₀" => R ⧸ hIdeal R

private theorem sw339_30_level_one :
    Q₁ = (algebraMap S P h) • (⊤ : Submodule P (U).mixedSpan) ⊔ (U).tail 1 := by
  have hd : ADII.d 1 = 1 := by simp [ADII.d_eq_prod, ADII.qInt_eq_sum]
  rw [Presentation.level, pow_one, hd, map_one, one_smul]

private theorem sw339_30_positive_mem_tail (ν : Fin (U).arity → ℕ) (hν : ν ≠ 0) :
    (U).generator ν ∈ (U).tail 1 := by
  obtain ⟨i, hi⟩ : ∃ i, ν i ≠ 0 := by
    by_contra! hz
    exact hν (funext hz)
  exact Submodule.subset_span ⟨ν, (Nat.one_le_iff_ne_zero.mpr hi).trans
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (ν j)) (Finset.mem_univ i)), rfl⟩

private theorem sw339_30_realize_surjective : Function.Surjective (U).realize := by
  intro x
  have hx : x.val ∈ Submodule.span P (Set.range (U).mixed) := x.property
  change ∃ v, (U).realize v = x
  have hm : x.val ∈ (LinearMap.range (U).realize).map (U).mixedSpan.subtype := by
    refine (Submodule.span_le.mpr ?_) hx
    rintro _ ⟨ν, rfl⟩
    exact ⟨(U).generator ν, ⟨Finsupp.single ν 1, by
      rw [Presentation.realize, Finsupp.linearCombination_single, one_smul]⟩, rfl⟩
  obtain ⟨y, ⟨v, hv⟩, hy⟩ := hm
  exact ⟨v, hv.trans (Subtype.ext hy)⟩

private theorem sw339_30_q_polynomial_surjective :
    Function.Surjective (fun p : P ↦ (Q₁).mkQ (p • (U).generator 0)) := by
  intro y
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Q₁ y
  obtain ⟨v, rfl⟩ := sw339_30_realize_surjective T x
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, by dsimp only; simp only [zero_smul, map_zero]⟩
  | add a b ha hb =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    dsimp only at hp hq
    exact ⟨p + q, by dsimp only; rw [add_smul, map_add, hp, hq, map_add, map_add]⟩
  | single ν p =>
    rw [Presentation.realize, Finsupp.linearCombination_single]
    by_cases hn : ν = 0
    · exact ⟨p, by rw [hn]⟩
    · refine ⟨0, ?_⟩
      dsimp only
      rw [zero_smul, map_zero, eq_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        sw339_30_level_one]
      exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (sw339_30_positive_mem_tail T ν hn))

private theorem sw339_30_reduced_coefficient :
    ∃ e : ((U).mixedSpan ⧸ Q₁) ≃+ R₀,
      ∀ (p : P) (ν : Fin (U).arity → ℕ),
        e ((Q₁).mkQ (p • (U).generator ν)) = if ν = 0 then ρ₀ ((U).ε p) else 0 := by
  let E := (U).classicalEnvelope
  let F := pdSystem E.object.dividedPowers
  let redA := E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal P))
  obtain ⟨a, ha, hk⟩ := (U).classicalEnvelope_reduced_augmentation
  have hf : F.level 1 ≤ RingHom.ker a := by
    change ((Nat.factorial 1 : ℕ) : E.object) • E.object.dividedPowers.pdFiltration 1 ≤ _
    rw [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one, hk]
  let a₁ := Ideal.Quotient.lift (F.level 1) a (fun b hb ↦ RingHom.mem_ker.mp (hf hb))
  let eval : F.limit →+* R₀ := a₁.comp
    { toFun := fun z ↦ z.val 1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have heval (b : E.object) : eval (F.of b) = a b  := by
    change a₁ (Ideal.Quotient.mk (F.level 1) b) = a b
    exact Ideal.Quotient.lift_mk _ _ _
  have ha' (b : P) : a (redA b) = ρ₀ ((U).ε b) := DFunLike.congr_fun ha _
  obtain ⟨s, -, -, hs, hg⟩ := (U).completed_special T.regular
  let : Algebra P R₀ := ((ρ₀).comp (U).ε.toRingHom).toAlgebra
  let φ : (U).mixedSpan →ₗ[P] R₀ :=
    { toFun := fun x ↦ eval (s ((U).toCompleted x))
      map_add' := fun x y ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun b x ↦ by
        rw [RingHom.id_apply, map_smul, hs, map_mul, heval, ha']
        rfl }
  have hφ (p : P) (ν : Fin (U).arity → ℕ) :
      φ (p • (U).generator ν) = if ν = 0 then ρ₀ ((U).ε p) else 0 := by
    change eval (s ((U).toCompleted (p • (U).generator ν))) = _
    rw [map_smul, hs, hg, map_mul, heval, heval, ha', map_prod]
    have hi (i : Fin (U).arity) : redA ((U).equation i) ∈ E.object.ideal := by
      rw [← hk, RingHom.mem_ker, ha']
      have hm : (U).equation i ∈ RingHom.ker (U).ε.toRingHom :=
        (U).generates ▸ Ideal.subset_span (Set.mem_range_self i)
      rw [show (U).ε ((U).equation i) = 0 from RingHom.mem_ker.mp hm, map_zero]
    split_ifs with hn
    · subst ν
      simp only [Pi.zero_apply]
      rw [Finset.prod_eq_one (fun i _ ↦ by rw [E.object.dividedPowers.dpow_zero (hi i), map_one]), mul_one]
    · obtain ⟨i, hi'⟩ : ∃ i, ν i ≠ 0 := by
        by_contra! hz
        exact hn (funext hz)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (RingHom.mem_ker.mp
        (hk.symm ▸ E.object.dividedPowers.dpow_mem hi' (hi i))), mul_zero]
  have hh : ρ₀ ((U).ε (algebraMap S P h)) = 0 := by
    rw [AlgHom.commutes, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hQ : Q₁ ≤ LinearMap.ker φ := by
    rw [sw339_30_level_one]
    refine sup_le ?_ ?_
    · intro x hx
      obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
      rw [LinearMap.mem_ker, map_smul]
      change ρ₀ ((U).ε (algebraMap S P h)) * φ y = 0
      rw [hh, zero_mul]
    · rw [Presentation.tail, Submodule.span_le]
      rintro _ ⟨ν, hν, rfl⟩
      have hn : ν ≠ 0 := by
        rintro rfl
        exact Nat.not_succ_le_zero 0 (by simpa only [Set.mem_ofPred_eq, Pi.zero_apply, Finset.sum_const_zero] using hν)
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← one_smul P ((U).generator ν), hφ,
        ite_eq_right hn]
  let l := (Q₁).liftQ φ hQ
  have hl (p : P) (ν : Fin (U).arity → ℕ) :
      l ((Q₁).mkQ (p • (U).generator ν)) = if ν = 0 then ρ₀ ((U).ε p) else 0 := hφ p ν
  have hpoly (p : P) (hp : ρ₀ ((U).ε p) = 0) : (Q₁).mkQ (p • (U).generator 0) = 0 := by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hp)
    obtain ⟨a, ha⟩ := (U).onto b
    have hker : p - algebraMap S P h * a ∈ RingHom.ker (U).ε.toRingHom := by
      rw [RingHom.mem_ker]
      show (U).ε (p - algebraMap S P h * a) = 0
      rw [map_sub, map_mul, AlgHom.commutes, ha, ← hb, sub_self]
    have hspan : ∀ q ∈ Ideal.span (Set.range (U).equation), (Q₁).mkQ (q • (U).generator 0) = 0 := by
      intro q hq
      induction hq using Submodule.span_induction with
      | zero => rw [zero_smul, map_zero]
      | add x y _ _ hx hy => rw [add_smul, map_add, hx, hy, add_zero]
      | smul a x _ hx => rw [smul_eq_mul, mul_smul, map_smul, hx, smul_zero]
      | mem q hq =>
        obtain ⟨i, rfl⟩ := hq
        let ν : Fin (U).arity → ℕ := Function.update 0 i 1
        have hn : ν ≠ 0 := fun hν ↦ by
          have he := congrFun hν i
          rw [show ν i = 1 from Function.update_self i 1 0] at he
          exact Nat.one_ne_zero he
        have hm : (U).equation i • (U).generator 0 = (U).generator ν := by
          apply Subtype.ext
          simp only [Submodule.coe_smul, Presentation.generator, Algebra.smul_def]
          have hm₀ : (U).mixed 0 = 1 := (U).mixed_zero
          rw [hm₀, mul_one, Presentation.mixed,
            Finset.prod_eq_single i (fun j _ hj ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ _)).elim)]
          · rw [show ν i = 1 from Function.update_self i 1 0, (U).power_one]
          · rw [show ν j = 0 from Function.update_of_ne hj 1 0, (U).power_zero]
        rw [hm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, sw339_30_level_one]
        exact Submodule.mem_sup_right (sw339_30_positive_mem_tail T ν hn)
    have hzero := hspan _ ((U).generates.symm ▸ hker)
    have hhzero : (Q₁).mkQ ((algebraMap S P h * a) • (U).generator 0) = 0 := by
      rw [mul_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, sw339_30_level_one]
      exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ trivial)
    rw [sub_smul, map_sub, hhzero, sub_zero] at hzero
    exact hzero
  refine ⟨AddEquiv.ofBijective l.toAddMonoidHom ⟨?_, ?_⟩, hl⟩
  · apply (injective_iff_map_eq_zero l.toAddMonoidHom).2
    intro x hx
    obtain ⟨p, rfl⟩ := sw339_30_q_polynomial_surjective T x
    exact hpoly p ((ite_eq_left rfl).symm.trans ((hl p 0).symm.trans hx))
  · intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, rfl⟩ := (U).onto b
    exact ⟨(Q₁).mkQ (p • (U).generator 0), (hl p 0).trans (ite_eq_left rfl)⟩

end RestrictionCoefficients

variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ} {g : Chart S R d}

/-- Paper: Complete Lemma A.3.4.2, p. 484. The canonical maps into the termwise completions that
give the source and target of `overHat.map T.j` their completed-base action are bijective and
intertwine the components of the section `T.j`. -/
theorem augmented_completion_units (T : FramedPresentation g) (r : ℕ) :
    Function.Bijective (AdicCompletion.of Ih (g.complex.X r)) ∧
      Function.Bijective (AdicCompletion.of Ih (T.complex.X r)) ∧
      ∀ z : g.complex.X r,
        ((hat).map T.j).f r (AdicCompletion.of Ih (g.complex.X r) z) =
          AdicCompletion.of Ih (T.complex.X r) (T.j.f r z) := by
  refine ⟨sw332_76_completion_pi Ih (sw332_76_complete_over_base
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton (algebraMap S R ADII.h)))),
    sw332_76_completion_pi Ih (sw332_76_complete_over_base
      (T.data.completed_complete T.regular)), ?_⟩
  exact AdicCompletion.map_of Ih (T.j.f r).hom

/-- Paper: Complete Lemma A.3.4.2, p. 484. On the ordinary special fibre the cochain restriction is
determined on every completed coefficient by the quotient at precision `(1, 1)` and on wedges by
the differentials of the images of the ambient variables in `R/hR`. -/
theorem existsUnique_augmentedRestriction (T : FramedPresentation g) :
    let F := (red).mapHomologicalComplex (.up ℕ)
    let u := (ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} ADII.completedBaseAug).unit
    let ρ := Ideal.Quotient.mk (hIdeal R)
    let Q := T.data.level 1 1
    ∃! f : F.obj ((hat).obj T.complex) ⟶ KaehlerDifferential.deRhamComplex ℤ (R ⧸ hIdeal R),
      ∃ e : (T.data.mixedSpan ⧸ Q) ≃+ (R ⧸ hIdeal R),
        (∀ (p : MvPolynomial (Fin T.vars) S) (ν : Fin T.data.arity → ℕ),
          e (Q.mkQ (p • T.data.generator ν)) = if ν = 0 then ρ (T.data.ε p) else 0) ∧
        ∀ (r : ℕ) (z : T.complex.X r),
          f.f r (u.app _ (AdicCompletion.of Ih (T.complex.X r) z)) =
            ∑ J : Fin r ↪o Fin T.vars, e ((z J).val 0) •
              exteriorPower.ιMulti (R ⧸ hIdeal R) r
                (fun i ↦ KaehlerDifferential.D ℤ _ (ρ (T.data.ε (MvPolynomial.X (J i))))) := by
  intro F u ρ Q
  obtain ⟨e, he⟩ := sw339_30_reduced_coefficient T
  obtain ⟨f, ⟨hrep, hf⟩, huniq⟩ :=
    T.toPolynomialPresentation.existsUnique_specialFibreRestriction (Or.inl T.regular)
  have hecoeff (p : MvPolynomial (Fin T.vars) S) :
      e ((T.coeff p).val 0) = ρ (T.data.ε p) :=
    (he p 0).trans (ite_eq_left rfl)
  have hsum (r : ℕ) (z : T.complex.X r) (b : (Fin r ↪o Fin T.vars) → MvPolynomial (Fin T.vars) S)
      (hb : ∀ J, (z J).val 0 = (T.coeff (b J)).val 0) :
      (∑ J, ρ (T.data.ε (b J)) • exteriorPower.ιMulti (R ⧸ hIdeal R) r
        (fun i ↦ KaehlerDifferential.D ℤ _ (ρ (T.data.ε (MvPolynomial.X (J i)))))) =
      ∑ J, e ((z J).val 0) • exteriorPower.ιMulti (R ⧸ hIdeal R) r
        (fun i ↦ KaehlerDifferential.D ℤ _ (ρ (T.data.ε (MvPolynomial.X (J i))))) := by
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [hb J, hecoeff]
  refine ⟨f, ⟨e, he, ?_⟩, ?_⟩
  · intro r z
    choose b hb using fun J : Fin r ↪o Fin T.vars ↦
      sw339_30_q_polynomial_surjective T ((z J).val 0)
    exact (hf r z b (fun J ↦ (hb J).symm)).trans (hsum r z b (fun J ↦ (hb J).symm))
  · rintro f' ⟨e', he', hf'⟩
    have heq : e' = e := by
      apply AddEquiv.ext
      intro z
      obtain ⟨p, rfl⟩ := sw339_30_q_polynomial_surjective T z
      exact (he' p 0).trans (he p 0).symm
    subst e'
    exact huniq f' ⟨hrep, fun r z b hb ↦ (hf' r z).trans (hsum r z b hb).symm⟩

/-- Paper: Complete Lemma A.3.4.2, p. 484. Restriction of the termwise special fibre of the
augmented presentation to the ordinary de Rham complex of `R/hR`. -/
def augmentedRestriction (T : FramedPresentation g) :
    ((red).mapHomologicalComplex (.up ℕ)).obj ((hat).obj T.complex) ⟶
      KaehlerDifferential.deRhamComplex ℤ (R ⧸ hIdeal R) :=
  T.existsUnique_augmentedRestriction.exists.choose

/-- Paper: Complete Lemma A.3.4.2, p. 484. The cochain restriction is the unique map with the
coefficient and differential formula in `existsUnique_augmentedRestriction`. -/
theorem augmentedRestriction_def (T : FramedPresentation g) :
    T.augmentedRestriction = T.existsUnique_augmentedRestriction.exists.choose := by
  rfl

/-- Paper: Complete Lemma A.3.4.2, p. 484. The derived restriction is the comparison to
termwise extension of scalars followed by the cochain restriction. -/
def derivedAugmentedRestriction (T : FramedPresentation g) :
    (Lred).functor.obj (overHat.obj T.complex) ⟶
      DerivedCategory.Q.obj ((KaehlerDifferential.deRhamComplex ℤ (R ⧸ hIdeal R)).extend emb) :=
  (Lred).comparison.app (((hat).obj T.complex).extend emb) ≫
    DerivedCategory.Q.map ((HomologicalComplex.mapHomologicalComplexExtendIso
      red ((hat).obj T.complex) emb).inv ≫ HomologicalComplex.extendMap T.augmentedRestriction emb)

/-- Paper: Complete Lemma A.3.4.2, p. 484. The map in the derived category is induced by the
cochain restriction via the scalar-extension comparison. -/
theorem derivedAugmentedRestriction_def (T : FramedPresentation g) :
    T.derivedAugmentedRestriction =
      (Lred).comparison.app (((hat).obj T.complex).extend emb) ≫
        DerivedCategory.Q.map ((HomologicalComplex.mapHomologicalComplexExtendIso
          red ((hat).obj T.complex) emb).inv ≫ HomologicalComplex.extendMap T.augmentedRestriction emb) := by
  rfl

section DerivedComparison

open CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars
open ADII (h)

local notation "Sh" => AdicCompletion Ih S
local notation "hSh" => algebraMap S Sh h

private theorem sw339_30_base_aug :
    Function.Surjective ADII.completedBaseAug ∧ RingHom.ker ADII.completedBaseAug = Ideal.span {hSh} := by
  let ev := Polynomial.evalRingHom (1 : ℤ)
  have hker : RingHom.ker ev = Ih := by
    dsimp only [ev]
    rw [Polynomial.ker_evalRingHom, h, map_one]
    rfl
  let ev₀ := Ideal.Quotient.lift Ih ev (fun p hp ↦ RingHom.mem_ker.mp (hker.symm ▸ hp))
  have hi : Function.Injective ev₀ := RingHom.lift_injective_of_ker_le_ideal Ih _ hker.le
  have ha : ADII.completedBaseAug = ev₀.comp (AdicCompletion.evalOneₐ Ih).toRingHom := rfl
  rw [ha]
  refine ⟨fun z ↦ ⟨algebraMap S Sh (Polynomial.C z), ?_⟩, ?_⟩
  · exact (congrArg ev₀ ((AdicCompletion.evalOneₐ Ih).commutes (Polynomial.C z))).trans
      (Polynomial.eval_C (x := (1 : ℤ)))
  · rw [RingHom.ker_comp_of_injective _ hi,
      AdicCompletion.ker_evalOneₐ_eq_map Ih (Submodule.fg_span_singleton h),
      Ideal.map_span]
    exact congrArg Ideal.span Set.image_singleton

private theorem sw339_30_comparison_iso (T : FramedPresentation g) :
    IsIso ((Lred).comparison.app (((hat).obj T.complex).extend emb)) := by
  let K := ((hat).obj T.complex).extend emb
  let f := ADII.completedBaseAug
  let e := RingHom.quotientKerEquivOfSurjective sw339_30_base_aug.1
  have hf : e.toRingHom.comp (Ideal.Quotient.mk (RingHom.ker f)) = f := RingHom.ext fun _ ↦ rfl
  have hb : IsRegular hSh := by
    have hI : hIdeal S = Ih := by rw [hIdeal, Algebra.algebraMap_self]; rfl
    obtain ⟨e', he'⟩ := completion_base
    have hX : IsRegular (PowerSeries.X : PowerSeries ℤ) :=
      IsRegular.of_ne_zero PowerSeries.X_ne_zero
    have hh : IsRegular (algebraMap S (AdicCompletion (hIdeal S) S) h) := by
      constructor
      · intro a b hab
        apply e'.injective
        apply hX.left
        simpa only [map_mul, he'] using congrArg e' hab
      · intro a b hab
        apply e'.injective
        apply hX.right
        simpa only [map_mul, he'] using congrArg e' hab
    exact hI ▸ hh
  have hK (n : ℤ) : IsSMulRegular (K.X n) hSh := by
    by_cases hn : ∃ r : ℕ, (emb).f r = n
    · obtain ⟨r, hr⟩ := hn
      refine ((HomologicalComplex.extendXIso _ emb hr).toLinearEquiv.isSMulRegular_congr hSh).mpr ?_
      have hm : IsSMulRegular ((Fin r ↪o Fin T.vars) → T.data.completedModule)
          (algebraMap S (MvPolynomial (Fin T.vars) S) h) :=
        IsSMulRegular.pi (fun _ ↦ T.data.completed_regular T.regular)
      have hS : IsSMulRegular (T.complex.X r) (h : S) :=
        (isSMulRegular_algebraMap_iff (MvPolynomial (Fin T.vars) S)
          (M := (Fin r ↪o Fin T.vars) → T.data.completedModule)).mp hm
      change IsSMulRegular (AdicCompletion Ih (T.complex.X r)) hSh
      apply (isSMulRegular_algebraMap_iff _).mpr
      let l := LinearEquiv.ofBijective (AdicCompletion.of Ih (T.complex.X r))
        (T.augmented_completion_units r).2.1
      exact (l.isSMulRegular_congr h).mp hS
    · have := ModuleCat.isZero_iff_subsingleton.mp
        (((hat).obj T.complex).isZero_extend_X emb n fun r hr ↦ hn ⟨r, hr⟩)
      exact fun _ _ _ ↦ Subsingleton.elim _ _
  have hq := ADIV.PrimeComparison.isIso_quotientComparison_of_regular _
    hSh sw339_30_base_aug.2 hb K hK
  have hc := ADII.Hab.isIso_baseChange_comparison_comp_flat
    (Ideal.Quotient.mk (RingHom.ker f)) e.toRingHom (.of_bijective e.bijective) K hq
  rw [hf] at hc
  exact hc

private theorem sw339_30_wedge_expansion {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    {r n : ℕ} (v : Fin r → Fin n) (ω : Fin n → M) (a : A) :
    (∑ I : Fin r ↪o Fin n, ((Matrix.of fun s t : Fin r ↦ if I s = v t then (1 : A) else 0).det * a) •
      exteriorPower.ιMulti A r (ω ∘ I)) = a • exteriorPower.ιMulti A r (ω ∘ v) := by
  let b := Pi.basisFun A (Fin n)
  let B := (b.exteriorPower r).reindex Set.powersetCard.ofFinEmbEquiv.symm
  let L := b.constr A ω
  let w := exteriorPower.ιMulti A r (b ∘ v)
  have hmap (y : Fin r → Fin n) :
      exteriorPower.map r L (exteriorPower.ιMulti A r (b ∘ y)) =
        exteriorPower.ιMulti A r (ω ∘ y) := by
    rw [exteriorPower.map_apply_ιMulti]
    congr 1
    funext j
    exact b.constr_basis A ω (y j)
  have hB (I : Fin r ↪o Fin n) : B I = exteriorPower.ιMulti A r (b ∘ I) := by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, exteriorPower.basis_apply]
    change exteriorPower.ιMulti A r (b ∘ Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofFinEmbEquiv I)) = _
    rw [Equiv.symm_apply_apply]
  have hcoeff (I : Fin r ↪o Fin n) :
      B.repr w I = (Matrix.of fun s t : Fin r ↦ if I s = v t then (1 : A) else 0).det := by
    rw [Module.Basis.repr_reindex_apply, exteriorPower.basis_repr_apply,
      exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
    congr 1
    ext i j
    change b.repr (b (v j)) (Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofFinEmbEquiv I) i) = _
    rw [Equiv.symm_apply_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [Matrix.of_apply, eq_comm]
  have hsum := congrArg (exteriorPower.map r L) (B.sum_repr w)
  rw [map_sum, hmap v] at hsum
  rw [← hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [map_smul, hB, hmap, hcoeff, smul_smul, mul_comm]

private theorem sw339_30_coefficient_smul (T : FramedPresentation g)
    (e : (T.data.mixedSpan ⧸ T.data.level 1 1) ≃+ (R ⧸ hIdeal R))
    (he : ∀ p : MvPolynomial (Fin T.vars) S,
      e ((T.coeff p).val 0) = Ideal.Quotient.mk (hIdeal R) (T.data.ε p))
    (a : MvPolynomial (Fin T.vars) S) (y : T.data.mixedSpan ⧸ T.data.level 1 1) :
    e (a • y) = Ideal.Quotient.mk (hIdeal R) (T.data.ε a) * e y := by
  obtain ⟨p, hp⟩ := sw339_30_q_polynomial_surjective T y
  have hp' : (T.data.level 1 1).mkQ (p • T.data.generator 0) = y := hp
  rw [← hp', ← map_smul, ← mul_smul]
  change e ((T.coeff (a * p)).val 0) =
    Ideal.Quotient.mk (hIdeal R) (T.data.ε a) * e ((T.coeff p).val 0)
  rw [he, he, map_mul, map_mul]

private theorem sw339_30_coeff_section (T : FramedPresentation g)
    (e : (T.data.mixedSpan ⧸ T.data.level 1 1) ≃+ (R ⧸ hIdeal R))
    (he : ∀ p : MvPolynomial (Fin T.vars) S,
      e ((T.coeff p).val 0) = Ideal.Quotient.mk (hIdeal R) (T.data.ε p))
    (b : AdicCompletion (hIdeal R) R) :
    e ((T.coeffMap (T.sectionMap b)).val 0) = AdicCompletion.evalOneₐ (hIdeal R) b := by
  let P := MvPolynomial (Fin T.vars) S
  let I := T.ordinaryIdeal
  let f := (Ideal.Quotient.mk (hIdeal R)).comp T.data.ε.toRingHom
  have hf : I ≤ RingHom.ker f := by
    change hIdeal P ⊔ RingHom.ker T.data.ε.toRingHom ≤ RingHom.ker f
    rw [← RingHom.comap_ker, Ideal.mk_ker]
    exact sup_le (Ideal.map_le_iff_le_comap.mp T.data.map_hIdeal.le)
      (fun p hp ↦ Ideal.mem_comap.mpr ((RingHom.mem_ker.mp hp).symm ▸ Ideal.zero_mem _))
  let f₀ := Ideal.Quotient.lift I f fun p hp ↦ RingHom.mem_ker.mp (hf hp)
  let β := f₀.comp (AdicCompletion.evalOneₐ I).toRingHom
  have hβ (p : P) : β (algebraMap P _ p) = f p :=
    (congrArg f₀ ((AdicCompletion.evalOneₐ I).commutes p)).trans (Ideal.Quotient.lift_mk _ _ _)
  have hcoeff (x : AdicCompletion I P) : e ((T.coeffMap x).val 0) = β x := by
    let π := AdicCompletion.evalOneₐ I
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (π x)
    let y := x - algebraMap P (AdicCompletion I P) p
    have hy : y ∈ (I.map (algebraMap P (AdicCompletion I P))) := by
      rw [← AdicCompletion.ker_evalOneₐ_eq_map I (IsNoetherian.noetherian I)]
      apply RingHom.mem_ker.mpr
      change π y = 0
      rw [map_sub, π.commutes]
      change π x - Ideal.Quotient.mk I p = 0
      rw [hp, sub_self]
    let l : AdicCompletion I P →+ (R ⧸ hIdeal R) :=
      e.toAddMonoidHom.comp ((LinearMap.proj 0).comp
        (T.data.completedModule.subtype.comp T.coeffMap)).toAddMonoidHom
    have hl (x : AdicCompletion I P) : l x = e ((T.coeffMap x).val 0) := rfl
    have hz : ∀ w : AdicCompletion I P, l (y * w) = 0 := by
      suffices H : ∀ v ∈ I.map (algebraMap P (AdicCompletion I P)),
          ∀ w : AdicCompletion I P, l (v * w) = 0 by exact H y hy
      intro v hv
      rw [Ideal.map] at hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨q, hq, rfl⟩ := hx
        intro w
        rw [hl, ← Algebra.smul_def, map_smul]
        change e (q • (T.coeffMap w).val 0) = 0
        rw [sw339_30_coefficient_smul T e he]
        have hq' : Ideal.Quotient.mk (hIdeal R) (T.data.ε q) = 0 := RingHom.mem_ker.mp (hf hq)
        rw [hq', zero_mul]
      | zero => intro w; rw [zero_mul, map_zero]
      | add a b _ _ ha hb => intro w; rw [add_mul, map_add, ha, hb, add_zero]
      | smul a b _ hb => intro w; rw [smul_eq_mul, mul_comm a b, mul_assoc, hb]
    have hlx : l x = l (algebraMap P _ p) := by
      have h := hz 1
      rw [mul_one] at h
      change l (x - algebraMap P _ p) = 0 at h
      rwa [map_sub, sub_eq_zero] at h
    rw [← hl, hlx, hl, T.ordinary_maps_spec.1, he]
    change f p = f₀ (π x)
    rw [← hp]
    exact (Ideal.Quotient.lift_mk _ _ _).symm
  rw [hcoeff]
  let π := AdicCompletion.evalOneₐ (hIdeal R)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (π b)
  obtain ⟨p, rfl⟩ := T.data.onto a
  let b₀ := algebraMap R (AdicCompletion (hIdeal R) R) (T.data.ε p)
  have hp : π b₀ = π b := (π.commutes _).trans ha
  have h₀ : β (T.sectionMap b₀) = π b₀ := by
    change f₀ (AdicCompletion.evalOneₐ I (T.sectionMap b₀)) = π b₀
    rw [T.sectionMap_spec.2, π.commutes]
    exact Ideal.Quotient.lift_mk _ _ _
  have hmem : b - b₀ ∈ RingHom.ker π.toRingHom := by
    exact RingHom.mem_ker.mpr (by
      change π (b - b₀) = 0
      rw [map_sub, hp, sub_self])
  change b - b₀ ∈ RingHom.ker (AdicCompletion.evalOneₐ (hIdeal R)).toRingHom at hmem
  have hmap : (hIdeal R).map (algebraMap R (AdicCompletion (hIdeal R) R)) =
      Ideal.span {algebraMap S (AdicCompletion (hIdeal R) R) h} := by
    change (Ideal.span {algebraMap S R h}).map (algebraMap R (AdicCompletion (hIdeal R) R)) = _
    rw [Ideal.map_span, Set.image_singleton,
      ← IsScalarTower.algebraMap_apply S R (AdicCompletion (hIdeal R) R)]
  rw [AdicCompletion.ker_evalOneₐ_eq_map (hIdeal R) (Submodule.fg_span_singleton _),
    hmap, Ideal.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hh : β (T.sectionMap (algebraMap S (AdicCompletion (hIdeal R) R) h)) = 0 := by
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply S P _, hβ]
    change Ideal.Quotient.mk (hIdeal R) (T.data.ε (algebraMap S P h)) = 0
    rw [AlgHom.commutes, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hz : β (T.sectionMap (b - b₀)) = 0 := by
    rw [hc, map_mul, map_mul, hh, zero_mul]
  rw [map_sub, map_sub, h₀, hp, sub_eq_zero] at hz
  exact hz

private theorem sw339_30_restriction_section (T : FramedPresentation g) :
    let X : AffineChart := ⟨CommAlgCat.of S R, d, g⟩
    ((red).mapHomologicalComplex (.up ℕ)).map ((hat).map T.j) ≫ T.augmentedRestriction =
      X.specialReduction := by
  intro X
  let A := ModuleCat.extendRestrictScalarsAdj.{0,0,0} ADII.completedBaseAug
  let H := ADII.ToricPresentation.hCompletion
  let L := KaehlerDifferential.deRhamComplex ℤ (R ⧸ hIdeal R)
  let φ := ((red).mapHomologicalComplex (.up ℕ)).map ((hat).map T.j) ≫ T.augmentedRestriction
  let ψ := X.specialReduction
  obtain ⟨e, he, hf⟩ := T.existsUnique_augmentedRestriction.exists.choose_spec
  have he' (p : MvPolynomial (Fin T.vars) S) :
      e ((T.coeff p).val 0) = Ideal.Quotient.mk (hIdeal R) (T.data.ε p) :=
    (he p 0).trans (ite_eq_left rfl)
  have hbasis (r : ℕ) (J : Fin r ↪o Fin d) (b : AdicCompletion (hIdeal R) R) :
      φ.f r (A.unit.app _ (AdicCompletion.of Ih (g.complex.X r) (Pi.single J b))) =
      ψ.f r (A.unit.app _ (AdicCompletion.of Ih (g.complex.X r) (Pi.single J b))) := by
    let z : g.complex.X r := fun I ↦ if I = J then b else 0
    have hz : Pi.single J b = z := funext fun I ↦ Pi.single_apply _ _ _
    rw [hz]
    have hj (I : Fin r ↪o Fin T.vars) :
        (T.j.f r z) I = (Matrix.of fun s t : Fin r ↦
          if I s = T.coord (J t) then (1 : S) else 0).det • T.coeffMap (T.sectionMap b) := by
      rw [FramedPresentation.j, HomologicalComplex.comp_f, ModuleCat.comp_apply,
        T.ordinary_maps_spec.2.2, T.ell_apply]
      exact (T.coeffMap.restrictScalars S).map_smul _ _
    change T.augmentedRestriction.f r
      (((red).map (((hat).map T.j).f r)) (A.unit.app _ (AdicCompletion.of Ih (g.complex.X r) z))) = _
    have hn := ConcreteCategory.congr_hom (A.unit.naturality (((hat).map T.j).f r))
      (AdicCompletion.of Ih (g.complex.X r) z)
    change (red).map (((hat).map T.j).f r) (A.unit.app _ (AdicCompletion.of Ih (g.complex.X r) z)) =
      A.unit.app _ ((((hat).map T.j).f r) (AdicCompletion.of Ih (g.complex.X r) z)) at hn
    rw [hn, (T.augmented_completion_units r).2.2, T.augmentedRestriction_def]
    refine (hf r (T.j.f r z)).trans ?_
    refine Eq.trans ?_ (AffineChart.specialReduction_apply X r J b).symm
    let ρ := Ideal.Quotient.mk (hIdeal R)
    let a := AdicCompletion.evalOneₐ (hIdeal R) b
    let ω := fun i : Fin T.vars ↦ KaehlerDifferential.D ℤ _ (ρ (T.data.ε (MvPolynomial.X i)))
    have hcoeff (I : Fin r ↪o Fin T.vars) :
        e (((T.j.f r) z I).val 0) =
          (Matrix.of fun s t : Fin r ↦ if I s = T.coord (J t) then (1 : R ⧸ hIdeal R) else 0).det * a := by
      let c := (Matrix.of fun s t : Fin r ↦ if I s = T.coord (J t) then (1 : S) else 0).det
      have hs (y : T.data.mixedSpan ⧸ T.data.level 1 1) :
          e (c • y) = algebraMap S (R ⧸ hIdeal R) c * e y := by
        rw [← algebraMap_smul (MvPolynomial (Fin T.vars) S),
          sw339_30_coefficient_smul T e he', AlgHom.commutes,
          IsScalarTower.algebraMap_apply S R (R ⧸ hIdeal R)]
        rfl
      rw [hj I]
      change e (c • (T.coeffMap (T.sectionMap b)).val 0) = _
      rw [hs, sw339_30_coeff_section T e he']
      have hdet : algebraMap S (R ⧸ hIdeal R) c =
          (Matrix.of fun s t : Fin r ↦ if I s = T.coord (J t) then (1 : R ⧸ hIdeal R) else 0).det := by
        dsimp only [c]
        rw [RingHom.map_det]
        congr 1
        ext s t
        change algebraMap S (R ⧸ hIdeal R) (if I s = T.coord (J t) then 1 else 0) =
          if I s = T.coord (J t) then 1 else 0
        split_ifs <;> simp only [map_one, map_zero]
      rw [hdet]
    have hcoord (i : Fin d) : T.data.ε (MvPolynomial.X (T.coord i)) = g.map (MvPolynomial.X i) := by
      have h := AlgHom.congr_fun T.extendsChart (MvPolynomial.X i)
      rw [AlgHom.comp_apply, MvPolynomial.rename_X] at h
      exact h
    change (∑ I, e (((T.j.f r) z I).val 0) • exteriorPower.ιMulti _ r (ω ∘ I)) =
      a • exteriorPower.ιMulti _ r (fun j ↦ KaehlerDifferential.D ℤ _ (ρ (g.map (MvPolynomial.X (J j)))))
    simp only [hcoeff, ← hcoord]
    exact sw339_30_wedge_expansion (T.coord ∘ J) ω a
  apply HomologicalComplex.hom_ext
  intro r
  let M := H.obj (g.complex.X r)
  apply (A.homEquiv M (L.X r)).injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (T.augmented_completion_units r).1.surjective x
  let F (p : ((red).obj M) ⟶ L.X r) : g.complex.X r →+ L.X r :=
    p.hom.toAddMonoidHom.comp ((A.unit.app M).hom.toAddMonoidHom.comp
      (AdicCompletion.of Ih (g.complex.X r)).toAddMonoidHom)
  change F (φ.f r) z = F (ψ.f r) z
  let z' : (Fin r ↪o Fin d) → AdicCompletion (hIdeal R) R := z
  have hz : z = ∑ J : Fin r ↪o Fin d, Pi.single J (z' J) :=
    (Finset.univ_sum_single z').symm
  rw [hz]
  exact (map_sum (F (φ.f r)) _ _).trans
    ((Finset.sum_congr rfl fun J _ ↦ hbasis r J (z' J)).trans (map_sum (F (ψ.f r)) _ _).symm)

private theorem sw339_30_extend_comp {C D Z : Type*} [Category C] [Category D] [Category Z]
    [HasZeroObject C] [HasZeroObject D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    (E : C ⥤ D) [E.PreservesZeroMorphisms]
    (F : CochainComplex C ℤ ⥤ Z) (G : CochainComplex D ℤ ⥤ Z)
    (α : F ⟶ E.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ G)
    {K L : CochainComplex C ℕ} {M : CochainComplex D ℕ} (f : K ⟶ L)
    (p : (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj L ⟶ M)
    (q : (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj K ⟶ M)
    (h : (E.mapHomologicalComplex (ComplexShape.up ℕ)).map f ≫ p = q) :
    F.map (HomologicalComplex.extendMap f emb) ≫
        (α.app (L.extend emb) ≫ G.map ((HomologicalComplex.mapHomologicalComplexExtendIso E L emb).inv ≫
          HomologicalComplex.extendMap p emb)) =
      α.app (K.extend emb) ≫ G.map ((HomologicalComplex.mapHomologicalComplexExtendIso E K emb).inv ≫
        HomologicalComplex.extendMap q emb) := by
  let m := HomologicalComplex.extendMap f emb
  let a := (HomologicalComplex.mapHomologicalComplexExtendIso E L emb).inv
  let b := (HomologicalComplex.mapHomologicalComplexExtendIso E K emb).inv
  let p' := HomologicalComplex.extendMap p emb
  let q' := HomologicalComplex.extendMap q emb
  let E' := E.mapHomologicalComplex (ComplexShape.up ℤ)
  have hc : E'.map m ≫ (a ≫ p') = b ≫ q' := by
    rw [← Category.assoc, HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality E K f emb,
      Category.assoc, ← HomologicalComplex.extendMap_comp, h]
  have hn : F.map m ≫ α.app (L.extend emb) = α.app (K.extend emb) ≫ G.map (E'.map m) :=
    α.naturality m
  rw [← Category.assoc, hn, Category.assoc, ← G.map_comp, hc]

private theorem sw339_30_comp_eq_of_inverse {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {K L : C} {Z : D} (f : K ⟶ L) [IsIso f]
    (a : F.obj L ⟶ Z) (b : F.obj K ⟶ Z) (h : F.map f ≫ a = b) :
    a = F.map (inv f) ≫ b := by
  rw [← h, ← Category.assoc, ← F.map_comp, IsIso.inv_hom_id, F.map_id, Category.id_comp]

private theorem sw339_30_derived_section (T : FramedPresentation g) :
    let X : AffineChart := ⟨CommAlgCat.of S R, d, g⟩
    (Lred).functor.map (overHat.map T.j) ≫ T.derivedAugmentedRestriction = X.specialFibre := by
  intro X
  let D := Lred
  let Qh := DerivedCategory.Q (C := ModuleCat.{0} Sh)
  let Q := DerivedCategory.Q (C := ModuleCat.{0} ℤ)
  let E := (red).mapHomologicalComplex (ComplexShape.up ℤ)
  let α : Qh ⋙ D.functor ⟶ E ⋙ Q := D.comparison
  rw [T.derivedAugmentedRestriction_def, AffineChart.specialFibre_def]
  exact sw339_30_extend_comp red (Qh ⋙ D.functor) Q α ((hat).map T.j)
    T.augmentedRestriction X.specialReduction (sw339_30_restriction_section T)

end DerivedComparison

/-- Paper: Complete Lemma A.3.4.2, p. 484. For every étale chart of a nonzero smooth affine
algebra there is an augmented presentation for which the inverse of the derived reduction
of `j_g` is restriction to `R₀`, under the usual derived de Rham identification of the chart. -/
theorem exists_augmented_special_fibre_inverse (g : Chart S R d) [Nontrivial R] :
    let X : AffineChart := ⟨CommAlgCat.of S R, d, g⟩
    ∃ T : FramedPresentation g, 0 < T.data.arity ∧
      IsIso ((Lred).comparison.app (((hat).obj T.complex).extend emb)) ∧
      letI := T.isIso_j
      T.derivedAugmentedRestriction =
        (Lred).functor.map (inv (overHat.map T.j)) ≫ X.specialFibre := by
  intro X
  obtain ⟨T, hT⟩ := exists_of_chart g
  let := T.isIso_j
  refine ⟨T, hT, sw339_30_comparison_iso T, ?_⟩
  exact sw339_30_comp_eq_of_inverse (Lred).functor (overHat.map T.j)
    T.derivedAugmentedRestriction X.specialFibre (sw339_30_derived_section T)

section LineWitness

open CategoryTheory.Limits

private theorem sw339_30_deRham_not_zero (B : Type) [CommRing B] [Nontrivial B] :
    ¬ IsZero (DerivedCategory.Q.obj ((KaehlerDifferential.deRhamComplex ℤ B).extend emb)) := by
  intro hz
  let K := KaehlerDifferential.deRhamComplex ℤ B
  have hZ : IsZero ((K.extend emb).homology 0) :=
    (Functor.map_isZero (DerivedCategory.homologyFunctor (ModuleCat.{0} ℤ) 0) hz).of_iso
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} ℤ) 0).app _).symm
  have h0 : IsZero (K.homology 0) :=
    hZ.of_iso (K.extendHomologyIso emb (j := 0) (j' := 0) rfl).symm
  have hE : (K.sc' 0 0 1).Exact :=
    (K.exactAt_iff' 0 0 1 CochainComplex.prev_nat_zero (by simp)).mp
      ((K.exactAt_iff_isZero_homology 0).mpr h0)
  rw [ShortComplex.moduleCat_exact_iff] at hE
  let u : K.X 0 := exteriorPower.ιMulti B 0 (fun _ ↦ KaehlerDifferential.D ℤ B 1)
  have hu : (K.d 0 1).hom u = 0 := by
    have hd := KaehlerDifferential.deRhamComplex_d_smul_ιMulti_D (A := ℤ) 0 (fun _ ↦ (1 : B))
    rw [one_smul] at hd
    have hz := AlternatingMap.map_coord_zero (exteriorPower.ιMulti B 1)
      (m := fun _ ↦ KaehlerDifferential.D ℤ B 1) 0 (KaehlerDifferential.D ℤ B).map_one_eq_zero
    exact hd.trans hz
  have hu₀ : u ≠ 0 := by
    intro hu
    have hv := congrArg (exteriorPower.zeroEquiv B (Ω[B⁄ℤ])) hu
    have hu₁ : exteriorPower.zeroEquiv B (Ω[B⁄ℤ]) u = 1 := exteriorPower.zeroEquiv_ιMulti _
    exact one_ne_zero (hu₁.symm.trans (hv.trans (map_zero _)))
  obtain ⟨x, hx⟩ := hE u hu
  have hk : K.d 0 0 = 0 := K.shape _ _ (by simp)
  have hx' : (K.d 0 0).hom x = u := hx
  rw [hk, ModuleCat.hom_zero, LinearMap.zero_apply] at hx'
  exact hu₀ hx'.symm

private theorem sw339_30_line_fibre_nontrivial :
    Nontrivial (MvPolynomial (Fin 1) S ⧸ hIdeal (MvPolynomial (Fin 1) S)) := by
  let P := MvPolynomial (Fin 1) S
  let ev : P →+* ℤ := (Polynomial.evalRingHom (1 : ℤ)).comp (MvPolynomial.eval fun _ ↦ (0 : S))
  have he : hIdeal P ≤ RingHom.ker ev := by
    change Ideal.span {algebraMap S P ADII.h} ≤ RingHom.ker ev
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    change Polynomial.eval 1 ((MvPolynomial.eval fun _ : Fin 1 ↦ (0 : S))
      (MvPolynomial.C (Polynomial.X - 1))) = 0
    rw [MvPolynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]
  exact (Ideal.Quotient.lift (hIdeal P) ev (fun _ hp ↦ RingHom.mem_ker.mp (he hp))).domain_nontrivial

end LineWitness

/-- Paper: Complete Lemma A.3.4.2, p. 484. The polynomial line with an auxiliary variable
has a nonzero comparison and nonzero restriction on its derived special fibre. -/
theorem augmented_special_fibre_line_witness :
    ∃ T : FramedPresentation (Graph.identityChart 1), T.data.arity = 1 ∧ T.vars = 2 ∧
      (Lred).functor.map (overHat.map T.j) ≠ 0 ∧ T.derivedAugmentedRestriction ≠ 0 := by
  let P := MvPolynomial (Fin 1) S
  let X : AffineChart := ⟨CommAlgCat.of S P, 1, Graph.identityChart 1⟩
  let : Nontrivial (P ⧸ hIdeal P) := sw339_30_line_fibre_nontrivial
  obtain ⟨T, ha, hv, -⟩ := line_witness
  have hnonzero : X.specialFibre ≠ 0 := by
    intro hzero
    let := X.specialFibre_isIso
    have h := (IsIso.inv_hom_id X.specialFibre).symm.trans
      ((congrArg (inv X.specialFibre ≫ ·) hzero).trans Limits.comp_zero)
    exact sw339_30_deRham_not_zero _ ((Limits.IsZero.iff_id_eq_zero _).mpr h)
  have h := sw339_30_derived_section T
  change (Lred).functor.map (overHat.map T.j) ≫ T.derivedAugmentedRestriction = X.specialFibre at h
  refine ⟨T, ha, hv, ?_, ?_⟩
  · intro hz
    exact hnonzero ((h.symm.trans (congrArg (· ≫ T.derivedAugmentedRestriction) hz)).trans
      Limits.zero_comp)
  · intro hz
    exact hnonzero ((h.symm.trans (congrArg ((Lred).functor.map (overHat.map T.j) ≫ ·) hz)).trans
      Limits.comp_zero)

end Masullo.ADI.FramedPresentation
