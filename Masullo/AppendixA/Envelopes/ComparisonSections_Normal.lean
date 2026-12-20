module

public import Masullo.AppendixA.Envelopes.ExactLayers
public import Masullo.GeneralBases.PDPoly
import Masullo.AppendixA.Envelopes.ComparisonSections_Normal_Imports

/-! Complete, Appendix A, Lemma A.3.4.2, pp. 485–486.

Specialize the completed module and describe the resulting factorial PD envelope
using the differences between the auxiliary variables and their sections.
These are the coordinates of (I.3.2.3.3), pp. 86–87. Working at each finite
factorial level makes the ordinary ideal of the variables nilpotent. This lets
us apply formal unramifiedness while keeping the retained coordinates fixed. -/

noncomputable section
namespace Masullo.ADI.FramedPresentation.Normal
open Masullo.ADII (h jacksonPolynomial jacksonShift qInt)
open Crystalline
open scoped Classical Pointwise
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ}

section ReducedChart
open scoped TensorProduct

private theorem etale_quotient_map {A T : Type} [CommRing A] [CommRing T]
    (f : A →+* T) (hf : f.Etale) (I : Ideal A) :
    (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).Etale := by
  let : Algebra A T := f.toAlgebra
  let e := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor T I).symm
  have hbase := RingHom.Etale.isStableUnderBaseChange.tensorProduct (A ⧸ I) hf
  have heq : e.toRingHom.comp (algebraMap (A ⧸ I) ((A ⧸ I) ⊗[A] T)) =
      Ideal.quotientMap (I.map f) f Ideal.le_comap_map := by
    apply RingHom.ext
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change e (Ideal.Quotient.mk I a ⊗ₜ[A] 1) = Ideal.Quotient.mk _ (f a)
    rw [AlgEquiv.symm_apply_eq, Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]
    change _ = 1 ⊗ₜ[A] algebraMap A T a
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
      ← Algebra.algebraMap_eq_smul_one, Ideal.Quotient.algebraMap_eq]
  exact heq ▸ RingHom.Etale.stableUnderComposition _ _ hbase (.of_bijective e.bijective)

/-- Base change of the étale chart along evaluation at one gives the polynomial
chart on the classical fibre. -/
private theorem reduced_chart (F : Chart S R d) :
    ∃ g : MvPolynomial (Fin d) ℤ →+* (R ⧸ hIdeal R), g.Etale ∧
      ∀ i, g (MvPolynomial.X i) = Ideal.Quotient.mk (hIdeal R) (F.map (MvPolynomial.X i)) := by
  let I : Ideal S := Ideal.span {Polynomial.X - Polynomial.C (1 : ℤ)}
  let J := I.map (MvPolynomial.C : S →+* P[d])
  let K := J.map F.map.toRingHom
  have hK : K = hIdeal R := by
    simp only [K, J, I, Ideal.map_span, Set.image_singleton, map_one]
    congr 2
    exact F.map.commutes _
  let e := (MvPolynomial.mapEquiv (Fin d)
    (Polynomial.quotientSpanXSubCAlgEquiv (1 : ℤ)).symm.toRingEquiv).trans
      (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin d) I).toRingEquiv
  let q := Ideal.quotientMap K F.map.toRingHom (Ideal.le_comap_map : J ≤ _)
  let u := (Ideal.quotEquivOfEq hK).toRingHom.comp (q.comp e.toRingHom)
  refine ⟨u, ?_, fun i => ?_⟩
  · apply RingHom.Etale.stableUnderComposition _ _ _ (.of_bijective (Ideal.quotEquivOfEq hK).bijective)
    apply RingHom.Etale.stableUnderComposition _ _ (.of_bijective e.bijective)
    exact etale_quotient_map _ F.etale J
  · have he : e (MvPolynomial.X i) = Ideal.Quotient.mk J (MvPolynomial.X i) := by
      change MvPolynomial.quotientEquivQuotientMvPolynomial I
        (MvPolynomial.map _ (MvPolynomial.X i)) = _
      rw [MvPolynomial.map_X]
      exact MvPolynomial.eval₂Hom_X' _ _ _
    change Ideal.quotEquivOfEq hK (q (e (MvPolynomial.X i))) = _
    rw [he, Ideal.quotientMap_mk, Ideal.quotEquivOfEq_mk]
    rfl

end ReducedChart

variable {k : ℕ}

section FactorialQuotients

/-- The PD operations descend to a positive factorial quotient. Its own filtration
vanishes at the level used to form the quotient. -/
private theorem factorial_quotient_powers (B : DividedPowerRing.{0}) (n : ℕ+) :
    let L := (pdSystem B.dividedPowers).level n
    let q := Ideal.Quotient.mk L
    ∃ ε : DividedPowers (B.ideal.map q), B.dividedPowers.IsDPMorphism ε q ∧
      (pdSystem ε).level n = ⊥ := by
  let m : ℕ+ := ⟨n.val.factorial, Nat.factorial_pos _⟩
  let K := truncationIdeal B m n
  let hK := truncationIdeal_isSubDPIdeal B m n
  have hinf : B.dividedPowers.IsSubDPIdeal (K ⊓ B.ideal) :=
    (inf_eq_left.mpr hK.isSubideal).symm ▸ hK
  let ε := DividedPowers.Quotient.dividedPowers B.dividedPowers hinf
  let q := Ideal.Quotient.mk K
  have hq : B.dividedPowers.IsDPMorphism ε q := DividedPowers.Quotient.isDPMorphism _ _
  refine ⟨ε, hq, ?_⟩
  have hz : ((n.val.factorial : B) • B.dividedPowers.pdFiltration n).map q = ⊥ :=
    Ideal.map_quotient_self K
  rw [Ideal.map_pointwise_smul, map_natCast, hq.map_pdFiltration_eq rfl n] at hz
  exact hz

private theorem pd_level_lift {A T : Type} [CommRing A] [CommRing T] {I : Ideal A} {J : Ideal T}
    {γ : DividedPowers I} {δ : DividedPowers J} {f : A →+* T}
    (hf : γ.IsDPMorphism δ f) (n : ℕ) (hn : (pdSystem δ).level n = ⊥) :
    let K := (pdSystem γ).level n
    let q := Ideal.Quotient.mk K
    ∀ (ε : DividedPowers (I.map q)), γ.IsDPMorphism ε q →
      ∃ g : A ⧸ K →+* T, g.comp q = f ∧ ε.IsDPMorphism δ g := by
  intro K q ε hq
  have hk : K ≤ RingHom.ker f := by
    intro x hx
    exact RingHom.mem_ker.mpr (Ideal.mem_bot.mp (hn ▸ (pd_le hf n hx)))
  let g := Ideal.Quotient.lift K f hk
  refine ⟨g, rfl, DividedPowers.IsDPMorphism.of_comp γ ε δ q g rfl hq ?_⟩
  exact hf

private theorem pd_bot_map {A : Type} [CommRing A] (T : DividedPowerRing.{0})
    (s : A →+* T) : (botDPRing A).dividedPowers.IsDPMorphism T.dividedPowers s := by
  apply DividedPowers.IsDPMorphism.on_span _ _ Ideal.span_empty.symm
  · exact fun x hx => (Set.notMem_empty x hx).elim
  · exact fun x hx => (Set.notMem_empty x hx).elim

private theorem normal_bot_compatible {A : Type} [CommRing A] (T : DividedPowerRing.{0})
    (s : botDPRing A →+* T) : DividedPowerRing.IsCompatible (botDPRing A) T s := by
  have h : T.ideal + (botDPRing A).ideal.map s = T.ideal := by
    change T.ideal + (⊥ : Ideal (botDPRing A)).map s = _
    rw [Ideal.map_bot, Ideal.add_eq_sup, sup_bot_eq]
  change ∃ ε : DividedPowers (T.ideal + (botDPRing A).ideal.map s), _
  rw [h]
  exact ⟨T.dividedPowers, pd_bot_map T s, (DividedPowers.DPMorphism.id _).isDPMorphism⟩

private theorem pd_poly_maps {A : Type} [CommRing A] (T : DividedPowerRing.{0})
    (s : A →+* T) (v : Fin k → T) (hv : ∀ j, v j ∈ T.ideal) :
    ∃! g : PDPoly A k →+* T, (PDPoly.gamma A k).IsDPMorphism T.dividedPowers g ∧
      (∀ a, g (algebraMap A _ a) = s a) ∧ ∀ j, g (PDPoly.X A k j) = v j := by
  let B := botDPRing A
  let u := MvPolynomial.eval₂Hom s v
  have hu : (Ideal.span (Set.range MvPolynomial.X)).map u ≤ T.ideal := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    change u (MvPolynomial.X j) ∈ T.ideal
    simpa only [u, MvPolynomial.eval₂Hom_X'] using hv j
  let V : CompatibleTarget B (MvPolynomial.C : A →+* MvPolynomial (Fin k) A)
      (Ideal.span (Set.range MvPolynomial.X)) :=
    { object := T
      map := u
      carries := hu
      compat := normal_bot_compatible T (u.comp MvPolynomial.C) }
  let ι : MvPolynomial (Fin k) A →+* PDPoly A k := (PDPoly.compatibleTarget k B).map
  have hC (a : A) : ι (MvPolynomial.C a) = algebraMap A (PDPoly A k) a :=
    MvPolynomial.aeval_C (PDPoly.X A k) a
  have hX (j : Fin k) : ι (MvPolynomial.X j) = PDPoly.X A k j := by
    change MvPolynomial.aeval (R := A) (PDPoly.X A k) (MvPolynomial.X j) = _
    exact MvPolynomial.aeval_X ..
  obtain ⟨g, hg, hg'⟩ := PDPoly.isCompatibleEnvelope k B V
  refine ⟨g, ⟨hg.2, fun a => ?_, fun j => ?_⟩, fun l hl => hg' l ⟨?_, hl.1⟩⟩
  · rw [← hC]
    exact (RingHom.congr_fun hg.1 _).trans (MvPolynomial.eval₂Hom_C ..)
  · rw [← hX]
    exact (RingHom.congr_fun hg.1 _).trans (MvPolynomial.eval₂Hom_X' ..)
  · exact MvPolynomial.ringHom_ext
      (fun a => ((congrArg l (hC a)).trans (hl.2.1 a)).trans (MvPolynomial.eval₂Hom_C ..).symm)
      (fun j => ((congrArg l (hX j)).trans (hl.2.2 j)).trans (MvPolynomial.eval₂Hom_X' ..).symm)

private theorem normal_level_zero {B : Type} [CommRing B] {I : Ideal B} (δ : DividedPowers I) :
    (pdSystem δ).level 0 = ⊤ := by
  change ((Nat.factorial 0 : ℕ) : B) • δ.pdFiltration 0 = ⊤
  rw [Nat.factorial_zero, Nat.cast_one, one_smul, δ.pdFiltration_zero]

end FactorialQuotients

private theorem system_equiv_of_quotients {B T : Type} [CommRing B] [CommRing T]
    (G : System B) (N : System T) (f : B →+* T)
    (hf : ∀ n, G.level n ≤ (N.level n).comap f)
    (hb : ∀ n, Function.Bijective (Ideal.quotientMap _ f (hf n))) :
    ∃ e : G.limit ≃+* N.limit, ∀ (x : G.limit) n,
      (e x).val n = Ideal.quotientMap _ f (hf n) (x.val n) := by
  let g := G.map N f id monotone_id hf
  have hs : Function.Surjective g := by
    intro z
    choose x hx using fun n => (hb n).surjective (z.val n)
    refine ⟨⟨x, ?_⟩, Subtype.ext (funext hx)⟩
    apply (TauCeti.mem_ringTowerLimit ..).mpr
    intro n
    apply (hb n).injective
    rw [hx, ← N.compat z (Nat.le_succ n), ← hx]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x (n+1))
    rw [← ha]
    rfl
  have hi : Function.Injective g := fun x y eq =>
    Subtype.ext (funext fun n => (hb n).injective (congrArg (fun w : N.limit => w.val n) eq))
  exact ⟨RingEquiv.ofBijective g ⟨hi, hs⟩, fun _ _ => rfl⟩

section
variable {A B : Type*} [CommRing A] [CommRing B]

private theorem pd_level_pow {I : Ideal A} (hI : I.FG) {J : Ideal B}
    (γ : DividedPowers J) (ρ : A →+* B) (hρ : I ≤ J.comap ρ) (n : ℕ) :
    ∃ r, I ^ r ≤ RingHom.ker ((Ideal.Quotient.mk ((pdSystem γ).level n)).comp ρ) := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ hI
  intro a ha
  refine ⟨n, ?_⟩
  rw [RingHom.mem_ker, RingHom.comp_apply, map_pow, Ideal.Quotient.eq_zero_iff_mem]
  rw [← γ.factorial_mul_dpow_eq_pow (hρ ha)]
  exact Submodule.smul_mem_pointwise_smul _ _ _ (γ.dpow_mem_pdFiltration (hρ ha))

private theorem eval_kernel {I : Ideal A} (hI : I.FG) (n : ℕ)
    (x : AdicCompletion I A) (hx : AdicCompletion.evalₐ I n x = 0) :
    x ∈ I ^ n • (⊤ : Submodule A (AdicCompletion I A)) := by
  rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker]
  have e : (I ^ n • ⊤ : Ideal A) = I ^ n := by rw [smul_eq_mul, Ideal.mul_top]
  rw [← AdicCompletion.factor_evalₐ_eq_eval I x (le_of_eq e.symm), hx, map_zero]

/-- Test multiplicativity on polynomial representatives at a sufficiently high
ordinary precision for each component of the target. -/
private theorem ext_ringHom {I : Ideal A} (hI : I.FG) (F : System B)
    (ρ : A →+* B) (f : AdicCompletion I A →+ (F).limit)
    (hsmul : ∀ (a : A) x, f (a • x) = (F).of (ρ a) * f x)
    (hpoly : ∀ a, f (algebraMap A (AdicCompletion I A) a) = (F).of (ρ a))
    (hpow : ∀ n, ∃ r, I ^ r ≤ RingHom.ker ((Ideal.Quotient.mk (F.level n)).comp ρ)) :
    ∃ ψ : AdicCompletion I A →+* (F).limit, ∀ x, ψ x = f x := by
  have happrox (n : ℕ) : ∃ r, ∀ x y : AdicCompletion I A,
      AdicCompletion.evalₐ I r x = AdicCompletion.evalₐ I r y → (f x).val n = (f y).val n := by
    obtain ⟨r, hr⟩ := hpow n
    refine ⟨r, fun x y hxy ↦ ?_⟩
    have hz : AdicCompletion.evalₐ I r (x-y) = 0 := by rw [map_sub, hxy, sub_self]
    have hm := eval_kernel hI r _ hz
    have he : ∀ z ∈ I ^ r • (⊤ : Submodule A (AdicCompletion I A)), (f z).val n = 0 := by
      intro z hz
      refine Submodule.smul_induction_on hz (fun a ha b hb ↦ ?_) (fun u v hu hv ↦ ?_)
      · rw [hsmul]
        change Ideal.Quotient.mk _ (ρ a) * (f b).val n = 0
        rw [show Ideal.Quotient.mk (F.level n) (ρ a) = 0 from RingHom.mem_ker.mp (hr ha), zero_mul]
      · rw [map_add]
        change (f u).val n + (f v).val n = 0
        rw [hu, hv, add_zero]
    have e := he _ hm
    rw [map_sub] at e
    exact sub_eq_zero.mp e
  refine ⟨{ f with map_one' := ?_, map_mul' := ?_ }, fun _ ↦ rfl⟩
  · change f 1 = 1
    rw [← (algebraMap A (AdicCompletion I A)).map_one, hpoly, map_one, map_one]
  · intro x y
    apply Subtype.ext
    funext n
    obtain ⟨r, hr⟩ := happrox n
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I r x)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I r y)
    let α := algebraMap A (AdicCompletion I A)
    have hx : AdicCompletion.evalₐ I r x = AdicCompletion.evalₐ I r (α a) :=
      ha.symm.trans ((AdicCompletion.evalₐ I r).commutes a).symm
    have hy : AdicCompletion.evalₐ I r y = AdicCompletion.evalₐ I r (α b) :=
      hb.symm.trans ((AdicCompletion.evalₐ I r).commutes b).symm
    change (f (x*y)).val n = (f x).val n * (f y).val n
    have hxy : AdicCompletion.evalₐ I r (x*y) = AdicCompletion.evalₐ I r (α a * α b) := by
      rw [map_mul, map_mul, hx, hy]
    rw [hr _ _ hxy, hr _ _ hx, hr _ _ hy, ← map_mul α, hpoly, hpoly, hpoly, map_mul, map_mul]
    rfl

end

section Specialization

variable (T : PolynomialPresentation R)
local notation "P" => P[T.vars]
local notation "I" => (hIdeal P ⊔ RingHom.ker T.data.ε.toRingHom)
local notation "H" => AdicCompletion I P
local notation "M" => T.data.completedModule
local notation "E" => T.data.classicalEnvelope
local notation "G" => pdSystem T.data.classicalEnvelope.object.dividedPowers
local notation "red" => T.data.classicalEnvelope.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal P))

private theorem carries : I ≤ (E).object.ideal.comap (red) := by
  apply sup_le
  · intro a ha
    change red a ∈ (E).object.ideal
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    exact Ideal.zero_mem _
  · intro a ha
    apply (dividedPowerEnvelope_factorization _ _ _ _ (E)).1
    apply Ideal.mem_map_of_mem
    exact Ideal.mem_map_of_mem _ ha

/-- The residue formula gives continuity in the diagonal precision, including
the trivial zeroth quotient. -/
private theorem specialize (hr : T.data.RegularEquations) :
    ∃ s : M →+ (G).limit, Function.Surjective s ∧
      (∀ x, s x = 0 ↔ ∃ y, x = h • y) ∧
      (∀ n, ∃ m, ∀ x : M, x.val m = 0 → (s x).val n = 0) ∧
      (∀ a : P, ∀ x, s (a • x) = (G).of (red a) * s x) ∧
      ∀ p, s (T.coeff p) = (G).of (red p) := by
  let hM := algebraMap S P h • (⊤ : Submodule P M)
  let : Algebra P (G).limit := ((G).of.comp (red)).toAlgebra
  obtain ⟨e, ⟨he, hev⟩, _⟩ := T.completed_specialization_equiv hr
  let s := e.toLinearMap.comp hM.mkQ
  have hm (a : P) (x : M) : s (a • x) = (G).of (red a) * s x :=
    (map_smul s a x).trans (Algebra.smul_def a (s x))
  refine ⟨s.toAddMonoidHom, e.surjective.comp hM.mkQ_surjective, ?_, ?_, hm, ?_⟩
  · intro x
    change e (hM.mkQ x) = 0 ↔ _
    rw [e.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hx
      obtain ⟨y, _, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
      exact ⟨y, hy.symm.trans (algebraMap_smul P h y)⟩
    · rintro ⟨y, rfl⟩
      rw [← algebraMap_smul P h y]
      exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  · rintro (_ | n)
    · have : Subsingleton ((E).object ⧸ (G).level 0) :=
        Ideal.Quotient.subsingleton_iff.mpr (normal_level_zero _)
      exact ⟨0, fun _ _ ↦ Subsingleton.elim ..⟩
    · refine ⟨n, fun x hx ↦ ?_⟩
      exact (hev x n 0 (by rw [hx, map_zero, map_zero])).trans (by rw [Finsupp.sum_zero_index, map_zero])
  · intro p
    change s (T.data.toCompleted (p • T.data.generator _)) = _
    rw [map_smul, hm]
    have heq (i : Fin T.data.arity) : red (T.data.equation i) ∈ (E).object.ideal := by
      apply carries T
      apply Ideal.mem_sup_right
      rw [← T.data.generates]
      exact Ideal.subset_span (Set.mem_range_self i)
    change _ * e (hM.mkQ _) = _
    rw [he]
    simp only [DividedPowers.dpow_zero _ (heq _), Finset.prod_const_one, map_one, mul_one]

/-- On the ordinary completion, the specialized linear coefficient map is multiplicative. -/
private theorem specialize_completion (hr : T.data.RegularEquations)
    (κ : H →ₗ[P] M) (hκ : ∀ p, κ (algebraMap P H p) = T.coeff p) :
    ∃ (s : M →+ (G).limit) (ψ : H →+* (G).limit), Function.Surjective s ∧
      (∀ x, s x = 0 ↔ ∃ y, x = h • y) ∧
      (∀ n, ∃ m, ∀ x : M, x.val m = 0 → (s x).val n = 0) ∧
      (∀ x, ψ x = s (κ x)) ∧ ∀ p, ψ (algebraMap P H p) = (G).of (red p) := by
  obtain ⟨s, hs, hk, hc, hm, hg⟩ := specialize T hr
  let f : H →+ (G).limit := s.comp κ.toAddMonoidHom
  have hf (a : P) (x : H) : f (a • x) = (G).of (red a) * f x := by
    change s (κ (a • x)) = (G).of (red a) * s (κ x)
    rw [map_smul, hm]
  have hpoly (a : P) : f (algebraMap P H a) = (G).of (red a) :=
    (congrArg s (hκ a)).trans (hg a)
  have hfg : (I).FG := IsNoetherian.noetherian _
  obtain ⟨ψ, hp⟩ := ext_ringHom hfg (G) (red) f hf hpoly
    (pd_level_pow hfg (E).object.dividedPowers (red) (carries T))
  exact ⟨s, ψ, hs, hk, hc, hp, fun a ↦ (hp _).trans (hpoly a)⟩

end Specialization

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

section NormalEnvelope
variable {T₀ : PolynomialPresentation R}
local notation "Pol" => P[T₀.vars]
local notation "bIdeal" => (hIdeal Pol ⊔ RingHom.ker T₀.data.ε.toRingHom)
local notation "H" => AdicCompletion bIdeal Pol
local notation "V" => T₀.data
local notation "A" => (R ⧸ hIdeal R)
local notation "W" => PDPoly A T₀.data.arity
local notation "ρ" => Ideal.Quotient.mk (hIdeal R)
local notation "Nsys" => pdSystem (PDPoly.gamma A T₀.data.arity)

/-- A splitting into retained and auxiliary variables, with an ordinary
section fixing the retained variables and lifting the residue map. -/
private structure Model (T₀ : PolynomialPresentation R) (d : ℕ) where
  g : P[d] →ₐ[S] R
  v : Fin d ↪ Fin T₀.vars
  aux : Fin T₀.data.arity ≃ {j : Fin T₀.vars // j ∉ Set.range v}
  coord : ∀ i, T₀.data.ε (MvPolynomial.X (v i)) = g (MvPolynomial.X i)
  sectionMap : R →ₐ[S] AdicCompletion (hIdeal P[T₀.vars] ⊔ RingHom.ker T₀.data.ε.toRingHom) P[T₀.vars]
  fixed : ∀ i, sectionMap (g (MvPolynomial.X i)) = algebraMap P[T₀.vars] _ (MvPolynomial.X (v i))
  residue : ∀ p, AdicCompletion.evalOneₐ _ (sectionMap (T₀.data.ε p)) = Ideal.Quotient.mk _ p

variable (F : Model T₀ d)

private theorem var_cases (l : Fin T₀.vars) :
    (∃ i, F.v i = l) ∨ ∃ j, (F.aux j).val = l := by
  by_cases hl : l ∈ Set.range F.v
  · exact Or.inl hl
  · obtain ⟨j, hj⟩ := F.aux.surjective ⟨l, hl⟩
    exact Or.inr ⟨j, congrArg Subtype.val hj⟩

private theorem specialEnvelope_maps (T₀ : PolynomialPresentation R)
    (T : DividedPowerRing.{0}) (f : P[T₀.vars] →+* T)
    (hf : (hIdeal P[T₀.vars] ⊔ RingHom.ker T₀.data.ε.toRingHom) ≤ T.ideal.comap f)
    (hh : f (algebraMap S P[T₀.vars] h) = 0) :
    let E := T₀.data.classicalEnvelope
    ∃! g : E.object →+* T,
      E.object.dividedPowers.IsDPMorphism T.dividedPowers g ∧
      g.comp (E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal P[T₀.vars]))) = f := by
  intro E
  let P₀ := P[T₀.vars] ⧸ hIdeal P[T₀.vars]
  have hker : hIdeal P[T₀.vars] ≤ RingHom.ker f :=
    (Ideal.span_singleton_le_iff_mem _).mpr hh
  let b : P₀ →+* T := Ideal.Quotient.lift _ f hker
  let J := (RingHom.ker T₀.data.ε.toRingHom).map (Ideal.Quotient.mk (hIdeal P[T₀.vars]))
  have hb : J.map b ≤ T.ideal := by
    dsimp only [J]
    rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
    exact le_sup_right.trans hf
  let a := DividedPowers.DPMorphism.mk' (pd_bot_map T b)
  have hbot : (botDPRing P₀).ideal.map (RingHom.id P₀) ≤ J :=
    (Ideal.map_bot (f := RingHom.id P₀)).le.trans bot_le
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom (RingHom.id P₀) hbot) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom b hb, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (E.homEquiv T a).symm t
  have hb' : q.val.toRingHom.comp E.algebraMap.toRingHom = b := by
    have eq := congrArg Subtype.val ((E.homEquiv T a).apply_symm_apply t)
    rw [E.homEquiv_apply] at eq
    exact congrArg IdealPair.Hom.toRingHom eq
  refine ⟨q.val.toRingHom, ⟨q.val.isDPMorphism, RingHom.ext fun p =>
    RingHom.congr_fun hb' (algebraMap P[T₀.vars] P₀ p)⟩, fun g hg => ?_⟩
  have hbase : g.comp E.algebraMap.toRingHom = q.val.toRingHom.comp E.algebraMap.toRingHom := by
    apply RingHom.ext
    intro z
    obtain ⟨p, rfl⟩ : ∃ p : P[T₀.vars], algebraMap P[T₀.vars] P₀ p = z := Ideal.Quotient.mk_surjective z
    exact (RingHom.congr_fun hg.2 p).trans (RingHom.congr_fun hb' (algebraMap P[T₀.vars] P₀ p)).symm
  refine congrArg DividedPowers.DPMorphism.toRingHom (envelopeHom_ext E T (.mk' hg.1) q.val ?_ hbase)
  apply DividedPowers.DPMorphism.ext
  funext z
  change g (E.structureMap z) = q.val (E.structureMap z)
  rw [show E.structureMap z = E.algebraMap.toRingHom z from (RingHom.congr_fun E.algebraMap_comp z).symm]
  exact RingHom.congr_fun hbase z

/-- Paper: Complete Equation (I.3.2.3.3), p. 86. Map the retained variables
to constants and translate each auxiliary variable by its residual value. -/
private def normalSubst : Pol →+* W :=
  let c := (algebraMap A W).comp ((ρ).comp (V).ε.toRingHom)
  MvPolynomial.eval₂Hom (c.comp MvPolynomial.C) (fun l =>
    c (MvPolynomial.X l) + if _hl : l ∈ Set.range F.v then 0
      else PDPoly.X A T₀.data.arity (F.aux.symm ⟨l, _hl⟩))

private theorem normalSubst_t (i : Fin d) :
    normalSubst F (MvPolynomial.X (F.v i)) = algebraMap A W (ρ (F.g (MvPolynomial.X i))) := by
  simp only [normalSubst, MvPolynomial.eval₂Hom_X', dite_eq_left (Set.mem_range_self i), add_zero,
    RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, F.coord]

private theorem normalSubst_y (j : Fin T₀.data.arity) :
    normalSubst F (MvPolynomial.X (F.aux j).val) =
      algebraMap A W (ρ ((V).ε (MvPolynomial.X (F.aux j).val))) + PDPoly.X A T₀.data.arity j := by
  simp only [normalSubst, MvPolynomial.eval₂Hom_X', dite_eq_right (F.aux j).property,
    Subtype.coe_eta, Equiv.symm_apply_apply, RingHom.comp_apply]
  rfl

private theorem normalSubst_parameter : normalSubst F (algebraMap S Pol h) = 0 := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C h) = _
  rw [MvPolynomial.eval₂Hom_C]
  change algebraMap A W (ρ ((V).ε (algebraMap S Pol h))) = 0
  rw [AlgHom.commutes, Ideal.Quotient.eq_zero_iff_mem.mpr
    (show algebraMap S R h ∈ hIdeal R from Ideal.mem_span_singleton_self _), map_zero]

private theorem normalSubst_mod (p : Pol) :
    normalSubst F p - algebraMap A W (ρ ((V).ε p)) ∈ Ideal.span (Set.range (PDPoly.X A T₀.data.arity)) := by
  let L := Ideal.span (Set.range (PDPoly.X A T₀.data.arity))
  let q := Ideal.Quotient.mk L
  let c := (algebraMap A W).comp ((ρ).comp (V).ε.toRingHom)
  have he : q.comp (normalSubst F) = q.comp c := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact congrArg q (MvPolynomial.eval₂Hom_C ..)
    · intro l
      rcases var_cases F l with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · change q (normalSubst F _) = q (c _)
        rw [normalSubst_t, ← F.coord]
        rfl
      · change q (normalSubst F _) = q (c _)
        rw [normalSubst_y, map_add, show q (PDPoly.X A T₀.data.arity j) = 0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j)), add_zero]
        rfl
  exact Ideal.Quotient.eq.mp (RingHom.congr_fun he p)

private theorem normalSubst_ideal :
    bIdeal ≤ (Ideal.span (Set.range (PDPoly.X A T₀.data.arity))).comap (normalSubst F) := by
  let L := Ideal.span (Set.range (PDPoly.X A T₀.data.arity))
  apply sup_le
  · rw [hIdeal, Ideal.span_singleton_le_iff_mem]
    exact show normalSubst F _ ∈ L from normalSubst_parameter F ▸ L.zero_mem
  · intro p hp
    change normalSubst F p ∈ L
    simpa only [show (V).ε p = 0 from hp, map_zero, sub_zero] using normalSubst_mod F p

private theorem section_congr {T : Type} [CommRing T] (f : H →+* T) (J : Ideal T)
    (hf : bIdeal ≤ J.comap (f.comp (algebraMap Pol H))) (p : Pol) :
    f (F.sectionMap ((V).ε p)) - f (algebraMap Pol H p) ∈ J := by
  have hm : F.sectionMap ((V).ε p) - algebraMap Pol H p ∈
      RingHom.ker (AdicCompletion.evalOneₐ bIdeal).toRingHom := by
    apply RingHom.mem_ker.mpr
    rw [map_sub]
    exact sub_eq_zero.mpr ((F.residue p).trans
      (AdicCompletion.evalOneₐ_of _ _).symm)
  rw [AdicCompletion.ker_evalOneₐ_eq_map bIdeal (IsNoetherian.noetherian bIdeal)] at hm
  rw [← map_sub]
  exact (Ideal.map_le_iff_le_comap.mpr hf : (bIdeal).map (algebraMap Pol H) ≤ J.comap f) hm

private theorem specialEnvelope_parameter (T₀ : PolynomialPresentation R) :
    T₀.data.classicalEnvelope.algebraMap.toRingHom
      (Ideal.Quotient.mk (hIdeal P[T₀.vars]) (algebraMap S P[T₀.vars] h)) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr
    (show algebraMap S P[T₀.vars] h ∈ hIdeal P[T₀.vars] from Ideal.mem_span_singleton_self _), map_zero]

/-- Abstract the classical PD ring when comparing factorial quotients. Only its
universal property and the ring map out of the ordinary completion are needed. -/
private structure Fibre (T₀ : PolynomialPresentation R) where
  D : DividedPowerRing.{0}
  map : P[T₀.vars] →+* D
  parameter : map (algebraMap S P[T₀.vars] h) = 0
  carries : hIdeal P[T₀.vars] ⊔ RingHom.ker T₀.data.ε.toRingHom ≤ D.ideal.comap map
  lifts : ∀ (T : DividedPowerRing.{0}) (f : P[T₀.vars] →+* T),
    hIdeal P[T₀.vars] ⊔ RingHom.ker T₀.data.ε.toRingHom ≤ T.ideal.comap f →
    f (algebraMap S P[T₀.vars] h) = 0 →
    ∃! g : D →+* T, D.dividedPowers.IsDPMorphism T.dividedPowers g ∧ g.comp map = f
  extend : AdicCompletion (hIdeal P[T₀.vars] ⊔ RingHom.ker T₀.data.ε.toRingHom) P[T₀.vars] →+*
    (pdSystem D.dividedPowers).limit
  extend_poly : ∀ p, extend (algebraMap P[T₀.vars] _ p) = (pdSystem D.dividedPowers).of (map p)

variable (Y : Fibre T₀)
local notation "Csys" => pdSystem Y.D.dividedPowers
local notation "inc" => RingHom.comp (System.of Csys) Y.map

private theorem redFrom_section :
    ∃ s : A →+* (System.limit (R := Y.D) Csys),
      (∀ r : R, s (ρ r) = Y.extend (F.sectionMap r)) ∧
      ∀ i : Fin d, s (ρ (F.g (MvPolynomial.X i))) = inc (MvPolynomial.X (F.v i)) := by
  let g := Y.extend.comp F.sectionMap.toRingHom
  have hh : g (algebraMap S R h) = 0 := by
    change Y.extend (F.sectionMap (algebraMap S R h)) = 0
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply S Pol H, Y.extend_poly]
    change (Csys).of (Y.map (algebraMap S Pol h)) = 0
    exact (congrArg (Csys).of Y.parameter).trans (map_zero _)
  have hker : hIdeal R ≤ RingHom.ker g := (Ideal.span_singleton_le_iff_mem _).mpr hh
  let s := Ideal.Quotient.lift (hIdeal R) g hker
  refine ⟨s, fun _ => rfl, fun i => ?_⟩
  · change Y.extend (F.sectionMap (F.g (MvPolynomial.X i))) = _
    exact (congrArg Y.extend (F.fixed i)).trans (Y.extend_poly _)

private def levelEval {T : Type} [CommRing T] (G : System T) (n : ℕ) :
    G.limit →+* T ⧸ G.level n := (Pi.evalRingHom _ n).comp G.limit.subtype

/-- Paper: Complete Lemma A.3.4.2, p. 485. At finite precision the ordinary ideal generated by
the normal variables is nilpotent. Formal unramifiedness then identifies the two sections. -/
private theorem normal_constant_at {T : Type} [CommRing T] (n : ℕ+)
    (gr : MvPolynomial (Fin d) ℤ →+* A) (hgr : gr.Etale)
    (hgrX : ∀ i, gr (MvPolynomial.X i) = ρ (F.g (MvPolynomial.X i)))
    (q : W →+* T) (J : Ideal T) (δ : DividedPowers J) (hz : (pdSystem δ).level n = ⊥)
    (hq : (PDPoly.gamma A T₀.data.arity).IsDPMorphism δ q)
    (b : (System.limit (R := Y.D) Csys) →+* T)
    (hb : ∀ p : Pol, b (inc p) = q (normalSubst F p))
    (s : A →+* (System.limit (R := Y.D) Csys))
    (hs : ∀ r : R, s (ρ r) = Y.extend (F.sectionMap r))
    (ht : ∀ i : Fin d, s (ρ (F.g (MvPolynomial.X i))) = inc (MvPolynomial.X (F.v i))) :
    ∀ a : A, b (s a) = q (algebraMap A W a) := by
  let L := Ideal.span (Set.range (PDPoly.X A T₀.data.arity))
  have hL : L ≤ PDPoly.augIdeal A T₀.data.arity :=
    Ideal.span_le.mpr (Set.range_subset_iff.mpr (PDPoly.X_mem_augIdeal A T₀.data.arity))
  have hn : IsNilpotent (L.map q) := by
    have hfg : L.FG := Submodule.fg_span (Set.finite_range _)
    apply (hfg.map q).isNilpotent_iff_le_nilradical.mpr
    intro x hx
    exact mem_nilradical.mpr ⟨_, pow_max_eq_zero_of_smul_pdFiltration_eq_bot δ
      (Nat.factorial_pos n.val) n.pos hz x (hq.ideal_comp (Ideal.map_mono hL hx))⟩
  let f := b.comp s
  let g := q.comp (algebraMap A W)
  have hfg : f.comp gr = g.comp gr := by
    apply MvPolynomial.ringHom_ext
    · exact fun a => RingHom.congr_fun
        (Subsingleton.elim (f.comp (gr.comp MvPolynomial.C)) (g.comp (gr.comp MvPolynomial.C))) a
    · intro i
      change b (s (gr (MvPolynomial.X i))) = q (algebraMap A W (gr (MvPolynomial.X i)))
      rw [hgrX, ht, hb, normalSubst_t]
  let P := MvPolynomial (Fin d) ℤ
  let : Algebra P A := gr.toAlgebra
  let : Algebra.Etale P A := hgr
  let : Algebra P T := (g.comp gr).toAlgebra
  let f' : A →ₐ[P] T := { f with commutes' := RingHom.congr_fun hfg }
  let g' : A →ₐ[P] T := { g with commutes' := fun _ => rfl }
  suffices h : f' = g' from AlgHom.congr_fun h
  apply Algebra.FormallyUnramified.ext (L.map q) hn
  intro a
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨p, rfl⟩ := (V).onto r
  apply Ideal.Quotient.eq.mpr
  change b (s (ρ ((V).ε p))) - q (algebraMap A W (ρ ((V).ε p))) ∈ L.map q
  rw [hs]
  have hpol (z : Pol) : b (Y.extend (algebraMap Pol H z)) = q (normalSubst F z) :=
    (congrArg b (Y.extend_poly z)).trans (hb z)
  have hc := section_congr F (b.comp Y.extend) (L.map q) (fun z hz => by
    change b (Y.extend (algebraMap Pol H z)) ∈ L.map q
    rw [hpol]
    exact Ideal.mem_map_of_mem _ (normalSubst_ideal F hz)) p
  change b (Y.extend _) - b (Y.extend (algebraMap Pol H p)) ∈ L.map q at hc
  rw [hpol] at hc
  have hm := Ideal.mem_map_of_mem q (normalSubst_mod F p)
  rw [map_sub] at hm
  simpa only [sub_add_sub_cancel] using (L.map q).add_mem hc hm

private theorem normal_ideal_section (n : ℕ) (p : Pol)
    (s : A →+* (System.limit (R := Y.D) Csys))
    (hs : ∀ r : R, s (ρ r) = Y.extend (F.sectionMap r)) :
    let q := Ideal.Quotient.mk ((Csys).level n)
    q (Y.map p) - (s (ρ ((V).ε p))).val n ∈
      Y.D.ideal.map q := by
  intro q
  let I : Ideal Y.D := Y.D.ideal
  let ev := levelEval Csys n
  have hpol (z : Pol) : ev (Y.extend (algebraMap Pol H z)) = q (Y.map z) :=
    congrArg ev (Y.extend_poly z)
  have hc := section_congr F (ev.comp Y.extend) (I.map q) (fun z hz => by
    change ev (Y.extend (algebraMap Pol H z)) ∈ I.map q
    rw [hpol]
    exact Ideal.mem_map_of_mem _ (Y.carries hz)) p
  rw [hs]
  change ev (Y.extend _) - ev (Y.extend (algebraMap Pol H p)) ∈ I.map q at hc
  rw [hpol] at hc
  change q _ - ev (Y.extend (F.sectionMap ((V).ε p))) ∈ I.map q
  simpa only [neg_sub] using (I.map q).neg_mem hc

/-- Paper: Complete Lemma A.3.4.2, p. 485. Construct the inverse at each positive level by
sending each PD variable to the difference between the polynomial lift and the section. -/
private theorem normal_level_bijective (n : ℕ+)
    (gr : MvPolynomial (Fin d) ℤ →+* A) (hgr : gr.Etale)
    (hgrX : ∀ i, gr (MvPolynomial.X i) = ρ (F.g (MvPolynomial.X i)))
    (s : A →+* (System.limit (R := Y.D) Csys))
    (hs : ∀ r : R, s (ρ r) = Y.extend (F.sectionMap r))
    (ht : ∀ i : Fin d, s (ρ (F.g (MvPolynomial.X i))) = inc (MvPolynomial.X (F.v i)))
    (f : Y.D →+* W)
    (hf : Y.D.dividedPowers.IsDPMorphism (PDPoly.gamma A T₀.data.arity) f)
    (hfp : f.comp Y.map = normalSubst F) :
    Function.Bijective (Ideal.quotientMap (I := (Csys).level n) ((Nsys).level n) f (pd_le hf n)) := by
  let qC := Ideal.Quotient.mk ((Csys).level n)
  let qN := Ideal.Quotient.mk ((Nsys).level n)
  let γ := Y.D.dividedPowers
  let δ := PDPoly.gamma A T₀.data.arity
  let θ := Ideal.quotientMap (I := (Csys).level n) ((Nsys).level n) f (pd_le hf n)
  obtain ⟨δC, hqC, hzC⟩ := factorial_quotient_powers Y.D n
  obtain ⟨δN, hqN, hzN⟩ := factorial_quotient_powers
    (DividedPowerRing.of W (PDPoly.augIdeal A T₀.data.arity) δ) n
  let T := DividedPowerRing.of _ _ δC
  let U := DividedPowerRing.of _ _ δN
  have hθq : θ.comp qC = qN.comp f := RingHom.ext fun _ => rfl
  have hθ : δC.IsDPMorphism δN θ := by
    apply DividedPowers.IsDPMorphism.of_comp γ δC δN qC θ rfl hqC
    exact hθq.symm ▸ hqN.comp δN hf
  let e := levelEval Csys n
  let sn := e.comp s
  let c := qC.comp Y.map
  let y (j : Fin T₀.data.arity) := MvPolynomial.X (R := S) (F.aux j).val
  let v (j : Fin T₀.data.arity) := c (y j) - sn (ρ ((V).ε (y j)))
  obtain ⟨u, ⟨hu, huA, huv⟩, _⟩ := pd_poly_maps T sn v (fun j => normal_ideal_section F Y n _ s hs)
  obtain ⟨ψ, hψ, hψdp⟩ := pd_level_lift hu n hzC δN hqN
  have hθc (p : Pol) : θ (c p) = qN (normalSubst F p) :=
    (RingHom.congr_fun hθq _).trans (congrArg qN (RingHom.congr_fun hfp p))
  have hconst (a : A) : θ (sn a) = qN (algebraMap A W a) :=
    normal_constant_at F Y n gr hgr hgrX qN _ δN hzN hqN (θ.comp e) hθc s hs ht a
  have hψA (a : A) : ψ (qN (algebraMap A W a)) = sn a :=
    (RingHom.congr_fun hψ _).trans (huA a)
  have hψX (j : Fin T₀.data.arity) : ψ (qN (PDPoly.X A T₀.data.arity j)) = v j :=
    (RingHom.congr_fun hψ _).trans (huv j)
  -- For the composite on the envelope it suffices to check the ambient polynomials.
  have hbase : (ψ.comp θ).comp c = c := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change ψ (θ (c (MvPolynomial.C a))) = _
      rw [hθc]
      change ψ (qN (MvPolynomial.eval₂Hom _ _ (MvPolynomial.C a))) = _
      rw [MvPolynomial.eval₂Hom_C]
      change ψ (qN (algebraMap A W (ρ ((V).ε (MvPolynomial.C a))))) = _
      rw [hψA]
      change e (s (ρ ((V).ε (algebraMap S Pol a)))) = _
      rw [AlgHom.commutes, hs, AlgHom.commutes, IsScalarTower.algebraMap_apply S Pol H,
        Y.extend_poly]
      rfl
    · intro l
      rcases var_cases F l with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · change ψ (θ (c _)) = _
        rw [hθc, normalSubst_t, hψA]
        exact congrArg e (ht i)
      · change ψ (θ (c _)) = _
        rw [hθc, normalSubst_y, map_add, map_add, hψA, hψX]
        exact add_sub_cancel _ _
  have hc : bIdeal ≤ T.ideal.comap c := fun z hz => Ideal.mem_map_of_mem qC (Y.carries hz)
  have hch : c (algebraMap S Pol h) = 0 :=
    (congrArg qC Y.parameter).trans (map_zero _)
  have hl := (Y.lifts T c hc hch).unique
    (y₁ := (ψ.comp θ).comp qC) ⟨(hψdp.comp δC hθ).comp δC hqC, hbase⟩
    (y₂ := qC) ⟨hqC, rfl⟩
  -- The other composite is determined by its effect on constants and PD variables.
  have hr := (pd_poly_maps U (qN.comp (algebraMap A W)) (fun j => qN (PDPoly.X A T₀.data.arity j))
    (fun j => Ideal.mem_map_of_mem qN (PDPoly.X_mem_augIdeal A T₀.data.arity j))).unique
    (y₁ := (θ.comp ψ).comp qN) (y₂ := qN)
  have hr' : (θ.comp ψ).comp qN = qN := by
    apply hr _ ⟨hqN, fun _ => rfl, fun _ => rfl⟩
    refine ⟨(hθ.comp δN hψdp).comp δN hqN, fun a => (congrArg θ (hψA a)).trans (hconst a), ?_⟩
    intro j
    change θ (ψ (qN (PDPoly.X A T₀.data.arity j))) = _
    rw [hψX]
    change θ (c (y j) - sn (ρ ((V).ε (y j)))) = _
    rw [map_sub, hθc, hconst, normalSubst_y, map_add, add_sub_cancel_left]
  exact ⟨Function.LeftInverse.injective (f := θ) (g := ψ) (fun z => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact RingHom.congr_fun hl x),
    Function.RightInverse.surjective (f := θ) (g := ψ) (fun z => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact RingHom.congr_fun hr' x)⟩

/-- Assemble the finite PD equivalences. The resulting equivalence of completions
preserves the section and evaluates polynomials by the translated substitution. -/
private theorem normal_form_of_chart
    (gr : MvPolynomial (Fin d) ℤ →+* A) (hgr : gr.Etale)
    (hgrX : ∀ i, gr (MvPolynomial.X i) = ρ (F.g (MvPolynomial.X i))) :
    ∃ φ : (System.limit (R := Y.D) Csys) ≃+* (Nsys).limit,
      (∀ r : R, φ (Y.extend (F.sectionMap r)) = (Nsys).of (algebraMap A _ (ρ r))) ∧
      (∀ n, ∀ z : (Csys).limit, z.val n = 0 → (φ z).val n = 0) ∧
      ∀ p, φ (inc p) = (Nsys).of (normalSubst F p) := by
  let U := DividedPowerRing.of W (PDPoly.augIdeal A T₀.data.arity) (PDPoly.gamma A T₀.data.arity)
  have hi : bIdeal ≤ U.ideal.comap (normalSubst F) :=
    (normalSubst_ideal F).trans (Ideal.comap_mono (Ideal.span_le.mpr
      (Set.range_subset_iff.mpr (PDPoly.X_mem_augIdeal A T₀.data.arity))))
  obtain ⟨f, ⟨hf, hfp⟩, _⟩ := Y.lifts U (normalSubst F) hi (normalSubst_parameter F)
  obtain ⟨s, hs, ht⟩ := redFrom_section F Y
  let u (n : ℕ) := Ideal.quotientMap (I := (Csys).level n) ((Nsys).level n) f (pd_le hf n)
  have hb (n : ℕ) : Function.Bijective (u n) := by
    cases n with
    | zero =>
      have : Subsingleton (Y.D ⧸ (Csys).level 0) := Ideal.Quotient.subsingleton_iff.mpr
        (normal_level_zero Y.D.dividedPowers)
      have : Subsingleton (W ⧸ (Nsys).level 0) :=
        Ideal.Quotient.subsingleton_iff.mpr (normal_level_zero (PDPoly.gamma A T₀.data.arity))
      exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩
    | succ n => exact normal_level_bijective F Y ⟨_, Nat.succ_pos n⟩ gr hgr hgrX s hs ht f hf hfp
  obtain ⟨φ, hφ⟩ := system_equiv_of_quotients Csys Nsys f (fun n => pd_le hf n) hb
  have hpoly (p : Pol) : φ (inc p) = (Nsys).of (normalSubst F p) := by
    apply Subtype.ext
    funext n
    exact (hφ _ _).trans (congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun hfp p))
  refine ⟨φ, fun r => ?_, fun n z hz => ?_, hpoly⟩
  · rw [← hs]
    apply Subtype.ext
    funext n
    cases n with
    | zero =>
      have : Subsingleton (W ⧸ (Nsys).level 0) := Ideal.Quotient.subsingleton_iff.mpr
        (normal_level_zero (PDPoly.gamma A T₀.data.arity))
      exact Subsingleton.elim ..
    | succ n =>
      let m : ℕ+ := ⟨n+1, Nat.succ_pos _⟩
      let q := Ideal.Quotient.mk ((Nsys).level m)
      obtain ⟨δ, hq, hz⟩ := factorial_quotient_powers U m
      let b := (levelEval Nsys m).comp φ.toRingHom
      exact normal_constant_at F Y m gr hgr hgrX q _ δ hz hq b
        (fun p => congrArg (levelEval Nsys m) (hpoly p)) s hs ht (ρ r)
  · exact (hφ z n).trans ((congrArg (u n) hz).trans (map_zero (u n)))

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

private theorem lower_subst_mul_X (i : Fin T₀.data.arity) (p : W) (l : Fin T₀.vars) :
    lower i (p * normalSubst F (MvPolynomial.X l)) =
      lower i p * normalSubst F (MvPolynomial.X l) +
      p * normalSubst F (jacksonPolynomial (F.aux i).val (MvPolynomial.X l)) := by
  rw [jackson_variable]
  rcases var_cases F l with ⟨u, rfl⟩ | ⟨j, rfl⟩
  · have hne : F.v u ≠ (F.aux i).val := fun he ↦ (F.aux i).property ⟨_, he⟩
    rw [normalSubst_t, ite_eq_right hne, map_zero, mul_zero, add_zero, lower_mul_const]
  · have he : (F.aux j).val = (F.aux i).val ↔ j = i :=
      Subtype.val_injective.eq_iff.trans F.aux.injective.eq_iff
    rw [normalSubst_y, mul_add, map_add, lower_mul_const, lower_mul, mul_add, add_assoc]
    simp only [he]
    split
    · rw [map_one, mul_one]
    · rw [map_zero, mul_zero]

/-- On polynomials the shift disappears modulo h. Differentiating a translated
variable then lowers the corresponding divided power index. -/
private theorem lower_subst (i : Fin T₀.data.arity) (p : Pol) :
    lower i (normalSubst F p) = normalSubst F (jacksonPolynomial (F.aux i).val p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [jackson_const, map_zero]
    have hc : normalSubst F (MvPolynomial.C a) =
        algebraMap A W (ρ ((V).ε (MvPolynomial.C a))) := MvPolynomial.eval₂Hom_C ..
    rw [hc, lower_const]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p j hp =>
    have hshift : normalSubst F (jacksonShift (F.aux i).val p) = normalSubst F p := by
      have hh : normalSubst F (MvPolynomial.C h) = 0 := normalSubst_parameter F
      rw [← sub_eq_zero, ← map_sub, ← jacksonPolynomial_difference, map_mul, map_mul, hh,
        zero_mul, zero_mul]
    rw [map_mul, lower_subst_mul_X, hp, jacksonPolynomial_mul, map_add, map_mul, map_mul, hshift]

end Jackson

end NormalEnvelope

section Reduction

variable (T : PolynomialPresentation R)
local notation "Pol" => P[T.vars]
local notation "I" => (hIdeal Pol ⊔ RingHom.ker T.data.ε.toRingHom)
local notation "H" => AdicCompletion I Pol
local notation "M" => T.data.completedModule
local notation "A" => (R ⧸ hIdeal R)
local notation "W" => PDPoly A T.data.arity
local notation "N" => pdSystem (PDPoly.gamma A T.data.arity)

/-- Paper: Complete Lemma A.3.4.2, p. 485. In translated auxiliary coordinates
the section specializes to constants and each auxiliary Jackson operator
on polynomials specializes to lowering the matching PD index. -/
public theorem exists_reduction (g : Chart S R d) (coord : Fin d ↪ Fin T.vars)
    (aux : Fin T.data.arity ≃ {i : Fin T.vars // i ∉ Set.range coord})
    (he : T.data.ε.comp (MvPolynomial.rename coord) = g.map)
    (hr : T.data.RegularEquations) (σ : R →ₐ[S] H)
    (ht : ∀ i, σ (g.map (MvPolynomial.X i)) = algebraMap Pol H (MvPolynomial.X (coord i)))
    (hs : ∀ p, AdicCompletion.evalOneₐ I (σ (T.data.ε p)) = Ideal.Quotient.mk I p)
    (κ : H →ₗ[Pol] M) (hκ : ∀ p, κ (algebraMap Pol H p) = T.coeff p) :
    IsAddTorsionFree A ∧
    ∃ (ρ : M →+ (N).limit) (f : Pol →+* W), Function.Surjective ρ ∧
      (∀ x, ρ x = 0 ↔ ∃ y, x = h • y) ∧
      (∀ r : R, ρ (κ (σ r)) = (N).of (algebraMap A _ (Ideal.Quotient.mk (hIdeal R) r))) ∧
      (∀ n, ∃ m, ∀ x : M, x.val m = 0 → (ρ x).val n = 0) ∧
      (∀ p, ρ (T.coeff p) = (N).of (f p)) ∧
      ∀ i (p : Pol) b,
        (PDPoly.basis A T.data.arity).repr (f (jacksonPolynomial (aux i).val p)) b =
        (PDPoly.basis A T.data.arity).repr (f p) (b + Finsupp.single i 1) := by
  obtain ⟨gr, hgr, hgrX⟩ := reduced_chart g
  constructor
  · let B := MvPolynomial (Fin d) ℤ
    let : Algebra B A := gr.toAlgebra
    let : Algebra.Etale B A := hgr
    have : Module.Flat ℤ A := Module.Flat.trans ℤ B _
    have : HasUniqueDiv A := HasUniqueDiv.of_isTorsionFree ℤ _
    infer_instance
  have hcoord (i : Fin d) : T.data.ε (MvPolynomial.X (coord i)) = g.map (MvPolynomial.X i) := by
    rw [← he, AlgHom.comp_apply, MvPolynomial.rename_X]
  let F : Model T d := ⟨g.map, coord, aux, hcoord, σ, ht, hs⟩
  obtain ⟨s, ψ, hsurj, hk, hc, hψ, hψpol⟩ := specialize_completion T hr κ hκ
  let Y : Fibre T := ⟨T.data.classicalEnvelope.object,
    T.data.classicalEnvelope.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal Pol)),
    specialEnvelope_parameter T, carries T, specialEnvelope_maps T, ψ, hψpol⟩
  obtain ⟨φ, hconst, hcont, hpoly⟩ := normal_form_of_chart F Y gr hgr hgrX
  refine ⟨φ.toRingHom.toAddMonoidHom.comp s, normalSubst F, φ.surjective.comp hsurj,
    fun x ↦ φ.map_eq_zero_iff.trans (hk x), fun r ↦ ?_, fun n ↦ ?_, fun p ↦ ?_, fun i p b ↦ ?_⟩
  · exact (congrArg φ (hψ (σ r)).symm).trans (hconst r)
  · obtain ⟨m, hm⟩ := hc n
    exact ⟨m, fun x hx ↦ hcont n _ (hm x hx)⟩
  · rw [← hκ]
    exact (congrArg φ (hψ _).symm).trans ((congrArg φ (hψpol p)).trans (hpoly p))
  · have hderiv : normalSubst F (jacksonPolynomial (aux i).val p) =
        lower i (normalSubst F p) := (lower_subst F i p).symm
    rw [hderiv, lower_coeff]
    rfl

end Reduction
end Masullo.ADI.FramedPresentation.Normal
