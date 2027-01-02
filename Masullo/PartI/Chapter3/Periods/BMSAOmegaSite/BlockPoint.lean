module

public import Masullo.Foundations.PrismaticSite.QCrystallinePresentation
public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Period
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.BlockPoint_Imports

/-!
# Labelled period blocks as pointed q-crystalline tests

Complete, Theorem I.3.5.3.1, p. 102 (1:thm:s2-period, lines 7923–7954).
The labels are evaluated in the ordinary special fibre before extension
to the valuation ring. Each Čech power uses this same list of labels in
every block. The closed ideal contains ξ and the prism has generator φ(ξ).
Regularity of (p,ξ) on the completed tensor supplies the two quotient
conditions and the length-one resolution needed for the Tor bound.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Opposite TauCeti
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
local notation "b" => QBase.period c

section Labels

variable [PeriodPair c] {R : Type} [CommRing R] [Algebra S R] {l : ℕ} {V : ToricPresentation l R}
    (q : Equations V) (A : SmoothZ) (φ : red(R) ≃+* A.obj)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Reduction of the original
label at q = 1, expressed in the given integral algebra. -/
@[expose] def periodLabel (j : Fin l) : A.obj :=
  φ (Ideal.Quotient.mk _ (q.setup.ε (MvPolynomial.X j)))

/-- Specializing coefficients at one commutes with the specified presentation. -/
theorem periodLabel_eval :
    (MvPolynomial.aeval (R := ℤ) (periodLabel q A φ)).toRingHom.comp
      (MvPolynomial.map (Polynomial.evalRingHom (1 : ℤ))) =
        φ.toRingHom.comp ((Ideal.Quotient.mk _).comp V.ε.toRingHom) := by
  let f := φ.toRingHom.comp ((Ideal.Quotient.mk _).comp V.ε.toRingHom)
  let g := (MvPolynomial.aeval (R := ℤ) (periodLabel q A φ)).toRingHom
  change g.comp _ = f
  apply MvPolynomial.ringHom_ext
  · intro z
    rw [RingHom.comp_apply, MvPolynomial.map_C]
    have he' : (g.comp (MvPolynomial.C.comp (Polynomial.evalRingHom (1 : ℤ)))) =
        f.comp MvPolynomial.C := by
      apply Polynomial.ringHom_ext'
      · exact Subsingleton.elim _ _
      · rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.coe_evalRingHom,
          Polynomial.eval_X, map_one, map_one, RingHom.comp_apply]
        symm
        apply sub_eq_zero.mp
        rw [← map_one f, ← map_sub, ← map_one (MvPolynomial.C : S →+* MvPolynomial (Fin l) S),
          ← map_sub]
        change φ (Ideal.Quotient.mk _ (V.ε (algebraMap S _ h))) = 0
        rw [AlgHom.commutes, Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton_self _), map_zero]
    exact RingHom.congr_fun he' z
  · intro i
    rw [RingHom.comp_apply, MvPolynomial.map_X]
    exact MvPolynomial.aeval_X (R := ℤ) (periodLabel q A φ) i

/-- The integral labels still generate after setting h = 0. -/
theorem periodLabel_onto :
    Function.Surjective (MvPolynomial.aeval (R := ℤ) (periodLabel q A φ)) := by
  have hf : Function.Surjective (φ.toRingHom.comp ((Ideal.Quotient.mk _).comp V.ε.toRingHom)) :=
    φ.surjective.comp (Ideal.Quotient.mk_surjective.comp V.onto)
  rw [← periodLabel_eval q A φ] at hf
  exact Function.Surjective.of_comp hf

local notation "ev₁" => MvPolynomial.map (σ := Fin l) (Polynomial.evalRingHom (1 : ℤ))

/-- The integral relations are obtained by evaluating the original
equations at one. Specialization kills the additional generator h. -/
theorem periodLabel_kernel :
    RingHom.ker (MvPolynomial.aeval (R := ℤ) (periodLabel q A φ)) = V.J.map ev₁ := by
  have hs : Function.Surjective ev₁ :=
    MvPolynomial.map_surjective _ (fun n => ⟨Polynomial.C n, Polynomial.eval_C⟩)
  have hk := PeriodEnvelope.special_kernel q.setup
  rw [level, pow_one] at hk
  have he := congrArg RingHom.ker (periodLabel_eval q A φ)
  rw [RingHom.ker_comp_of_injective (f := φ.toRingHom) _ φ.injective, ← RingHom.comap_ker] at he
  have h₀ : ev₁ (algebraMap S (MvPolynomial (Fin l) S) h) = 0 := by
    change ev₁ (MvPolynomial.C h) = 0
    rw [MvPolynomial.map_C, h, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X,
      Polynomial.eval_one, sub_self, map_zero]
  have hJ : (RingHom.ker (MvPolynomial.aeval (R := ℤ) (periodLabel q A φ))).comap ev₁ =
      V.J ⊔ Ideal.span {algebraMap S (MvPolynomial (Fin l) S) h} := he.trans hk
  rw [← Ideal.map_comap_of_surjective ev₁ hs (RingHom.ker _), hJ, Ideal.map_sup,
    Ideal.map_span, Set.image_singleton, h₀, Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The finite presentation
over 𝒪 uses the original variables. Surjectivity holds before completion. -/
@[expose] def present : QPresentation (.period c) A where
  n := l
  π := MvPolynomial.aeval (fun j => (1 : (b).V) ⊗ₜ[ℤ] periodLabel q A φ j)
  onto := ((Algebra.Generators.ofSurjective _ (periodLabel_onto q A φ)).baseChange
    (b).V).aeval_val_surjective

local notation "coeff₁" =>
  RingHom.comp (MvPolynomial.map (σ := Fin l) (algebraMap ℤ (QBase.V b))) ev₁

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The kernel over 𝒪 is
generated by the constant equations, before any completion. -/
theorem present_kernel : RingHom.ker (present c q A φ).π = V.J.map coeff₁ := by
  let I := RingHom.ker (MvPolynomial.aeval (R := ℤ) (periodLabel q A φ))
  let G := Algebra.Generators.ofSurjective _ (periodLabel_onto q A φ)
  let Q : Algebra.Presentation ℤ A.obj (Fin l) I :=
    { toGenerators := G
      relation := fun z => z.val
      span_range_relation_eq_ker := by
        rw [G.ker_eq_ker_aeval_val]
        change Ideal.span (Set.range (Subtype.val : I → MvPolynomial (Fin l) ℤ)) = I
        rw [Subtype.range_coe, Ideal.span_eq] }
  rw [← Ideal.map_map, ← periodLabel_kernel q A φ]
  change _ = Ideal.span (MvPolynomial.map (algebraMap ℤ (b).V) '' (I : Set (MvPolynomial (Fin l) ℤ)))
  rw [Set.image_eq_range]
  exact (Q.span_range_relation_eq_ker_baseChange (b).V).symm

/-- The ordinary quotient by the specialized equations is the required
scalar extension, with no p-adic completion. -/
def presentResidue (q : Equations V) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    (MvPolynomial (Fin l) (b).V ⧸ V.J.map coeff₁) ≃ₐ[(b).V] ((b).V ⊗[ℤ] A.obj) :=
  let f : MvPolynomial (Fin l) (b).V →ₐ[(b).V] ((b).V ⊗[ℤ] A.obj) := (present c q A φ).π
  let he : V.J.map coeff₁ = RingHom.ker f := (present_kernel c q A φ).symm
  (Ideal.quotientEquivAlgOfEq (b).V he).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := f) (present c q A φ).onto)

/-- The quotient identification is induced by the specified evaluation. -/
theorem presentResidue_mk (z : MvPolynomial (Fin l) (b).V) :
    presentResidue c q A φ (Ideal.Quotient.mk _ z) = (present c q A φ).π z :=
  Ideal.quotientKerAlgEquivOfSurjective_mk (present c q A φ).onto z

/-- Each residue coordinate is the original integral label tensored with one. -/
theorem present_X (j : Fin l) :
    (present c q A φ).π (MvPolynomial.X j) =
      (1 : (b).V) ⊗ₜ[ℤ] φ (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X j))) :=
  MvPolynomial.aeval_X (R := (b).V) (fun k => (1 : (b).V) ⊗ₜ[ℤ] periodLabel q A φ k) j

/-- On every copy of a variable the diagonal gives the same ordinary label. -/
theorem present_diagonal_X (m : SimplexCategory) (i : Fin (m.len + 1)) (j : Fin l) :
    (present c q A φ).diagonal b A m (MvPolynomial.X (i,j)) =
      (1 : (b).V) ⊗ₜ[ℤ] periodLabel q A φ j :=
  ((present c q A φ).diagonal_X b A m (i,j)).trans (present_X c q A φ j)

/-- Before completion, the diagonal kills ξ via the residue map θ. -/
theorem present_diagonal_xi (m : SimplexCategory) :
    (present c q A φ).diagonal b A m (MvPolynomial.C c.ξ) = 0 := by
  have hx : (b).reduce c.ξ = 0 :=
    RingHom.mem_ker.mp ((b).kernel.ge (Ideal.mem_span_singleton_self c.ξ))
  refine ((present c q A φ).diagonal_C b A m c.ξ).trans ?_
  rw [hx, map_zero]

/-- The twisted generator [p]q instead reduces to the prime. -/
theorem present_diagonal_qInteger (m : SimplexCategory) :
    (present c q A φ).diagonal b A m (MvPolynomial.C (QCrys.qInteger (b).q p.val)) = p.val := by
  rw [QPresentation.diagonal_C, QBase.reduce_d, map_natCast]

/-- The coordinate used by the site is the completion of the same tensor. -/
theorem present_coord (j : Fin l) :
    (present c q A φ).coord b A j =
      AdicCompletion.of (Ideal.span {(p.val : (b).V ⊗[ℤ] A.obj)}) ((b).V ⊗[ℤ] A.obj)
        ((1 : (b).V) ⊗ₜ[ℤ] periodLabel q A φ j) :=
  congrArg (AdicCompletion.of (Ideal.span {(p.val : (b).V ⊗[ℤ] A.obj)}) ((b).V ⊗[ℤ] A.obj))
    (present_X c q A φ j)

end Labels

section Regularity

open RingTheory.Sequence PeriodEnvelope
open scoped Pointwise

variable {D : Type} [CommRing D]

/-- Regularity on the completed module gives the ring version, using
the structure map of the completed tensor. -/
private theorem regular_of_module {W : Type} [CommRing W] [Algebra W D]
    (n : ℕ) (x : W) (hr : PrimeAction.PairRegular (n : W) x (ModuleCat.of W D)) :
    IsWeaklyRegular D [(n : D), algebraMap W D x] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
    isSMulRegular_quotient_iff_mem_of_smul_mem, ← Submodule.ideal_span_singleton_smul,
    Ideal.smul_eq_mul, Ideal.mul_top]
  have he (y : D) : (n : W) • y = (n : D) * y := by rw [Algebra.smul_def, map_natCast]
  constructor
  · intro u v huv
    exact hr.regular ((he u).trans (huv.trans (he v).symm))
  · intro u hu
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hu
    obtain ⟨z, hz⟩ := hr.cancel u v ((Algebra.smul_def x u).trans (hv.trans (he v).symm))
    exact Ideal.mem_span_singleton.mpr ⟨z, hz.trans (he z)⟩

/-- If a power of x lies in (p,y), then y too is regular modulo p. -/
private theorem regular_of_power {t x y : D} (hr : IsWeaklyRegular D [t,x])
    {k : ℕ} (h : x ^ k ∈ Ideal.span {t,y}) : IsWeaklyRegular D [t,y] := by
  obtain ⟨u, v, he⟩ := Ideal.mem_span_pair.mp h
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff] at hr ⊢
  refine ⟨hr.1, ?_⟩
  have hp := hr.2.pow k
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem, ← Submodule.ideal_span_singleton_smul,
    Ideal.smul_eq_mul, Ideal.mul_top] at hp ⊢
  intro z hz
  apply hp
  rw [smul_eq_mul, ← he, add_mul, mul_assoc v]
  exact Ideal.add_mem _ (Ideal.mem_span_singleton.mpr
    (dvd_mul_of_dvd_left (dvd_mul_left t u) z)) (Ideal.mul_mem_left _ _ hz)

/-- Interchange the two elements for the non-zero-divisor assertion
on the quotient. No domain hypothesis on the period envelope is needed. -/
private theorem regular_quotient {n : ℕ} {y : D} (hr : IsWeaklyRegular D [(n : D), y]) :
    IsLeftRegular (n : D ⧸ Ideal.span {y}) := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff,
    isSMulRegular_quotient_iff_mem_of_smul_mem, ← Submodule.ideal_span_singleton_smul,
    Ideal.smul_eq_mul, Ideal.mul_top] at hr
  rw [isLeftRegular_iff_right_eq_zero_of_mul]
  intro z hz
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {y})), ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem] at hz
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_of_mul_mem_swap
    (a := (n : D)) («b» := y) hr.1 hr.2 hz)

/-- The length-one free resolution of the quotient by a regular
element gives the Tor bound for any ideal of completion. -/
private theorem tor_of_regular {x : D} (hx : IsRegular x) (I : Ideal D) :
    finiteCompleteTor D I (ModuleCat.of D (D ⧸ Ideal.span {x})) := by
  let J := Ideal.span {x}
  let e := LinearEquiv.funUnique (Fin 1) D D
  let f := J.mkQ.comp e.toLinearMap
  have hf : Function.Surjective f := J.mkQ_surjective.comp e.surjective
  have h : Submodule.map e.toLinearMap (LinearMap.ker f) = J := by
    rw [show LinearMap.ker f = Submodule.comap e.toLinearMap J by
      rw [show f = J.mkQ.comp e.toLinearMap from rfl, LinearMap.ker_comp, Submodule.ker_mkQ]]
    exact Submodule.map_comap_eq_of_surjective e.surjective _
  let a := LinearEquiv.toSpanSingletonOfInjective x hx.right
  let : Module.Flat D (LinearMap.ker f) :=
    Module.Flat.of_linearEquiv ((e.ofSubmodules _ J h).trans a.symm)
  refine ⟨1, fun N _ n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n from hn)
  exact (isZero_Tor_succ_of_flat (ModuleCat.of D (LinearMap.ker f)) N k).of_iso
    (torShiftIsoApp k (ModuleCat.of D (D ⧸ J)) f hf N)

/-- A closed ideal containing the second parameter has p-complete
quotient. Apply derived completeness to the kernel of the quotient map. -/
private theorem closed_ideal_complete (n : ℕ) (x : D) (J : Ideal D)
    [IsAdicComplete (Ideal.span {(n : D), x}) D]
    (hJ : close (Ideal.span {(n : D), x}) J = J) (hx : x ∈ J) :
    IsDerivedComplete (Ideal.span {(n : D), x}) J := by
  let I := Ideal.span {(n : D), x}
  have hc : IsDerivedComplete I (D ⧸ J) := by
    apply IsDerivedComplete.of_map («S» := D ⧸ J)
    have he : I.map (algebraMap D (D ⧸ J)) = Ideal.span {(n : D ⧸ J)} := by
      change Ideal.map (Ideal.Quotient.mk J) (Ideal.span {(n : D), x}) = _
      rw [Ideal.map_span, Set.image_pair, map_natCast, Ideal.Quotient.eq_zero_iff_mem.mpr hx,
        Ideal.span_pair_zero]
    rw [he]
    have := closed_quotient_complete n x J hJ hx
    exact .of_isAdicComplete
  have h := IsDerivedComplete.ker (M := D) .of_isAdicComplete hc J.mkQ
  rw [Submodule.ker_mkQ] at h
  exact h

end Regularity

section Pair

open PeriodEnvelope RingTheory.Sequence DeltaRing QCrys

/-- On the completed envelope, φ(x) = [p]q and cofinality for x
and q−1 turn regularity modulo p of x into both quotient conditions.
Here x is the image of the untwisted generator ξ. -/
private theorem prism_of_target (s : QBase p) {D : Type} [CommRing D] [DeltaRing p.val D]
    (f : s.P.obj.carrier →+* D) (hf : IsDeltaMap p.val f)
    (x : D) (J : Ideal D) (hx : x ∈ J) (ho : s.H ≤ J.comap f)
    (ht : IsTarget p.val (f s.q) x J)
    (hd : DeltaRing.frobenius p.val D x = qInteger (f s.q) p.val)
    (hr : IsWeaklyRegular D [(p.val : D), x])
    (h₁ : Ideal.span {(p.val : D), f s.q - 1} ≤ Ideal.span {(p.val : D), x})
    (h₂ : Ideal.span {(p.val : D), x} ^ p.val ≤ Ideal.span {(p.val : D), f s.q - 1}) :
    ∃ (P : Prism p.val D) (hb : P.IsBounded),
      IsQPD (⟨PrismCat.of P, hb⟩ : BP p.val) (f s.q) J := by
  obtain ⟨hc, hJ, hreg, hφ, hγ⟩ := ht
  let d := qInteger (f s.q) p.val
  let I := Ideal.span {(p.val : D), x}
  let K := Ideal.span {(p.val : D), d}
  have hμ := regular_of_power hr (h₂ (Ideal.pow_mem_pow
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) p.val))
  have hm : IsRegular (f s.q - 1) := ((divisionBound_second hμ).cofinal h₁ h₂).regular
  have hxp : x ^ p.val ∈ K := by
    rw [DeltaRing.frobenius_apply] at hd
    exact Ideal.mem_span_pair.mpr ⟨-DeltaRing.delta p.val x, 1, by
      rw [one_mul, show d = _ from hd.symm, neg_mul, mul_comm (DeltaRing.delta p.val x),
        add_comm (x ^ p.val), neg_add_cancel_left]⟩
  have hdk : K ≤ I := by
    rw [show K = Ideal.span {(p.val : D), d} from rfl, Ideal.span_le, Set.pair_subset_iff]
    have hp : (p.val : D) ∈ I := Ideal.subset_span (Set.mem_insert _ _)
    refine ⟨hp, ?_⟩
    rw [show d = _ from hd.symm, DeltaRing.frobenius_apply]
    exact I.add_mem (I.pow_mem_of_mem (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      _ p.property.pos) (I.mul_mem_right _ hp)
  have hdc : IsDerivedComplete K D :=
    (IsDerivedComplete.of_isAdicComplete (I := I) (M := D)).of_le hdk
  have hdis : IsDistinguished p.val d := by
    let o : s.P.obj.prism.Orientation := ⟨qInteger s.q p.val, s.pair.prismIdeal⟩
    rw [show d = f (qInteger s.q p.val) from (map_qInteger _ _ _).symm]
    exact o.isDistinguished.map hf
  let P := Prism.ofIsDistinguished hreg hdis (by rw [← Ideal.span_insert]; exact hdc)
  have hP : P.ideal = Ideal.span {d} := Prism.ofIsDistinguished_ideal _ _ _
  have hb : P.IsBounded := P.isBounded_of_isLeftRegular (by
    rw [hP]
    exact regular_quotient (regular_of_power hr hxp))
  have hq : DeltaRing.delta p.val (f s.q) = 0 := by
    rw [← hf.map_delta, s.pair.delta_q, map_zero]
  have hsub : f s.q - 1 ∈ J := by
    rw [← map_one f, ← map_sub]
    exact ho s.pair.sub_one
  exact ⟨P, hb, hq, hsub, hP, hreg, hdc, (closed_ideal_complete p.val x J hJ hx).of_le hdk,
    hφ, hγ, regular_quotient hμ, tor_of_regular hm K⟩

end Pair

open PeriodEnvelope DeltaRing QCrys

local instance blockNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit

local instance blockComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "ξ₀" => xi p.val c.C c.ε c.roots
local notation "β" => periodPadicBase p.val c.C c.ε c.roots
local notation "P[" D "]" => MvPolynomial (Fin (Chart.vars D)) S
local notation "Env(" D ")" => CommAlgCat.of P[D] (Setup.E (Chart.setup D) p)
local notation "F(" D ")" => primeCompletion p Env(D)
local notation "E(" D ")" => periodObj p c.C c.ε c.roots D
local notation "ι(" D ")" => algebraMap W E(D)

section Chart

variable (D : Chart)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The right factor of the
completed tensor, with the given Taylor specialization on both factors. -/
@[expose] def periodRight : F(D) →+* E(D) := by
  letI := (β).toAlgebra
  letI := (factorBase p D.setup).toAlgebra
  exact PeriodEnvelope.right Dp p.val ξ₀ F(D)

/-- The map of the original toric polynomial ring into the envelope. -/
@[expose] def periodPolynomial : P[D] →+* E(D) :=
  (periodRight c D).comp (algebraMap P[D] F(D))

/-- The ideal of the test is the closed sum with the untwisted ξ. -/
@[expose] def periodIdeal : Ideal E(D) :=
  jointIdeal p.val ξ₀ ι(D) (periodRight c D) (RingHom.ker (D.setup.primeFactorAug p))

/-- The completed tensor inherits its δ-structure from both factors. -/
@[expose, instance_reducible] def periodBlockDelta : DeltaRing p.val E(D) := by
  letI := periodDeltaRing p.val c.C
  letI := DeltaRing.qDeRham p.val
  letI := primeCompletionDelta p Env(D)
  letI := (β).toAlgebra
  letI := (factorBase p D.setup).toAlgebra
  exact tensorDelta Dp p.val ξ₀ F(D)
    (periodPadicBase_isDeltaMap p.val c.C c.ε c.roots) (factorBase_delta p D.setup)

attribute [local instance] periodBlockDelta

/-- The left factor respects the site's Witt δ-structure. -/
theorem periodBlock_scalar_delta : IsDeltaMap p.val ι(D) := by
  have hl : @IsDeltaMap p.val W _ E(D) _ (periodDeltaRing p.val c.C) (periodBlockDelta c D)
      ι(D) := (period_scalars p c.C c.ε D.setup c.roots).1
  rw [period_delta_eq c] at hl
  exact hl

/-- The polynomial coordinates are δ-constant in the completed tensor. -/
theorem periodPolynomial_delta_X (j : Fin D.vars) :
    DeltaRing.delta p.val (periodPolynomial c D (MvPolynomial.X j)) = 0 := by
  let := D.pres.toAmbient.deltaRing p
  let := primeCompletionDelta p Env(D)
  have hr : IsDeltaMap p.val (periodRight c D) :=
    (period_scalars p c.C c.ε D.setup c.roots).2.1
  have hf : IsDeltaMap p.val (periodPolynomial c D) :=
    hr.comp (factor_delta p D.setup)
  have hx : DeltaRing.delta p.val (MvPolynomial.X j : P[D]) = 0 := by
    rw [← (D.pres.toAmbient.prime_regular p).left.mul_left_eq_zero_iff,
      ← DeltaRing.frobenius_sub_pow, D.pres.toAmbient.frobenius_deltaRing,
      D.pres.toric p j, sub_self]
  rw [← hf.map_delta, hx, map_zero]

/-- Regularity of the pair (p,ξ) on the ring underlying this test. -/
theorem periodBlock_regular :
    RingTheory.Sequence.IsWeaklyRegular E(D) [(p.val : E(D)), ι(D) ξ₀] :=
  regular_of_module p.val ξ₀ (regular_iso _ _ (component p c.C c.ε c.roots D).symm
    (term_regular p c.C c.ε c.roots D).2)

/-- ξ, before Frobenius, belongs to the q-PD ideal. -/
theorem periodIdeal_xi : ι(D) ξ₀ ∈ periodIdeal c D :=
  le_close _ _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))

variable [PeriodPair c]

/-- On this tensor the q-integer is the image of φ(ξ). -/
theorem periodBlock_qInteger :
    DeltaRing.frobenius p.val E(D) (ι(D) ξ₀) = qInteger (ι(D) (b).q) p.val := by
  refine ((periodBlock_scalar_delta c D).map_frobenius ξ₀).symm.trans
    ((congrArg ι(D) ?_).trans (map_qInteger ι(D) (WittVector.teichmuller p.val c.ε) p.val))
  rw [frobenius_wittVector]
  exact (period_qInteger p.val c.C c.ε c.roots).symm

/-- The left coefficient arrow carries the Fontaine ideal into the test ideal. -/
theorem periodIdeal_over : (b).H ≤ (periodIdeal c D).comap ι(D) := by
  refine (Ideal.span_singleton_le_iff_mem ((periodIdeal c D).comap ι(D))).mpr ?_
  rw [period_xi_eq]
  exact periodIdeal_xi c D

/-- The complete pair on a chart has a bounded prism with ideal (φ(ξ))
and satisfies all q-crystalline test conditions. -/
private theorem periodBlock_pair :
    ∃ (P : Prism p.val E(D)) (hb : P.IsBounded),
      IsQPD (⟨PrismCat.of P, hb⟩ : BP p.val) (ι(D) (b).q) (periodIdeal c D) := by
  obtain ⟨h₁, h₂⟩ := topologies_agree p.val c.C c.ε c.roots
  obtain ⟨ha, hb⟩ := cofinal_map p.val _ _ h₁ h₂ ι(D)
  have hm : ι(D) (mu p.val c.C c.ε) = ι(D) (WittVector.teichmuller p.val c.ε) - 1 :=
    (map_sub ι(D) (WittVector.teichmuller p.val c.ε) 1).trans (congrArg (_ - ·) (map_one ι(D)))
  rw [hm] at ha hb
  exact prism_of_target b ι(D) (periodBlock_scalar_delta c D) _ _
    (periodIdeal_xi c D) (periodIdeal_over c D)
    (period_qPD p c.C c.ε D.setup c.roots D.equations.finite)
    (periodBlock_qInteger c D) (periodBlock_regular c D) ha hb

/-- Paper: Complete I.3.5.3.1, p. 102. A period target with the regular
pair (p,ξ) has a bounded prism with q-PD ideal. This form applies also
to retracts of the completed regular period blocks. -/
theorem prism_of_period_target {A : Type} [CommRing A] [DeltaRing p.val A]
    (f : W →+* A) (hf : IsDeltaMap p.val f) (J : Ideal A) (ho : (b).H ≤ J.comap f)
    (ht : IsTarget p.val (f (b).q) (f ξ₀) J)
    (hr : RingTheory.Sequence.IsWeaklyRegular A [(p.val : A), f ξ₀]) :
    ∃ (P : Prism p.val A) (hb : P.IsBounded),
      IsQPD (⟨PrismCat.of P, hb⟩ : BP p.val) (f (b).q) J := by
  obtain ⟨h₁, h₂⟩ := topologies_agree p.val c.C c.ε c.roots
  obtain ⟨ha, hb⟩ := cofinal_map p.val _ _ h₁ h₂ f
  have hm : f (mu p.val c.C c.ε) = f (WittVector.teichmuller p.val c.ε) - 1 :=
    (map_sub f (WittVector.teichmuller p.val c.ε) 1).trans (congrArg (_ - ·) (map_one f))
  rw [hm] at ha hb
  have hx : f ξ₀ ∈ J := by
    apply ho
    rw [← period_xi_eq]
    exact Ideal.mem_span_singleton_self _
  refine prism_of_target b f hf _ _ hx ho ht ?_ hr ha hb
  refine (hf.map_frobenius ξ₀).symm.trans
    ((congrArg f ?_).trans (map_qInteger f (WittVector.teichmuller p.val c.ε) p.val))
  rw [frobenius_wittVector]
  exact (period_qInteger p.val c.C c.ε c.roots).symm

end Chart

section Residue

local notation "T(" n "," O "," R ")" =>
  AdicCompletion (Ideal.span {((n : ℕ) : O ⊗[ℤ] R)}) (O ⊗[ℤ] R)
local notation "r(" n "," O "," R ")" =>
  AdicCompletion.of (Ideal.span {((n : ℕ) : O ⊗[ℤ] R)}) (O ⊗[ℤ] R)

/-- Pass the specified identification of the integral fibre through
scalar extension and p-adic completion, on actual pure tensors. -/
private theorem completed_fibre (n : ℕ) (O R A : Type) [CommRing O] [CommRing R] [CommRing A]
    (x : R) (φ : (R ⧸ Ideal.span {x}) ≃+* A) :
    ∃ e : T(n,O,R ⧸ level x 1) ≃ₐ[O] T(n,O,A), ∀ (u : O) (z : R),
      e (r(n,O,R ⧸ level x 1) (u ⊗ₜ[ℤ] Ideal.Quotient.mk _ z)) =
        r(n,O,A) (u ⊗ₜ[ℤ] φ (Ideal.Quotient.mk _ z)) := by
  have h : level x 1 = Ideal.span {x} := pow_one _
  let g := (Ideal.quotientEquivAlgOfEq ℤ h).trans φ.toIntAlgEquiv
  let k := Algebra.TensorProduct.congr (AlgEquiv.refl : O ≃ₐ[O] O) g
  have he : (Ideal.span {(n : O ⊗[ℤ] (R ⧸ level x 1))}).map k =
      Ideal.span {(n : O ⊗[ℤ] A)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  refine ⟨AdicCompletion.congrₐ k he, fun u z => ?_⟩
  rw [AdicCompletion.congrₐ_of]
  rfl

private theorem quotient_from_ker {D T : Type} [CommRing D] [CommRing T]
    (J : Ideal D) (f : D →+* T) (hs : Function.Surjective f) (hk : RingHom.ker f = J) :
    ∃ e : D ⧸ J ≃+* T, ∀ z, e (Ideal.Quotient.mk J z) = f z := by
  subst J
  exact ⟨RingHom.quotientKerEquivOfSurjective hs, RingHom.quotientKerEquivOfSurjective_apply_mk hs⟩

variable [PeriodPair c] (D : Chart) (A : SmoothZ) (φ : red(D.R) ≃+* A.obj)
local notation "O" => valuationRing c.C

/-- The closed ideal is exactly the kernel of the augmentation.
Its quotient is the completed constant family, with θ on coefficients
and the original evaluation modulo h on every polynomial. -/
private theorem periodResidue_exists :
    ∃ e : E(D) ⧸ periodIdeal c D ≃+* (qTarget b).obj A,
      (∀ w : W, e (Ideal.Quotient.mk _ (ι(D) w)) = algebraMap (b).V ((qTarget b).obj A)
        ((b).reduce w)) ∧
      (∀ z : P[D], e (Ideal.Quotient.mk _ (periodPolynomial c D z)) =
        r(p.val,O,A.obj) ((1 : O) ⊗ₜ[ℤ] φ (Ideal.Quotient.mk _ (D.pres.ε z)))) := by
  obtain ⟨f, hs, hk, _, _, hl, hr⟩ :=
    period_augmentation p c.C c.ε D.setup c.roots D.equations.finite
  obtain ⟨e, he⟩ := quotient_from_ker (periodIdeal c D) f hs hk
  obtain ⟨g, hg⟩ := completed_fibre p.val O D.R A.obj (algebraMap S D.R h) φ
  refine ⟨e.trans g.toRingEquiv, fun w => ?_, fun z => ?_⟩
  · refine (congrArg g (he (ι(D) w))).trans ?_
    exact (congrArg g (RingHom.congr_fun hl w)).trans
      (g.commutes (WittVector.fontaineTheta O p.val w))
  · refine (congrArg g (he (periodPolynomial c D z))).trans ?_
    exact (congrArg g (RingHom.congr_fun hr z)).trans (hg 1 (D.pres.ε z))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The residue of the period
envelope is the p-adic completion of 𝒪 ⊗ A via the given identification. -/
def periodResidue : E(D) ⧸ periodIdeal c D ≃+* (qTarget b).obj A :=
  (periodResidue_exists c D A φ).choose

/-- The augmentation restricts to Fontaine's θ on the Witt vectors. -/
theorem periodResidue_scalar (w : W) :
    periodResidue c D A φ (Ideal.Quotient.mk _ (ι(D) w)) =
      algebraMap (b).V ((qTarget b).obj A) ((b).reduce w) :=
  (periodResidue_exists c D A φ).choose_spec.1 w

/-- Reduction of any toric polynomial, including all the original equations. -/
theorem periodResidue_polynomial (z : P[D]) :
    periodResidue c D A φ (Ideal.Quotient.mk _ (periodPolynomial c D z)) =
      r(p.val,O,A.obj) ((1 : O) ⊗ₜ[ℤ] φ (Ideal.Quotient.mk _ (D.pres.ε z))) :=
  (periodResidue_exists c D A φ).choose_spec.2 z

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The envelope augmentation
to the p-adic completion of the given constant family. -/
@[expose] def periodAugmentation : E(D) →+* (qTarget b).obj A :=
  (periodResidue c D A φ).toRingHom.comp (Ideal.Quotient.mk (periodIdeal c D))

/-- The augmentation is onto and its kernel is precisely the closed
sum used in the fraction presentation. -/
theorem periodAugmentation_spec :
    Function.Surjective (periodAugmentation c D A φ) ∧
      RingHom.ker (periodAugmentation c D A φ) = periodIdeal c D := by
  refine ⟨(periodResidue c D A φ).surjective.comp Ideal.Quotient.mk_surjective, ?_⟩
  exact (RingHom.ker_comp_of_injective (Ideal.Quotient.mk (periodIdeal c D))
    (f := (periodResidue c D A φ).toRingHom) (periodResidue c D A φ).injective).trans
      Ideal.mk_ker

end Residue

section Test

attribute [local instance] periodBlockDelta

variable [PeriodPair c] (D : Chart)

/-- The bounded prism supporting the q-PD test on the actual completed
tensor. Its ideal is generated by the q-integer. -/
def periodBlockPrism : Prism p.val E(D) := (periodBlock_pair c D).choose

/-- Boundedness follows from p-regularity modulo the q-integer. -/
theorem periodBlockPrism_bounded : (periodBlockPrism c D).IsBounded :=
  (periodBlock_pair c D).choose_spec.choose

/-- All the q-PD conditions for the closed ideal on the completed tensor. -/
theorem periodBlockPrism_pair :
    IsQPD (⟨PrismCat.of (periodBlockPrism c D), periodBlockPrism_bounded c D⟩ : BP p.val)
      (ι(D) (b).q) (periodIdeal c D) :=
  (periodBlock_pair c D).choose_spec.choose_spec

/-- The Witt coefficient map preserves the twisted prism ideal. -/
theorem periodBlockPrism_map_ideal :
    (b).P.obj.prism.ideal.map ι(D) ≤ (periodBlockPrism c D).ideal := by
  have h : (periodBlockPrism c D).ideal = Ideal.span {qInteger (ι(D) (b).q) p.val} :=
    (periodBlockPrism_pair c D).prismIdeal
  rw [(b).pair.prismIdeal, h]
  exact le_of_eq ((Ideal.map_span _ _).trans (by
    rw [Set.image_singleton]
    exact congrArg (fun z => Ideal.span {z}) (map_qInteger ι(D) (b).q p.val)))

variable (A : SmoothZ) (φ : red(D.R) ≃+* A.obj)

/-- The q-PD test over the period pair. Its scalar structure on the
quotient is transported from the completed residue algebra. -/
@[expose] def periodChartTest : QTest b := by
  let P : BP p.val := ⟨PrismCat.of (periodBlockPrism c D), periodBlockPrism_bounded c D⟩
  let f : Prism.Hom (b).P.obj.prism (periodBlockPrism c D) :=
    ⟨ι(D), periodBlock_scalar_delta c D, periodBlockPrism_map_ideal c D⟩
  let u : (b).P ⟶ P := ObjectProperty.homMk f
  exact {
    U := Under.mk u
    J := periodIdeal c D
    pair := periodBlockPrism_pair c D
    over := periodIdeal_over c D
    scalar := (periodResidue c D A φ).symm.toRingHom.comp (algebraMap (b).V ((qTarget b).obj A))
    scalar_reduce := fun w => (periodResidue c D A φ).symm_apply_eq.mpr
      (periodResidue_scalar c D A φ w).symm }

/-- The point is the inverse of the augmentation on the quotient. -/
@[expose] def periodChartPoint : ((qPoints b).obj (op A)).Elements :=
  ((qPoints b).obj (op A)).elementsMk (periodChartTest c D A φ)
    (QTest.overHom (A := (qTarget b).obj A) (B := QTest.residue b (periodChartTest c D A φ))
      (periodResidue c D A φ).symm.toRingHom (fun _ => rfl))

end Test

section Blocks

variable [PeriodPair c] {R : Type} [CommRing R] [Algebra S R] {l : ℕ} {V : ToricPresentation l R}
    (q : Equations V) (A : SmoothZ) (φ : red(R) ≃+* A.obj) (m : SimplexCategory)

local notation "Dₘ" => Functor.obj (cech q) m

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The pointed period
envelope on the m-th Čech block of this presentation. -/
@[expose] def periodTest : ((qPoints b).obj (op A)).Elements :=
  periodChartPoint c Dₘ A φ

local notation "test" => periodTest c q A φ m

/-- The full point on the p-completed tensor product is bijective. -/
theorem periodTest_residue :
    Function.Bijective (qPointHom b (R := A) (E := (test).obj) (test).val) :=
  (periodResidue c Dₘ A φ).symm.bijective

/-- All vertices evaluate to the original label in the completed residue. -/
theorem periodTest_reduce (i : Fin (m.len + 1)) (j : Fin l) :
    Ideal.Quotient.mk (test).obj.J
      (periodPolynomial c Dₘ (MvPolynomial.X (finProdFinEquiv (i,j)))) =
        qPointHom b (R := A) (E := (test).obj) (test).val ((present c q A φ).coord b A j) := by
  apply (periodResidue c Dₘ A φ).eq_symm_apply.mpr
  refine (periodResidue_polynomial c Dₘ A φ _).trans ?_
  have he : (Dₘ).pres.ε (MvPolynomial.X (finProdFinEquiv (i,j))) = V.ε (MvPolynomial.X j) := by
    change (V.blocks m.len).ε (MvPolynomial.X (finProdFinEquiv (i,j))) = _
    rw [V.blocks_eval, ToricPresentation.blockEval, MvPolynomial.aeval_X,
      Equiv.symm_apply_apply]
  rw [he]
  exact (present_coord c q A φ j).symm

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The δ-constant lifts
are precisely the toric variables in the m+1 labelled blocks. -/
@[expose] def blockLifts : QLifts b A (present c q A φ) m test where
  x i j := periodPolynomial c Dₘ (MvPolynomial.X (finProdFinEquiv (i,j)))
  delta i j := periodPolynomial_delta_X c Dₘ (finProdFinEquiv (i,j))
  reduce := periodTest_reduce c q A φ m

/-- The lift in a given copy is the image of the corresponding variable
under the original polynomial map into the completed tensor. -/
theorem blockLifts_x (i : Fin (m.len + 1)) (j : Fin l) :
    (blockLifts c q A φ m).x i j =
      periodPolynomial c Dₘ (MvPolynomial.X (finProdFinEquiv (i,j))) := rfl

end Blocks

end Masullo.Foundations.PrismaticSite
