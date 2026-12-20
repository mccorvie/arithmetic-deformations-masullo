module

public import Masullo.PartIV.Chapter1.LocalCompletionGerms
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Rank
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.Topology.Algebra.UniformConvergence
import StacksFrontier.RingTheory.Etale.Lifting
import StacksFrontier.RingTheory.Henselian.Pair.FiniteEtale
import StacksFrontier.RingTheory.Henselian.Pair.Operations
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.Topology.Algebra.IsUniformGroup.Quotient
import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries
import TauCeti.Topology.Algebra.Ring.MaximalIdeals

/-! Complete IV.1.6.4 (pp. 393–394). Finite étale descent on the geometric bands.
We adapt the private henselian germ and spreading arguments of LocalCompletionGerms
to a system of integral tests. The kernel of reduction need no longer be principal. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion.GeometricBand

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {D : Place g}

open Bands

/-- The hypotheses for shrinking finite diagrams, independent of the
valuation group. A section of reduction need only be continuous. -/
structure Neighbourhoods (T : TowerParameter D.w M) where
  U : ℕ → IntegralLocalTest M D.w.w
  S : IntegralLocalTest M D.w.w
  transition : ∀ {i j}, i ≤ j → IntegralLocalTest.Hom (U i) (U j)
  toClosed : ∀ i, IntegralLocalTest.Hom (U i) S
  compatible : ∀ {i j} (h : i ≤ j), (transition h).hom ≫ (toClosed j).hom = (toClosed i).hom
  comp : ∀ {i j r} (h : i ≤ j) (l : j ≤ r),
    (transition h).hom ≫ (transition l).hom = (transition (h.trans l)).hom
  closed_section : ∀ i, ∃ s : S.test.carrier → (U i).test.carrier, Continuous s ∧
    Function.RightInverse s (toClosed i).hom.toRingHom
  eventually_plus : ∀ i (x : (U i).test.carrier), (toClosed i).hom.toRingHom x = 0 →
    ∃ j : ℕ, ∃ h : i ≤ j, (transition h).hom.toRingHom x ∈ (U j).test.plus

namespace Neighbourhoods

variable {T : TowerParameter D.w M} (B : Neighbourhoods T)
local notation "S" => B.S.test.carrier
local notation "P" n => (Fin n → D.units)

/-- Paper: Complete IV.1.6.3, p. 393. Restriction of functions along the
closed immersion, also after product with a power of Γ. -/
@[expose] def closed (n i : ℕ) : C(P n, (B.U i).test.carrier) →+* C(P n, S) :=
  RingHom.compLeftContinuous _ (B.toClosed i).hom.toRingHom
    (B.toClosed i).hom.continuous_toRingHom

/-- Restriction to a smaller neighbourhood, leaving the profinite factor fixed. -/
@[expose] def shrink (n : ℕ) {i j : ℕ} (h : i ≤ j) :
    C(P n, (B.U i).test.carrier) →+* C(P n, (B.U j).test.carrier) :=
  RingHom.compLeftContinuous _ (B.transition h).hom.toRingHom
    (B.transition h).hom.continuous_toRingHom

private theorem closed_surjective (n i : ℕ) : Function.Surjective (B.closed n i) := by
  obtain ⟨s, hs, he⟩ := B.closed_section i
  intro f
  exact ⟨⟨s ∘ f, hs.comp f.continuous⟩, ContinuousMap.ext fun p ↦ he (f p)⟩

section Shrinking

/-- The same bound holds uniformly for compact families. -/
private theorem compact_eventually_plus (i : ℕ) (X : Set (B.U i).test.carrier)
    (hX : IsCompact X) (hz : ∀ x ∈ X, (B.toClosed i).hom.toRingHom x = 0) :
    ∃ j : ℕ, ∃ h : i ≤ j, ∀ x ∈ X,
      (B.transition h).hom.toRingHom x ∈ (B.U j).test.plus := by
  let U (j : Set.Ici i) := (B.transition j.property).hom.toRingHom ⁻¹'
    ((B.U j.val).test.plus : Set _)
  have hm : Monotone U := by
    intro j l h x hx
    have he := congrArg (fun f : (B.U i).test ⟶ (B.U l.val).test ↦
      f.toRingHom x) (B.comp j.property (show j.val ≤ l.val from h))
    exact (congrArg (fun z ↦ z ∈ (B.U l.val).test.plus) he).mp
      ((B.transition (show j.val ≤ l.val from h)).hom.map_mem_plus _ hx)
  have hc : X ⊆ ⋃ j, U j := by
    intro x hx
    obtain ⟨j, h, hj⟩ := B.eventually_plus i x (hz x hx)
    exact Set.mem_iUnion.mpr ⟨⟨j, h⟩, hj⟩
  obtain ⟨j, hj⟩ := hX.elim_directed_cover U (fun j ↦ (B.U j.val).test.isOpen_plus.preimage
    (B.transition j.property).hom.continuous_toRingHom) hc hm.directed_le
  exact ⟨j.val, j.property, fun _ hx ↦ hj hx⟩

/-- Any finite list of errors in the kernel can be made uniformly divisible
by an arbitrary power of the parameter, with integral quotients. -/
private theorem shrink_errors (n i d : ℕ) {ι : Type*} [Finite ι]
    (x : ι → C(P n, (B.U i).test.carrier))
    (hz : ∀ a, B.closed n i (x a) = 0) :
    ∃ j : ℕ, ∃ h : i ≤ j, ∀ a, ∃ y : C(P n, (B.U j).test.carrier),
      (∀ p, y p ∈ (B.U j).test.plus) ∧
      ∀ p, B.shrink n h (x a) p = T.root (B.U j) 0 ^ d * y p := by
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  obtain ⟨u, hu⟩ := ((T.punctured (B.U i)).isUnit.pow d)
  let z (a : ι) := ContinuousMap.const (P n) (↑u⁻¹ : (B.U i).test.carrier) * x a
  let X := ⋃ a, Set.range (z a)
  have hX : IsCompact X := isCompact_iUnion fun a ↦ isCompact_range (z a).continuous
  have hf : ∀ y ∈ X, (B.toClosed i).hom.toRingHom y = 0 := by
    intro y hy
    obtain ⟨a, p, rfl⟩ := Set.mem_iUnion.mp hy
    exact DFunLike.congr_fun ((map_mul (B.closed n i) _ (x a)).trans
      (by rw [hz, mul_zero]) : B.closed n i (z a) = 0) p
  obtain ⟨j, h, hj⟩ := B.compact_eventually_plus i X hX hf
  refine ⟨j, h, fun a ↦ ⟨B.shrink n h (z a), fun p ↦ hj _ (Set.mem_iUnion.mpr ⟨a, p, rfl⟩), ?_⟩⟩
  intro p
  have he : x a p = T.root (B.U i) 0 ^ d * z a p := by
    dsimp only [z]
    rw [← hu, mul_apply, ContinuousMap.const_apply, ← mul_assoc, Units.mul_inv, one_mul]
  have hh := congrArg (B.transition h).hom.toRingHom he
  rw [map_mul, map_pow, root_natural (D := D) T (B.transition h)] at hh
  exact hh

end Shrinking

/- We prove the limit assertion for these rings directly. A germ is represented
by a family of functions compatible from some stage onwards. Requiring a common
closed restriction at every stage lets us evaluate representatives at any stage
without changing the prescribed special fibre.

The two quotients serve different purposes. The kernel of restriction from
germs to the puncture is henselian by shrinking finite tuples into a complete
integral ring. The kernel from representatives to germs consists of eventually
zero families, so finitely many relations over germs hold at a common stage. -/

section CompleteFamilies

open Polynomial

private theorem gabber_monic {R : Type u} [CommRing R] (n : ℕ) (a : Fin (n + 1) → R) :
    (Polynomial.X ^ n * (Polynomial.X - 1) + ∑ i, C (a i) * Polynomial.X ^ (i : ℕ) : R[X]).Monic := by
  nontriviality R
  rw [← C_1]
  apply ((monic_X_pow n).mul (monic_X_sub_C 1)).add_of_left
  apply degree_lt_degree
  rw [(monic_X_pow n).natDegree_mul (monic_X_sub_C 1), natDegree_X_pow, natDegree_X_sub_C]
  exact Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.le_of_lt_succ i.isLt)))

/-- Gabber's criterion only needs each finite tuple of errors to come from
an ideal of definition of some complete ring. -/
private theorem hensel_of_small {A : Type u} [CommRing A] (I : Ideal A)
    (small : ∀ (n : ℕ) (x : Fin (n + 1) → I),
      ∃ (R : Type u) (_ : CommRing R) (J : Ideal R) (_ : IsAdicComplete J R)
        (f : R →+* A) (y : Fin (n + 1) → J), ∀ i, f (y i) = x i) :
    HenselianPair A I := by
  apply ((henselianPair_tfae_exists.{u, u} A I).out 5 1).mp
  constructor
  · apply le_trans _ Ideal.jacobson_bot.symm.le
    intro x hx
    apply Ring.mem_jacobson_iff.mpr
    intro b
    obtain ⟨R, _, J, _, f, y, hy⟩ := small 0 (fun _ ↦ ⟨x * b, I.mul_mem_right b hx⟩)
    have hu := (Ring.mem_jacobson_iff.mp (IsAdicComplete.le_jacobson J (y 0).property) 1).map f
    rw [mul_one, map_add, map_one, hy] at hu
    exact hu
  rintro g _ n hn x rfl
  obtain ⟨R, _, J, _, f, y, hy⟩ := small n x
  have := IsAdicComplete.henselianRing R J
  have hh := ((henselianPair_tfae_exists.{u, u} R J).out 1 5).mp
    (henselianPair_of_henselianRing R J)
  obtain ⟨z, hz, hr⟩ := hh.2 _ (gabber_monic n (fun i ↦ (y i : R))) n hn y rfl
  have hu := Ring.mem_jacobson_iff.mp (IsAdicComplete.le_jacobson J hz) 1
  rw [mul_one, sub_add_cancel] at hu
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_sub, eval_one,
    eval_finsetSum, eval_C] at hr ⊢
  have he := congrArg f hr
  simp only [map_add, map_mul, map_sub, map_one, map_pow, map_sum, hy, map_zero] at he
  refine ⟨f z, ?_, he⟩
  have hm := congrArg (Ideal.Quotient.mk I) he
  have hx (i) := Ideal.Quotient.eq_zero_iff_mem.mpr (x i).property
  simp only [map_add, map_mul, map_sum, hx,
    zero_mul, Finset.sum_const_zero, add_zero, map_zero] at hm
  exact Ideal.Quotient.eq_zero_iff_mem.mp (((hu.map f).pow n |>.map
    (Ideal.Quotient.mk I)).mul_right_eq_zero.mp hm)

end CompleteFamilies

section ContinuousFamilies

/-- The compact-open topology is adic for the constant parameter. Pointwise
division by its powers is continuous because it is a unit in the Tate ring. -/
private theorem complete_plus_functions (W : UniformTateTest (𝓞 H))
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X] (t : W.plus)
    (ht : Huber.IsPseudoUniformizer (t : W.carrier)) :
    IsAdicComplete (Ideal.span {ContinuousMap.const X t}) C(X, W.plus) := by
  have : IsUniformAddGroup W.plus := W.isUniformAddGroup_plus
  have : CompleteSpace W.plus := W.completeSpace_plus
  have ha : IsAdic (Ideal.span {t}) := W.plus.isAdic_span_singleton_of_isOpen_of_isBounded
    W.isOpen_plus (Huber.IsUniform.isBounded_powerBoundedSubring.subset W.le_powerBounded)
    ht t.property
  let J := Ideal.span {ContinuousMap.const X t}
  have hm (n : ℕ) (f : C(X, W.plus)) :
      f ∈ J ^ n ↔ ∀ x, f x ∈ (Ideal.span {t} : Ideal W.plus) ^ n := by
    simp only [J, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨g, rfl⟩ x
      exact ⟨g x, by rw [mul_apply, pow_apply, ContinuousMap.const_apply]⟩
    · intro h
      choose g hg using h
      obtain ⟨u, hu⟩ := ht.isUnit.pow n
      have he : (fun x ↦ (g x : W.carrier)) = fun x ↦ (↑u⁻¹ : W.carrier) * f x := by
        funext x
        rw [hg, Subring.coe_mul, Subring.coe_pow, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
      have hc : Continuous g := continuous_induced_rng.mpr (by
        rw [Function.comp_def, he]
        exact continuous_const.mul (continuous_subtypeVal.comp f.continuous))
      refine ⟨⟨g, hc⟩, ContinuousMap.ext fun x ↦ ?_⟩
      rw [mul_apply, pow_apply, ContinuousMap.const_apply]
      exact hg x
  have hj : IsAdic J := by
    rw [isAdic_iff]
    constructor
    · intro n
      have he : (↑(J ^ n) : Set C(X, W.plus)) =
          {f : C(X, W.plus) | Set.MapsTo f Set.univ (↑((Ideal.span {t} : Ideal W.plus) ^ n) : Set W.plus)} :=
        Set.ext fun f ↦ (hm n f).trans ⟨fun h x _ ↦ h x, fun h x ↦ h (Set.mem_univ x)⟩
      rw [he]
      exact ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ ((isAdic_iff.mp ha).1 n)
    · intro U hU
      obtain ⟨⟨_, n⟩, -, h⟩ := ha.hasBasis_nhds_zero.nhds_continuousMapConst
        (X := X) |>.mem_iff.mp hU
      exact ⟨n, fun f hf ↦ h (fun x _ ↦ (hm n f).mp hf x)⟩
  -- As in TauCeti.Topology.ContinuousMap.CompactConvergence.Group, induce
  -- the uniform group structure along the embedding into uniform convergence.
  have : IsUniformAddGroup C(X, W.plus) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isUniformInducing.isUniformAddGroup
      (AddMonoidHom.mk' (ContinuousMap.toUniformOnFunIsCompact : C(X, W.plus) → _) fun _ _ ↦ rfl)
  exact hj.isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩

end ContinuousFamilies

section GermPresentation

open Filter

variable {ι : Type} [LinearOrder ι] [OrderBot ι]
    {A : ι → Type u} [∀ j, CommRing (A j)] {C₀ : Type u} [CommRing C₀]
    (r : ∀ {i j : ι}, i ≤ j → A i →+* A j) (s : ∀ j, A j →+* C₀)

/-- Representatives of germs with fixed reduction even at the initial stages. -/
private def representatives : Subring (∀ j, A j) where
  carrier := {x | (∀ j, s j (x j) = s ⊥ (x ⊥)) ∧
    ∀ᶠ j in atTop, ∀ m (h : j ≤ m), r h (x j) = x m}
  zero_mem' := ⟨fun j ↦ (map_zero _).trans (map_zero _).symm,
    Eventually.of_forall fun _ _ _ ↦ map_zero _⟩
  one_mem' := ⟨fun j ↦ (map_one _).trans (map_one _).symm,
    Eventually.of_forall fun _ _ _ ↦ map_one _⟩
  neg_mem' := by
    rintro x ⟨hx, h⟩
    exact ⟨fun j ↦ by simp only [Pi.neg_apply, map_neg, hx j],
      h.mono fun j hj m hk ↦ by simp only [Pi.neg_apply, map_neg, hj m hk]⟩
  add_mem' := by
    rintro x y ⟨hx, h⟩ ⟨hy, g⟩
    exact ⟨fun j ↦ by simp only [Pi.add_apply, map_add, hx j, hy j],
      (h.and g).mono fun j hj m hk ↦ by
        simp only [Pi.add_apply, map_add, hj.1 m hk, hj.2 m hk]⟩
  mul_mem' := by
    rintro x y ⟨hx, h⟩ ⟨hy, g⟩
    exact ⟨fun j ↦ by simp only [Pi.mul_apply, map_mul, hx j, hy j],
      (h.and g).mono fun j hj m hk ↦ by
        simp only [Pi.mul_apply, map_mul, hj.1 m hk, hj.2 m hk]⟩

private def eventualKernel {R : Type u} [CommRing R] {L : ι → Type u} [∀ j, CommRing (L j)]
    (v : ∀ j, R →+* L j) : Ideal R where
  carrier := {x | ∀ᶠ j in atTop, v j x = 0}
  zero_mem' := Eventually.of_forall fun _ ↦ map_zero _
  add_mem' := fun {x y} hx hy ↦ (Eventually.and hx hy).mono fun j h ↦ by
    rw [map_add, h.1, h.2, add_zero]
  smul_mem' := fun c _ h ↦ Eventually.mono h fun j hj ↦ by rw [smul_eq_mul, map_mul, hj, mul_zero]

private theorem eventually_equal_lift {R G : Type u} [CommRing R] [CommRing G]
    (q : R →+* G) (v : ∀ j, R →+* A j) (hq : RingHom.ker q = eventualKernel v)
    {x y : R} (h : ∀ᶠ j in atTop, v j x = v j y) : q x = q y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, hq]
  exact h.mono fun j hj ↦ by rw [map_sub, hj, sub_self]

/-- A stage maps to the quotient even though extending a representative
to the finitely many earlier stages requires arbitrary choices. -/
private theorem stage_hom (hs : ∀ j, Function.Surjective (s j))
    (hc : ∀ i j (h : i ≤ j), (s j).comp (r h) = s i)
    (ht : ∀ i j m (h : i ≤ j) (l : j ≤ m), (r l).comp (r h) = r (h.trans l))
    (v : ∀ j, representatives @r s →+* A j) (hv : ∀ j x, v j x = x.val j)
    (i : ι) :
    ∃ f : A i →+* (representatives @r s ⧸ eventualKernel v),
      ∀ x (y : representatives @r s), (∀ᶠ j in atTop, ∀ h : i ≤ j, r h x = v j y) →
        f x = Ideal.Quotient.mk _ y := by
  classical
  let q := Ideal.Quotient.mk (eventualKernel v)
  have he (x : A i) : ∃ y : representatives @r s, ∀ j (h : i ≤ j), v j y = r h x := by
    let z (j : ι) := if h : i ≤ j then r h x else (hs j (s i x)).choose
    have hz (j) : s j (z j) = s i x := by
      dsimp only [z]
      split
      · exact RingHom.congr_fun (hc _ _ _) x
      · exact (hs j (s i x)).choose_spec
    refine ⟨⟨z, fun j ↦ (hz j).trans (hz ⊥).symm, ?_⟩, fun j h ↦ (hv _ _).trans (dite_eq_left h)⟩
    filter_upwards [eventually_ge_atTop i] with j hj m hk
    simp only [z, dite_eq_left hj, dite_eq_left (hj.trans hk)]
    exact RingHom.congr_fun (ht i j m hj hk) x
  choose y hy using he
  have eq := fun {a b} ↦ eventually_equal_lift q v Ideal.mk_ker (x := a) (y := b)
  refine ⟨{ toFun := fun x ↦ q (y x)
            map_one' := ?_
            map_zero' := ?_
            map_add' := ?_
            map_mul' := ?_ }, fun x z h ↦ eq ?_⟩
  · rw [← map_one q]
    exact eq ((eventually_ge_atTop i).mono fun j h ↦ by rw [hy _ j h, map_one, map_one])
  · intro x z
    rw [← map_mul]
    exact eq ((eventually_ge_atTop i).mono fun j h ↦ by rw [hy _ j h, map_mul, map_mul, hy _ j h, hy _ j h])
  · rw [← map_zero q]
    exact eq ((eventually_ge_atTop i).mono fun j h ↦ by rw [hy _ j h, map_zero, map_zero])
  · intro x z
    rw [← map_add]
    exact eq ((eventually_ge_atTop i).mono fun j h ↦ by rw [hy _ j h, map_add, map_add, hy _ j h, hy _ j h])
  · exact (h.and (eventually_ge_atTop i)).mono fun j hj ↦ (hy x j hj.2).trans (hj.1 hj.2)

/-- Present the germ ring as a quotient with evaluation maps on representatives.
For each finite family choose a common stage of compatibility before shrinking. -/
private theorem germ_presentation
    (hs : ∀ j, Function.Surjective (s j))
    (hc : ∀ i j (h : i ≤ j), (s j).comp (r h) = s i)
    (ht : ∀ i j m (h : i ≤ j) (l : j ≤ m), (r l).comp (r h) = r (h.trans l))
    (small : ∀ (i : ι) (n : ℕ) (x : Fin (n + 1) → A i), (∀ a, s i (x a) = 0) →
      ∃ (j : ι) (h : i ≤ j) (L : Type u) (_ : CommRing L) (J : Ideal L)
        (_ : IsAdicComplete J L) (f : L →+* A j) (y : Fin (n + 1) → J),
        ∀ a, f (y a) = r h (x a)) :
    ∃ (R : Type u) (_ : CommRing R) (v : ∀ j, R →+* A j) (w : A ⊥ →+* R)
      (p : (R ⧸ eventualKernel v) →+* C₀), Function.Surjective p ∧
      HenselianPair _ (RingHom.ker p) ∧
      ∀ j, (v j).comp w = r bot_le ∧ (s j).comp (v j) = p.comp (Ideal.Quotient.mk _) := by
  let R := representatives @r s
  let v (j) : R →+* A j := (Pi.evalRingHom A j).comp R.subtype
  let w : A ⊥ →+* R := (RingHom.pi fun j ↦ r (bot_le : ⊥ ≤ j)).codRestrict R fun x ↦
    ⟨fun j ↦ (RingHom.congr_fun (hc ⊥ j bot_le) x).trans
      (RingHom.congr_fun (hc ⊥ ⊥ bot_le) x).symm,
      Eventually.of_forall fun j m h ↦ RingHom.congr_fun (ht ⊥ j m bot_le h) x⟩
  let q := Ideal.Quotient.mk (eventualKernel v)
  let p := Ideal.Quotient.lift (eventualKernel v) ((s ⊥).comp (v ⊥)) (by
    intro x hx
    obtain ⟨j, hj⟩ := (show ∀ᶠ j in atTop, v j x = 0 from hx).exists
    exact (x.property.1 j).symm.trans ((congrArg (s j) hj).trans (map_zero _)))
  refine ⟨R, inferInstance, v, w, p, ?_, hensel_of_small _ ?_,
    fun j ↦ ⟨rfl, RingHom.ext fun x ↦ x.property.1 j⟩⟩
  · intro z
    obtain ⟨x, rfl⟩ := hs ⊥ z
    exact ⟨q (w x), RingHom.congr_fun (hc ⊥ ⊥ bot_le) x⟩
  intro n x
  choose z hz using fun a ↦ Ideal.Quotient.mk_surjective (x a).val
  obtain ⟨i, hi⟩ := (eventually_all.mpr fun a ↦ (z a).property.2).exists
  have hzero (a) : s i (v i (z a)) = 0 := ((z a).property.1 i).trans
    ((congrArg p (hz a)).trans (x a).property)
  obtain ⟨j, h, L, _, J, hJ, f, y, hy⟩ := small i n _ hzero
  obtain ⟨g, hg⟩ := stage_hom @r s hs hc ht v (fun _ _ ↦ rfl) j
  refine ⟨L, inferInstance, J, hJ, g.comp f, y, fun a ↦ Eq.trans ?_ (hz a)⟩
  rw [RingHom.comp_apply, hy]
  apply hg
  exact Eventually.of_forall fun m hk ↦ (RingHom.congr_fun (ht i j m h hk) _).trans
    (hi a m (h.trans hk))

end GermPresentation

section GermBands

private theorem band_presentation (n i : ℕ) :
    let A (j : ℕ) := C(P n, (B.U (i + j)).test.carrier)
    ∃ (R : Type u) (_ : CommRing R) (v : ∀ j, R →+* A j) (w : A ⊥ →+* R)
      (p : (R ⧸ eventualKernel v) →+* C(P n, S)), Function.Surjective p ∧
      HenselianPair _ (RingHom.ker p) ∧
      ∀ j, (v j).comp w = B.shrink n (Nat.le_add_right i j) ∧
        (B.closed n (i + j)).comp (v j) = p.comp (Ideal.Quotient.mk _) := by
  let A (j : ℕ) := C(P n, (B.U (i + j)).test.carrier)
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  refine germ_presentation (A := A) (fun {j l₁} h ↦ B.shrink n (Nat.add_le_add_left h i))
    (fun j ↦ B.closed n (i + j)) (fun j ↦ B.closed_surjective n (i + j)) ?_ ?_ ?_
  · intro j l₁ h
    ext x p
    exact congrArg (fun f : (B.U (i + j)).test ⟶ B.S.test ↦ f.toRingHom (x p))
      (B.compatible (Nat.add_le_add_left h i))
  · intro j l₁ l h g
    ext x p
    exact congrArg (fun f : (B.U (i + j)).test ⟶ (B.U (i + l)).test ↦
      f.toRingHom (x p)) (B.comp (Nat.add_le_add_left h i) (Nat.add_le_add_left g i))
  intro j d x hx
  obtain ⟨l₂, h, hy⟩ := B.shrink_errors n (i + j) 1 x hx
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right i j).trans h)
  choose y hm he using hy
  let W := (B.U (i + m))
  let t : W.test.plus := ⟨T.root W 0, W.test.mem_plus_of_isTopologicallyNilpotent
    (T.punctured W).isTopologicallyNilpotent⟩
  let z (a) : C(P n, W.test.plus) := ⟨fun p ↦ ⟨y a p, hm a p⟩,
    (y a).continuous.subtype_mk _⟩
  let f := RingHom.compLeftContinuous (P n) W.test.plus.subtype continuous_subtypeVal
  refine ⟨m, Nat.le_of_add_le_add_left h, _, _, _, complete_plus_functions W.test (P n) t
    (T.punctured W), f, fun a ↦ ⟨ContinuousMap.const _ t * z a,
      Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)⟩, fun a ↦ ContinuousMap.ext fun p ↦ ?_⟩
  exact ((congrArg (· * y a p) (pow_one (T.root W 0))).symm.trans (he a p).symm)

end GermBands

section SpreadObjects

open Algebra.TensorProduct Filter

variable {R C₀ G L : Type u} [CommRing R] [CommRing C₀] [CommRing G] [CommRing L]

/-- Transport the equivalence for a henselian quotient across the identification
of that quotient with the ring of the puncture. -/
private theorem germ_object (p : G →+* C₀) (hp : Function.Surjective p)
    (hh : HenselianPair _ (RingHom.ker p)) (Y : CommAlgCat.FiniteEtale.{u} C₀) :
    letI := p.toAlgebra
    ∃ Z : CommAlgCat.FiniteEtale.{u} G, Nonempty ((C₀ ⊗[G] Z.obj) ≃ₐ[C₀] Y.obj) := by
  let := p.toAlgebra
  let Q := G ⧸ RingHom.ker p
  let e := RingHom.quotientKerEquivOfSurjective hp
  let : Algebra Q C₀ := e.toRingHom.toAlgebra
  let : Algebra Q Y.obj := ((algebraMap C₀ Y.obj).comp e.toRingHom).toAlgebra
  have : IsScalarTower G Q C₀ := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Q C₀ Y.obj := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.Etale Q C₀ := RingHom.etale_algebraMap.mp (.of_bijective e.bijective)
  have : Algebra.Etale Q Y.obj := Algebra.Etale.comp Q C₀ _
  have : Module.Finite Q C₀ := Module.Finite.of_surjective (Algebra.ofId Q C₀).toLinearMap e.surjective
  have : Module.Finite Q Y.obj := Module.Finite.trans C₀ _
  let F₀ := CommAlgCat.FiniteEtale.baseChange.{u, u, u} G Q
  have : F₀.IsEquivalence := isEquivalence_baseChange_quotient G _ hh
  let W := CommAlgCat.FiniteEtale.of Q Y.obj
  let Z := F₀.objPreimage W
  let a : (Q ⊗[G] Z.obj) ≃ₐ[Q] Y.obj := CommAlgCat.algEquivOfIso
    ((CommAlgCat.finiteEtale Q).ι.mapIso (F₀.objObjPreimageIso W))
  let b : (C₀ ⊗[Q] Y.obj) ≃ₐ[C₀] Y.obj := AlgEquiv.extendScalarsOfSurjective
    (R := Q) e.surjective (AlgEquiv.ofBijective includeRight
      (includeRight_bijective (R := Q) (A := C₀) e.bijective)).symm
  exact ⟨Z, ⟨(cancelBaseChange G Q C₀ C₀ Z.obj).symm.trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl a).trans b)⟩⟩

variable {A : ℕ → Type u} [∀ j, CommRing (A j)] [Algebra R L]

/-- A relation in the quotient of representatives holds at all sufficiently late stages. -/
private theorem relation_eventually (v : ∀ j, R →+* A j) (x : L)
    (hx : x ∈ (eventualKernel v).map (algebraMap R L)) :
    ∀ᶠ j in atTop,
      letI := (v j).toAlgebra
      (1 ⊗ₜ[R] x : A j ⊗[R] L) = 0 := by
  let alg (j : ℕ) : Algebra R (A j) := (v j).toAlgebra
  let w (j) := (includeRight : L →ₐ[R] A j ⊗[R] L).toRingHom
  suffices (eventualKernel v).map (algebraMap R L) ≤ eventualKernel w from this hx
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  apply (show ∀ᶠ j in atTop, v j a = 0 from ha).mono
  intro j hj
  have he : algebraMap R (A j) a = 0 := hj
  exact (includeRight.commutes a).trans (by
    rw [IsScalarTower.algebraMap_apply R (A j) (A j ⊗[R] L), he, map_zero])

/-- The monic equations for a finite set of algebra generators over the germ
ring hold simultaneously at a sufficiently late stage. -/
private theorem finite_eventually (v : ∀ j, R →+* A j) [Algebra.FiniteType R L]
    [Module.Finite R ((R ⧸ eventualKernel v) ⊗[R] L)] :
    ∀ᶠ j in atTop,
      letI := (v j).toAlgebra
      Module.Finite (A j) (A j ⊗[R] L) := by
  let I := eventualKernel v
  let alg (j : ℕ) : Algebra R (A j) := (v j).toAlgebra
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := L)
  have hi (x : L) : ∀ᶠ j in atTop, IsIntegral (A j) (1 ⊗ₜ[R] x : A j ⊗[R] L) := by
    let g : L →ₐ[R] (R ⧸ I) ⊗[R] L := includeRight
    obtain ⟨p, hp, he⟩ := Algebra.IsIntegral.isIntegral (R := R) (g x)
    rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply] at he
    have hz := (quotIdealMapEquivQuotTensor L I).injective
      ((quotIdealMapEquivQuotTensor_mk L I _).trans (he.trans (map_zero _).symm))
    filter_upwards [relation_eventually v _ (Ideal.Quotient.eq_zero_iff_mem.mp hz)] with j hj
    exact IsIntegral.tower_top (R := R) ⟨p, hp,
      (Polynomial.aeval_algHom_apply (includeRight : L →ₐ[R] A j ⊗[R] L) x p).trans hj⟩
  filter_upwards [(eventually_all_finite s.finite_toSet).mpr fun x _ ↦ hi x] with j hj
  have hfin := Algebra.finite_adjoin_of_finite_of_isIntegral (R := A j)
    (s.finite_toSet.image (fun x ↦ (1 : A j) ⊗ₜ[R] x)) (by
      rintro _ ⟨x, hx, rfl⟩
      exact hj x hx)
  rw [adjoin_one_tmul_image_eq_top _ hs] at hfin
  exact Module.Finite.of_surjective (Subalgebra.val (⊤ : Subalgebra (A j) (A j ⊗[R] L))).toLinearMap
    (fun x ↦ ⟨⟨x, trivial⟩, rfl⟩)

/-- Lift an étale algebra along the quotient by eventually zero families.
At this point the algebra over representatives need only be étale. -/
private theorem etale_representatives (I : Ideal R)
    (Z : CommAlgCat.FiniteEtale.{u} (R ⧸ I)) :
    ∃ (L : Type u) (_ : CommRing L) (_ : Algebra R L), Algebra.Etale R L ∧
      Nonempty (((R ⧸ I) ⊗[R] L) ≃ₐ[R ⧸ I] Z.obj) := by
  let Q := R ⧸ I
  let : Algebra R Z.obj := ((algebraMap Q Z.obj).comp (Ideal.Quotient.mk I)).toAlgebra
  have : IsScalarTower R Q Z.obj := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨L, _, _, he, ψ, hψ, hk⟩ := etale_lift_along_surjection R Q Z.obj
    Ideal.Quotient.mk_surjective
  have hker : RingHom.ker ψ.toRingHom = I.map (algebraMap R L) :=
    hk.trans (congrArg (Ideal.map (algebraMap R L)) Ideal.mk_ker)
  have a : (L ⧸ I.map (algebraMap R L)) ≃ₐ[R] Z.obj :=
    hker ▸ Ideal.quotientKerAlgEquivOfSurjective hψ
  exact ⟨L, inferInstance, inferInstance, he,
    ⟨(quotIdealMapEquivQuotTensor L I).symm.trans
      (AlgEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective a)⟩⟩

private theorem spread_object (v : ∀ j, R →+* A j) (s : ∀ j, A j →+* C₀)
    (p : (R ⧸ eventualKernel v) →+* C₀) (hp : Function.Surjective p)
    (hh : HenselianPair _ (RingHom.ker p))
    (hs : ∀ j, (s j).comp (v j) = p.comp (Ideal.Quotient.mk _))
    (Y : CommAlgCat.FiniteEtale.{u} C₀) :
    ∃ (j : ℕ) (Z : CommAlgCat.FiniteEtale.{u} (A j)) (f : Z.obj →+* Y.obj),
      Pull (s j) Z Y f := by
  let I := eventualKernel v
  let Q := R ⧸ I
  let := p.toAlgebra
  let := (p.comp (Ideal.Quotient.mk I)).toAlgebra
  have : IsScalarTower R Q C₀ := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨Z, ⟨e⟩⟩ := germ_object p hp hh Y
  obtain ⟨L, _, _, hL, ⟨a⟩⟩ := etale_representatives I Z
  have : Module.Finite R Q := Module.Finite.of_surjective (Algebra.linearMap R Q)
    Ideal.Quotient.mk_surjective
  let : Algebra R Z.obj := ((algebraMap Q Z.obj).comp (Ideal.Quotient.mk I)).toAlgebra
  have : IsScalarTower R Q Z.obj := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite R Z.obj := Module.Finite.trans Q _
  have : Module.Finite R (Q ⊗[R] L) :=
    Module.Finite.of_surjective (a.symm.toLinearEquiv.toLinearMap.restrictScalars R) a.symm.surjective
  obtain ⟨j, hj⟩ := (finite_eventually (L := L) v).exists
  let := (v j).toAlgebra
  let := (s j).toAlgebra
  have : IsScalarTower R (A j) C₀ := .of_algebraMap_eq fun x ↦ (RingHom.congr_fun (hs j) x).symm
  let W := CommAlgCat.FiniteEtale.of (A j) (A j ⊗[R] L)
  let b : (C₀ ⊗[A j] W.obj) ≃ₐ[C₀] Y.obj := (cancelBaseChange R (A j) C₀ C₀ L).trans
    ((cancelBaseChange R Q C₀ C₀ L).symm.trans
      ((Algebra.TensorProduct.congr AlgEquiv.refl a).trans e))
  exact ⟨j, W, b.toRingHom.comp includeRight.toRingHom, b, fun _ ↦ rfl⟩

end SpreadObjects

/-- Paper: Complete IV.1.6.4, pp. 393–394. A finite étale algebra on the
closed puncture times a finite power of Γ descends to a neighbourhood.
The henselian calculation gives the limit assertion used in (IV.1.6.3.5). -/
theorem descend_object (n : ℕ) (Y : CommAlgCat.FiniteEtale.{u} C(P n, S)) :
    ∃ (i : ℕ) (Y' : CommAlgCat.FiniteEtale.{u} C(P n, (B.U i).test.carrier)) (f : Y'.obj →+* Y.obj),
      Pull (B.closed n i) Y' Y f := by
  obtain ⟨R, _, v, _, p, hp, hh, hv⟩ := B.band_presentation n 0
  obtain ⟨j, Z, f, hf⟩ := spread_object v (fun j ↦ B.closed n (0 + j)) p hp hh
    (fun j ↦ (hv j).2) Y
  exact ⟨0 + j, Z, f, hf⟩

section SpreadMaps

open Algebra.TensorProduct Filter

variable {A R G C₀ Y Z : Type u} [CommRing A] [CommRing R] [CommRing G] [CommRing C₀]
    [CommRing Y] [CommRing Z] [Algebra A R] [Algebra A G] [Algebra A C₀] [Algebra A Y]
    [Algebra A Z]

private theorem tensor_kernel (q : R →ₐ[A] G) (hq : Function.Surjective q) (Z : Type u)
    [CommRing Z] [Algebra A Z] :
    RingHom.ker (Algebra.TensorProduct.map q (AlgHom.id A Z)).toRingHom =
      (RingHom.ker q.toRingHom).map (algebraMap R (R ⊗[A] Z)) := by
  let f := Algebra.TensorProduct.map q (AlgHom.id A Z)
  let I := (RingHom.ker q.toRingHom).map (algebraMap R (R ⊗[A] Z))
  let g := Ideal.Quotient.mkₐ A I
  have h : RingHom.ker q.toRingHom ≤ RingHom.ker (g.comp includeLeft).toRingHom :=
    fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
  let d := AlgHom.liftOfSurjective q hq (g.comp includeLeft) h
  let u := Algebra.TensorProduct.lift d (g.comp includeRight) (fun _ _ ↦ Commute.all _ _)
  have he : u.comp f = g := by
    apply Algebra.TensorProduct.ext'
    intro a z
    simp only [u, f, d, AlgHom.comp_apply, map_tmul, AlgHom.id_apply, lift_tmul,
      AlgHom.liftOfSurjective_apply, ← map_mul, includeLeft_apply, includeRight_apply,
      tmul_mul_tmul, mul_one, one_mul]
  refine le_antisymm (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    (Ideal.map_le_iff_le_comap.mpr ?_)
  · exact (AlgHom.congr_fun he x).symm.trans ((congrArg u hx).trans (map_zero u))
  · intro x hx
    have hz : q x = 0 := hx
    exact (map_tmul q (AlgHom.id A Z) x 1).trans (by rw [hz, TensorProduct.zero_tmul])

private theorem lift_etale_map [Algebra.Etale A Y] (q : R →ₐ[A] G)
    (hq : Function.Surjective q) (hh : HenselianPair R (RingHom.ker q.toRingHom))
    (f : Y →ₐ[A] G) : ∃ g : Y →ₐ[A] R, q.comp g = f := by
  let I := RingHom.ker q.toRingHom
  let e := Ideal.quotientKerAlgEquivOfSurjective hq
  let a := e.symm.toAlgHom.comp f
  let b := AlgHom.liftEquiv A R Y (R ⧸ I) a
  have hl := ((henselianPair_tfae_exists.{u, u} R I).out 1 2).mp hh
  obtain ⟨t, ht⟩ := hl (R ⊗[A] Y) b
  let g := (t.restrictScalars A).comp includeRight
  refine ⟨g, AlgHom.ext fun y ↦ ?_⟩
  have he : Ideal.Quotient.mk I (g y) = a y :=
    (AlgHom.congr_fun ht (1 ⊗ₜ[A] y)).trans
      (AlgHom.congr_fun ((AlgHom.liftEquiv A R Y (R ⧸ I)).symm_apply_apply a) y)
  exact (Ideal.quotientKerAlgEquivOfSurjective_mk hq _).symm.trans
    ((congrArg e he).trans (e.apply_symm_apply (f y)))

/-- Lift the images of polynomial generators to representatives, then choose
one stage where all generators of the relation ideal vanish. -/
private theorem spread_relations {L : ℕ → Type u} [∀ j, CommRing (L j)] [∀ j, Algebra A (L j)]
    [Algebra.FinitePresentation A Y] (q : R →ₐ[A] G) (hq : Function.Surjective q)
    (v : ∀ j, R →ₐ[A] L j) (s : ∀ j, L j →ₐ[A] C₀) (p : G →ₐ[A] C₀)
    (hv : ∀ x, q x = 0 → ∀ᶠ j in atTop, v j x = 0)
    (hs : ∀ j, (s j).comp (v j) = p.comp q)
    (f : Y →ₐ[A] G) : ∃ j, ∃ g : Y →ₐ[A] L j, (s j).comp g = p.comp f := by
  obtain ⟨n, a, ha, t, ht⟩ := Algebra.FinitePresentation.out (R := A) (A := Y)
  choose z hz using fun i ↦ hq (f (a (MvPolynomial.X i)))
  let b : MvPolynomial (Fin n) A →ₐ[A] R := MvPolynomial.aeval z
  have he : q.comp b = f.comp a := MvPolynomial.algHom_ext fun i ↦ by
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact hz i
  have hzero (x) (hx : x ∈ (t : Set _)) : q (b x) = 0 := by
    have hax : x ∈ RingHom.ker a.toRingHom := ht ▸ (Ideal.subset_span hx : x ∈ Ideal.span (t : Set _))
    exact (AlgHom.congr_fun he x).trans ((congrArg f (show a x = 0 from hax)).trans (map_zero _))
  obtain ⟨j, hj⟩ := ((eventually_all_finite t.finite_toSet).mpr
    fun x hx ↦ hv (b x) (hzero x hx)).exists
  have hk : RingHom.ker a.toRingHom ≤ RingHom.ker ((v j).comp b).toRingHom := by
    rw [← ht]
    exact Ideal.span_le.mpr fun x hx ↦ hj x hx
  refine ⟨j, AlgHom.liftOfSurjective a ha _ hk, AlgHom.ext fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := ha y
  rw [AlgHom.comp_apply, AlgHom.liftOfSurjective_apply]
  exact (AlgHom.congr_fun (hs j) (b x)).trans (congrArg p (AlgHom.congr_fun he x))

/-- Tensoring with the finite target algebra preserves the henselian pair.
Lift the map over the germs and use finite presentation of its source. -/
private theorem spread_tensor_map {L : ℕ → Type u} [∀ j, CommRing (L j)] [∀ j, Algebra A (L j)]
    [Algebra.Etale A Y] [Module.Finite A Z]
    (q : R →ₐ[A] G) (hq : Function.Surjective q)
    (v : ∀ j, R →ₐ[A] L j) (s : ∀ j, L j →ₐ[A] C₀) (p : G →ₐ[A] C₀)
    (hp : Function.Surjective p) (hh : HenselianPair G (RingHom.ker p.toRingHom))
    (hv : ∀ x, q x = 0 → ∀ᶠ j in atTop, v j x = 0)
    (hs : ∀ j, (s j).comp (v j) = p.comp q)
    (f : Y →ₐ[A] C₀ ⊗[A] Z) :
    ∃ j, ∃ g : Y →ₐ[A] L j ⊗[A] Z,
      (Algebra.TensorProduct.map (s j) (AlgHom.id A Z)).comp g = f := by
  let t := AlgHom.id A Z
  let w (j) := Algebra.TensorProduct.map (v j) t
  have h₁ : HenselianPair (G ⊗[A] Z) (RingHom.ker (Algebra.TensorProduct.map p t).toRingHom) := by
    rw [tensor_kernel p hp Z]
    exact henselianPair_map_of_isIntegral _ hh
  obtain ⟨g, hg⟩ := lift_etale_map _ (map_surjective p t hp Function.surjective_id) h₁ f
  have h₂ : RingHom.ker (Algebra.TensorProduct.map q t).toRingHom ≤
      eventualKernel (fun j ↦ (w j).toRingHom) := by
    rw [tensor_kernel q hq Z, Ideal.map_le_iff_le_comap]
    intro x hx
    exact (hv x hx).mono fun j hj ↦ (map_tmul (v j) t x 1).trans
      (by rw [hj, TensorProduct.zero_tmul])
  have h₃ (j) : (Algebra.TensorProduct.map (s j) t).comp (w j) =
      (Algebra.TensorProduct.map p t).comp (Algebra.TensorProduct.map q t) := by
    dsimp only [w]
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp, hs]
  rw [← hg]
  exact spread_relations _ (map_surjective q t hq Function.surjective_id) w _ _
    (fun _ hx ↦ h₂ hx) h₃ g

end SpreadMaps

section CompatibleModels

open Algebra.TensorProduct

variable {A L C₀ : Type u} [CommRing A] [CommRing L] [CommRing C₀] [Algebra A C₀]

private theorem restrict_model [Algebra A L] (s : L →ₐ[A] C₀) (Y : CommAlgCat.FiniteEtale.{u} A)
    (Y₀ : CommAlgCat.FiniteEtale.{u} C₀) (e : C₀ ⊗[A] Y.obj ≃ₐ[C₀] Y₀.obj) :
    Pull s.toRingHom (CommAlgCat.FiniteEtale.of L (L ⊗[A] Y.obj)) Y₀
      (e.toRingHom.comp (Algebra.TensorProduct.map s (AlgHom.id A Y.obj)).toRingHom) := by
  let := s.toRingHom.toAlgebra
  have : IsScalarTower A L C₀ := .of_algebraMap_eq fun x ↦ (s.commutes x).symm
  refine ⟨(cancelBaseChange A L C₀ C₀ Y.obj).trans e, fun z ↦ ?_⟩
  suffices cancelBaseChange A L C₀ C₀ Y.obj (1 ⊗ₜ[L] z) =
      Algebra.TensorProduct.map s (AlgHom.id A Y.obj) z from congrArg e this
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  | tmul x y =>
    rw [cancelBaseChange_tmul, map_tmul, Algebra.smul_def, mul_one]
    rfl

private theorem pull_canonical (t : A →+* L)
    (Y : CommAlgCat.FiniteEtale.{u} A) :
    letI := t.toAlgebra
    Pull t Y (CommAlgCat.FiniteEtale.of L (L ⊗[A] Y.obj))
      (includeRight : Y.obj →ₐ[A] L ⊗[A] Y.obj).toRingHom := by
  let := t.toAlgebra
  exact ⟨AlgEquiv.refl, fun _ ↦ rfl⟩

/-- Extend a stage map by scalars and identify the two restrictions with the
specified models. Compatibility on pure tensors gives the full square. -/
private theorem compatible_map (t : A →+* L) :
    letI := t.toAlgebra
    ∀ (s : L →ₐ[A] C₀)
    (Y Z : CommAlgCat.FiniteEtale.{u} A) (Y₀ Z₀ : CommAlgCat.FiniteEtale.{u} C₀)
    (a : Y.obj →+* Y₀.obj) (b : Z.obj →+* Z₀.obj)
    (e : C₀ ⊗[A] Y.obj ≃ₐ[C₀] Y₀.obj) (d : C₀ ⊗[A] Z.obj ≃ₐ[C₀] Z₀.obj)
    (_he : ∀ y, e (1 ⊗ₜ[A] y) = a y) (_hd : ∀ z, d (1 ⊗ₜ[A] z) = b z)
    (f : Y₀.obj →ₐ[C₀] Z₀.obj) (g : Y.obj →ₐ[A] L ⊗[A] Z.obj)
    (_hg : ∀ y, d (Algebra.TensorProduct.map s (AlgHom.id A Z.obj) (g y)) = f (a y)),
    ∃ (Y' Z' : CommAlgCat.FiniteEtale.{u} L)
      (a' : Y.obj →+* Y'.obj) (b' : Z.obj →+* Z'.obj)
      (α : Y'.obj →+* Y₀.obj) (β : Z'.obj →+* Z₀.obj) (f' : Y'.obj →ₐ[L] Z'.obj),
      Pull (algebraMap A L) Y Y' a' ∧ Pull (algebraMap A L) Z Z' b' ∧
      Pull s.toRingHom Y' Y₀ α ∧ Pull s.toRingHom Z' Z₀ β ∧
      α.comp a' = a ∧ β.comp b' = b ∧ β.comp f'.toRingHom = f.toRingHom.comp α := by
  let := t.toAlgebra
  intro s Y Z Y₀ Z₀ a b e d he hd f g hg
  let g' := AlgHom.liftEquiv A L Y.obj (L ⊗[A] Z.obj) g
  refine ⟨CommAlgCat.FiniteEtale.of L (L ⊗[A] Y.obj), CommAlgCat.FiniteEtale.of L (L ⊗[A] Z.obj),
    includeRight.toRingHom, includeRight.toRingHom, _, _, g',
    pull_canonical t Y, pull_canonical t Z,
    restrict_model s Y Y₀ e, restrict_model s Z Z₀ d,
    RingHom.ext fun y ↦ ?_, RingHom.ext fun z ↦ ?_, RingHom.ext fun x ↦ ?_⟩
  · exact (congrArg e ((map_tmul s (AlgHom.id A Y.obj) 1 y).trans
      (congrArg (fun l ↦ l ⊗ₜ[A] y) (map_one s)))).trans (he y)
  · exact (congrArg d ((map_tmul s (AlgHom.id A Z.obj) 1 z).trans
      (congrArg (fun l ↦ l ⊗ₜ[A] z) (map_one s)))).trans (hd z)
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul l y =>
    suffices d (Algebra.TensorProduct.map s (AlgHom.id A Z.obj) (g' (l ⊗ₜ[A] y))) =
        f (e (Algebra.TensorProduct.map s (AlgHom.id A Y.obj) (l ⊗ₜ[A] y))) from this
    have hm : algebraMap L (L ⊗[A] Z.obj) l = l ⊗ₜ[A] 1 := rfl
    have ht : s l ⊗ₜ[A] y = algebraMap C₀ (C₀ ⊗[A] Y.obj) (s l) * (1 ⊗ₜ[A] y) := by
      rw [show algebraMap C₀ (C₀ ⊗[A] Y.obj) (s l) = s l ⊗ₜ[A] 1 from rfl,
        tmul_mul_tmul, mul_one, one_mul]
    have h₁ : s l ⊗ₜ[A] (1 : Z.obj) = algebraMap C₀ (C₀ ⊗[A] Z.obj) (s l) := rfl
    dsimp only [g']
    rw [AlgHom.liftEquiv_tmul, Algebra.smul_def, map_mul, hm, map_tmul, map_tmul,
      AlgHom.id_apply, AlgHom.id_apply, h₁, map_mul, d.commutes, hg, ht, map_mul,
      e.commutes, he, map_mul, f.commutes]

end CompatibleModels

section StageMap

open Algebra.TensorProduct

private theorem stage_map {A C₀ R : Type u} [CommRing A] [CommRing C₀] [CommRing R]
    {L : ℕ → Type u} [∀ j, CommRing (L j)] (r : A →+* C₀) (t : ∀ j, A →+* L j)
    (s : ∀ j, L j →+* C₀) (ht : ∀ j, (s j).comp (t j) = r)
    (v : ∀ j, R →+* L j) (w : A →+* R) (p : (R ⧸ eventualKernel v) →+* C₀)
    (hp : Function.Surjective p) (hh : HenselianPair _ (RingHom.ker p))
    (hv : ∀ j, (v j).comp w = t j ∧ (s j).comp (v j) = p.comp (Ideal.Quotient.mk _))
    (Y Z : CommAlgCat.FiniteEtale.{u} A) (Y₀ Z₀ : CommAlgCat.FiniteEtale.{u} C₀)
    (a : Y.obj →+* Y₀.obj) (b : Z.obj →+* Z₀.obj)
    (ha : Pull r Y Y₀ a) (hb : Pull r Z Z₀ b) (f : Y₀.obj →ₐ[C₀] Z₀.obj) :
    ∃ (j : ℕ) (Y' Z' : CommAlgCat.FiniteEtale.{u} (L j))
      (a' : Y.obj →+* Y'.obj) (b' : Z.obj →+* Z'.obj)
      (α : Y'.obj →+* Y₀.obj) (β : Z'.obj →+* Z₀.obj) (f' : Y'.obj →ₐ[L j] Z'.obj),
      Pull (t j) Y Y' a' ∧ Pull (t j) Z Z' b' ∧
      Pull (s j) Y' Y₀ α ∧ Pull (s j) Z' Z₀ β ∧
      α.comp a' = a ∧ β.comp b' = b ∧ β.comp f'.toRingHom = f.toRingHom.comp α := by
  let := r.toAlgebra
  let := w.toAlgebra
  let alg (j) := (t j).toAlgebra
  let I := eventualKernel v
  let q := Ideal.Quotient.mkₐ A I
  let s' (j) : L j →ₐ[A] C₀ := { s j with commutes' := RingHom.congr_fun (ht j) }
  let v' (j) : R →ₐ[A] L j := { v j with commutes' := RingHom.congr_fun (hv j).1 }
  have hw : (p.comp (Ideal.Quotient.mk I)).comp w = r := by
    rw [← (hv 0).2, RingHom.comp_assoc, (hv 0).1, ht]
  let p' : (R ⧸ I) →ₐ[A] C₀ := { p with commutes' := RingHom.congr_fun hw }
  obtain ⟨e, he⟩ := ha
  obtain ⟨d, hd⟩ := hb
  let u := ((d.symm.toAlgHom.comp (f.comp e.toAlgHom)).restrictScalars A).comp includeRight
  obtain ⟨j, g, hg⟩ := spread_tensor_map q (Ideal.Quotient.mkₐ_surjective A I) v' s' p' hp hh
    (fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp hx)
    (fun j ↦ AlgHom.ext (RingHom.congr_fun (hv j).2)) u
  refine ⟨j, compatible_map (t j) (s' j) Y Z Y₀ Z₀ a b e d he hd f g (fun y ↦ ?_)⟩
  exact (congrArg d (AlgHom.congr_fun hg y)).trans
    ((d.apply_symm_apply (f (e (1 ⊗ₜ[A] y)))).trans (congrArg f (he y)))

end StageMap

/-- Paper: Complete IV.1.6.4, pp. 393–394. A morphism of restrictions descends
after shrinking, compatibly with both prescribed models. -/
theorem descend_map (n : ℕ) (i : ℕ)
    (Y Z : CommAlgCat.FiniteEtale.{u} C(P n, (B.U i).test.carrier))
    (Y₀ Z₀ : CommAlgCat.FiniteEtale.{u} C(P n, S))
    (a : Y.obj →+* Y₀.obj) (b : Z.obj →+* Z₀.obj)
    (ha : Pull (B.closed n i) Y Y₀ a) (hb : Pull (B.closed n i) Z Z₀ b)
    (f : Y₀.obj →ₐ[C(P n, S)] Z₀.obj) :
    ∃ (j : ℕ) (h : i ≤ j) (Y' Z' : CommAlgCat.FiniteEtale.{u} C(P n, (B.U j).test.carrier))
      (a' : Y.obj →+* Y'.obj) (b' : Z.obj →+* Z'.obj)
      (α : Y'.obj →+* Y₀.obj) (β : Z'.obj →+* Z₀.obj)
      (f' : Y'.obj →ₐ[C(P n, (B.U j).test.carrier)] Z'.obj),
      Pull (B.shrink n h) Y Y' a' ∧ Pull (B.shrink n h) Z Z' b' ∧
      Pull (B.closed n j) Y' Y₀ α ∧ Pull (B.closed n j) Z' Z₀ β ∧
      α.comp a' = a ∧ β.comp b' = b ∧ β.comp f'.toRingHom = f.toRingHom.comp α := by
  obtain ⟨R, _, v, w, p, hp, hh, hv⟩ := B.band_presentation n i
  have ht (j : ℕ) : (B.closed n (i + j)).comp (B.shrink n (Nat.le_add_right i j)) =
      B.closed n i := by
    ext x z
    exact congrArg (fun u : (B.U i).test ⟶ B.S.test ↦ u.toRingHom (x z))
      (B.compatible (Nat.le_add_right i j))
  obtain ⟨j, hj⟩ := stage_map (B.closed n i) (fun j ↦ B.shrink n (Nat.le_add_right i j))
    (fun j ↦ B.closed n (i + j)) ht v w p hp hh hv Y Z Y₀ Z₀ a b ha hb f
  exact ⟨i + j, Nat.le_add_right i j, hj⟩

end Neighbourhoods

end Masullo.PartIV.Chapter1.LocalCompletion.GeometricBand
