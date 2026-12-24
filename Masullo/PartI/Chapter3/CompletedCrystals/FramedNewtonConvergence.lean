module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedNewtonLevels
public import Masullo.PartI.Chapter3.Relative.CompletedDiagonalWave360Exact
public import Mathlib.Algebra.Module.Projective
import Masullo.PartI.Chapter3.CompletedCrystals.FramedNewtonConvergence_Imports

/-! Newton series on the framed diagonal (Complete, pp. 93–94).
We use the ordinary quotient by hˢ and its canonical identification with the
inner inverse limit. Partial sums are tested in the actual two-precision rings. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Frame
open CategoryTheory Limits Opposite Masullo.Complete.Crystals
open scoped Simplicial TensorProduct

local notation "D(" F "," a "," s "," r ")" => diagonalRing F (a, op s, op r)
local notation "Aₛ(" F "," s ")" => truncation F s
local notation "Iₐ(" F "," a ")" => Fin (SimplexCategory.len a) → Fin (Frame.dim F) → ℕ
local notation "K(" F "," a ")" =>
  Functor.obj Functor.curry (Functor.obj (Functor.obj Functor.curry (diagonalDiagram F)) a)

variable (F : Frame) (a : SimplexCategory) (s r : ℕ+)

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The ordinary quotient Dₓᵃ / hˢ Dₓᵃ. -/
@[expose] def Qx : CommRingCat :=
  CommRingCat.of (F.completedDiagonal.obj a ⧸ (Ideal.span {F.completedDiagonalParameter a}) ^ s.val)

/-- Reduction of a completed section modulo hˢ. -/
def toQx : F.completedDiagonal.obj a →+* F.Qx a s :=
  Ideal.Quotient.mk _

theorem toQx_apply (x : F.completedDiagonal.obj a) :
    F.toQx a s x = Ideal.Quotient.mk
      ((Ideal.span {F.completedDiagonalParameter a}) ^ s.val) x := by rfl

theorem toQx_surjective : Function.Surjective (F.toQx a s) :=
  Ideal.Quotient.mk_surjective

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Projection to factorial precision r
via the canonical isomorphism of the quotient with the inner limit. -/
def ρ : F.Qx a s →+* D(F,a,s,r) :=
  (limit.π (K(F,a).obj (op s)) (op r)).hom.comp
    (F.completedDiagonal_quotient a s).exists.choose.toRingHom

theorem ρ_toQx (x : F.completedDiagonal.obj a) :
    F.ρ a s r (F.toQx a s x) = F.completedProj a s r x := by
  have h := RingHom.congr_fun (F.completedDiagonal_quotient a s).exists.choose_spec x
  rw [completedProj_def]
  exact congrArg (limit.π (K(F,a).obj (op s)) (op r))
    (h.trans (RingHom.congr_fun (F.completedPrecisionProjection_def a s) x))

theorem ρ_ext {x y : F.Qx a s} (h : ∀ r, F.ρ a s r x = F.ρ a s r y) : x = y := by
  apply (F.completedDiagonal_quotient a s).exists.choose.injective
  refine Concrete.limit_ext (K(F,a).obj (op s)) _ _ ?_
  rintro ⟨r⟩
  exact h r

theorem ρ_transition {r r' : ℕ+} (hr : r' ≤ r) (x : F.Qx a s) :
    F.levelTransition a (le_refl s) hr (F.ρ a s r x) = F.ρ a s r' x := by
  obtain ⟨z, rfl⟩ := F.toQx_surjective a s x
  rw [ρ_toQx, ρ_toQx]
  exact F.completedProj_transition a (le_refl s) hr z

section Limits

private theorem limitElement {ι : Type} [Category ι] (B : ι ⥤ CommRingCat.{0})
    (z : ∀ i, B.obj i) (hz : ∀ {i j} (f : i ⟶ j), B.map f (z i) = z j) :
    ∃ x : (limit B : CommRingCat), ∀ i, (limit.π B i) x = z i := by
  let h := isLimitOfPreserves (forget CommRingCat) (limit.isLimit B)
  let w : (B ⋙ forget CommRingCat).sections := ⟨z, fun f => hz f⟩
  exact ⟨(Types.isLimitEquivSections h).symm w, Types.isLimitEquivSections_symm_apply h w⟩

/-- Compatible residues at fixed h-precision give a section modulo hˢ. -/
theorem exists_of_ρ (z : ∀ r, D(F,a,s,r))
    (hz : ∀ {r r' : ℕ+} (hr : r' ≤ r), F.levelTransition a (le_refl s) hr (z r) = z r') :
    ∃ x : F.Qx a s, ∀ r, F.ρ a s r x = z r := by
  obtain ⟨y, hy⟩ := limitElement (K(F,a).obj (op s)) (fun r => z r.unop)
    (fun f => hz (leOfHom f.unop))
  let e := (F.completedDiagonal_quotient a s).exists.choose
  refine ⟨e.symm y, fun r => ?_⟩
  exact (congrArg (limit.π (K(F,a).obj (op s)) (op r))
    (e.apply_symm_apply y)).trans (hy (op r))

/-- The two precision projections jointly realize every compatible family. -/
theorem exists_of_completedProj (z : ∀ s r, D(F,a,s,r))
    (hz : ∀ {s s' r r' : ℕ+} (hs : s' ≤ s) (hr : r' ≤ r),
      F.levelTransition a hs hr (z s r) = z s' r') :
    ∃ x : F.completedDiagonal.obj a, ∀ s r, F.completedProj a s r x = z s r := by
  let B := K(F,a)
  have hs (s : (ℕ+)ᵒᵖ) : ∃ x : (limit (B.obj s) : CommRingCat),
      ∀ r : (ℕ+)ᵒᵖ, (limit.π (B.obj s) r) x = z s.unop r.unop :=
    limitElement (B.obj s) _ (fun f => hz (le_refl s.unop) (leOfHom f.unop))
  choose x hx using hs
  have hcompat {s t : (ℕ+)ᵒᵖ} (f : s ⟶ t) : (B ⋙ lim).map f (x s) = x t := by
    apply Concrete.limit_ext (B.obj t)
    intro r
    refine (CategoryTheory.congr_fun (limMap_π (B.map f) r) (x s)).trans ?_
    rw [CommRingCat.comp_apply, hx]
    exact (hz (leOfHom f.unop) (le_refl r.unop)).trans (hx t r).symm
  obtain ⟨w, hw⟩ := limitElement (B ⋙ lim) x (fun f => hcompat f)
  refine ⟨w, fun s r => ?_⟩
  rw [completedProj_def]
  exact (congrArg (limit.π (B.obj (op s)) (op r)) (hw (op s))).trans (hx _ _)

end Limits

/-- Paper: Complete Equation (I.3.4.2.2), p. 93. The product of normalized
Newton elements over all additional positions, in the completed ring. -/
def Gamma (ν : Iₐ(F,a)) : F.completedDiagonal.obj a :=
  (F.exists_of_completedProj a (fun s r => F.gammaLevel a s r ν)
    (fun hs hr => F.gammaLevel_transition a hs hr ν)).choose

theorem gamma_proj (ν : Iₐ(F,a)) :
    F.completedProj a s r (F.Gamma a ν) = F.gammaLevel a s r ν :=
  (F.exists_of_completedProj a (fun s r => F.gammaLevel a s r ν)
    (fun hs hr => F.gammaLevel_transition a hs hr ν)).choose_spec s r

theorem gamma_zero : F.Gamma a (fun _ _ => 0) = 1 := by
  apply F.completed_ext
  intro s r
  rw [gamma_proj, gammaLevel_zero, map_one]

/-- The Newton element at fixed h-precision. -/
def gammaQ (ν : Iₐ(F,a)) : F.Qx a s := F.toQx a s (F.Gamma a ν)

theorem toQx_Gamma (ν : Iₐ(F,a)) :
    F.toQx a s (F.Gamma a ν) = F.gammaQ a s ν := by rfl

theorem ρ_gammaQ (ν : Iₐ(F,a)) :
    F.ρ a s r (F.gammaQ a s ν) = F.gammaLevel a s r ν := by
  rw [gammaQ, ρ_toQx, gamma_proj]

theorem truncTransition_self (t : Aₛ(F,s)) : F.truncTransition (le_refl s) t = t := by
  obtain ⟨p, rfl⟩ := F.truncPoly_surjective s t
  exact F.truncTransition_poly (le_refl s) p

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Unordered partial sums eventually
agree with the prescribed section in each finite quotient. -/
@[expose] def Sums {F : Frame} {a : SimplexCategory} {s : ℕ+} (x : F.Qx a s)
    (c : Iₐ(F,a) → Aₛ(F,s)) : Prop :=
  ∀ r, ∃ L : Finset (Iₐ(F,a)), ∀ K, L ⊆ K →
    ∑ ν ∈ K, F.p₀ a s r (c ν) * F.gammaLevel a s r ν = F.ρ a s r x

section Coordinates

private theorem partialCoord (c : Iₐ(F,a) → Aₛ(F,s)) (K : Finset (Iₐ(F,a))) (ν : Iₐ(F,a)) :
    F.newtonLevel a s r (∑ μ ∈ K, F.p₀ a s r (c μ) * F.gammaLevel a s r μ) ν =
      if ν ∈ K then Ideal.Quotient.mk _ (c ν) else 0 := by
  rw [map_sum, DFinsupp.finsetSum_apply]
  simp only [newtonLevel_term]
  split
  next h =>
    rw [Finset.sum_eq_single_of_mem ν h (fun μ _ hμ => DFinsupp.single_eq_of_ne hμ.symm),
      DFinsupp.single_eq_same]
  next h =>
    exact Finset.sum_eq_zero fun μ hm => DFinsupp.single_eq_of_ne (by rintro rfl; exact h hm)

/-- Testing a sum on one coefficient is legitimate even when restriction is unknown.
Conversely the finite support of each residue supplies the required finite set. -/
theorem sums_iff (x : F.Qx a s) (c : Iₐ(F,a) → Aₛ(F,s)) :
    Sums x c ↔ ∀ r ν, F.newtonLevel a s r (F.ρ a s r x) ν =
      Ideal.Quotient.mk _ (c ν) := by
  classical
  constructor
  · intro h r ν
    obtain ⟨L, hL⟩ := h r
    rw [← hL (insert ν L) (Finset.subset_insert _ _), partialCoord,
      ite_eq_left (Finset.mem_insert_self _ _)]
  · intro h r
    refine ⟨(F.newtonLevel a s r (F.ρ a s r x)).support, fun K hK => ?_⟩
    apply (F.newtonLevel a s r).injective
    apply DFinsupp.ext
    intro ν
    rw [partialCoord]
    split
    · exact (h r ν).symm
    next hn => exact (DFinsupp.notMem_support_iff.mp (mt (@hK ν) hn)).symm

private theorem stable_injective (ν : Iₐ(F,a)) (hr : wt ν + s.val ≤ r.val) :
    Function.Injective (Ideal.Quotient.mk (F.coeffIdeal a s r ν)) := by
  intro x y h
  rw [Ideal.Quotient.eq, coeffIdeal_eq_bot F a s r ν hr, Ideal.mem_bot, sub_eq_zero] at h
  exact h

private theorem coord_reduce (x : F.Qx a s) (ν : Iₐ(F,a)) {m n : ℕ+} (hm : m ≤ n)
    (t : Aₛ(F,s)) (ht : F.newtonLevel a s n (F.ρ a s n x) ν = Ideal.Quotient.mk _ t) :
    F.newtonLevel a s m (F.ρ a s m x) ν = Ideal.Quotient.mk _ t := by
  rw [← ρ_transition F a s hm, newtonLevel_transition, ht, coeffTransition_mk,
    truncTransition_self]

private theorem stableCoord (x : F.Qx a s) (ν : Iₐ(F,a)) :
    ∃! t : Aₛ(F,s), ∀ r, F.newtonLevel a s r (F.ρ a s r x) ν =
      Ideal.Quotient.mk _ t := by
  let n : ℕ+ := ⟨wt ν + s.val, Nat.add_pos_right _ s.pos⟩
  have inj := F.stable_injective a s n ν le_rfl
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (F.newtonLevel a s n (F.ρ a s n x) ν)
  refine ⟨t, fun r => ?_, fun u hu => inj ((hu n).symm.trans ht.symm)⟩
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective
    (F.newtonLevel a s (max n r) (F.ρ a s (max n r) x) ν)
  have he := F.coord_reduce a s x ν (le_max_left n r) u hu.symm
  have hut : u = t := inj (he.symm.trans ht.symm)
  rw [← hut]
  exact F.coord_reduce a s x ν (le_max_right n r) u hu.symm

end Coordinates

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Every section has a unique
expansion, with uniqueness among *all* coefficient families. -/
theorem expansion (x : F.Qx a s) : ∃! c, Sums x c := by
  let c := fun ν => (F.stableCoord a s x ν).exists.choose
  have hc (ν : Iₐ(F,a)) := (F.stableCoord a s x ν).exists.choose_spec
  refine ⟨c, (F.sums_iff a s x c).mpr (fun r ν => hc ν r), fun b hb => ?_⟩
  exact funext fun ν => (F.stableCoord a s x ν).unique
    (fun r => (F.sums_iff a s x b).mp hb r ν) (hc ν)

/-- Coefficient extraction at fixed parameter precision. -/
def newtonCoeff (x : F.Qx a s) : Iₐ(F,a) → Aₛ(F,s) :=
  (F.expansion a s x).exists.choose

theorem sums_newtonCoeff (x : F.Qx a s) : Sums x (F.newtonCoeff a s x) :=
  (F.expansion a s x).exists.choose_spec

theorem sums_unique (c : Iₐ(F,a) → Aₛ(F,s)) {x y : F.Qx a s}
    (hx : Sums x c) (hy : Sums y c) : x = y := by
  apply F.ρ_ext a s
  intro r
  apply (F.newtonLevel a s r).injective
  exact DFinsupp.ext fun ν => ((F.sums_iff a s x c).mp hx r ν).trans
    ((F.sums_iff a s y c).mp hy r ν).symm

section Cofinality

private theorem factorial_pow_dvd (k n : ℕ) : d k ^ n ∣ d (k * n) := by
  induction n with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    apply (mul_dvd_mul ih (dvd_refl (d k))).trans
    refine ⟨Masullo.ADI.gaussian (k * n + k) (k * n), ?_⟩
    rw [mul_comm (d (k * n) * d k)]
    simpa only [Nat.add_sub_cancel_left] using
      (Masullo.ADI.gaussian_mul_factorials (Nat.le_add_right (k * n) k)).symm

private theorem pow_dvd_of_nil {B : Type} [CommRing B] {u v : B} {n : ℕ}
    (hn : (u - v) ^ n = 0) : v ∣ u ^ n := by
  have h := sub_dvd_pow_sub_pow u (u - v) n
  rwa [sub_sub_cancel, hn, sub_zero] at h

private theorem evalQ_factorial_sub (n : ℕ) :
    (F.evalQ s (d n) - (n.factorial : Aₛ(F,s))) ^ s.val = 0 := by
  have he : (d n).eval 1 = (n.factorial : ℤ) := by
    rw [d_eq_prod, Polynomial.eval_prod, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp only [qInt_eq_sum, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  obtain ⟨v, hv⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := d n)
  rw [he, Polynomial.C_1, ← h] at hv
  have hv' := congrArg (F.evalQ s) hv
  simp only [map_sub, map_mul, eq_intCast Polynomial.C, map_natCast, Int.cast_natCast,
    evalQ_h] at hv'
  rw [hv', mul_pow, hₛ_pow, zero_mul]

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. At r ≥ ks the factorial ideal is
contained in kAₛ. Group the factorial into s blocks of size k using Gaussian binomials. -/
theorem natCast_dvd_evalQ_d (k : ℕ+) (hr : k.val * s.val ≤ r.val) :
    (k.val : Aₛ(F,s)) ∣ F.evalQ s (d r.val) := by
  have h₁ : (k.val : Aₛ(F,s)) ∣ (k.val.factorial : Aₛ(F,s)) :=
    map_dvd (Nat.castRingHom _) (Nat.dvd_factorial k.pos le_rfl)
  have h₂ : d (k.val * s.val) ∣ d r.val := by
    rw [d_eq_prod, d_eq_prod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hr)
  have h₃ := map_dvd (F.evalQ s) ((factorial_pow_dvd k.val s.val).trans h₂)
  rw [map_pow] at h₃
  exact h₁.trans ((pow_dvd_of_nil (F.evalQ_factorial_sub s k.val)).trans h₃)

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The ordinary factorial to the power s
belongs to the q-factorial ideal. -/
theorem evalQ_d_dvd_factorial :
    F.evalQ s (d r.val) ∣ ((r.val.factorial ^ s.val : ℕ) : Aₛ(F,s)) := by
  rw [Nat.cast_pow]
  apply pow_dvd_of_nil
  rw [← neg_sub, neg_pow, evalQ_factorial_sub, mul_zero]

private theorem finite_low_weight {n e : ℕ} (r : ℕ) :
    {ν : Fin n → Fin e → ℕ | wt ν < r}.Finite := by
  refine (Set.finite_range (fun v : Fin n → Fin e → Fin r => fun j i => (v j i).val)).subset ?_
  intro ν hν
  have h (j : Fin n) (i : Fin e) : ν j i < r := by
    refine lt_of_le_of_lt ?_ (show wt ν < r from hν)
    exact (Finset.single_le_sum (f := ν j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun k => ∑ l, ν k l) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j))
  exact ⟨fun j i => ⟨ν j i, h j i⟩, rfl⟩

end Cofinality

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Outside a finite set each
coefficient is divisible by any given positive integer. -/
theorem sums_restricted {x : F.Qx a s} {c : Iₐ(F,a) → Aₛ(F,s)} (hx : Sums x c) :
    Restricted c := by
  classical
  intro k
  let r : ℕ+ := ⟨k.val * s.val, Nat.mul_pos k.pos s.pos⟩
  let v := F.newtonLevel a s r (F.ρ a s r x)
  refine v.support.finite_toSet.subset ?_
  intro ν hν
  by_contra hn
  have hzero := DFinsupp.notMem_support_iff.mp (show ν ∉ v.support from hn)
  have hmem := Ideal.Quotient.eq_zero_iff_mem.mp
    (((F.sums_iff a s x c).mp hx r ν).symm.trans hzero)
  rw [coeffIdeal, Ideal.mem_span_singleton] at hmem
  exact hν ((F.natCast_dvd_evalQ_d s r k le_rfl).trans ((dvd_mul_right _ _).trans hmem))

section RestrictedSum

private theorem finiteResidue (c : Iₐ(F,a) → Aₛ(F,s)) (hc : Restricted c) :
    ∃ z : D(F,a,s,r), ∀ ν, F.newtonLevel a s r z ν = Ideal.Quotient.mk _ (c ν) := by
  classical
  let k : ℕ+ := ⟨r.val.factorial ^ s.val, pow_pos (Nat.factorial_pos _) _⟩
  let L := ((hc k).union (finite_low_weight r.val)).toFinset
  refine ⟨∑ ν ∈ L, F.p₀ a s r (c ν) * F.gammaLevel a s r ν, fun ν => ?_⟩
  rw [partialCoord]
  split
  · rfl
  next hn =>
    simp only [L, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq,
      not_or, not_not, not_lt] at hn
    symm
    rw [Ideal.Quotient.eq_zero_iff_mem, coeffIdeal_of_le_weight F a s r ν hn.2,
      Ideal.mem_span_singleton]
    exact (F.evalQ_d_dvd_factorial s r).trans hn.1

private theorem restrictedSum (c : Iₐ(F,a) → Aₛ(F,s)) (hc : Restricted c) :
    ∃ x : F.Qx a s, Sums x c := by
  choose z hz using fun r => F.finiteResidue a s r c hc
  have compat {r r' : ℕ+} (hr : r' ≤ r) :
      F.levelTransition a (le_refl s) hr (z r) = z r' := by
    apply (F.newtonLevel a s r').injective
    apply DFinsupp.ext
    intro ν
    rw [newtonLevel_transition, hz, coeffTransition_mk, truncTransition_self, hz]
  obtain ⟨x, hx⟩ := F.exists_of_ρ a s z (fun hr => compat hr)
  refine ⟨x, (F.sums_iff a s x c).mpr (fun r ν => ?_)⟩
  rw [hx, hz]

end RestrictedSum

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. A family sums to a unique
section exactly when it is restricted. -/
theorem summable_iff (c : Iₐ(F,a) → Aₛ(F,s)) :
    (∃! x : F.Qx a s, Sums x c) ↔ Restricted c := by
  constructor
  · rintro ⟨x, hx, _⟩
    exact F.sums_restricted a s hx
  · intro hc
    obtain ⟨x, hx⟩ := F.restrictedSum a s c hc
    exact ⟨x, hx, fun _ hy => F.sums_unique a s c hy hx⟩

/-- Canonical reduction of R[[h]] to Aₛ. -/
def truncSeries : PowerSeries F.R.obj →+* Aₛ(F,s) := Ideal.Quotient.mk _

theorem truncSeries_apply (f : PowerSeries F.R.obj) :
    F.truncSeries s f = Ideal.Quotient.mk
      (Ideal.span {(PowerSeries.X : PowerSeries F.R.obj) ^ s.val}) f := by rfl

theorem truncSeries_coe (p : Polynomial F.R.obj) :
    F.truncSeries s p = F.truncPoly s p := (F.truncPoly_apply s p).symm

theorem truncSeries_transition {s t : ℕ+} (hst : s ≤ t) (f : PowerSeries F.R.obj) :
    F.truncTransition hst (F.truncSeries t f) = F.truncSeries s f :=
  F.truncTransition_mk hst f

theorem truncSeries_eq_iff (f g : PowerSeries F.R.obj) :
    F.truncSeries s f = F.truncSeries s g ↔
      ∀ n < s.val, PowerSeries.coeff n f = PowerSeries.coeff n g := by
  refine (Ideal.Quotient.eq (I := Ideal.span {(PowerSeries.X : PowerSeries F.R.obj) ^ s.val})
    (x := f) (y := g)).trans ?_
  rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

section Anchors

private theorem ringOfResidues {A B : Type} [CommRing A] [CommRing B] {ι : Type}
    {C : ι → Type} [∀ i, CommRing (C i)] (p : ∀ i, B →+* C i)
    (ext : ∀ {x y}, (∀ i, p i x = p i y) → x = y) (f : ∀ i, A →+* C i)
    (lift : ∀ t, ∃ x, ∀ i, p i x = f i t) :
    ∃ g : A →+* B, ∀ i t, p i (g t) = f i t := by
  choose g hg using lift
  exact ⟨{ toFun := g
           map_zero' := ext fun i => by rw [hg, map_zero, map_zero]
           map_one' := ext fun i => by rw [hg, map_one, map_one]
           map_add' := fun x y => ext fun i => by rw [hg, map_add, map_add, hg, hg]
           map_mul' := fun x y => ext fun i => by rw [hg, map_mul, map_mul, hg, hg] },
    fun i t => hg t i⟩

private theorem existsAnchorQ :
    ∃ g : Aₛ(F,s) →+* F.Qx a s, ∀ r t, F.ρ a s r (g t) = F.p₀ a s r t := by
  apply ringOfResidues (C := fun r => ↥D(F,a,s,r)) (F.ρ a s) (F.ρ_ext a s) (F.p₀ a s)
  intro t
  apply F.exists_of_ρ
  intro r r' hr
  rw [p₀_transition, truncTransition_self]

private theorem existsPowerAnchor :
    ∃ g : PowerSeries F.R.obj →+* F.completedDiagonal.obj a, ∀ s r f,
      F.completedProj a s r (g f) = F.p₀ a s r (F.truncSeries s f) := by
  obtain ⟨g, hg⟩ := ringOfResidues
    (ι := ℕ+ × ℕ+) (C := fun p => ↥D(F,a,p.1,p.2))
    (fun p => F.completedProj a p.1 p.2) (fun e => F.completed_ext fun s r => e (s, r))
    (fun p => (F.p₀ a p.1 p.2).comp (F.truncSeries p.1)) (by
      intro f
      obtain ⟨x, hx⟩ := F.exists_of_completedProj a
        (fun s r => F.p₀ a s r (F.truncSeries s f))
        (fun hs hr => by rw [p₀_transition, truncSeries_transition])
      exact ⟨x, fun p => hx p.1 p.2⟩)
  exact ⟨g, fun s r f => hg (s, r) f⟩

end Anchors

/-- The first position at fixed parameter precision. -/
def p₀Q : Aₛ(F,s) →+* F.Qx a s := (F.existsAnchorQ a s).choose

theorem ρ_p₀Q (t : Aₛ(F,s)) : F.ρ a s r (F.p₀Q a s t) = F.p₀ a s r t :=
  (F.existsAnchorQ a s).choose_spec r t

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. The first endpoint on power series,
defined by truncation at every finite precision. -/
def powerAnchor : PowerSeries F.R.obj →+* F.completedDiagonal.obj a :=
  (F.existsPowerAnchor a).choose

theorem powerAnchor_proj (f : PowerSeries F.R.obj) :
    F.completedProj a s r (F.powerAnchor a f) = F.p₀ a s r (F.truncSeries s f) :=
  (F.existsPowerAnchor a).choose_spec s r f

theorem toQx_powerAnchor (f : PowerSeries F.R.obj) :
    F.toQx a s (F.powerAnchor a f) = F.p₀Q a s (F.truncSeries s f) := by
  apply F.ρ_ext a s
  intro r
  rw [ρ_toQx, powerAnchor_proj, ρ_p₀Q]

theorem powerAnchor_C (t : F.R.obj) :
    F.powerAnchor a (PowerSeries.C t) = F.completedEndpoint a 0 t := by
  apply F.completed_ext
  intro s r
  rw [powerAnchor_proj, completedEndpoint_proj, endpointLift_zero,
    ← Polynomial.coe_C, truncSeries_coe, p₀_truncPoly]
  exact Polynomial.eval₂_C _ _

theorem powerAnchor_X : F.powerAnchor a PowerSeries.X = F.completedDiagonalParameter a := by
  apply F.completed_ext
  intro s r
  rw [powerAnchor_proj, ← Polynomial.coe_X, truncSeries_coe, p₀_truncPoly,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
    completedDiagonalParameter_def, completedPolynomial_proj, levelScalar_apply, polyImage_apply]
  rfl

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Extend the étale lift at position j
to R[[h]] by applying the vertex map to the truncated series. -/
def powerEndpoint (j : Fin (a.len + 1)) : PowerSeries F.R.obj →+* F.completedDiagonal.obj a :=
  (F.completedDiagonal.map (SimplexCategory.const ⦋0⦌ a j)).hom.comp (F.powerAnchor ⦋0⦌)

theorem powerEndpoint_proj (j : Fin (a.len + 1)) (f : PowerSeries F.R.obj) :
    F.completedProj a s r (F.powerEndpoint a j f) =
      F.simplexMap (t := (⦋0⦌, op s, op r)) (u := (a, op s, op r))
        (SimplexCategory.const ⦋0⦌ a j, 𝟙 _) (F.p₀ ⦋0⦌ s r (F.truncSeries s f)) := by
  refine (F.completedDiagonal_map_proj (SimplexCategory.const ⦋0⦌ a j) s r
    (F.powerAnchor ⦋0⦌ f)).trans ?_
  rw [powerAnchor_proj]

theorem powerEndpoint_C (j : Fin (a.len + 1)) (t : F.R.obj) :
    F.powerEndpoint a j (PowerSeries.C t) = F.completedEndpoint a j t := by
  rw [powerEndpoint, RingHom.comp_apply, powerAnchor_C]
  exact F.completedDiagonal_map_endpoint (SimplexCategory.const ⦋0⦌ a j) 0 t

theorem powerEndpoint_X (j : Fin (a.len + 1)) :
    F.powerEndpoint a j PowerSeries.X = F.completedDiagonalParameter a := by
  rw [powerEndpoint, RingHom.comp_apply, powerAnchor_X, completedDiagonalParameter_def]
  refine (F.completedDiagonal_map_polynomial (SimplexCategory.const ⦋0⦌ a j)
    (polyCoeff F.dim ⦋0⦌ (algebraMap (Polynomial ℤ) _ h))).trans ?_
  rw [polySimplexMap_coeff, AlgHom.commutes, completedDiagonalParameter_def]

section Vertex

private theorem anchor_detect (t u : Aₛ(F,s))
    (he : ∀ r, F.p₀ a s r t = F.p₀ a s r u) : t = u := by
  let ν : Iₐ(F,a) := fun _ _ => 0
  let n : ℕ+ := ⟨wt ν + s.val, Nat.add_pos_right _ s.pos⟩
  apply F.stable_injective a s n ν le_rfl
  have h := congrArg (fun z => F.newtonLevel a s n z ν) (he n)
  simpa only [newtonLevel_p₀, ν, DFinsupp.single_eq_same] using h

private theorem anchor_only (he : F.dim = 0 ∨ a = ⦋0⦌) (x : F.Qx a s) :
    ∃ t, F.p₀Q a s t = x := by
  obtain ⟨c, hc, _⟩ := F.expansion a s x
  refine ⟨c (fun _ _ => 0), F.ρ_ext a s fun r => ?_⟩
  apply (F.newtonLevel a s r).injective
  apply DFinsupp.ext
  intro ν
  have hν : ν = fun _ _ => 0 := by
    funext j i
    rcases he with hd | ha
    · have hi := i.isLt
      omega
    · subst a
      exact Fin.elim0 j
  rw [ρ_p₀Q, newtonLevel_p₀, (F.sums_iff a s x c).mp hc r ν, hν, DFinsupp.single_eq_same]

private theorem glueSeries (c : ∀ s, Aₛ(F,s))
    (hc : ∀ {s t : ℕ+} (hst : s ≤ t), F.truncTransition hst (c t) = c s) :
    ∃ f, ∀ s, F.truncSeries s f = c s := by
  have surj (s : ℕ+) : Function.Surjective (F.truncSeries s) := Ideal.Quotient.mk_surjective
  choose g hg using fun s => surj s (c s)
  let next (n : ℕ) : ℕ+ := ⟨n + 1, Nat.succ_pos _⟩
  refine ⟨PowerSeries.mk fun n => PowerSeries.coeff n (g (next n)), fun s => ?_⟩
  rw [← hg s, truncSeries_eq_iff]
  intro n hn
  rw [PowerSeries.coeff_mk]
  have hns : next n ≤ s := hn
  apply (F.truncSeries_eq_iff (next n) _ _).mp _ n (Nat.lt_succ_self n)
  rw [← F.truncSeries_transition hns (g s), hg, hg, hc]

private theorem anchor_surj (he : F.dim = 0 ∨ a = ⦋0⦌) :
    Function.Surjective (F.powerAnchor a) := by
  intro x
  choose c hc using fun s => F.anchor_only a s he (F.toQx a s x)
  have h (s r : ℕ+) : F.p₀ a s r (c s) = F.completedProj a s r x := by
    rw [← ρ_p₀Q, hc, ρ_toQx]
  have compat {s t : ℕ+} (hst : s ≤ t) : F.truncTransition hst (c t) = c s := by
    apply F.anchor_detect a s
    intro r
    rw [← F.p₀_transition a hst (le_refl r), h, h]
    exact F.completedProj_transition a hst (le_refl r) x
  obtain ⟨f, hf⟩ := F.glueSeries c (fun hst => compat hst)
  refine ⟨f, F.completed_ext fun s r => ?_⟩
  rw [powerAnchor_proj, hf, h]

end Vertex

theorem powerAnchor_injective : Function.Injective (F.powerAnchor a) := by
  intro f g e
  have h (s : ℕ+) : F.truncSeries s f = F.truncSeries s g := by
    apply F.anchor_detect a s
    intro r
    rw [← powerAnchor_proj, ← powerAnchor_proj, e]
  ext n
  exact (F.truncSeries_eq_iff ⟨n + 1, Nat.succ_pos _⟩ f g).mp (h _) n (Nat.lt_succ_self n)

/-- With no variables, or no additional positions, the empty product is 1. -/
theorem gamma_empty (he : F.dim = 0 ∨ a = ⦋0⦌) (ν : Iₐ(F,a)) : F.Gamma a ν = 1 := by
  apply F.completed_ext
  intro s r
  rw [gamma_proj, gammaLevel_empty F a s r he, map_one]

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. Whenever there are no Newton
variables, the first position identifies the completed diagonal with A. -/
def emptyIso (he : F.dim = 0 ∨ a = ⦋0⦌) :
    F.completedDiagonal.obj a ≃+* PowerSeries F.R.obj :=
  (RingEquiv.ofBijective (F.powerAnchor a)
    ⟨F.powerAnchor_injective a, F.anchor_surj a he⟩).symm

theorem emptyIso_symm_apply (he : F.dim = 0 ∨ a = ⦋0⦌) (f : PowerSeries F.R.obj) :
    (F.emptyIso a he).symm f = F.powerAnchor a f := by rfl

/-- Paper: Complete Equation (I.3.4.2.3), p. 93. Dₓ⁰ = R[[h]]. -/
def vertexIso : F.completedDiagonal.obj ⦋0⦌ ≃+* PowerSeries F.R.obj :=
  F.emptyIso ⦋0⦌ (Or.inr rfl)

theorem vertexIso_symm_apply (f : PowerSeries F.R.obj) :
    F.vertexIso.symm f = F.powerAnchor ⦋0⦌ f := by rfl

/-- The series endpoint is the cosimplicial vertex map in the coordinates of Dₓ⁰. -/
theorem powerEndpoint_vertex (j : Fin (a.len + 1)) (f : PowerSeries F.R.obj) :
    F.powerEndpoint a j f =
      F.completedDiagonal.map (SimplexCategory.const ⦋0⦌ a j) (F.vertexIso.symm f) := by rfl

section EndpointUniqueness

private theorem seriesExt {R B : Type} [CommRing R] [CommRing B]
    (g u : PowerSeries R →+* B) (hC : ∀ t, g (PowerSeries.C t) = u (PowerSeries.C t))
    (hX : g PowerSeries.X = u PowerSeries.X) (n : ℕ) (hn : u PowerSeries.X ^ n = 0)
    (f : PowerSeries R) : g f = u f := by
  have hp : g.comp Polynomial.coeToPowerSeries.ringHom =
      u.comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro t
      simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C, hC]
    · simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X, hX]
  rw [PowerSeries.eq_X_pow_mul_shift_add_trunc n f, map_add, map_add, map_mul, map_mul,
    map_pow, map_pow, hX, hn, zero_mul, zero_mul, zero_add, zero_add]
  exact RingHom.congr_fun hp (PowerSeries.trunc n f)

end EndpointUniqueness

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. An extension of the jth étale
endpoint with the prescribed parameter is unique by finite truncation. -/
theorem powerEndpoint_unique (j : Fin (a.len + 1))
    (g : PowerSeries F.R.obj →+* F.completedDiagonal.obj a)
    (hc : ∀ t, g (PowerSeries.C t) = F.completedEndpoint a j t)
    (hx : g PowerSeries.X = F.completedDiagonalParameter a) : g = F.powerEndpoint a j := by
  refine RingHom.ext fun f => F.completed_ext fun s r => ?_
  refine seriesExt ((F.completedProj a s r).comp g)
    ((F.completedProj a s r).comp (F.powerEndpoint a j)) ?_ ?_ s.val ?_ f
  · intro t
    rw [RingHom.comp_apply, RingHom.comp_apply, hc, powerEndpoint_C]
  · rw [RingHom.comp_apply, RingHom.comp_apply, hx, powerEndpoint_X]
  · rw [RingHom.comp_apply, powerEndpoint_X, ← powerAnchor_X, powerAnchor_proj,
      ← Polynomial.coe_X, truncSeries_coe, p₀_truncPoly,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, levelScalar_h_pow]

theorem powerEndpoint_zero : F.powerEndpoint a 0 = F.powerAnchor a :=
  (F.powerEndpoint_unique a 0 _ (F.powerAnchor_C a) (F.powerAnchor_X a)).symm

section ProjectiveTools

private theorem finiteDual (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (φ : Fin n → M →ₗ[R] R) (v : Fin n → M),
      ∀ m : M, ∑ i, φ i m • v i = m := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨j, hj⟩ := Module.projective_lifting_property p LinearMap.id hp
  let b := Pi.basisFun R (Fin n)
  refine ⟨n, fun i => (b.coord i).comp j, fun i => p (b i), fun m => ?_⟩
  have h := congrArg p (b.sum_repr (j m))
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h.trans (LinearMap.congr_fun hj m)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private def onTensor (B : Type*) [AddCommGroup B] [Module R B] (f : M →ₗ[R] R) :
    B ⊗[R] M →ₗ[R] B :=
  (TensorProduct.rid R B).toLinearMap.comp (f.lTensor B)

private theorem onTensor_tmul {B : Type*} [AddCommGroup B] [Module R B] (f : M →ₗ[R] R)
    (b : B) (m : M) : onTensor B f (b ⊗ₜ[R] m) = f m • b := by
  rw [onTensor, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul]

private theorem onTensor_map {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    [Module R B] [Module R C] (g : B →ₗ[R] C) (f : M →ₗ[R] R) (x : B ⊗[R] M) :
    onTensor C f (g.rTensor M x) = g (onTensor B f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b m => rw [LinearMap.rTensor_tmul, onTensor_tmul, onTensor_tmul, map_smul]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem tensorOfDual {B : Type*} [AddCommGroup B] [Module R B] {n : ℕ}
    (φ : Fin n → M →ₗ[R] R) (v : Fin n → M) (h : ∀ m, ∑ i, φ i m • v i = m)
    (x : B ⊗[R] M) : ∑ i, onTensor B (φ i) x ⊗ₜ[R] v i = x := by
  induction x using TensorProduct.inductionOn with
  | tmul b m =>
    simp only [onTensor_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, h]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]

/-- Scalar sums for finitely many components have a common cutoff. -/
private theorem tensorSum {ι B : Type*} [AddCommGroup B] [Module R B] {n : ℕ}
    (N : ι → B) (v : Fin n → M) (y : Fin n → B) (c : Fin n → ι → R)
    (h : ∀ i, ∃ L : Finset ι, ∀ K, L ⊆ K → ∑ ν ∈ K, c i ν • N ν = y i) :
    ∃ L : Finset ι, ∀ K, L ⊆ K →
      ∑ ν ∈ K, N ν ⊗ₜ[R] (∑ i, c i ν • v i) = ∑ i, y i ⊗ₜ[R] v i := by
  classical
  choose L hL using h
  refine ⟨Finset.univ.biUnion L, fun K hK => ?_⟩
  simp only [TensorProduct.tmul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hsub : L i ⊆ K := fun _ hν => hK (Finset.mem_biUnion.mpr ⟨i, hi, hν⟩)
  rw [← hL i K hsub, TensorProduct.sum_tmul]
  exact Finset.sum_congr rfl fun ν _ => (TensorProduct.smul_tmul _ _ _).symm

/-- Pass an expansion to a direct summand of a finite free module, with
uniqueness tested by the coordinate forms of the splitting. -/
private theorem tensorExpansion {ι B : Type*} [AddCommGroup B] [Module R B]
    [Module.Finite R M] [Module.Projective R M]
    (S : B → (ι → R) → Prop) (T : B ⊗[R] M → (ι → M) → Prop)
    (hex : ∀ x, ∃! c, S x c)
    (dual : ∀ (φ : M →ₗ[R] R) {x c}, T x c → S (onTensor B φ x) (fun ν => φ (c ν)))
    (fin : ∀ {n : ℕ} (v : Fin n → M) (x : Fin n → B) (c : Fin n → ι → R),
      (∀ i, S (x i) (c i)) → T (∑ i, x i ⊗ₜ[R] v i) (fun ν => ∑ i, c i ν • v i))
    (x : B ⊗[R] M) : ∃! c, T x c := by
  obtain ⟨n, φ, v, hv⟩ := finiteDual R M
  let y := fun i => onTensor B (φ i) x
  choose c hc using fun i => (hex (y i)).exists
  have H := fin v y c hc
  have he : ∑ i, y i ⊗ₜ[R] v i = x := tensorOfDual φ v hv x
  rw [he] at H
  refine ⟨_, H, fun b hb => funext fun ν => ?_⟩
  refine (hv (b ν)).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  have hi := (hex (y i)).unique (dual (φ i) hb) (hc i)
  exact congrArg (· • v i) (congrFun hi ν)

end ProjectiveTools

/-- Paper: Complete Lemma I.3.4.2.2 and the paragraph on tensor products, pp. 93–94.
For module coefficients, restriction is eventual membership in kM for each k > 0. -/
@[expose] def ModuleRestricted {ι M : Type*} [AddCommGroup M] (c : ι → M) : Prop :=
  ∀ k : ℕ+, {i | ¬ ∃ v : M, c i = k.val • v}.Finite

namespace NewtonTensor

/-- Scalar extension along the first position in the quotient. -/
scoped instance algebraQx : Algebra Aₛ(F,s) (F.Qx a s) := (F.p₀Q a s).toAlgebra

/-- Scalar extension along the first position at each finite level. -/
scoped instance algebraLevel : Algebra Aₛ(F,s) D(F,a,s,r) := (F.p₀ a s r).toAlgebra

end NewtonTensor

open scoped NewtonTensor

/-- The quotient projection, linear over the first position. -/
def ρLinear : F.Qx a s →ₗ[Aₛ(F,s)] D(F,a,s,r) where
  toFun := F.ρ a s r
  map_add' := map_add _
  map_smul' t x := by
    simp only [RingHom.id_apply, Algebra.smul_def,
      RingHom.algebraMap_toAlgebra, map_mul, ρ_p₀Q]

theorem ρLinear_apply (x : F.Qx a s) : F.ρLinear a s r x = F.ρ a s r x := by rfl

/-- Paper: Complete Lemma I.3.4.2.2 and the paragraph on tensor products, pp. 93–94.
Newton sums with module coefficients are tested in the tensor products at every r.
The scalar structures use position zero (scope `Frame.NewtonTensor`). -/
@[expose] def ModuleSums {F : Frame} {a : SimplexCategory} {s : ℕ+} {M : Type*}
    [AddCommGroup M] [Module Aₛ(F,s) M] (x : F.Qx a s ⊗[Aₛ(F,s)] M)
    (c : Iₐ(F,a) → M) : Prop :=
  ∀ r, ∃ L : Finset (Iₐ(F,a)), ∀ K, L ⊆ K →
    ∑ ν ∈ K, F.gammaLevel a s r ν ⊗ₜ[Aₛ(F,s)] c ν = (F.ρLinear a s r).rTensor M x

section ModuleExpansion

variable {M : Type*} [AddCommGroup M] [Module Aₛ(F,s) M]

private theorem moduleSums_dual (φ : M →ₗ[Aₛ(F,s)] Aₛ(F,s))
    {x : F.Qx a s ⊗[Aₛ(F,s)] M} {c : Iₐ(F,a) → M} (hx : ModuleSums x c) :
    Sums (onTensor (F.Qx a s) φ x) (fun ν => φ (c ν)) := by
  intro r
  obtain ⟨L, hL⟩ := hx r
  refine ⟨L, fun K hK => ?_⟩
  have h := congrArg (onTensor D(F,a,s,r) φ) (hL K hK)
  rw [map_sum, onTensor_map, ρLinear_apply] at h
  simpa only [onTensor_tmul, Algebra.smul_def, RingHom.algebraMap_toAlgebra] using h

/-- A finite sum of scalar Newton expansions times module elements has an
expansion in the actual tensor product. Take the union of the finite cutoffs. -/
private theorem moduleSums_of_finite {n : ℕ} (v : Fin n → M) (x : Fin n → F.Qx a s)
    (c : Fin n → Iₐ(F,a) → Aₛ(F,s)) (h : ∀ i, Sums (x i) (c i)) :
    ModuleSums (∑ i, x i ⊗ₜ[Aₛ(F,s)] v i) (fun ν => ∑ i, c i ν • v i) := by
  intro r
  simp only [map_sum, LinearMap.rTensor_tmul, ρLinear_apply]
  apply tensorSum (F.gammaLevel a s r) v (fun i => F.ρ a s r (x i)) c
  intro i
  simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using h i r

variable [Module.Finite Aₛ(F,s) M] [Module.Projective Aₛ(F,s) M]

/-- Paper: Complete Lemma I.3.4.2.2 and the paragraph on tensor products, pp. 93–94.
For a finite projective Aₛ-module, expansions in the first-position pullback
exist and are unique among arbitrary module-valued families, in every degree. -/
theorem moduleExpansion (x : F.Qx a s ⊗[Aₛ(F,s)] M) :
    ∃! c : Iₐ(F,a) → M, ModuleSums x c :=
  tensorExpansion Sums ModuleSums (F.expansion a s) (F.moduleSums_dual a s)
    (F.moduleSums_of_finite a s) x

private theorem moduleSums_unique (c : Iₐ(F,a) → M)
    {x y : F.Qx a s ⊗[Aₛ(F,s)] M} (hx : ModuleSums x c) (hy : ModuleSums y c) :
    x = y := by
  obtain ⟨n, φ, v, hv⟩ := finiteDual Aₛ(F,s) M
  refine (tensorOfDual φ v hv x).symm.trans (Eq.trans ?_ (tensorOfDual φ v hv y))
  apply Finset.sum_congr rfl
  intro i _
  rw [F.sums_unique a s _ (F.moduleSums_dual a s (φ i) hx) (F.moduleSums_dual a s (φ i) hy)]

end ModuleExpansion

section Restriction

private theorem dual_restricted {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (φ : M →ₗ[R] R) {c : ι → M} (hc : ModuleRestricted c) :
    Restricted (fun i => φ (c i)) := by
  intro k
  apply (hc k).subset
  intro i hi h
  obtain ⟨v, hv⟩ := h
  apply hi
  simp only [hv, map_nsmul, nsmul_eq_mul]
  exact dvd_mul_right _ _

private theorem restricted_of_dual {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (φ : Fin n → M →ₗ[R] R) (v : Fin n → M)
    (hv : ∀ m, ∑ i, φ i m • v i = m) (c : ι → M)
    (hc : ∀ i, Restricted fun ν => φ i (c ν)) : ModuleRestricted c := by
  intro k
  refine (Set.finite_iUnion (fun i => hc i k)).subset ?_
  intro ν hν
  by_contra hn
  have hd (i : Fin n) : (k.val : R) ∣ φ i (c ν) := by
    by_contra hi
    exact hn (Set.mem_iUnion.mpr ⟨i, hi⟩)
  choose w hw using hd
  apply hν
  refine ⟨∑ i, w i • v i, (hv (c ν)).symm.trans ?_⟩
  simp only [hw, mul_smul, Nat.cast_smul_eq_nsmul, Finset.smul_sum]

end Restriction

/-- Paper: Complete Lemma I.3.4.2.2 and the paragraph on tensor products, pp. 93–94.
The convergence criterion for a finite projective coefficient module. The
splitting is over Aₛ and works for all lists of rows, including an empty list. -/
theorem moduleSummable_iff {M : Type*} [AddCommGroup M] [Module Aₛ(F,s) M]
    [Module.Finite Aₛ(F,s) M] [Module.Projective Aₛ(F,s) M] (c : Iₐ(F,a) → M) :
    (∃! x : F.Qx a s ⊗[Aₛ(F,s)] M, ModuleSums x c) ↔ ModuleRestricted c := by
  obtain ⟨n, φ, v, hv⟩ := finiteDual Aₛ(F,s) M
  constructor
  · rintro ⟨x, hx, _⟩
    exact restricted_of_dual φ v hv c fun i =>
      F.sums_restricted a s (F.moduleSums_dual a s (φ i) hx)
  · intro hc
    choose x hx using fun i => ((F.summable_iff a s _).mpr (dual_restricted (φ i) hc)).exists
    have h := F.moduleSums_of_finite a s v x (fun i ν => φ i (c ν)) hx
    simp only [hv] at h
    exact ⟨_, h, fun _ hy => F.moduleSums_unique a s c hy h⟩

section CompleteSeries

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Convergence in Dₓᵃ is
convergence of the series at every parameter precision. -/
@[expose] def CompletedSums {F : Frame} {a : SimplexCategory}
    (x : F.completedDiagonal.obj a) (c : Iₐ(F,a) → PowerSeries F.R.obj) : Prop :=
  ∀ s, Sums (F.toQx a s x) (fun ν => F.truncSeries s (c ν))

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. In the outer limit each coefficient
is a power series, restricted modulo every hˢ. -/
theorem completedExpansion (x : F.completedDiagonal.obj a) : ∃! c, CompletedSums x c := by
  choose c hc using fun s => (F.expansion a s (F.toQx a s x)).exists
  have compat {s t : ℕ+} (hst : s ≤ t) (ν : Iₐ(F,a)) :
      F.truncTransition hst (c t ν) = c s ν := by
    have h : Sums (F.toQx a s x) (fun μ => F.truncTransition hst (c t μ)) := by
      apply (F.sums_iff a s _ _).mpr
      intro r μ
      have he : F.levelTransition a hst (le_refl r) (F.ρ a t r (F.toQx a t x)) =
          F.ρ a s r (F.toQx a s x) := by
        rw [ρ_toQx, ρ_toQx]
        exact F.completedProj_transition a hst (le_refl r) x
      rw [← he, newtonLevel_transition, (F.sums_iff a t _ _).mp (hc t), coeffTransition_mk]
    exact congrFun ((F.expansion a s _).unique h (hc s)) ν
  choose f hf using fun ν => F.glueSeries (fun s => c s ν) (fun hst => compat hst ν)
  refine ⟨f, fun s => ?_, fun g hg => ?_⟩
  · simp only [hf]
    exact hc s
  · funext ν
    ext n
    let s : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    apply (F.truncSeries_eq_iff s _ _).mp _ n (Nat.lt_succ_self n)
    rw [hf]
    exact congrFun ((F.expansion a s _).unique (hg s) (hc s)) ν

private theorem completedSums_unique {x y : F.completedDiagonal.obj a}
    {c : Iₐ(F,a) → PowerSeries F.R.obj} (hx : CompletedSums x c) (hy : CompletedSums y c) :
    x = y := by
  apply F.completed_ext
  intro s r
  rw [← ρ_toQx, ← ρ_toQx, F.sums_unique a s _ (hx s) (hy s)]

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. A compatible collection of
restricted truncations suffices for convergence in the completed diagonal. -/
theorem completedSummable_iff (c : Iₐ(F,a) → PowerSeries F.R.obj) :
    (∃! x : F.completedDiagonal.obj a, CompletedSums x c) ↔
      ∀ s, Restricted (fun ν => F.truncSeries s (c ν)) := by
  constructor
  · rintro ⟨x, hx, _⟩ s
    exact F.sums_restricted a s (hx s)
  intro h
  choose y hy using fun s => ((F.summable_iff a s _).mpr (h s)).exists
  have coeff (s r : ℕ+) := (F.sums_iff a s _ _).mp (hy s) r
  have compat {s t r n : ℕ+} (hst : s ≤ t) (hrn : r ≤ n) :
      F.levelTransition a hst hrn (F.ρ a t n (y t)) = F.ρ a s r (y s) := by
    apply (F.newtonLevel a s r).injective
    apply DFinsupp.ext
    intro ν
    rw [newtonLevel_transition, coeff, coeffTransition_mk, truncSeries_transition, coeff]
  obtain ⟨x, hx⟩ := F.exists_of_completedProj a (fun s r => F.ρ a s r (y s))
    (fun hst hrn => compat hst hrn)
  have H : CompletedSums x c := by
    intro s
    have he : F.toQx a s x = y s := F.ρ_ext a s fun r => by rw [ρ_toQx, hx]
    rw [he]
    exact hy s
  exact ⟨x, H, fun _ hz => F.completedSums_unique a hz H⟩

end CompleteSeries

section Prefix

/-- Freezing the final rows leaves a restricted family on the initial rows. -/
theorem ModuleRestricted.prefix {d n m : ℕ} {M : Type*} [AddCommGroup M]
    {c : (Fin (n + m) → Fin d → ℕ) → M} (hc : ModuleRestricted c)
    (w : Fin m → Fin d → ℕ) :
    ModuleRestricted (fun v : Fin n → Fin d → ℕ => c (Fin.append v w)) := by
  have hi : Function.Injective (fun v : Fin n → Fin d → ℕ => Fin.append v w) := by
    intro v v' h
    funext i
    simpa only [Fin.append_left] using congrFun h (Fin.castAdd m i)
  exact fun k => (hc k).preimage hi.injOn

/-- For fixed final rows, the coefficients of a module expansion themselves
sum on the prefix simplex. This includes either empty part of the list. -/
theorem modulePrefixSummable {n m : ℕ} {M : Type*} [AddCommGroup M] [Module Aₛ(F,s) M]
    [Module.Finite Aₛ(F,s) M] [Module.Projective Aₛ(F,s) M]
    {x : F.Qx ⦋n + m⦌ s ⊗[Aₛ(F,s)] M} {c : (Fin (n + m) → Fin F.dim → ℕ) → M}
    (hx : ModuleSums x c) (w : Fin m → Fin F.dim → ℕ) :
    ∃! y : F.Qx ⦋n⦌ s ⊗[Aₛ(F,s)] M, ModuleSums y (fun v => c (Fin.append v w)) := by
  have hc := (F.moduleSummable_iff ⦋n + m⦌ s c).mp
    ⟨x, hx, fun _ hy => F.moduleSums_unique _ s c hy hx⟩
  exact (F.moduleSummable_iff ⦋n⦌ s _).mpr (hc.prefix w)

end Prefix

section CompletedCoefficients

local notation "A(" F ")" => PowerSeries (ObjectProperty.FullSubcategory.obj (Frame.R F) : CommRingCat)
local notation "Dx(" F "," a ")" => (Functor.obj (completedDiagonal F) a : CommRingCat)

namespace NewtonTensor

/-- The A-algebra structure on the completed diagonal at position zero. -/
scoped instance algebraCompleted : Algebra A(F) Dx(F,a) := (F.powerAnchor a).toAlgebra

/-- The A-algebra structure on a finite quotient via truncation and position zero. -/
scoped instance algebraFinite : Algebra A(F) D(F,a,s,r) :=
  ((F.p₀ a s r).comp (F.truncSeries s)).toAlgebra

end NewtonTensor

/-- The finite projection as a linear map for the action of R[[h]]. -/
def completedProjLinear : Dx(F,a) →ₗ[A(F)] D(F,a,s,r) where
  toFun := F.completedProj a s r
  map_add' := map_add _
  map_smul' t x := by
    simp only [RingHom.id_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
      RingHom.comp_apply, map_mul, powerAnchor_proj]

theorem completedProjLinear_apply (x : Dx(F,a)) :
    F.completedProjLinear a s r x = F.completedProj a s r x := by rfl

/-- Paper: Complete Lemma I.3.4.2.2 and the paragraph on tensor products, pp. 93–94.
Convergence for a module over A is tested on every finite tensor product. -/
@[expose] def CompletedModuleSums {F : Frame} {a : SimplexCategory}
    {M : Type*} [AddCommGroup M] [Module A(F) M]
    (x : Dx(F,a) ⊗[A(F)] M) (c : Iₐ(F,a) → M) : Prop :=
  ∀ s r, ∃ L : Finset (Iₐ(F,a)), ∀ K, L ⊆ K →
    ∑ ν ∈ K, F.gammaLevel a s r ν ⊗ₜ[A(F)] c ν = (F.completedProjLinear a s r).rTensor M x

/-- Paper: Complete Lemma I.3.4.2.2, pp. 93–94. The coefficients eventually
belong to kM + hˢM for each pair of positive integers k and s. -/
@[expose] def CompletedModuleRestricted {ι M : Type*} [AddCommGroup M] [Module A(F) M]
    (c : ι → M) : Prop :=
  ∀ k s : ℕ+, {i | ¬ ∃ u v : M, c i = k.val • u +
    (PowerSeries.X ^ s.val : A(F)) • v}.Finite

variable {M : Type*} [AddCommGroup M] [Module A(F) M]

private theorem completeDual (φ : M →ₗ[A(F)] A(F)) {x : Dx(F,a) ⊗[A(F)] M}
    {c : Iₐ(F,a) → M} (hx : CompletedModuleSums x c) :
    CompletedSums (onTensor Dx(F,a) φ x) (fun ν => φ (c ν)) := by
  intro s r
  obtain ⟨L, hL⟩ := hx s r
  refine ⟨L, fun K hK => ?_⟩
  have h := congrArg (onTensor D(F,a,s,r) φ) (hL K hK)
  rw [map_sum, onTensor_map, completedProjLinear_apply] at h
  rw [ρ_toQx]
  simpa only [onTensor_tmul, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
    RingHom.comp_apply] using h

private theorem completeFinite {n : ℕ} (v : Fin n → M) (x : Fin n → Dx(F,a))
    (c : Fin n → Iₐ(F,a) → A(F)) (h : ∀ i, CompletedSums (x i) (c i)) :
    CompletedModuleSums (∑ i, x i ⊗ₜ[A(F)] v i) (fun ν => ∑ i, c i ν • v i) := by
  intro s r
  simp only [map_sum, LinearMap.rTensor_tmul, completedProjLinear_apply]
  apply tensorSum (F.gammaLevel a s r) v (fun i => F.completedProj a s r (x i)) c
  intro i
  simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, ρ_toQx]
    using h i s r

private theorem trunc_divisible (k : ℕ+) (f : A(F)) :
    (k.val : Aₛ(F,s)) ∣ F.truncSeries s f ↔
      ∃ u v : A(F), f = k.val • u + PowerSeries.X ^ s.val * v := by
  have hz (t : A(F)) : F.truncSeries s t = 0 ↔ PowerSeries.X ^ s.val ∣ t :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  constructor
  · rintro ⟨y, hy⟩
    have surj : Function.Surjective (F.truncSeries s) := Ideal.Quotient.mk_surjective
    obtain ⟨u, rfl⟩ := surj y
    have hd : PowerSeries.X ^ s.val ∣ f - k.val • u := by
      rw [← hz, map_sub, map_nsmul, nsmul_eq_mul, hy, sub_self]
    obtain ⟨v, hv⟩ := hd
    exact ⟨u, v, by rw [← hv, add_sub_cancel]⟩
  · rintro ⟨u, v, rfl⟩
    refine ⟨F.truncSeries s u, ?_⟩
    rw [map_add, map_nsmul, nsmul_eq_mul, (hz _).mpr (dvd_mul_right _ _), add_zero]

private theorem completeDual_restricted (φ : M →ₗ[A(F)] A(F)) {c : Iₐ(F,a) → M}
    (hc : F.CompletedModuleRestricted c) :
    Restricted (fun ν => F.truncSeries s (φ (c ν))) := by
  intro k
  apply (hc k s).subset
  intro ν hν h
  obtain ⟨u, v, huv⟩ := h
  apply hν
  exact (F.trunc_divisible s k _).mpr ⟨φ u, φ v, by rw [huv, map_add, map_nsmul, map_smul,
    smul_eq_mul]⟩

private theorem completeRestricted_of_dual {n : ℕ} (φ : Fin n → M →ₗ[A(F)] A(F))
    (v : Fin n → M) (hv : ∀ m, ∑ i, φ i m • v i = m) (c : Iₐ(F,a) → M)
    (hc : ∀ i s, Restricted fun ν => F.truncSeries s (φ i (c ν))) :
    F.CompletedModuleRestricted c := by
  intro k s
  refine (Set.finite_iUnion (fun i => hc i s k)).subset ?_
  intro ν hν
  by_contra hn
  have hd (i : Fin n) : (k.val : Aₛ(F,s)) ∣ F.truncSeries s (φ i (c ν)) := by
    by_contra hi
    exact hn (Set.mem_iUnion.mpr ⟨i, hi⟩)
  choose u w hw using fun i => (F.trunc_divisible s k _).mp (hd i)
  apply hν
  refine ⟨∑ i, u i • v i, ∑ i, w i • v i, (hv (c ν)).symm.trans ?_⟩
  simp only [hw, add_smul, nsmul_eq_mul, mul_smul, Nat.cast_smul_eq_nsmul,
    Finset.sum_add_distrib, Finset.smul_sum]

variable [Module.Finite A(F) M] [Module.Projective A(F) M]

/-- Paper: Complete Lemma I.3.4.2.2 and the paragraph on tensor products, pp. 93–94.
Expansion with finite projective A-coefficients on the full completed diagonal. -/
theorem completedModuleExpansion (x : Dx(F,a) ⊗[A(F)] M) :
    ∃! c, CompletedModuleSums x c :=
  tensorExpansion CompletedSums CompletedModuleSums (F.completedExpansion a)
    (F.completeDual a) (F.completeFinite a) x

/-- Paper: Complete Lemma I.3.4.2.2, pp. 93–94. Convergence with finite projective
coefficients on the full diagonal is equivalent to restriction modulo each hˢ. -/
theorem completedModuleSummable_iff (c : Iₐ(F,a) → M) :
    (∃! x : Dx(F,a) ⊗[A(F)] M, CompletedModuleSums x c) ↔ F.CompletedModuleRestricted c := by
  obtain ⟨n, φ, v, hv⟩ := finiteDual A(F) M
  constructor
  · rintro ⟨x, hx, _⟩
    exact F.completeRestricted_of_dual a φ v hv c fun i s =>
      F.sums_restricted a s (F.completeDual a (φ i) hx s)
  · intro hc
    choose y hy using fun i => ((F.completedSummable_iff a _).mpr
      (fun s => F.completeDual_restricted a s (φ i) hc)).exists
    have h := F.completeFinite a v y (fun i ν => φ i (c ν)) hy
    simp only [hv] at h
    refine ⟨_, h, fun x hx => ?_⟩
    refine (tensorOfDual φ v hv x).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [F.completedSums_unique a (F.completeDual a (φ i) hx) (hy i)]

/-- On a prefix of rows the full module-valued coefficient series still converges
for every fixed tuple of remaining indices. -/
theorem completedModulePrefixSummable {n m : ℕ}
    {x : Dx(F,⦋n + m⦌) ⊗[A(F)] M} {c : (Fin (n + m) → Fin F.dim → ℕ) → M}
    (hx : CompletedModuleSums x c) (w : Fin m → Fin F.dim → ℕ) :
    ∃! y : Dx(F,⦋n⦌) ⊗[A(F)] M, CompletedModuleSums y (fun v => c (Fin.append v w)) := by
  obtain ⟨d, φ, v, hv⟩ := finiteDual A(F) M
  have hc := F.completeRestricted_of_dual ⦋n + m⦌ φ v hv c fun i s =>
    F.sums_restricted _ s (F.completeDual _ (φ i) hx s)
  have hi : Function.Injective (fun u : Fin n → Fin F.dim → ℕ => Fin.append u w) := by
    intro u u' h
    funext i
    simpa only [Fin.append_left] using congrFun h (Fin.castAdd m i)
  exact (F.completedModuleSummable_iff ⦋n⦌ _).mpr fun k s => (hc k s).preimage hi.injOn

end CompletedCoefficients

end Masullo.ADII.Site.Frame
