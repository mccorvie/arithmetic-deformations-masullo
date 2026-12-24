module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Restriction
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Factorial_Imports

/-!
# The factorial limit at one joint precision

Complete Lemma II.3.7.1.1, p. 201. The powers of the Cartier equation dₚ
give reduction isomorphisms before joint completion. Since dₚ belongs to
(p,I), these give the quotient by each power of (p,I) as well.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory Masullo.PartII.Chapter2
open CompletedSupplements PrimeComparison

universe u

section
variable {R : Type u} [CommRing R] (S : Masullo.System R) (H : Ideal R)
  (n : ℕ → ℕ) (hn : Monotone n) (hle : ∀ m, S.level (n m) ≤ H ^ m)

private def pcs_eval (m : ℕ) : S.limit →+* R ⧸ H ^ m :=
  (Ideal.Quotient.factor (hle m)).comp (Pi.evalRingHom _ (n m) |>.comp S.limit.subtype)

include hn in
private theorem pcs_joint_lift :
    ∃ t : S.limit →+* AdicCompletion H R,
      (∀ x, t (S.of x) = algebraMap R _ x) ∧
      ∀ m x, AdicCompletion.evalₐ H m (t x) = Ideal.Quotient.factor (hle m) (x.val (n m)) := by
  have h {a b : ℕ} (hab : a ≤ b) :
      (Ideal.Quotient.factorPow H hab).comp (pcs_eval S H n hle b) =
        pcs_eval S H n hle a := by
    refine RingHom.ext fun x => ?_
    change Ideal.Quotient.factorPow H hab (Ideal.Quotient.factor (hle b) (x.val (n b))) =
      Ideal.Quotient.factor (hle a) (x.val (n a))
    rw [← S.compat x (hn hab)]
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (x.val (n b))
    rw [← hz]
    rfl
  let t := AdicCompletion.liftRingHom H (pcs_eval S H n hle) h
  have ht (m x) : AdicCompletion.evalₐ H m (t x) = pcs_eval S H n hle m x :=
    AdicCompletion.evalₐ_liftRingHom _ _ _ _ _
  exact ⟨t, fun x => AdicCompletion.ext_evalₐ fun m =>
    (ht m _).trans (AdicCompletion.evalₐ_of H m x).symm, ht⟩

private theorem pcs_kernel (d : R) (hd : d ∈ H)
    (hs : Function.Surjective (AllOrders.quotientLimitMap S d))
    (q : S.limit →+* R ⧸ H) (hq : ∀ x, q (S.of x) = Ideal.Quotient.mk H x) :
    RingHom.ker q = H.map S.of := by
  have hle : H.map S.of ≤ RingHom.ker q :=
    Ideal.map_le_iff_le_comap.mpr fun x hx => show q (S.of x) = 0 from
      (hq x).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  refine le_antisymm ?_ hle
  intro x hx
  obtain ⟨y, hy⟩ := hs (Ideal.Quotient.mk _ x)
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [AllOrders.quotientLimitMap_mk, Ideal.Quotient.eq] at hy
  have hz : S.of z - x ∈ H.map S.of :=
    (show Ideal.span {S.of d} ≤ H.map S.of by
      rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.mem_map_of_mem _ hd) hy
  have h : z ∈ H := Ideal.Quotient.eq_zero_iff_mem.mp
    ((hq z).symm.trans (show S.of z ∈ RingHom.ker q from
      (sub_add_cancel (S.of z) x) ▸ (RingHom.ker q).add_mem (hle hz) hx))
  exact sub_sub_cancel (S.of z) x ▸ (H.map S.of).sub_mem (Ideal.mem_map_of_mem _ h) hz

end

section
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}
  {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u}
  (U : AllOrders.Presentation G R σ) (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  (p : Nat.Primes)

local notation "F" => AllOrders.adams N σ k U.K
local notation "H" => Ideal.map (algebraMap A F) (Ideal.span {(p.val : A)} ⊔ G.I)
local notation "S" => U.system N k
local notation "n(" m ")" => PNat.natPred (chartOrder p m)

/-- The ordinary factorial limit has the same finite joint quotients as F.
The map computes its reduction from one explicit factorial order. -/
theorem factorial_joint_precision
    (hle : ∀ m : ℕ, (S).level n(m) ≤ H ^ m) :
    ∃ t : (S).limit →+* AdicCompletion H F,
      (∀ x, t ((S).of x) = algebraMap F _ x) ∧
      ∀ m, (∀ x, AdicCompletion.evalₐ H m (t x) = Ideal.Quotient.factor (hle m) (x.val n(m))) ∧
        RingHom.ker ((AdicCompletion.evalₐ H m).toRingHom.comp t) = (H ^ m).map (S).of := by
  have hn : Monotone fun m => n(m) := by
    intro a b hab
    exact PNat.natPred_le_natPred.mpr (Nat.mul_le_mul_right p.val (Nat.succ_le_succ hab))
  obtain ⟨t, ht, he⟩ := pcs_joint_lift (S) H _ hn hle
  refine ⟨t, ht, fun m => ⟨he m, ?_⟩⟩
  have hd : N.d p.val ∈ Ideal.span {(p.val : A)} ⊔ G.I := by
    have hr : Ideal.Quotient.mk G.I (N.d p.val) = Ideal.Quotient.mk G.I (p.val : A) := by
      simpa only [pow_one, zero_add, map_natCast] using N.residue_primePow p 0
    exact sub_add_cancel (N.d p.val) (p.val : A) ▸
      (Ideal.add_mem (Ideal.span {(p.val : A)} ⊔ G.I)
        (Ideal.mem_sup_right (Ideal.Quotient.eq.mp hr))
        (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
  apply pcs_kernel (S) (H ^ m) (algebraMap A F (N.d p.val ^ (m+1)))
  · rw [map_pow]
    exact (Ideal.pow_le_pow_right (Nat.le_succ m)) (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ hd) _)
  · exact (U.cartier_bijective N k p.val (m+1) p.property.one_lt (Nat.succ_pos _)).surjective
  · exact fun x => (congrArg (AdicCompletion.evalₐ H m) (ht x)).trans (AdicCompletion.evalₐ_of H m x)

end

section
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)
  (M : MarkedCharts f N k p J)

local notation "ℭ" => Masullo.PartII.Chapter2.Chart f
local notation "vars(" i ")" =>
  Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation "F(" i ")" => (AllOrders.adams N vars(i) k
  (Masullo.PartII.Chapter2.Chart.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)
local notation "n(" m ")" => PNat.natPred (chartOrder p m)
local notation "G₀(" i "," r ")" => N.factorialLevel k
  (Masullo.PartII.Chapter2.Chart.ideal_le_kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))) r

/-- The map from the ordinary factorial tower to the joint completion.
At precision m evaluation is surjective, with kernel the extended
m-th power of the joint ideal. -/
structure FactorialChartMap (R : Type u) [CommRing R] (B : ℕ+ → Ideal R) (I : Ideal R)
    (p : Nat.Primes) where
  S : Masullo.System R
  level (r : ℕ+) : S.level r.natPred = B r
  bound (m : ℕ) : S.level (chartOrder p m).natPred ≤ I ^ m
  t : S.limit →+* AdicCompletion I R
  of (x) : t (S.of x) = algebraMap R _ x
  kernel (m : ℕ) : RingHom.ker ((AdicCompletion.evalₐ I m).toRingHom.comp t) =
    (I ^ m).map S.of
  eval (m : ℕ) (x : S.limit) : AdicCompletion.evalₐ I m (t x) =
    Ideal.Quotient.factor (bound m) (x.val (chartOrder p m).natPred)

include M in
/-- Paper: Complete Lemma II.3.7.1.1, p. 201. The finite comparison for
the original factorial towers in both choices of Adams fractions. -/
theorem factorialChartMap_nonempty [Smooth f] (i : ℭ × SimplexCategory) :
    Nonempty (FactorialChartMap F(i) (fun r => G₀(i,r)) H(i) p) := by
  let := (chartScalars f i.1.U).toAlgebra
  let U : AllOrders.Presentation G (etaleAlgebra f i.1.U) vars(i) :=
    { finite := inferInstanceAs (Finite (Fin (i.2.len+1) × i.1.V))
      gen := fun t => t.2.val
      adjoin := by
        refine (Algebra.adjoin_range_eq_range_aeval (A ⧸ G.I)
          (fun t : vars(i) => (t.2.val : etaleAlgebra f i.1.U))).trans
            ((AlgHom.range_eq_top _).mpr ?_)
        intro z
        obtain ⟨x, hx⟩ := i.1.generates z
        let d : i.1.V → vars(i) := fun v => (0,v)
        exact ⟨MvPolynomial.rename d x, (MvPolynomial.eval₂Hom_rename
          (chartScalars f i.1.U) d (fun t => t.2.val) x).trans hx⟩
      smooth := etaleAlgebra_smooth f i.1.U }
  have hl (r : ℕ+) : (U.system N k).level r.natPred = G₀(i,r) := by
    rw [U.system_level, PNat.natPred_add_one]
    exact U.weighted_eq_factorialLevel N k r
  have hb (m : ℕ) : (U.system N k).level n(m) ≤ H(i) ^ m :=
    (hl (chartOrder p m)).le.trans (chartReduction f N k p J M i m).bound
  obtain ⟨t, ht, he⟩ := factorial_joint_precision U N k p hb
  exact ⟨⟨U.system N k, hl, hb, t, ht, fun m => (he m).2, fun m => (he m).1⟩⟩


/-- A comparison on the factorial limit specifies the map out of the
single factorial stage, since constant families surject onto that stage. -/
theorem factorialChartMap_unique (i : ℭ × SimplexCategory) (m : ℕ)
    (T : FactorialChartMap F(i) (fun r => G₀(i,r)) H(i) p)
    (q : (ModuleCat.uliftFunctor.{u+1,u} A).obj ((levelModules f N k).obj (i, OrderDual.toDual (chartOrder p m))) ⟶
      (ModuleCat.uliftFunctor.{u+1,u} A).obj (ModuleCat.of A (F(i) ⧸ H(i) ^ m)))
    (hq : ∀ x : T.S.limit,
      q.hom (ULift.up (Ideal.Quotient.factor (T.level (chartOrder p m)).le (x.val n(m)))) =
        ULift.up (AdicCompletion.evalₐ H(i) m (T.t x))) :
    q = (chartReduction f N k p J M i m).q := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  obtain ⟨x⟩ := x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (hq (T.S.of x)).trans ((congrArg ULift.up (T.eval m (T.S.of x))).trans
    ((chartReduction f N k p J M i m).hq (Ideal.Quotient.mk _ x)).symm)

/-- The comparison `T.t` sends the extended joint ideal `(p, I)` of the factorial limit into
the extended joint ideal of the joint completion. -/
theorem joint_le_comap (i : ℭ × SimplexCategory)
    (T : FactorialChartMap F(i) (fun r => G₀(i,r)) H(i) p) :
    (H(i)).map T.S.of ≤
      ((H(i)).map (algebraMap F(i) (AdicCompletion H(i) F(i)))).comap T.t := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, Ideal.mem_comap, T.of]
  exact Ideal.mem_map_of_mem _ hx

/-- Paper: Complete Lemma II.3.7.1.1, p. 201. The map from the factorial limit to the
joint `(p, I)`-completion induces a bijection modulo the extended joint ideal `(p, I)`. -/
theorem joint_residue_bijective (i : ℭ × SimplexCategory)
    (T : FactorialChartMap F(i) (fun r => G₀(i,r)) H(i) p) :
    Function.Bijective (Ideal.quotientMap (I := (H(i)).map T.S.of)
      ((H(i)).map (algebraMap F(i) (AdicCompletion H(i) F(i)))) T.t
      (joint_le_comap f N k p i T)) := by
  have := N.noetherian
  have hfg : (H(i)).FG := Ideal.FG.map (Ideal.fg_of_isNoetherianRing _) _
  refine ⟨Ideal.quotientMap_injective' ?_, fun y => ?_⟩
  · have hker : RingHom.ker (AdicCompletion.evalₐ H(i) 1).toRingHom =
        (H(i)).map (algebraMap F(i) (AdicCompletion H(i) F(i))) :=
      (AdicCompletion.ker_evalₐ_eq_map_powTC hfg 1).trans (congrArg (Ideal.map _) (pow_one H(i)))
    rw [← hker, RingHom.comap_ker, T.kernel, pow_one]
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hfg 1 x
    rw [pow_one] at ha
    refine ⟨Ideal.Quotient.mk _ (T.S.of a), ?_⟩
    rw [Ideal.quotientMap_mk, T.of]
    exact (Ideal.Quotient.eq.mpr ha).symm

end
end Masullo.ADIV.PrimewiseComparisonUncompleted
