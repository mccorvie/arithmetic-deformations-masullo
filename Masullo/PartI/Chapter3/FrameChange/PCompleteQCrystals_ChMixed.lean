module

public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChMixed_Comparison
import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChMixed_Imports

/-! # Chatzistamatiou crystal comparison for two toric lifts

Complete, Lemma I.3.5.7.3, p. 113. Truncation and passage to the integral
lattice use the same finite diagonal as the cocycle and the horizontal
identity. The final theorem chooses the mixed objects for all pairs.
-/

public section
noncomputable section

namespace Masullo.ADII.Scholze.PComplete.Ch

open CategoryTheory Opposite ModuleCat
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open MixedTest MixedFrameJets
open scoped TensorProduct

local notation "Rp(" p "," R ")" => AdicCompletion (Ideal.span {((Subtype.val p : ℕ) : R)}) R

local instance instPrimeFactChMain (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))
local notation "χ(" f ")" => ρ(InducedCategory.Hom.hom f)
variable {p : Nat.Primes} {R : Type} [CommRing R]
variable {d e : ℕ} {F : ZFrame d R} {G : ZFrame e R}

local notation "cut(" A "," m ")" => AdjoinRoot ((Polynomial.X : Polynomial A) ^ (m : ℕ))
local notation "rat(" p "," R ")" => Localization.Away ((Subtype.val p : ℕ) : Rp(p,R))
local notation "K(" p "," R "," m ")" => cut(rat(p,R),m)
local notation "π(" L "," p "," R "," m ")" => Lift.reduce L (algebraMap Rp(p,R) rat(p,R)) m
local notation "ι(" L "," m ")" => Lift.reduce L (RingHom.id _) m

variable {a : Lift p F} {b : Lift p G}

variable {X : QObj F}

local notation "down(" p "," R "," h ")" => parameterMap (RingHom.id rat(p,R)) h

section Precision

/-- A map from the overlap is determined on the completed lift, since
the only extra scalar inverted there is p. -/
private theorem pqc347_overlap_ext (a : Lift p F) (l : ℕ)
    {W : Type} [CommRing W] {u v : K(p,R,l) →+* W}
    (h : u.comp π(a,p,R,l) = v.comp π(a,p,R,l)) : u = v := by
  have eq (z : Polynomial Rp(p,R)) :
      π(a,p,R,l) (a.chart z) =
        AdjoinRoot.mk _ (z.map (algebraMap Rp(p,R) rat(p,R))) := by
    change AdjoinRoot.mk _ (PowerSeries.trunc l (PowerSeries.map _
      (a.chart.symm (a.chart _)))) = _
    rw [RingEquiv.symm_apply_apply, AdjoinRoot.mk_eq_mk, Polynomial.X_pow_dvd_iff]
    intro i hi
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hi, PowerSeries.coeff_map,
      Polynomial.coeff_coe, Polynomial.coeff_map, sub_self]
  apply AdjoinRoot.ringHom_ext
  · apply IsLocalization.ringHom_ext (Submonoid.powers (p.val : Rp(p,R)))
    ext1 x
    have he := RingHom.congr_fun h (a.chart (Polynomial.C x : Polynomial Rp(p,R)))
    rw [RingHom.comp_apply, RingHom.comp_apply, eq, Polynomial.map_C, AdjoinRoot.mk_C] at he
    exact he
  · have he := RingHom.congr_fun h (a.chart (Polynomial.X : Polynomial Rp(p,R)))
    rw [RingHom.comp_apply, RingHom.comp_apply, eq, Polynomial.map_X, AdjoinRoot.mk_X] at he
    exact he

/-- The order-zero jet transition agrees with ordinary parameter truncation.
It suffices to compare the two maps on one leg of the envelope. -/
private theorem pqc347_diag_truncate (P : ChMixed a b) {l m : ℕ} (hm : 1 ≤ m) (hl : m ≤ l) :
    down(p,R,hl).comp (diagonalMap (T := P.T.obj) P.E P.ring l (hm.trans hl)) =
      diagonalMap (T := P.T.obj) P.E P.ring m hm := by
  let e := RingEquiv.ofBijective (toDiagonal p.val 2 R l)
    (toDiagonal_bijective (0 : Fin 2) l)
  let t := truncateJet (p := p.val) (n := 2) (R := R) (le_refl 0) hl
  let u := (toDiagonal p.val 2 R m).comp (t.comp e.symm.toRingHom)
  have hu : u.comp (diagonalMap (T := P.T.obj) P.E P.ring l (hm.trans hl)) =
      diagonalMap (T := P.T.obj) P.E P.ring m hm := by
    ext1 z
    change toDiagonal p.val 2 R m (t
      (e.symm (e (evaluate P.E 0 l (hm.trans hl) (P.ring z))))) =
        toDiagonal p.val 2 R m (evaluate P.E 0 m hm (P.ring z))
    rw [RingEquiv.symm_apply_apply]
    exact congrArg (toDiagonal p.val 2 R m)
      (RingHom.congr_fun (evaluation_truncate P.E (le_refl 0) hl hm) (P.ring z))
  have h : down(p,R,hl) = u := by
    apply pqc347_overlap_ext a l
    erw [reduce_truncate, ← P.leg₀ l (hm.trans hl), ← RingHom.comp_assoc, hu, P.leg₀]
  rw [h, hu]

/-- Changing the target of a two-sided scalar extension commutes with
specializing the isomorphism, even for different source rings. -/
private theorem pqc347_evaluate_change {A D E K W : Type}
    [CommRing A] [CommRing D] [CommRing E] [CommRing K] [CommRing W]
    {M : ModuleCat.{0} A} {N : ModuleCat.{0} D} {a : A →+* E} {b : D →+* E}
    {s : A →+* K} {t : D →+* K} {s' : A →+* W} {t' : D →+* W}
    {g : E →+* K} {g' : E →+* W} (f : K →+* W) (hf : f.comp g = g')
    (hs : g.comp a = s) (ht : g.comp b = t) (hs' : g'.comp a = s') (ht' : g'.comp b = t')
    (ha : f.comp s = s') (hb : f.comp t = t')
    (w : (extendScalars b).obj N ≅ (extendScalars a).obj M) (x : (extendScalars t).obj N) :
    (TaylorCrystal.evaluate g' hs' ht' w).hom (changeScalars f hb N x) =
      changeScalars f ha M ((TaylorCrystal.evaluate g hs ht w).hom x) := by
  subst g'
  have he : push f hb N ≫ (restrictScalars f).map (TaylorCrystal.evaluate _ hs' ht' w).hom =
      (TaylorCrystal.evaluate _ hs ht w).hom ≫ push f ha M := by
    apply ExtendScalars.hom_ext
    intro v
    change (TaylorCrystal.evaluate _ hs' ht' w).hom (push f hb N (gen t N v)) =
      changeScalars f ha M ((TaylorCrystal.evaluate _ hs ht w).hom (gen t N v))
    rw [push_gen, TaylorCrystal.evaluate_gen, TaylorCrystal.evaluate_gen, changeScalars_comp g f hs ha hs']
  exact congrArg (fun l ↦ l x) he

end Precision

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. Clause c4. For all positive
precisions m ≤ l the mixed comparisons commute with reduction. -/
theorem chComparison_truncate (A : ChAssociated p X) (P : ChMixed A.source b)
    {l m : ℕ} (hm : 1 ≤ m) (hl : m ≤ l)
    (v : (extendScalars π(b,p,R,l)).obj (chValue A.crystal b.chTest)) :
    (chComparison A.crystal P m hm).hom
        (changeScalars down(p,R,hl) (reduce_truncate b hl) _ v) =
      changeScalars down(p,R,hl) (reduce_truncate A.source hl) _
        ((chComparison A.crystal P l (hm.trans hl)).hom v) := by
  exact pqc347_evaluate_change _ (pqc347_diag_truncate P hm hl)
    (P.leg₀ l (hm.trans hl)) (P.leg₁ l (hm.trans hl)) (P.leg₀ m hm) (P.leg₁ m hm)
    (reduce_truncate A.source hl) (reduce_truncate b hl) (chMixedIso A.crystal P) v

section IntegralComparison

open TaylorCrystal (LogData moved moved_gen moved_scalar)

variable {U V : Type} [CommRing U] [CommRing V] {m : ℕ}

private theorem pqc_gen_surjective {A : Type} [CommRing A] {j : A →+* U}
    (hj : Function.Surjective j) (N : ModuleCat.{0} A) : Function.Surjective (gen j N) := by
  let := j.toAlgebra
  intro x
  change U ⊗[A] N at x
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, ((extendRestrictScalarsAdj j).unit.app N).hom.map_add _ _⟩
  | tmul u v =>
    obtain ⟨a, rfl⟩ := hj u
    refine ⟨a • v, ?_⟩
    change (1 : U) ⊗ₜ[A] (a • v) = j a ⊗ₜ[A] v
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl

private theorem pqc_moved_injective {A : Type} [CommRing A] {j : A →+* U} {l : A →+* V}
    {f : U →+* V} (hf : Function.Injective f) (hl : f.comp j = l)
    (N : ModuleCat.{0} A) [Module.Projective A N] :
    Function.Injective (moved j f hl N) := by
  let := j.toAlgebra
  let := l.toAlgebra
  let t : U →ₐ[A] V := { f with commutes' := RingHom.congr_fun hl }
  let e := MixedTriple.tensorIso j rfl N
  have he (x : U ⊗[A] N) : moved j f hl N (e.hom x) =
      (MixedTriple.tensorIso l rfl N).hom (t.toLinearMap.rTensor N x) :=
    TaylorCrystal.tensor_change N rfl rfl t hl x
  intro x y hxy
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective x
  obtain ⟨w, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective y
  rw [he, he] at hxy
  exact congrArg e.hom (Module.Flat.rTensor_preserves_injective_linearMap t.toLinearMap hf
    ((ConcreteCategory.bijective_of_isIso (MixedTriple.tensorIso l rfl N).hom).injective hxy))

/-- The denominator bound makes every required integer invertible on the lattice. -/
private theorem pqc_factorial_unit (p : Nat.Primes) (R : Type) [CommRing R] {m : ℕ}
    (hp : m + 1 < p.val) : IsUnit ((m+1).factorial : cut(Rp(p,R),m)) := by
  let N := (m+1).factorial
  have hn : ¬ p.val ∣ N := mt p.property.dvd_factorial.mp (not_le.mpr hp)
  have h := (Nat.isCoprime_iff_coprime.mpr
    (p.property.coprime_iff_not_dvd.mpr hn).symm).map (Int.castRingHom Rp(p,R))
  simp only [map_natCast] at h
  obtain ⟨a, b, he⟩ := h
  have := MixedJets.padic_complete p.val R
  have hu : IsUnit (N : Rp(p,R)) := by
    apply isUnit_of_mul_isUnit_right (x := a)
    apply Ideal.isUnit_of_sub_one_mem_jacobson
    rw [show a * (N : Rp(p,R)) - 1 = -(b * p.val) by
      rw [← he, sub_add_eq_sub_sub, sub_self, zero_sub]]
    exact IsAdicComplete.le_jacobson (Ideal.span {(p.val : Rp(p,R))})
      (neg_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  simpa only [map_natCast] using hu.map (AdjoinRoot.of ((Polynomial.X : Polynomial Rp(p,R)) ^ m))

private theorem pqc_log_data (hm : 1 ≤ m) (hu : IsUnit ((m+1).factorial : U))
    (t : U) (ht : t ^ m = 0) : ∃ P : LogData m U, P.h = t := by
  let inv (k : ℕ) := Ring.inverse (k : U)
  let u := ∑ j ∈ Finset.range m, (-1 : U)^j * t^j * inv (j+1)
  have unit : IsUnit u := by
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hm)
    | succ n =>
      have ht' : t ∈ nilradical U := mem_nilradical.mpr ⟨_, ht⟩
      dsimp only [u, inv]
      rw [Finset.sum_range_succ', pow_zero, pow_zero, one_mul, one_mul, zero_add,
        Nat.cast_one, Ring.inverse_one]
      refine IsNilpotent.isUnit_add_one (mem_nilradical.mp ?_)
      refine Ideal.sum_mem _ fun k _ => ?_
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
        (Ideal.pow_mem_of_mem _ ht' _ (Nat.succ_pos k)))
  refine ⟨⟨t, inv, u, Ring.inverse u, ht, ?_, rfl, Ring.mul_inverse_cancel _ unit⟩, rfl⟩
  intro k _ hk
  exact Ring.mul_inverse_cancel _ (isUnit_of_dvd_unit (Nat.cast_dvd_cast hk) hu)

/-- Restrict an additive operator that preserves a lattice, using a surjection
onto that lattice to test stability. -/
private theorem pqc_restrict_op {M N W : Type} [AddCommGroup M] [AddCommGroup N]
    (g : M →+ N) (hg : Function.Injective g) (s : W → M) (hs : Function.Surjective s)
    (T : N →+ N) (D : W → W) (h : ∀ w, T (g (s w)) = g (s (D w))) :
    ∃ t : M →+ M, (∀ w, t (s w) = s (D w)) ∧ ∀ x, g (t x) = T (g x) := by
  have he (x : M) : ∃ y, g y = T (g x) := by
    obtain ⟨w, rfl⟩ := hs x
    exact ⟨_, (h w).symm⟩
  choose t ht using he
  refine ⟨AddMonoidHom.mk' t (fun x y => hg ?_), fun w => hg ((ht _).trans (h w)), ht⟩
  rw [ht, map_add g, map_add T, map_add g, ht, ht]

/-- Inverses appearing in the finite series are unique, even though LogData
also stores a choice of values at unused indices. -/
private theorem pqc_log_map {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module U M] [Module V N] (P : LogData m U) (Q : LogData m V)
    (f : U →+* V) (hh : f P.h = Q.h) (g : M →+ N) (hg : ∀ a v, g (a • v) = f a • g v)
    (D : M →+ M) (T : N →+ N) (hd : ∀ v, g (D v) = T (g v)) (x : U) (v : M) :
    g (P.log x D v) = Q.log (f x) T (g v) := by
  have hi (j : ℕ) (hj : j ∈ Finset.range m) : f (P.inv (j+1)) = Q.inv (j+1) := by
    have hdiv := Nat.dvd_factorial (Nat.succ_pos j)
      (Nat.succ_le_succ (Finset.mem_range.mp hj).le)
    apply inv_unique _ (Q.cancel _ (Nat.succ_pos j) hdiv)
    rw [← map_natCast f, ← map_mul, P.cancel _ (Nat.succ_pos j) hdiv, map_one]
  have hu : f P.u = Q.u := by
    rw [P.series, Q.series, map_sum]
    exact Finset.sum_congr rfl fun j hj => by
      rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow, hh, hi j hj]
  have hw : f P.w = Q.w := by
    apply inv_unique _ Q.unit
    rw [← hu, ← map_mul, P.unit, map_one]
  have he (n : ℕ) : g ((fun y => x • D y)^[n] v) =
      (fun y => f x • T y)^[n] (g v) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hg, hd, ih]
  rw [LogData.log_apply, LogData.log_apply, hg, hw, map_sum]
  apply congrArg (Q.w • ·)
  exact Finset.sum_congr rfl fun j hj => by
    rw [hg, hd, he, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, hh, hi j hj]

/-- Restrict the rational Jackson operators and their rules to an integral
quotient, then compare both divided logarithms. -/
private theorem pqc_restrict_log (C : ChCrystal p R) (L : Lift p F)
    {j : B(L.T) →+* U} {l : B(L.T) →+* V} {f : U →+* V}
    (hf : Function.Injective f) (hl : f.comp j = l) (hj : Function.Surjective j)
    (hm : 1 ≤ m) (hu : IsUnit ((m+1).factorial : U)) (Q : ChLogarithm C L m l) :
    let g := moved j f hl (chValue C L.chTest)
    ∃ P : ChLogarithm C L m j, ∀ i x,
      (∀ v, g (P.coeff.log x (P.D i) v) = Q.coeff.log (f x) (Q.D i) (g v)) ∧
      (∀ z, f (P.coeff.log x (P.scalar i) z) = Q.coeff.log (f x) (Q.scalar i) (f z)) := by
  let g := moved j f hl (chValue C L.chTest)
  have : Module.Projective B(L.T) (chValue C L.chTest) := (C.property.2 (op (op L.chTest))).2
  have hg : Function.Injective g := pqc_moved_injective hf hl _
  have hh : f (j (L.chart PowerSeries.X)) = Q.coeff.h :=
    (RingHom.congr_fun hl _).trans Q.parameter.symm
  obtain ⟨P, hp⟩ := pqc_log_data hm hu (j (L.chart PowerSeries.X))
    (hf (by rw [map_pow, hh, Q.coeff.nil, map_zero]))
  have hP : f P.h = Q.coeff.h := (congrArg f hp).trans hh
  choose s hs hs' using fun i => pqc_restrict_op f.toAddMonoidHom hf j hj (Q.scalar i)
    (Q.original.scalar i) (fun r => by
      exact (congrArg (Q.scalar i) (RingHom.congr_fun hl r)).trans
        ((Q.scalar_base i r).trans (RingHom.congr_fun hl _).symm))
  choose D hD hD' using fun i => pqc_restrict_op g hg (gen j (chValue C L.chTest))
    (pqc_gen_surjective hj _) (Q.D i) (Q.original.D i) (fun v => by
      rw [moved_gen, moved_gen, Q.generators])
  have hsf (i) (z : U) : f (s i z) = Q.scalar i (f z) := hs' i z
  refine ⟨⟨Q.original, P, hp, s, D, hs, hD, ?_, ?_⟩, fun i x => ⟨?_, ?_⟩⟩
  · intro i r v
    apply hg
    rw [hD', moved_scalar, Q.rule, map_add, moved_scalar, moved_scalar, hsf, hD',
      map_add, map_mul, map_mul, hP, hsf, ← RingHom.comp_apply f j, hl]
  · intro i r z
    apply hf
    rw [hsf, map_mul, Q.scalar_rule, map_add, map_mul, hsf, map_mul, map_add, map_mul,
      map_mul, hP, hsf, ← RingHom.comp_apply f j, hl, hsf]
  · exact pqc_log_map P Q.coeff f hP g (moved_scalar _ _ _ _) (D i) (Q.D i) (hD' i) x
  · exact pqc_log_map P Q.coeff f hP f.toAddMonoidHom (map_mul f)
      (s i) (Q.scalar i) (hsf i) x

/-- Descend the horizontal identity through the injective map of lattices. -/
private theorem pqc_horizontal_of_inclusion (C : ChCrystal p R) (a : Lift p F) (b : Lift p G)
    {j : B(a.T) →+* U} {l : B(b.T) →+* U} {j' : B(a.T) →+* V} {l' : B(b.T) →+* V}
    {f : U →+* V} (hf : Function.Injective f)
    (ha : f.comp j = j') (hb : f.comp l = l') (hj : Function.Surjective j)
    (hl : Function.Surjective l) (hm : 1 ≤ m) (hu : IsUnit ((m+1).factorial : U))
    (u : (extendScalars l).obj (chValue C b.chTest) ⟶ (extendScalars j).obj (chValue C a.chTest))
    (v : (extendScalars l').obj (chValue C b.chTest) ⟶ (extendScalars j').obj (chValue C a.chTest))
    (hv : ChHorizontal C a b m j' l' v)
    (he : ∀ x, v (moved l f hb _ x) = moved j f ha _ (u x)) :
    ChHorizontal C a b m j l u := by
  obtain ⟨A, B', h⟩ := hv
  obtain ⟨P, hP⟩ := pqc_restrict_log C a hf ha hj hm hu A
  obtain ⟨Q, hQ⟩ := pqc_restrict_log C b hf hb hl hm hu B'
  have : Module.Projective B(a.T) (chValue C a.chTest) := (C.property.2 (op (op a.chTest))).2
  refine ⟨P, Q, fun i x => ?_⟩
  apply pqc_moved_injective hf ha (chValue C a.chTest)
  rw [(hP i _).1, ← he, ← RingHom.comp_apply f j, ha, h, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [moved_scalar, (hP i _).2, ← he, (hQ t _).1, ← RingHom.comp_apply f j, ha,
    ← RingHom.comp_apply f l, hb]

/-- Recover both legs from the integral image of the diagonal. -/
private theorem pqc_integral_map (P : ChMixed a b) (hm : 1 ≤ m) (hp : m + 1 < p.val)
    (hi : Function.Injective (diagonalInclusion p.val R m)) :
    ∃ t : B(P.T.obj) →+* cut(Rp(p,R),m),
      (diagonalInclusion p.val R m).comp t = diagonalMap (T := P.T.obj) P.E P.ring m hm ∧
      t.comp χ(P.left) = ι(a,m) ∧ t.comp χ(P.right) = ι(b,m) := by
  let f := diagonalInclusion p.val R m
  let q := diagonalMap (T := P.T.obj) P.E P.ring m hm
  have h (x : B(P.T.obj)) : ∃ y, f y = q x :=
    (evaluation_integral P.E hm hp).2 ⟨P.ring x, rfl⟩
  choose t ht using h
  let u : B(P.T.obj) →+* cut(Rp(p,R),m) :=
    { toFun := t
      map_zero' := hi ((ht 0).trans ((map_zero q).trans (map_zero f).symm))
      map_one' := hi ((ht 1).trans ((map_one q).trans (map_one f).symm))
      map_mul' := fun x y => hi ((ht (x * y)).trans ((map_mul q x y).trans
        ((congrArg₂ (· * ·) (ht x) (ht y)).symm.trans (map_mul f _ _).symm)))
      map_add' := fun x y => hi ((ht (x + y)).trans ((map_add q x y).trans
        ((congrArg₂ (· + ·) (ht x) (ht y)).symm.trans (map_add f _ _).symm))) }
  have he : f.comp u = q := RingHom.ext ht
  refine ⟨u, he, ?_, ?_⟩
  · have e : f.comp (u.comp χ(P.left)) = f.comp ι(a,m) := by
      rw [← RingHom.comp_assoc, he]
      exact (P.leg₀ m hm).trans (reduce_inclusion a m).symm
    exact RingHom.ext fun z => hi (RingHom.congr_fun e z)
  · have e : f.comp (u.comp χ(P.right)) = f.comp ι(b,m) := by
      rw [← RingHom.comp_assoc, he]
      exact (P.leg₁ m hm).trans (reduce_inclusion b m).symm
    exact RingHom.ext fun z => hi (RingHom.congr_fun e z)

end IntegralComparison

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. Clause c5. For p > m+1
the comparison and its inverse are integral. The integral isomorphism is
horizontal for the integral logarithms and induces the specified rational
comparison under the lattice inclusions. -/
theorem chComparison_integral (A : ChAssociated p X) (P : ChMixed A.source b)
    (m : ℕ) (hm : 1 ≤ m) (hp : m + 1 < p.val) :
    ∃ f : (extendScalars ι(b,m)).obj (chValue A.crystal b.chTest) ≅
        (extendScalars ι(A.source,m)).obj (chValue A.crystal A.source.chTest),
      ChHorizontal A.crystal A.source b m ι(A.source,m) ι(b,m) f.hom ∧
      ∀ v, (chComparison A.crystal P m hm).hom
        (changeScalars (diagonalInclusion p.val R m) (reduce_inclusion b m) _ v) =
        changeScalars (diagonalInclusion p.val R m) (reduce_inclusion A.source m) _ (f.hom v) := by
  have hi := pqc_inclusion_injective F p m
  obtain ⟨t, ht, ha, hb⟩ := pqc_integral_map P hm hp hi
  let f := TaylorCrystal.evaluate t ha hb (chMixedIso A.crystal P)
  have he := pqc347_evaluate_change _ ht ha hb (P.leg₀ m hm) (P.leg₁ m hm)
    (reduce_inclusion A.source m) (reduce_inclusion b m) (chMixedIso A.crystal P)
  refine ⟨f, ?_, he⟩
  exact pqc_horizontal_of_inclusion A.crystal A.source b hi
    (reduce_inclusion A.source m) (reduce_inclusion b m)
    (pqc_reduce_surjective A.source m) (pqc_reduce_surjective b m) hm
    (pqc_factorial_unit p R hp) f.hom _ (chComparison_horizontal A P m hm) he

/-- Choose the coproduct furnished by the mixed envelope for each pair of lifts. -/
def chosenMixed (a : Lift p F) (b : Lift p G) : ChMixed a b :=
  Classical.choice (chMixed_exists a b)

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. For an associated crystal and
any second lift, the comparison is an isomorphism, is horizontal, satisfies
the cocycle for every third lift, commutes with reduction, and has a horizontal
integral form when p > m+1. No overlap data are required as hypotheses. -/
theorem chComparison_unconditional (A : ChAssociated p X) (b : Lift p G)
    (m : ℕ) (hm : 1 ≤ m) :
    let P := chosenMixed A.source b
    IsIso (chComparison A.crystal P m hm).hom ∧
    ChHorizontal A.crystal A.source b m π(A.source,p,R,m) π(b,p,R,m)
      (chComparison A.crystal P m hm).hom ∧
    (∀ {k : ℕ} {H : ZFrame k R} (c : Lift p H),
      (chComparison A.crystal (chosenMixed b c) m hm).hom ≫
        (chComparison A.crystal P m hm).hom =
      (chComparison A.crystal (chosenMixed A.source c) m hm).hom) ∧
    (∀ {l : ℕ} (hl : m ≤ l)
        (v : (extendScalars π(b,p,R,l)).obj (chValue A.crystal b.chTest)),
      (chComparison A.crystal P m hm).hom
          (changeScalars down(p,R,hl) (reduce_truncate b hl) _ v) =
        changeScalars down(p,R,hl) (reduce_truncate A.source hl) _
          ((chComparison A.crystal P l (hm.trans hl)).hom v)) ∧
    (m + 1 < p.val →
      ∃ f : (extendScalars ι(b,m)).obj (chValue A.crystal b.chTest) ≅
          (extendScalars ι(A.source,m)).obj (chValue A.crystal A.source.chTest),
        ChHorizontal A.crystal A.source b m ι(A.source,m) ι(b,m) f.hom ∧
        ∀ v, (chComparison A.crystal P m hm).hom
          (changeScalars (diagonalInclusion p.val R m) (reduce_inclusion b m) _ v) =
          changeScalars (diagonalInclusion p.val R m) (reduce_inclusion A.source m) _ (f.hom v)) := by
  intro P
  exact ⟨chComparison_isIso A P m hm, chComparison_horizontal A P m hm,
    fun {_ _} c => chComparison_mul A P (chosenMixed b c) (chosenMixed A.source c) m hm,
    fun {_} hl v => chComparison_truncate A P hm hl v, chComparison_integral A P m hm⟩

end Masullo.ADII.Scholze.PComplete.Ch
