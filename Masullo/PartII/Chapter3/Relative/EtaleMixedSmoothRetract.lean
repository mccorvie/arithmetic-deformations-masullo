module

public import Masullo.GeneralBases.Sec6_SlotTower
public import Mathlib.CategoryTheory.Retract
import Mathlib.RingTheory.Smooth.AdicCompletion

/-!
# Smooth presentation towers as retracts of polynomial towers

GB Remark 2.2.2 and Proposition 5.2.1 use factorial quotients of the PD envelope.
We keep the parameters at every level, numbering the first quotient by zero.
For the affine calculation in Complete II.3.5.2.2, p. 189, the finitely many
relations of a smooth algebra allow one to specialize a single formal section
to all levels. Only the polynomial tower needs a frame.
-/

public section
noncomputable section

namespace Masullo.CrystalPresentation

open CategoryTheory Crystalline Opposite
open scoped Pointwise

universe u
variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
variable (T : CrystalPresentation S)

/-- The parameter map regarded as an algebra map over the PD base. -/
@[expose] def parameters (n : ℕ) : T.P →ₐ[A] (T.fiber n).B :=
  { __ := T.parameterMap n, commutes' := fun _ ↦ rfl }

/-- The augmentation recovers the original presentation. -/
theorem augmentation_parameters (n : ℕ) :
    (T.fiber n).augmentation.comp (T.parameters n) = T.π :=
  AlgHom.toRingHom_injective (Cris.presentation_augmentation S T.π T.surjective
    ⟨(n+1).factorial, Nat.factorial_pos _⟩ ⟨n+1, Nat.succ_pos _⟩).choose_spec.1

/-- Paper: GB §3.2, p. 10. The factorial bound holds at the indicated precision. -/
theorem fiber_bound (n : ℕ) : Slot.Bound (T.fiber n) n :=
  truncatedCompatibleEnvelope_smul_pdFiltration_eq_bot A (algebraMap A T.P)
    (RingHom.ker T.π.toRingHom) ⟨(n+1).factorial, Nat.factorial_pos _⟩ ⟨n+1, Nat.succ_pos _⟩

/-- Paper: GB Remark 2.2.2, p. 7. For a target satisfying the factorial bound,
every algebra lift of the presentation extends uniquely to a crystalline map. -/
theorem fiber_lifts (r : ℕ) (X : Cris S) (hb : Slot.Bound X r)
    (f : T.P →ₐ[A] X.B) (hf : X.augmentation.comp f = T.π) :
    ∃! h : T.fiber r ⟶ X, ∀ t, h.hom (T.parameterMap r t) = f t := by
  let m : ℕ+ := ⟨(r+1).factorial, Nat.factorial_pos _⟩
  let n : ℕ+ := ⟨r+1, Nat.succ_pos _⟩
  let J := RingHom.ker T.π.toRingHom
  let U : CompatibleTarget A (algebraMap A T.P) J := {
    object := X.B
    map := f.toRingHom
    carries := Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
      rw [← X.ker_eq]
      exact RingHom.mem_ker.mpr ((AlgHom.congr_fun hf x).trans (RingHom.mem_ker.mp hx))
    compat := f.comp_algebraMap ▸ X.compatible }
  obtain ⟨g, ⟨hg, hpd⟩, hu⟩ := truncatedCompatibleEnvelope_existsUnique A _ J m n U hb
  let l : (T.fiber r).B →ₐ[A] X.B :=
    { __ := g
      commutes' := fun a ↦ (DFunLike.congr_fun hg (algebraMap A T.P a)).trans (f.commutes a) }
  have hl (t) : l (T.parameterMap r t) = f t := DFunLike.congr_fun hg t
  let Y := T.fiber r
  have hover : X.augmentation.comp l = Y.augmentation := by
    apply AlgHom.ext
    intro y
    obtain ⟨t, ht⟩ := T.surjective (Y.augmentation y)
    have ha : Y.augmentation (T.parameterMap r t) = Y.augmentation y :=
      (AlgHom.congr_fun (T.augmentation_parameters r) t).trans ht
    have hz : y - T.parameterMap r t ∈ Y.B.ideal := by
      rw [← Y.ker_eq]
      exact RingHom.mem_ker.mpr ((map_sub Y.augmentation _ _).trans (sub_eq_zero.mpr ha.symm))
    have hm := hpd.ideal_comp (Ideal.mem_map_of_mem g hz)
    have hh : X.augmentation (l (y - T.parameterMap r t)) = 0 :=
      RingHom.mem_ker.mp (X.ker_eq.symm ▸ hm)
    rw [map_sub l, map_sub X.augmentation, hl, sub_eq_zero] at hh
    exact hh.trans ((AlgHom.congr_fun hf t).trans ht)
  refine ⟨⟨l, hpd, hover⟩, hl, fun h hh ↦ ?_⟩
  exact Cris.Hom.ext (AlgHom.toRingHom_injective (hu h.hom.toRingHom ⟨RingHom.ext hh, h.pd⟩))

/-- Maps to a bounded target are determined by their values on the parameters. -/
theorem fiber_ext {r : ℕ} {Z : Cris S} (hz : Slot.Bound Z r) (f g : T.fiber r ⟶ Z)
    (h : ∀ t, f.hom (T.parameterMap r t) = g.hom (T.parameterMap r t)) : f = g :=
  (T.fiber_lifts r Z hz (g.hom.comp (T.parameters r))
    (by rw [← AlgHom.comp_assoc, g.over, T.augmentation_parameters])).unique h (fun _ ↦ rfl)

/-- Reduction to lower factorial precision. -/
@[expose] def reduce {n m : ℕ} (h : m ≤ n) : T.fiber n ⟶ T.fiber m :=
  (T.fiber_lifts n _ ((T.fiber_bound m).mono h) (T.parameters m)
    (T.augmentation_parameters m)).choose

/-- Reduction sends each parameter to its residue. -/
theorem reduce_parameter {n m : ℕ} (h : m ≤ n) (t : T.P) :
    (T.reduce h).hom (T.parameterMap n t) = T.parameterMap m t :=
  (T.fiber_lifts n _ ((T.fiber_bound m).mono h) (T.parameters m)
    (T.augmentation_parameters m)).choose_spec.1 t

/-- Paper: GB Proposition 5.2.1, p. 28. The inverse system of factorial thickenings
for a single copy of the smooth presentation. -/
@[expose] def factorialTower : ℕᵒᵖ ⥤ Cris S where
  obj n := T.fiber n.unop
  map a := T.reduce (leOfHom a.unop)
  map_id n := T.fiber_ext (T.fiber_bound n.unop) _ _ (T.reduce_parameter _)
  map_comp {n m k} a b := by
    have ha := leOfHom a.unop
    have hb := leOfHom b.unop
    apply T.fiber_ext ((T.fiber_bound k.unop).mono (hb.trans ha))
    intro t
    exact (T.reduce_parameter (hb.trans ha) t).trans
      ((congrArg (T.reduce hb).hom (T.reduce_parameter ha t)).trans
        (T.reduce_parameter hb t)).symm

/-- The tower transition on a presentation parameter. -/
theorem factorialTower_map {n m : ℕᵒᵖ} (a : n ⟶ m) (t : T.P) :
    (T.factorialTower.map a).hom (T.parameterMap n.unop t) = T.parameterMap m.unop t :=
  T.reduce_parameter (leOfHom a.unop) t

variable {T} {U V : CrystalPresentation S}

/-- Compatible algebra lifts into a second tower give a unique natural transformation. -/
theorem factorialTower_lifts (f : ∀ n, T.P →ₐ[A] (U.fiber n).B)
    (hf : ∀ n, (U.fiber n).augmentation.comp (f n) = T.π)
    (hc : ∀ {n m} (h : m ≤ n) t, (U.reduce h).hom (f n t) = f m t) :
    ∃! g : T.factorialTower ⟶ U.factorialTower,
      ∀ n t, (g.app n).hom (T.parameterMap n.unop t) = f n.unop t := by
  choose g hg hu using fun n ↦ T.fiber_lifts n _ (U.fiber_bound n) (f n) (hf n)
  have nat {n m : ℕᵒᵖ} (a : n ⟶ m) :
      T.factorialTower.map a ≫ g m.unop = g n.unop ≫ U.factorialTower.map a := by
    have h := leOfHom a.unop
    apply T.fiber_ext ((U.fiber_bound m.unop).mono h)
    intro t
    exact ((congrArg (g m.unop).hom (T.reduce_parameter h t)).trans (hg m.unop t)).trans
      ((congrArg (U.reduce h).hom (hg n.unop t)).trans (hc h t)).symm
  refine ⟨⟨fun n ↦ g n.unop, fun _ _ a ↦ nat a⟩, fun n ↦ hg n.unop, fun k hk ↦ ?_⟩
  exact NatTrans.ext (funext fun n ↦ hu n.unop (k.app n) (hk n))

/-- A homomorphism of presenting algebras over the quotient induces a tower map. -/
@[expose] def factorialTowerMap (f : T.P →ₐ[A] U.P) (hf : U.π.comp f = T.π) :
    T.factorialTower ⟶ U.factorialTower :=
  (factorialTower_lifts (T := T) (U := U) (fun n ↦ (U.parameters n).comp f)
    (fun n ↦ by rw [← AlgHom.comp_assoc, augmentation_parameters, hf])
    (fun h t ↦ U.reduce_parameter h (f t))).choose

/-- Substitution on the parameters of a factorial quotient. -/
theorem factorialTowerMap_apply (f : T.P →ₐ[A] U.P) (hf : U.π.comp f = T.π)
    (n : ℕᵒᵖ) (t : T.P) :
    ((factorialTowerMap f hf).app n).hom (T.parameterMap n.unop t) =
      U.parameterMap n.unop (f t) :=
  (factorialTower_lifts (T := T) (U := U) (fun n ↦ (U.parameters n).comp f)
    (fun n ↦ by rw [← AlgHom.comp_assoc, augmentation_parameters, hf])
    (fun h t ↦ U.reduce_parameter h (f t))).choose_spec.1 n t

/-- The identity substitution acts trivially. -/
theorem factorialTowerMap_id (T : CrystalPresentation S) :
    factorialTowerMap (T := T) (U := T) (AlgHom.id A T.P) rfl = 𝟙 T.factorialTower :=
  NatTrans.ext (funext fun n ↦ T.fiber_ext (T.fiber_bound n.unop) _ _
    (factorialTowerMap_apply (T := T) (U := T) _ rfl n))

/-- Composition of substitutions gives composition of tower maps. -/
theorem factorialTowerMap_comp (f : T.P →ₐ[A] U.P) (hf : U.π.comp f = T.π)
    (g : U.P →ₐ[A] V.P) (hg : V.π.comp g = U.π) :
    factorialTowerMap f hf ≫ factorialTowerMap g hg =
      factorialTowerMap (T := T) (U := V) (g.comp f)
        (by rw [← AlgHom.comp_assoc, hg, hf]) := by
  apply NatTrans.ext
  funext n
  apply T.fiber_ext (V.fiber_bound n.unop)
  intro t
  exact ((congrArg ((factorialTowerMap g hg).app n).hom (factorialTowerMap_apply f hf n t)).trans
    (factorialTowerMap_apply g hg n (f t))).trans
    (factorialTowerMap_apply (T := T) (U := V) (g.comp f) _ n t).symm

section Polynomial

variable {d : ℕ} (q : MvPolynomial (Fin d) A →ₐ[A] S.R)

/-- The smooth presentation attached to a finite polynomial surjection. -/
@[expose] def polynomial (hq : Function.Surjective q) : CrystalPresentation S where
  P := MvPolynomial (Fin d) A
  smooth := ⟨inferInstance, inferInstance⟩
  π := q
  surjective := hq

/-- The polynomial variables give a framing at every factorial precision. -/
@[expose] def polynomialFraming (hq : Function.Surjective q) :
    Slot.Framing (polynomial q hq).factorialTower (Fin d) where
  bounded n := (polynomial q hq).fiber_bound n.unop
  x n i := (polynomial q hq).parameterMap n.unop (MvPolynomial.X i)
  change a i := (polynomial q hq).factorialTower_map a (MvPolynomial.X i)
  lifts n Z hz v hv := by
    let W := polynomial q hq
    let f := MvPolynomial.aeval (R := A) v
    have hx (i) : f (MvPolynomial.X i) = v i := MvPolynomial.aeval_X v i
    have hf : Z.augmentation.comp f = q := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, hx]
      exact (hv i).trans (AlgHom.congr_fun (W.augmentation_parameters n.unop) _)
    obtain ⟨g, hg, hu⟩ := W.fiber_lifts n.unop Z hz f hf
    refine ⟨g, fun i ↦ (hg (MvPolynomial.X i)).trans (hx i), fun k hk ↦ hu k ?_⟩
    have he : k.hom.comp (W.parameters n.unop) = f :=
      MvPolynomial.algHom_ext (fun i ↦ (hk i).trans (hx i).symm)
    exact AlgHom.congr_fun he

end Polynomial

section Adic

open AdicCompletion

variable {R P Q : Type u} [CommRing R] [CommRing P] [CommRing Q]
  [Algebra R P] [Algebra R Q]

/-- Evaluating in a ring which kills a power of the ideal only reads a
finite residue. Every later representative gives the same answer. -/
private theorem specialize {B : Type u} [CommRing B] [Algebra R B]
    (I : Ideal Q) (f : Q →ₐ[R] B) (m : ℕ) (h : I ^ m ≤ RingHom.ker f) :
    ∃ l : AdicCompletion I Q →ₐ[R] B, ∀ x : AdicCauchySequence I Q,
      ∀ k ≥ m, l (AdicCompletion.mk I Q x) = f (x.val k) := by
  let g := Ideal.Quotient.liftₐ (I ^ m) f (fun _ ha ↦ RingHom.mem_ker.mp (h ha))
  refine ⟨g.comp ((evalₐ I m).restrictScalars R), fun x k hk ↦ ?_⟩
  change g (evalₐ I m (AdicCompletion.mk I Q x)) = _
  rw [evalₐ_mk, ← AdicCompletion.Ideal.mk_eq_mk I hk x]
  rfl

private theorem kerProj_mk (p : Q →ₐ[R] P) (hp : Function.Surjective p)
    (x : AdicCauchySequence (RingHom.ker p) Q) (k : ℕ) (hk : 1 ≤ k) :
    kerProj hp (AdicCompletion.mk _ Q x) = p (x.val k) := by
  let I := RingHom.ker p
  have e : evalₐ I 1 (AdicCompletion.mk I Q x) = evalₐ I 1 (of I Q (x.val k)) := by
    rw [evalₐ_mk, evalₐ_of, AdicCompletion.Ideal.mk_eq_mk I hk x]
  exact (congrArg (fun y ↦ Ideal.quotientKerAlgEquivOfSurjective hp
    (Ideal.Quotient.factor (show I ^ 1 ≤ I by rw [pow_one]) y)) e).trans (kerProj_of hp _)

/-- A single formal section admits a common polynomial representative
at any two prescribed precisions, still mapping to the original element. -/
private theorem commonRepresentatives [Algebra.FormallySmooth R P]
    (p : Q →ₐ[R] P) (hp : Function.Surjective p)
    (B : ℕ → Type u) [∀ n, CommRing (B n)] [∀ n, Algebra R (B n)]
    (f : ∀ n, Q →ₐ[R] B n)
    (h : ∀ n, ∃ m : ℕ, (RingHom.ker p) ^ m ≤ RingHom.ker (f n)) :
    ∃ l : ∀ n, P →ₐ[R] B n, ∀ n m x, ∃ y, p y = x ∧ l n x = f n y ∧ l m x = f m y := by
  let I := RingHom.ker p
  obtain ⟨s, hs⟩ := Algebra.FormallySmooth.exists_kerProj_comp_eq_id p hp
  choose e he using h
  choose g hg using fun n ↦ specialize I (f n) (e n) (he n)
  refine ⟨fun n ↦ (g n).comp s, fun n m x ↦ ?_⟩
  obtain ⟨a, ha⟩ := mk_surjective I Q (s x)
  let k := max 1 (max (e n) (e m))
  refine ⟨a.val k, ?_, ?_, ?_⟩
  · exact (kerProj_mk p hp a k (le_max_left _ _)).symm.trans
      ((congrArg (kerProj hp) ha).trans (AlgHom.congr_fun hs x))
  · exact (congrArg (g n) ha.symm).trans
      (hg n a k ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (congrArg (g m) ha.symm).trans
      (hg m a k ((le_max_right _ _).trans (le_max_right _ _)))

end Adic

section Relations

/-- Only the finitely generated ideal of relations has to vanish to some
power. The whole augmentation ideal need only be nil. -/
private theorem relations_vanish (p : U.P →ₐ[A] T.P) (hp : Function.Surjective p)
    (hπ : T.π.comp p = U.π) (n : ℕ) :
    ∃ m : ℕ, (RingHom.ker p) ^ m ≤ RingHom.ker (U.parameters n) := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_
    (Algebra.FinitePresentation.ker_fG_of_surjective p hp)
  intro x hx
  have hz : U.parameters n x ∈ (U.fiber n).B.ideal := by
    rw [← (U.fiber n).ker_eq]
    apply RingHom.mem_ker.mpr
    exact (AlgHom.congr_fun (U.augmentation_parameters n) x).trans
      ((AlgHom.congr_fun hπ x).symm.trans
        ((congrArg T.π (RingHom.mem_ker.mp hx)).trans (map_zero _)))
  have hpow := pow_max_eq_zero_of_smul_pdFiltration_eq_bot (U.fiber n).B.dividedPowers
    (Nat.factorial_pos (n+1)) (Nat.succ_pos n) (U.fiber_bound n) _ hz
  exact ⟨_, RingHom.mem_ker.mpr ((map_pow (U.parameters n) x _).trans hpow)⟩

end Relations

/-- Every surjective map of smooth presentations splits on factorial towers.
The chosen section need only exist formally along the kernel. -/
theorem factorialTowerMap_section (p : U.P →ₐ[A] T.P) (hp : Function.Surjective p)
    (hπ : T.π.comp p = U.π) :
    ∃ i : T.factorialTower ⟶ U.factorialTower,
      i ≫ factorialTowerMap p hπ = 𝟙 T.factorialTower := by
  obtain ⟨l, hl⟩ := commonRepresentatives p hp (fun n ↦ (U.fiber n).B)
    U.parameters (relations_vanish p hp hπ)
  have ho (n) : (U.fiber n).augmentation.comp (l n) = T.π := by
    apply AlgHom.ext
    intro x
    obtain ⟨y, hy, he, _⟩ := hl n n x
    exact (congrArg (U.fiber n).augmentation he).trans
      ((AlgHom.congr_fun (U.augmentation_parameters n) y).trans
        ((AlgHom.congr_fun hπ y).symm.trans (congrArg T.π hy)))
  have hc {n m} (h : m ≤ n) (x) : (U.reduce h).hom (l n x) = l m x := by
    obtain ⟨y, _, hn, hm⟩ := hl n m x
    exact (congrArg (U.reduce h).hom hn).trans ((U.reduce_parameter h y).trans hm.symm)
  obtain ⟨i, hi, _⟩ := factorialTower_lifts (T := T) (U := U) l ho hc
  refine ⟨i, NatTrans.ext (funext fun n ↦ T.fiber_ext (T.fiber_bound n.unop) _ _ ?_)⟩
  intro x
  obtain ⟨y, hy, he, _⟩ := hl n.unop n.unop x
  exact (congrArg ((factorialTowerMap p hπ).app n).hom ((hi n x).trans he)).trans
    ((factorialTowerMap_apply p hπ n y).trans (congrArg (T.parameterMap n.unop) hy))

/-- Each smooth tower is a retract of the tower of a finite polynomial
presentation of the same algebra. -/
theorem polynomial_retract (T : CrystalPresentation S) :
    ∃ (d : ℕ) (q : MvPolynomial (Fin d) A →ₐ[A] S.R) (hq : Function.Surjective q),
      Nonempty (Retract T.factorialTower (polynomial q hq).factorialTower) := by
  obtain ⟨d, p, hp, _⟩ := Algebra.FinitePresentation.out (R := A) (A := T.P)
  let q := T.π.comp p
  have hq : Function.Surjective q := T.surjective.comp hp
  let W := polynomial q hq
  obtain ⟨i, hi⟩ := factorialTowerMap_section (T := T) (U := W) p hp rfl
  exact ⟨d, q, hq, ⟨⟨i, factorialTowerMap (T := W) (U := T) p rfl, hi⟩⟩⟩

/-- A finite framing is available on a tower of which the given smooth
tower is a retract in the functor category. -/
theorem framed_retract (T : CrystalPresentation S) :
    ∃ (d : ℕ) (F : ℕᵒᵖ ⥤ Cris S), Nonempty (Slot.Framing F (Fin d)) ∧
      Nonempty (Retract T.factorialTower F) := by
  obtain ⟨d, q, hq, h⟩ := T.polynomial_retract
  exact ⟨d, _, ⟨polynomialFraming q hq⟩, h⟩

/-- Every pair of smooth presentations admits a comparison on the entire
tower. Lift polynomial generators through the target presentation. -/
theorem nonempty_factorialTower_hom (T U : CrystalPresentation S) :
    Nonempty (T.factorialTower ⟶ U.factorialTower) := by
  obtain ⟨d, q, hq, ⟨r⟩⟩ := T.polynomial_retract
  choose v hv using fun i ↦ U.surjective (q (MvPolynomial.X i))
  let f := MvPolynomial.aeval (R := A) v
  have hf : U.π.comp f = q := MvPolynomial.algHom_ext fun i ↦
    (congrArg U.π (MvPolynomial.aeval_X v i)).trans (hv i)
  exact ⟨r.i ≫ factorialTowerMap (T := polynomial q hq) (U := U) f hf⟩

end Masullo.CrystalPresentation
