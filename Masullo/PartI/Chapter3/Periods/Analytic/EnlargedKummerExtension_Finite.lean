module

public import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower
import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension_Finite_Imports

/-!
# Kummer covers for arbitrary finite lists of units

Complete I.3.5.3.1, p. 102, via BS Theorem 17.2, pp. 117–118.
The base A is already complete over O. The evaluation of the level-zero
torus in A need not be étale. Only the torus transition is used to
prove the torsor assertion. The integral pushouts are auxiliary models.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EnlargedKummer

open Ideal KummerTorus EtaleKummerTower TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Coordinates

open AddMonoidAlgebra Multiplicative

variable (p : ℕ) [Fact p.Prime] {R T : Type} [CommRing R] [CommRing T]
  [IsAdicComplete (span {(p : T)}) T] {d : ℕ} (n : ℕ)

local notation "H" => stage p d n
local notation "M" => AddMonoidAlgebra R H
local notation "Cₙ" => Torus(p, R, H)
local notation "N" => numerators p d n

/-- Two maps out of a completed finite torus agree if they agree on
coefficients and the chosen coordinate roots. -/
theorem torus_ext {u v : Cₙ →+* T}
    (hc : ∀ a, u (algebraMap R Cₙ a) = v (algebraMap R Cₙ a))
    (hx : ∀ i, u (coord p d R i n) = v (coord p d R i n)) : u = v := by
  let m : (Fin d → ℤ) → Cₙ := fun z => algebraMap M Cₙ (single (N z) 1)
  have hm (z w) : m (z + w) = m z * m w := by
    simp only [m, map_add, ← map_mul, single_mul_single, one_mul]
  have h0 : m 0 = 1 := by
    simp only [m, map_zero, ← AddMonoidAlgebra.one_def, map_one]
  let K : AddSubgroup (Fin d → ℤ) := {
    carrier := {z | u (m z) = v (m z)}
    zero_mem' := by simp only [Set.mem_ofPred_eq, h0, map_one]
    add_mem' := by
      intro x y a b
      simp only [Set.mem_ofPred_eq] at a b ⊢
      rw [hm, map_mul, map_mul, a, b]
    neg_mem' := by
      intro x a
      simp only [Set.mem_ofPred_eq] at a ⊢
      have hx' : m (-x) * m x = 1 := by rw [← hm, neg_add_cancel, h0]
      have hu : IsUnit (m x) := isUnit_of_mul_isUnit_right (hx'.symm ▸ isUnit_one : IsUnit (m (-x) * m x))
      apply (hu.map v).mul_left_inj.mp
      rw [← map_mul, ← a, ← map_mul, hx', map_one, map_one] }
  have ha (z) : z ∈ K := by
    rw [pi_eq_sum_univ' z]
    refine K.sum_mem fun i _ => K.zsmul_mem ?_ _
    have h := hx i
    rw [coord_eq] at h
    exact h
  apply completion_ext p
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add _ _ h k => rw [map_add, map_add, map_add, h, k]
  | single z r =>
    obtain ⟨z,rfl⟩ := (N).surjective z
    have eq : algebraMap M Cₙ (single (N z) r) = algebraMap R Cₙ r * m z := by
      rw [IsScalarTower.algebraMap_apply R M Cₙ]
      change _ = algebraMap M Cₙ (single 0 r) * algebraMap M Cₙ (single _ 1)
      rw [← map_mul, single_mul_single, zero_add, mul_one]
    rw [eq, map_mul, map_mul, hc, show u (m z) = v (m z) from ha z]

variable (b : R →+* T) (U : Fin d → Tˣ)

private def monomial : Multiplicative H →* T :=
  (Units.coeHom T).comp (MonoidHom.mk'
    (fun z : Multiplicative H => ∏ i, U i ^ ((N).symm z.toAdd i))
    (fun x y => by simp only [toAdd_mul, map_add, Pi.add_apply, zpow_add,
      Finset.prod_mul_distrib]))

/-- Evaluate the level n torus at a tuple of units. -/
def evaluate : Cₙ →+* T :=
  letI := b.toAlgebra
  extendTo p (AddMonoidAlgebra.lift R T H (monomial p n U)).toRingHom

theorem evaluate_coeff (a : R) : evaluate p n b U (algebraMap R Cₙ a) = b a := by
  let := b.toAlgebra
  rw [IsScalarTower.algebraMap_apply R M Cₙ]
  exact (extendTo_apply p (AddMonoidAlgebra.lift R T H (monomial p n U)).toRingHom _).trans
    (AlgHom.commutes _ a)

theorem evaluate_coord (i : Fin d) : evaluate p n b U (coord p d R i n) = (U i).val := by
  let := b.toAlgebra
  rw [coord_eq]
  refine (extendTo_apply p (AddMonoidAlgebra.lift R T H (monomial p n U)).toRingHom _).trans ?_
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, lift_single, one_smul]
  change (↑(∏ j, U j ^ ((N).symm (N (Pi.single i 1)) j)) : T) = _
  rw [AddEquiv.symm_apply_apply,
    Finset.prod_eq_single i (fun j _ h => by simp [Pi.single_eq_of_ne h]) (by simp),
    Pi.single_eq_same, zpow_one]

end Coordinates

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d e f : ℕ} (U : Fin d → Aˣ) (V : Fin e → Aˣ) (W : Fin f → Aˣ)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Dₙ" n:max => Torus(q, O, stage q d n)
local notation "Γ" k:max => gamma q k O

/-- The finite integral model used to present the generic cover. -/
scoped notation "Aux(" p ", " c ", " b ", " U ", " n ")" =>
  ChartRing p (evaluate p 0 b U)
    (AlgHom.toRingHom (transition p _ 𝒪[Cyclo.C c] (Nat.zero_le n)))

local notation "S" n:max => Aux(q, c, b, U, n)
local notation "μ" n:max => (Fin d → rootsOfUnity (q ^ n) O)

variable (n : ℕ)

/-- Structural map of the auxiliary model. -/
def base : A →+* S n := toric q _ _

/-- Map from the finite torus to the auxiliary model. -/
def factor : Dₙ n →+* S n := functions q _ _

theorem square : Square q (evaluate q 0 b U)
    (transition q d O (Nat.zero_le n)).toRingHom (base c b U n) (factor c b U n) :=
  chart q _ _

/-- Completion does not change this finite base change. -/
theorem ordinary : Square 0 (evaluate q 0 b U)
    (transition q d O (Nat.zero_le n)).toRingHom (base c b U n) (factor c b U n) := by
  let := (evaluate q 0 b U).toAlgebra
  let := baseAlgebra q d n O
  have hf := cycloFiniteFree c d n
  have := hf.1
  have := hf.2.1
  exact Square.finite q (Dₙ 0) A (Dₙ n) (square c b U n)

/-- The Kummer root labelled by i at level n. -/
def unitRoot (i : Fin d) : S n := factor c b U n (coord q d O i n)

theorem unitRoot_def (i : Fin d) :
    unitRoot c b U n i = factor c b U n (coord q d O i n) := by rfl

theorem factor_coeff (x : O) :
    factor c b U n (algebraMap O (Dₙ n) x) = base c b U n (b x) := by
  have h := (square c b U n).comm (algebraMap O (Dₙ 0) x)
  rw [evaluate_coeff] at h
  exact (congrArg (factor c b U n) ((transition q d O (Nat.zero_le n)).commutes x).symm).trans h.symm

theorem unitRoot_pow (i : Fin d) :
    unitRoot c b U n i ^ (q ^ n) = base c b U n (U i).val := by
  rw [unitRoot, ← map_pow, coord_pow_level]
  exact ((square c b U n).comm (coord q d O i 0)).symm.trans
    (congrArg (base c b U n) (evaluate_coord q 0 b U i))

theorem unitRoot_unit (i : Fin d) : IsUnit (unitRoot c b U n i) := by
  apply (isUnit_pow_iff (pow_ne_zero n hp.out.ne_zero)).mp
  rw [unitRoot_pow]
  exact (U i).isUnit.map _

theorem aux_ext {T : Type} [CommRing T] [IsAdicComplete (span {(q : T)}) T]
    {u v : S n →+* T} (ha : ∀ a, u (base c b U n a) = v (base c b U n a))
    (hx : ∀ i, u (unitRoot c b U n i) = v (unitRoot c b U n i)) : u = v := by
  apply (square c b U n).ext ha
  have h : u.comp (factor c b U n) = v.comp (factor c b U n) := by
    apply torus_ext q n _ hx
    intro a
    rw [RingHom.comp_apply, RingHom.comp_apply, factor_coeff, ha]
  exact DFunLike.congr_fun h

section

variable {D A R B : Type} [CommRing D] [CommRing A] [CommRing R] [CommRing B]
  [Algebra D A] [Algebra D R] {l : A →+* B} {r : R →+* B}

private theorem finite_left [Module.Finite D R]
    (s : Square 0 (algebraMap D A) (algebraMap D R) l r) : l.Finite := by
  let := l.toAlgebra
  let := zero_complete B
  let := zero_complete (A ⊗[D] R)
  let t := Square.tensor 0 D A R
  let e : A ⊗[D] R ≃ₐ[A] B := AlgEquiv.ofCommutes (t.equiv s) (t.equiv_left s)
  exact Module.Finite.equiv e.toLinearEquiv

end

theorem base_finite : (base c b U n).Finite := by
  let := (evaluate q 0 b U).toAlgebra
  let := baseAlgebra q d n O
  have := (cycloFiniteFree c d n).1
  exact finite_left (D := Dₙ 0) (A := A) (R := Dₙ n) (ordinary c b U n)

section Lift

variable {T : Type} [CommRing T] [IsAdicComplete (span {(p.val : T)}) T]
  (a : A →+* T) (x : Fin d → Tˣ)

/-- A choice of roots over A in a complete ring defines a map out of the model. -/
def liftRoots (h : ∀ i, (x i).val ^ (q ^ n) = a (U i).val) : S n →+* T :=
  (square c b U n).desc a (evaluate q n (a.comp b) x) (by
    suffices a.comp (evaluate q 0 b U) =
        (evaluate q n (a.comp b) x).comp (transition q d O (Nat.zero_le n)).toRingHom from
      DFunLike.congr_fun this
    apply torus_ext q 0
    · intro y
      simp only [RingHom.comp_apply, evaluate_coeff, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, AlgHom.commutes]
    · intro i
      simp only [RingHom.comp_apply, evaluate_coord, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, ← coord_pow_level, map_pow, h])

theorem liftRoots_base (h : ∀ i, (x i).val ^ (q ^ n) = a (U i).val) (y : A) :
    liftRoots c b U n a x h (base c b U n y) = a y :=
  (square c b U n).left _ _ _ _

theorem liftRoots_root (h : ∀ i, (x i).val ^ (q ^ n) = a (U i).val) (i : Fin d) :
    liftRoots c b U n a x h (unitRoot c b U n i) = (x i).val :=
  ((square c b U n).right _ _ _ _).trans (evaluate_coord q n (a.comp b) x i)

end Lift

section Steps

variable {m n k : ℕ}

/-- Transition induced by inclusion of exponent lattices. -/
def advance (h : m ≤ n) : S m →+* S n :=
  (square c b U m).desc (base c b U n)
    ((factor c b U n).comp (transition q d O h).toRingHom)
    (fun x => ((square c b U n).comm x).trans
      (congrArg (factor c b U n) (transition_comp q d O (Nat.zero_le m) h x).symm))

theorem advance_base (h : m ≤ n) (x : A) :
    advance c b U h (base c b U m x) = base c b U n x :=
  (square c b U m).left _ _ _ _

theorem advance_factor (h : m ≤ n) (x : Dₙ m) :
    advance c b U h (factor c b U m x) = factor c b U n (transition q d O h x) :=
  (square c b U m).right _ _ _ _

theorem advance_id (x : S n) : advance c b U (le_refl n) x = x := by
  suffices advance c b U (le_refl n) = RingHom.id _ from DFunLike.congr_fun this x
  apply (square c b U n).ext (advance_base c b U _)
  intro a
  rw [advance_factor, transition_id, RingHom.id_apply]

theorem advance_comp (h : m ≤ n) (k' : n ≤ k) (x : S m) :
    advance c b U k' (advance c b U h x) = advance c b U (h.trans k') x := by
  suffices (advance c b U k').comp (advance c b U h) = advance c b U (h.trans k') from
    DFunLike.congr_fun this x
  apply (square c b U m).ext
  · intro y
    rw [RingHom.comp_apply, advance_base, advance_base, advance_base]
  · intro y
    rw [RingHom.comp_apply, advance_factor, advance_factor, advance_factor, transition_comp]

theorem advance_root (n : ℕ) (i : Fin d) :
    advance c b U n.le_succ (unitRoot c b U n i) = unitRoot c b U (n+1) i ^ q := by
  rw [unitRoot, unitRoot, advance_factor, ← coord_pow, map_pow]

end Steps

/-- Full product of the finite root groups acting over A. -/
def finiteTwist : μ n →* (S n ≃ₐ[ℤ] S n) :=
  (square c b U n).induced (finiteAction q n) (fixes_base q d n)

theorem finiteTwist_base (t : μ n) (x : A) :
    finiteTwist c b U n t (base c b U n x) = base c b U n x :=
  (square c b U n).induced_left _ _ _ _

theorem finiteTwist_factor (t : μ n) (x : Dₙ n) :
    finiteTwist c b U n t (factor c b U n x) = factor c b U n (finiteAction q n t x) :=
  (square c b U n).induced_right _ _ _ _

theorem finiteTwist_root (t : μ n) (i : Fin d) :
    finiteTwist c b U n t (unitRoot c b U n i) =
      base c b U n (b (t i).val.val) * unitRoot c b U n i := by
  rw [unitRoot, finiteTwist_factor, finiteAction_coord, map_mul, factor_coeff]

/-- Generic Kummer extension Kₙ(U). -/
scoped notation "Kn(" p ", " c ", " b ", " U ", " n ")" =>
  GenericRing p Aux(p, c, b, U, n)

local notation "K" n:max => Kn(q, c, b, U, n)

/-- Paper: BS Theorem 17.2, p. 118. After inverting p the finite
extension is the base change of the torus Kummer map. -/
theorem genericSquare :
    Square 0 (localMap q (GenericRing q (Dₙ 0)) (GenericRing q A) (evaluate q 0 b U))
      (localMap q (GenericRing q (Dₙ 0)) (GenericRing q (Dₙ n))
        (transition q d O (Nat.zero_le n)).toRingHom)
      (localMap q (GenericRing q A) (K n) (base c b U n))
      (localMap q (GenericRing q (Dₙ n)) (K n) (factor c b U n)) :=
  (ordinary c b U n).generic q

/-- Paper: BS Theorem 17.2, p. 118. The finite étale torsor with one
root-group factor for every entry, including the extra units. -/
theorem torsor :
    letI : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    letI := awayAlgebra q (GenericRing q A) (K n) (base c b U n)
    letI := awayAction q (K n) (finiteTwist c b U n)
    letI := awayComm q (GenericRing q A) (K n) (base c b U n)
      (finiteTwist c b U n) (finiteTwist_base c b U n)
    TauCeti.Algebra.IsFiniteEtaleTorsor (μ n) (GenericRing q A) (K n) := by
  let : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  exact (ordinary c b U n).torsor q (finiteAction q n) (finiteTwist c b U n)
    (fixes_base q d n) (finiteTwist_base c b U n) (finiteTwist_factor c b U n)
    (cycloTorsor c d n)

/-- A map over A on all auxiliary levels, respecting the transitions. -/
@[ext] structure TowerMap where
  app : ∀ n, S n →+* Aux(q, c, b, V, n)
  over : ∀ n a, app n (base c b U n a) = base c b V n a
  natural : ∀ {m n} (h : m ≤ n) x,
    app n (advance c b U h x) = advance c b V h (app m x)

namespace TowerMap

variable {c b U V W}

/-- Identity of a tower. -/
def identity (c : Cyclo p) (b : 𝒪[c.C] →+* A) (U : Fin d → Aˣ) : TowerMap c b U U where
  app _ := RingHom.id _
  over _ _ := rfl
  natural _ _ := rfl

/-- Composition over the fixed formal base. -/
def comp (g : TowerMap c b V W) (f : TowerMap c b U V) : TowerMap c b U W where
  app n := (g.app n).comp (f.app n)
  over n a := by rw [RingHom.comp_apply, f.over, g.over]
  natural h x := by rw [RingHom.comp_apply, f.natural, g.natural, RingHom.comp_apply]

theorem comp_apply (g : TowerMap c b V W) (f : TowerMap c b U V) (n : ℕ) (x : S n) :
    (g.comp f).app n x = g.app n (f.app n x) := by rfl

theorem identity_apply (n : ℕ) (x : S n) : (identity c b U).app n x = x := by rfl

theorem ext_roots {f g : TowerMap c b U V}
    (h : ∀ n i, f.app n (unitRoot c b U n i) = g.app n (unitRoot c b U n i)) : f = g := by
  apply TowerMap.ext
  funext n
  exact aux_ext c b U n (fun a => (f.over n a).trans (g.over n a).symm) (h n)

end TowerMap

/-- A compatible sequence of finite twists. -/
def twistMap (t : Γ d) : TowerMap c b U U where
  app n := (finiteTwist c b U n (t.val n)).toAlgHom.toRingHom
  over n := finiteTwist_base c b U n _
  natural {m n} h x := by
    let σ (j) := (finiteTwist c b U j (t.val j)).toAlgHom.toRingHom
    suffices (σ n).comp (advance c b U h) = (advance c b U h).comp (σ m) from
      DFunLike.congr_fun this x
    apply (square c b U m).ext
    · intro a
      change finiteTwist c b U n _ (advance c b U h (base c b U m a)) =
        advance c b U h (finiteTwist c b U m _ (base c b U m a))
      rw [advance_base, finiteTwist_base, finiteTwist_base, advance_base]
    · intro a
      change finiteTwist c b U n _ (advance c b U h (factor c b U m a)) =
        advance c b U h (finiteTwist c b U m _ (factor c b U m a))
      rw [advance_factor, finiteTwist_factor, finiteAction_transition,
        finiteTwist_factor, advance_factor]

theorem twistMap_apply (t : Γ d) (x : S n) :
    (twistMap c b U t).app n x = finiteTwist c b U n (t.val n) x := by rfl

theorem twistMap_one : twistMap c b U 1 = TowerMap.identity c b U := by
  apply TowerMap.ext_roots
  intro n i
  rw [twistMap_apply, TowerMap.identity_apply]
  change finiteTwist c b U n 1 _ = _
  rw [map_one]
  rfl

theorem twistMap_mul (t s : Γ d) :
    twistMap c b U (t*s) = (twistMap c b U t).comp (twistMap c b U s) := by
  apply TowerMap.ext_roots
  intro n i
  rw [TowerMap.comp_apply, twistMap_apply, twistMap_apply, twistMap_apply,
    Subgroup.coe_mul, Pi.mul_apply, map_mul]
  rfl

section Reindex

variable (j : Fin d → Fin e)

private def reindexAt (h : ∀ i, V (j i) = U i) : S n →+* Aux(q, c, b, V, n) :=
  liftRoots c b U n (base c b V n) (fun i => (unitRoot_unit c b V n (j i)).unit)
    (fun i => by rw [← h i]; exact unitRoot_pow c b V n (j i))

private theorem reindexAt_base (h : ∀ i, V (j i) = U i) (a : A) :
    reindexAt c b U V n j h (base c b U n a) = base c b V n a :=
  liftRoots_base c b U n _ _ _ _

private theorem reindexAt_root (h : ∀ i, V (j i) = U i) (i : Fin d) :
    reindexAt c b U V n j h (unitRoot c b U n i) = unitRoot c b V n (j i) :=
  liftRoots_root c b U n _ _ _ _

/-- Reindexing may identify labels. In particular it accepts any inclusion
of unit lists without requiring the longer list to be an étale frame. -/
def reindex (h : ∀ i, V (j i) = U i) : TowerMap c b U V where
  app n := reindexAt c b U V n j h
  over n := reindexAt_base c b U V n j h
  natural {m n} l x := by
    induction l with
    | refl => rw [advance_id, advance_id]
    | @step n l ih =>
      have e : (reindexAt c b U V (n+1) j h).comp (advance c b U n.le_succ) =
          (advance c b V n.le_succ).comp (reindexAt c b U V n j h) := by
        apply aux_ext c b U n
        · intro a
          rw [RingHom.comp_apply, advance_base, reindexAt_base, RingHom.comp_apply,
            reindexAt_base, advance_base]
        · intro i
          rw [RingHom.comp_apply, advance_root, map_pow, reindexAt_root, RingHom.comp_apply,
            reindexAt_root, advance_root]
      rw [← advance_comp c b U l n.le_succ, ← advance_comp c b V l n.le_succ,
        ← RingHom.comp_apply, e, RingHom.comp_apply, ih]

theorem reindex_root (h : ∀ i, V (j i) = U i) (i : Fin d) :
    (reindex c b U V j h).app n (unitRoot c b U n i) = unitRoot c b V n (j i) :=
  reindexAt_root c b U V n j h i

theorem reindex_id :
    reindex c b U U id (fun _ => rfl) = TowerMap.identity c b U := by
  apply TowerMap.ext_roots
  intro n i
  rw [reindex_root, TowerMap.identity_apply, id_eq]

theorem reindex_comp (h : ∀ i, V (j i) = U i) (l : Fin e → Fin f) (hl : ∀ i, W (l i) = V i) :
    (reindex c b V W l hl).comp (reindex c b U V j h) =
      reindex c b U W (l ∘ j) (fun i => (hl _).trans (h i)) := by
  apply TowerMap.ext_roots
  intro n i
  rw [TowerMap.comp_apply, reindex_root, reindex_root, reindex_root, Function.comp_apply]

/-- Restrict the compatible root-group coordinates to the selected labels. -/
def project : Γ e →* Γ d where
  toFun t := ⟨fun n i => t.val n (j i), fun n i => t.property n (j i)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem project_apply (t : Γ e) (i : Fin d) :
    (project c j t).val n i = t.val n (j i) := by rfl

theorem reindex_twist (h : ∀ i, V (j i) = U i) (t : Γ e) :
    (twistMap c b V t).comp (reindex c b U V j h) =
      (reindex c b U V j h).comp (twistMap c b U (project c j t)) := by
  apply TowerMap.ext_roots
  intro n i
  rw [TowerMap.comp_apply, TowerMap.comp_apply, reindex_root, twistMap_apply, twistMap_apply,
    finiteTwist_root, finiteTwist_root, map_mul, TowerMap.over, reindex_root, project_apply]

end Reindex

end Masullo.Foundations.PrismaticSite.EnlargedKummer
