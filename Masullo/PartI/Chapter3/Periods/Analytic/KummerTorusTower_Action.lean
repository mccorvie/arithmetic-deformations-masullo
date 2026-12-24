module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Lattice
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

/-!
# The Kummer action

BS Theorem 17.2, p. 118. The inverse limit is the subgroup of the
product cut out by the p-th power compatibility equations.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.KummerTorus

open AddMonoidAlgebra Multiplicative

section Twist

variable (p : ℕ) {R M : Type} [CommRing R] [AddCommGroup M]

/-- Extend a monomial twist across p-adic completion. -/
def twist (χ : Multiplicative M →* Rˣ) : Torus(p, R, M) →ₐ[R] Torus(p, R, M) :=
  extend p (charTwist χ).toAlgHom

theorem twist_of (χ : Multiplicative M →* Rˣ) (a : AddMonoidAlgebra R M) :
    twist p χ (algebraMap _ _ a) = algebraMap _ _ (charTwist χ a) :=
  extend_of p (charTwist χ).toAlgHom a

theorem twist_single (χ : Multiplicative M →* Rˣ) (m : M) (r : R) :
    twist p χ (algebraMap (AddMonoidAlgebra R M) _ (single m r)) =
      algebraMap _ _ (single m ((χ (ofAdd m) : R) * r)) := by
  rw [twist, extend_of, AlgEquiv.coe_toAlgHom, charTwist_single]

theorem twist_comp (χ ψ : Multiplicative M →* Rˣ) (x : Torus(p, R, M)) :
    twist p χ (twist p ψ x) = twist p (χ * ψ) x := by
  have eq : (charTwist χ).toAlgHom.comp (charTwist ψ).toAlgHom =
      (charTwist (χ * ψ)).toAlgHom := AlgHom.ext (charTwist_charTwist χ ψ)
  rw [twist, twist, twist, extend_comp, eq]

theorem twist_one (x : Torus(p, R, M)) : twist p 1 x = x := by
  rw [twist, charTwist_one]
  exact extend_id p x (R := R)

theorem twist_push {N : Type} [AddCommGroup N] (f : M →+ N)
    (χ : Multiplicative N →* Rˣ) (x : Torus(p, R, M)) :
    twist p χ (push p R f x) = push p R f (twist p (χ.comp f.toMultiplicative) x) := by
  have eq : (charTwist χ).toAlgHom.comp (mapDomainAlgHom R R f) =
      (mapDomainAlgHom R R f).comp (charTwist (χ.comp f.toMultiplicative)).toAlgHom := by
    ext g
    simp
  rw [twist, twist, push_eq, extend_comp, extend_comp, eq]

/-- Characters act through R-algebra automorphisms. -/
def twists : (Multiplicative M →* Rˣ) →* (Torus(p, R, M) ≃ₐ[R] Torus(p, R, M)) where
  toFun χ := AlgEquiv.ofAlgHom (twist p χ) (twist p χ⁻¹)
    (AlgHom.ext fun x => by rw [AlgHom.comp_apply, twist_comp, mul_inv_cancel, twist_one]; rfl)
    (AlgHom.ext fun x => by rw [AlgHom.comp_apply, twist_comp, inv_mul_cancel, twist_one]; rfl)
  map_one' := AlgEquiv.ext (twist_one p)
  map_mul' χ ψ := AlgEquiv.ext fun x => (twist_comp p χ ψ x).symm

theorem twists_apply (χ : Multiplicative M →* Rˣ) (x : Torus(p, R, M)) :
    twists p χ x = twist p χ x := by rfl

end Twist

variable (p d : ℕ) [hp : Fact p.Prime] (R : Type) [CommRing R]

local notation "μ" n:max => (Fin d → rootsOfUnity (p ^ n) R)
local notation "A" n:max => Torus(p, R, stage p d n)
local notation "B" => Torus(p, R, lattice p d)

/-- The inverse limit of the root groups, with the subspace topology
from the finite levels when R is a Hausdorff topological domain. -/
@[expose] def gamma : Subgroup (∀ n : ℕ, μ n) where
  carrier := {g | ∀ n i, (g (n+1) i).val ^ p = (g n i).val}
  one_mem' := by intro n i; exact one_pow _
  mul_mem' := by
    intro g h hg hh n i
    change ((g (n+1) i).val * (h (n+1) i).val) ^ p = (g n i).val * (h n i).val
    rw [mul_pow, hg, hh]
  inv_mem' := by
    intro g hg n i
    change (g (n+1) i).val⁻¹ ^ p = (g n i).val⁻¹
    rw [inv_pow, hg]

variable {R d}

@[expose] def pairing {n : ℕ} (a : μ n) (z : Fin d → ℤ) : Rˣ :=
  ∏ i, (a i).val ^ z i

theorem pairing_add {n : ℕ} (a : μ n) (x y : Fin d → ℤ) :
    pairing p a (x+y) = pairing p a x * pairing p a y := by
  simp only [pairing, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem pairing_mul {n : ℕ} (a b : μ n) (x : Fin d → ℤ) :
    pairing p (a*b) x = pairing p a x * pairing p b x := by
  simp only [pairing, Pi.mul_apply, Subgroup.coe_mul, mul_zpow, Finset.prod_mul_distrib]

theorem pairing_single {n : ℕ} (a : μ n) (i : Fin d) :
    pairing p a (Pi.single i 1) = (a i).val := by
  rw [pairing, Finset.prod_eq_single i (fun j _ h => by simp [Pi.single_eq_of_ne h])
    (by simp), Pi.single_eq_same, zpow_one]

/-- At a finite level the character multiplies the chosen coordinate
by the corresponding root of unity. -/
def finiteChar (n : ℕ) :
    μ n →* (Multiplicative (stage p d n) →* Rˣ) where
  toFun a := MonoidHom.mk' (fun g => pairing p a ((numerators p d n).symm g.toAdd))
    (fun x y => by rw [toAdd_mul, map_add, pairing_add])
  map_one' := MonoidHom.ext fun g => by simp [pairing]
  map_mul' a b := MonoidHom.ext fun g => pairing_mul p a b _

theorem finiteChar_apply {n : ℕ} (a : μ n) (z : Fin d → ℤ) :
    finiteChar p n a (ofAdd (numerators p d n z)) = pairing p a z := by
  change pairing p a ((numerators p d n).symm (numerators p d n z)) = _
  rw [AddEquiv.symm_apply_apply]

@[expose] def finiteAction (n : ℕ) : μ n →* (A n ≃ₐ[R] A n) :=
  (twists p).comp (finiteChar p n)

theorem finiteAction_coord {n : ℕ} (a : μ n) (i : Fin d) :
    finiteAction p n a (coord p d R i n) = algebraMap R _ (a i).val.val * coord p d R i n := by
  rw [finiteAction, MonoidHom.comp_apply, twists_apply, coord_eq, twist_single, finiteChar_apply,
    pairing_single, IsScalarTower.algebraMap_apply R (AddMonoidAlgebra R (stage p d n)),
    ← map_mul, coe_algebraMap, Function.comp_apply, single_mul_single, zero_add]
  rfl

section Descent

private theorem pairing_step (g : gamma p d R) (n : ℕ) (z : Fin d → ℤ) :
    pairing p (g.val (n+1)) (p • z) = pairing p (g.val n) z := by
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.smul_apply, nsmul_eq_mul, zpow_mul, zpow_natCast, g.property n i]

private theorem pairing_lift (g : gamma p d R) {n m : ℕ} (h : n ≤ m) (z : Fin d → ℤ) :
    ∃ w, frac p d m w = frac p d n z ∧ pairing p (g.val m) w = pairing p (g.val n) z := by
  induction h with
  | refl => exact ⟨_, rfl, rfl⟩
  | @step m _ ih =>
    obtain ⟨w, hw, he⟩ := ih
    exact ⟨p • w, by rw [map_nsmul, frac_succ, hw], (pairing_step p g m w).trans he⟩

private theorem pairing_wellDefined (g : gamma p d R) {n m : ℕ} {z w : Fin d → ℤ}
    (h : frac p d n z = frac p d m w) :
    pairing p (g.val n) z = pairing p (g.val m) w := by
  obtain ⟨a, ha, h1⟩ := pairing_lift p g (le_max_left n m) z
  obtain ⟨b, hb, h2⟩ := pairing_lift p g (le_max_right n m) w
  rw [← h1, ← h2, frac_injective p d _ (ha.trans (h.trans hb.symm))]

private def value (g : gamma p d R) (x : lattice p d) : Rˣ :=
  let h := exists_frac p d x
  pairing p (g.val h.choose) h.choose_spec.choose

private theorem value_frac (g : gamma p d R) (n : ℕ) (z : Fin d → ℤ) :
    value p g (frac p d n z) = pairing p (g.val n) z :=
  pairing_wellDefined p g (exists_frac p d (frac p d n z)).choose_spec.choose_spec

private theorem value_add (g : gamma p d R) (x y : lattice p d) :
    value p g (x+y) = value p g x * value p g y := by
  obtain ⟨n, z, rfl⟩ := exists_frac p d x
  obtain ⟨m, w, rfl⟩ := exists_frac p d y
  obtain ⟨a, ha, _⟩ := pairing_lift p g (le_max_left n m) z
  obtain ⟨b, hb, _⟩ := pairing_lift p g (le_max_right n m) w
  rw [← ha, ← hb, ← map_add, value_frac, value_frac, value_frac, pairing_add]

end Descent

/-- The character obtained by evaluating a compatible family at a
common denominator of the exponent vector. -/
def limitChar : gamma p d R →* (Multiplicative (lattice p d) →* Rˣ) where
  toFun g := MonoidHom.mk' (fun x => value p g x.toAdd) (fun x y => value_add p g _ _)
  map_one' := MonoidHom.ext fun x => by
    change value p (1 : gamma p d R) x.toAdd = 1
    obtain ⟨n, z, h⟩ := exists_frac p d x.toAdd
    rw [← h, value_frac]
    simp [pairing]
  map_mul' g h := MonoidHom.ext fun x => by
    change value p (g*h) x.toAdd = value p g x.toAdd * value p h x.toAdd
    obtain ⟨n, z, hx⟩ := exists_frac p d x.toAdd
    rw [← hx, value_frac, value_frac, value_frac]
    exact pairing_mul p _ _ _

theorem limitChar_into (g : gamma p d R) (n : ℕ) :
    (limitChar p g).comp (into p d n).toMultiplicative = finiteChar p n (g.val n) := by
  apply MonoidHom.ext
  intro x
  obtain ⟨z, hz⟩ := (numerators p d n).surjective x.toAdd
  have hx : x = ofAdd (numerators p d n z) := congrArg ofAdd hz.symm
  rw [hx, finiteChar_apply]
  exact value_frac p g n z

/-- Paper: BS Theorem 17.2, p. 118. The inverse-limit root group acts
on the completed integral torus by coefficient-algebra automorphisms. -/
def action : gamma p d R →* (B ≃ₐ[R] B) := (twists p).comp (limitChar p)

theorem action_toLimit (g : gamma p d R) (n : ℕ) (x : A n) :
    action p g (toLimit p d R n x) = toLimit p d R n (finiteAction p n (g.val n) x) := by
  rw [action, finiteAction, MonoidHom.comp_apply, MonoidHom.comp_apply, twists_apply,
    twists_apply, toLimit, twist_push, limitChar_into]

theorem finiteAction_transition (g : gamma p d R) {m n : ℕ} (h : m ≤ n) (x : A m) :
    finiteAction p n (g.val n) (transition p d R h x) =
      transition p d R h (finiteAction p m (g.val m) x) := by
  apply toLimit_injective p d R n
  rw [← action_toLimit, toLimit_transition, toLimit_transition, action_toLimit]

theorem action_u (g : gamma p d R) (i : Fin d) (n : ℕ) :
    action p g (u p d R i n) = algebraMap R B (g.val n i).val.val * u p d R i n := by
  rw [u_def, action_toLimit, finiteAction_coord, map_mul, AlgHom.commutes]

section Continuity

open Filter Topology

/-- The action is jointly continuous for the inverse limit topology and the
p-adic topology. A single level controls the orbit modulo each p^k. -/
theorem continuous_action [IsDomain R] [TopologicalSpace R] [T2Space R] :
    letI := (Ideal.span {(p : B)}).adicTopology
    Continuous (fun x : gamma p d R × B => action p x.1 x.2) := by
  let := (Ideal.span {(p : B)}).adicTopology
  have had : IsAdic (Ideal.span {(p : B)}) := rfl
  apply continuous_iff_continuousAt.mpr
  rintro ⟨g,x⟩
  apply (had.hasBasis_nhds _).tendsto_right_iff.mpr
  intro k _
  obtain ⟨n,y,hy⟩ := levels_approx p d R k x
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : DiscreteTopology (μ n) := inferInstance
  have hc : Continuous (fun t : gamma p d R × B => t.1.val n) :=
    (continuous_apply n).comp (continuous_subtypeVal.comp continuous_fst)
  have hg : ∀ᶠ t : gamma p d R × B in 𝓝 (g,x), t.1.val n = g.val n :=
    (hc.tendsto (g,x)) ((isOpen_discrete {g.val n}).mem_nhds (Set.mem_singleton _))
  have hx := (continuous_snd.tendsto (g,x)).eventually
    ((had.hasBasis_nhds x).eventually_iff.mpr ⟨k, trivial, fun _ h => h⟩)
  filter_upwards [hg, hx] with t ht hu
  obtain ⟨z,hz,he⟩ := hu
  change x + z = t.2 at he
  refine ⟨action p t.1 t.2 - action p g x, ?_, add_sub_cancel _ _⟩
  rw [SetLike.mem_coe, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz ⊢
  have h1 : (p : B) ^ k ∣ t.2 - toLimit p d R n y := by
    rw [← he, add_comm, add_sub_assoc]
    exact dvd_add hz hy
  have h2 := dvd_sub (show (p : B) ^ k ∣ action p t.1 (t.2 - toLimit p d R n y) by
    simpa only [map_natCast, map_pow] using map_dvd (action p t.1) h1)
    (show (p : B) ^ k ∣ action p g (x - toLimit p d R n y) by
      simpa only [map_natCast, map_pow] using map_dvd (action p g) hy)
  simp only [map_sub, action_toLimit, ht,
    sub_sub_sub_cancel_right] at h2
  exact h2

end Continuity

end Masullo.Foundations.PrismaticSite.KummerTorus
