module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fin.Basic
import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Lattice_Imports

/-!
# The Kummer lattices and the integral direct limit

BS Theorem 17.2, p. 118, and BMS Theorem 9.4(iii), p. 70.
All groups are subgroups of the same rational vector space.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.KummerTorus

open Ideal AdicCompletion AddMonoidAlgebra

variable (p d : ℕ) [hp : Fact p.Prime]

/-- Divide an integral exponent vector by p^n. -/
def scale (n : ℕ) : (Fin d → ℤ) →+ (Fin d → ℚ) :=
  AddMonoidHom.mk' (fun z i => (z i : ℚ) / (p : ℚ) ^ n)
    (by intros; funext; simp only [Pi.add_apply, Int.cast_add, add_div])

theorem scale_apply (n : ℕ) (z : Fin d → ℤ) (i : Fin d) :
    scale p d n z i = (z i : ℚ) / (p : ℚ) ^ n := by rfl

theorem scale_injective (n : ℕ) : Function.Injective (scale p d n) := by
  intro x y h
  funext i
  have hn : (p : ℚ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  exact Int.cast_injective (div_left_inj₀ hn |>.mp (congrFun h i))

/-- Paper: BMS Theorem 9.4(iii), p. 70. The level n lattice p^(-n) ℤ^d. -/
@[expose] def stage (n : ℕ) : AddSubgroup (Fin d → ℚ) := (scale p d n).range

/-- Integral numerator coordinates for the level n lattice. -/
def numerators (n : ℕ) : (Fin d → ℤ) ≃+ stage p d n :=
  AddEquiv.ofBijective (scale p d n).rangeRestrict
    ⟨fun _ _ h => scale_injective p d n (congrArg Subtype.val h),
      fun ⟨_, z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩

theorem numerators_val (n : ℕ) (z : Fin d → ℤ) :
    (numerators p d n z).val = scale p d n z := by rfl

theorem scale_add (n k : ℕ) (z : Fin d → ℤ) :
    scale p d (n + k) (p ^ k • z) = scale p d n z := by
  have hn : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  funext i
  rw [scale_apply, Pi.smul_apply]
  rw [scale_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, pow_add]
  field_simp

theorem stage_mono : Monotone (stage p d) := by
  rintro m n h _ ⟨z, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_, scale_add p d m k z⟩

/-- Paper: BS Theorem 17.2, p. 118. The common-denominator lattice ℤ[1/p]^d. -/
@[expose] def lattice : AddSubgroup (Fin d → ℚ) := ⨆ n, stage p d n

/-- The inclusion of exponents between finite levels. -/
@[expose] def inc {m n : ℕ} (h : m ≤ n) : stage p d m →+ stage p d n :=
  AddSubgroup.inclusion (stage_mono p d h)

/-- The inclusion of a finite lattice into the limit. -/
@[expose] def into (n : ℕ) : stage p d n →+ lattice p d :=
  AddSubgroup.inclusion (le_iSup (stage p d) n)

theorem inc_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (inc p d h) :=
  AddSubgroup.inclusion_injective _

theorem into_injective (n : ℕ) : Function.Injective (into p d n) :=
  AddSubgroup.inclusion_injective _

theorem into_inc {m n : ℕ} (h : m ≤ n) :
    (into p d n).comp (inc p d h) = into p d m := by rfl

/-- The exponent z / p^n in the union. -/
@[expose] def frac (n : ℕ) : (Fin d → ℤ) →+ lattice p d :=
  (into p d n).comp (numerators p d n).toAddMonoidHom

theorem frac_val (n : ℕ) (z : Fin d → ℤ) : (frac p d n z).val = scale p d n z :=
  numerators_val p d n z

theorem frac_injective (n : ℕ) : Function.Injective (frac p d n) :=
  (into_injective p d n).comp (numerators p d n).injective

theorem exists_frac (g : lattice p d) : ∃ n z, frac p d n z = g := by
  obtain ⟨n, z, hz⟩ := (AddSubgroup.mem_iSup_of_directed
    (stage_mono p d).directed_le).mp g.property
  exact ⟨n, z, Subtype.ext ((frac_val p d n z).trans hz)⟩

theorem frac_add (n k : ℕ) (z : Fin d → ℤ) :
    frac p d (n + k) (p ^ k • z) = frac p d n z := by
  apply Subtype.ext
  rw [frac_val, frac_val, scale_add]

theorem frac_succ (n : ℕ) (z : Fin d → ℤ) :
    p • frac p d (n + 1) z = frac p d n z := by
  simpa only [map_nsmul, pow_one] using frac_add p d n 1 z

/-- Division of exponents by p is unique in the limit. -/
def timesPrime : lattice p d ≃+ lattice p d :=
  AddEquiv.ofBijective (p • AddMonoidHom.id (lattice p d)) (by
    constructor
    · intro x y h
      apply Subtype.ext
      funext i
      have e : p • x.val i = p • y.val i := congrFun (congrArg Subtype.val h) i
      rw [nsmul_eq_mul, nsmul_eq_mul] at e
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) e
    · intro g
      obtain ⟨n, z, rfl⟩ := exists_frac p d g
      exact ⟨_, frac_succ p d n z⟩)

theorem timesPrime_apply (x : lattice p d) : timesPrime p d x = p • x := by rfl

variable (R : Type) [CommRing R]

local notation "A" n:max => Torus(p, R, stage p d n)
local notation "B" => Torus(p, R, lattice p d)

/-- The completed transition map from level m to level n. -/
@[expose] def transition {m n : ℕ} (h : m ≤ n) : A m →ₐ[R] A n := push p R (inc p d h)

/-- The completed transition map to infinity, also for level zero. -/
@[expose] def toLimit (n : ℕ) : A n →ₐ[R] B := push p R (into p d n)

theorem transition_injective {m n : ℕ} (h : m ≤ n) :
    Function.Injective (transition p d R h) :=
  push_injective p R _ (inc_injective p d h)

theorem toLimit_injective (n : ℕ) : Function.Injective (toLimit p d R n) :=
  push_injective p R _ (into_injective p d n)

theorem toLimit_transition {m n : ℕ} (h : m ≤ n) (x : A m) :
    toLimit p d R n (transition p d R h x) = toLimit p d R m x := by
  rw [toLimit, transition, push_comp, into_inc, toLimit]

theorem transition_id (n : ℕ) (x : A n) : transition p d R (le_refl n) x = x := by
  apply toLimit_injective p d R n
  rw [toLimit_transition]

theorem transition_comp {m n l : ℕ} (h : m ≤ n) (k : n ≤ l) (x : A m) :
    transition p d R k (transition p d R h x) = transition p d R (h.trans k) x := by
  apply toLimit_injective p d R l
  rw [toLimit_transition, toLimit_transition, toLimit_transition]

/-- Coordinate monomials at a finite stage. -/
def coord (i : Fin d) (n : ℕ) : A n :=
  algebraMap (AddMonoidAlgebra R (stage p d n)) _
    (single (numerators p d n (Pi.single i 1)) 1)

/-- The compatible coordinate system viewed in the completed union. -/
def u (i : Fin d) (n : ℕ) : B := toLimit p d R n (coord p d R i n)

theorem coord_eq (i : Fin d) (n : ℕ) :
    coord p d R i n = algebraMap (AddMonoidAlgebra R (stage p d n)) _
      (single (numerators p d n (Pi.single i 1)) 1) := by rfl

theorem u_def (i : Fin d) (n : ℕ) :
    u p d R i n = toLimit p d R n (coord p d R i n) := by rfl

theorem u_eq (i : Fin d) (n : ℕ) :
    u p d R i n = algebraMap (AddMonoidAlgebra R (lattice p d)) _
      (single (frac p d n (Pi.single i 1)) 1) := by
  rw [u, toLimit, coord, push_of]
  exact congrArg (algebraMap _ _) (mapDomain_single (f := into p d n))

theorem u_pow (i : Fin d) (n : ℕ) : u p d R i (n + 1) ^ p = u p d R i n := by
  rw [u_eq, u_eq, ← map_pow, single_pow, frac_succ, one_pow]

theorem coord_pow (i : Fin d) (n : ℕ) :
    coord p d R i (n + 1) ^ p = transition p d R n.le_succ (coord p d R i n) := by
  apply toLimit_injective p d R (n + 1)
  rw [map_pow, toLimit_transition]
  exact u_pow p d R i n

/-- The level n coordinate is a p^n-th root of the level zero coordinate. -/
theorem coord_pow_level (i : Fin d) (n : ℕ) :
    coord p d R i n ^ (p ^ n) = transition p d R (Nat.zero_le n) (coord p d R i 0) := by
  induction n with
  | zero => rw [pow_zero, pow_one, transition_id]
  | succ n ih =>
    rw [pow_succ', pow_mul, coord_pow, ← map_pow, ih, transition_comp]

/-- The directed union inside the completed torus. -/
def levels : Subalgebra R B := ⨆ n, (toLimit p d R n).range

theorem mem_levels (x : B) :
    x ∈ levels p d R ↔ ∃ n y, toLimit p d R n y = x := by
  have hm : Monotone (fun n => (toLimit p d R n).range) := by
    rintro m n h _ ⟨y, rfl⟩
    exact ⟨_, toLimit_transition p d R h y⟩
  rw [levels, ← SetLike.mem_coe, Subalgebra.coe_iSup_of_directed hm.directed_le, Set.mem_iUnion]
  rfl

theorem polynomial_mem_levels (x : AddMonoidAlgebra R (lattice p d)) :
    algebraMap _ B x ∈ levels p d R := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [_root_.map_zero]; exact zero_mem _
  | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | single g r =>
    obtain ⟨n, z, rfl⟩ := exists_frac p d g
    refine (mem_levels p d R _).mpr ⟨n, algebraMap (AddMonoidAlgebra R (stage p d n)) _
      (single (numerators p d n z) r), ?_⟩
    rw [toLimit, push_of]
    exact congrArg (algebraMap _ _) (mapDomain_single (f := into p d n))

theorem levels_approx (k : ℕ) (x : B) :
    ∃ n y, (p : B) ^ k ∣ x - toLimit p d R n y := by
  obtain ⟨a, ha⟩ := approx p k x
  obtain ⟨n, y, hy⟩ := (mem_levels p d R _).mp (polynomial_mem_levels p d R a)
  exact ⟨n, y, hy.symm ▸ ha⟩

theorem levels_dvd (k : ℕ) (x : levels p d R) :
    (p : B) ^ k ∣ x.val → (p : levels p d R) ^ k ∣ x := by
  intro h
  obtain ⟨n, y, hy⟩ := (mem_levels p d R _).mp x.property
  rw [← hy] at h
  obtain ⟨z, hz⟩ := (push_dvd p R _ (into_injective p d n) k y).mp h
  refine ⟨⟨_, (mem_levels p d R _).mpr ⟨n, z, rfl⟩⟩, Subtype.ext ?_⟩
  rw [← hy, hz, map_mul, map_pow, map_natCast]
  rfl

/-- Paper: BS Theorem 17.2, p. 118. Completing the directed union of the
finite integral tori gives the integral torus with all p-power roots. -/
def completionLevels : PComp(p, ↥(levels p d R)) ≃+* B := by
  letI := complete p (AddMonoidAlgebra R (lattice p d))
  let f := (levels p d R).val
  have e := mapEquivOfSpanSingleton f (I := span {(p : levels p d R)}) rfl
    (fun x => by
      obtain ⟨n, y, hy⟩ := levels_approx p d R 1 x
      refine ⟨⟨_, (mem_levels p d R _).mpr ⟨n, y, rfl⟩⟩, ?_⟩
      rw [map_natCast]
      rwa [pow_one] at hy)
    (fun k x => by rw [map_natCast]; exact levels_dvd p d R k x)
  haveI : IsAdicComplete (span {f (p : levels p d R)}) B := by rw [map_natCast]; infer_instance
  exact e.toRingEquiv.trans (ofAlgEquiv _).symm.toRingEquiv

/-- The completion equivalence extends the original inclusion. -/
theorem completionLevels_of (a : levels p d R) :
    completionLevels p d R (algebraMap (levels p d R) _ a) = a.val := by
  change completionLevels p d R (AdicCompletion.of _ _ a) = _
  simp only [completionLevels, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
    mapEquivOfSpanSingleton_of, ofAlgEquiv_symm_of]
  rfl

end Masullo.Foundations.PrismaticSite.KummerTorus
