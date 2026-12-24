module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Closure
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Action
public import TauCeti.RingTheory.Etale.Torsor.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Torsor_Imports

/-!
# The finite étale Kummer torsor

BS Theorem 17.2, p. 118. We use the Chase–Harrison–Rosenberg criterion
in TauCeti. Monomials diagonalize the group action over the integral
base. Inverting p makes the differences between distinct roots units.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.KummerTorus

open scoped nonZeroDivisors

section Localize

variable (p : ℕ) {A B R G : Type} [CommRing A] [CommRing B] [CommRing R] [Algebra R B]
  [Group G] (S T : Type) [CommRing S] [CommRing T] [Algebra A S] [Algebra B T]
  [IsLocalization.Away (p : A) S] [IsLocalization.Away (p : B) T]
  (f : A →+* B) (ρ : G →* (B ≃ₐ[R] B))

local notation "ι" => algebraMap B T
local notation "L" g:max => localMap p T T (AlgHom.toRingHom (AlgEquiv.toAlgHom (ρ g)))

section

include p in
private theorem away_ext {U : Type} [CommRing U] {g h : T →+* U}
    (he : ∀ b, g (ι b) = h (ι b)) : g = h :=
  IsLocalization.ringHom_ext (Submonoid.powers (p : B)) (RingHom.ext he)

end

/-- The action by algebra automorphisms localized away from p. -/
@[instance_reducible] def awayAction : MulSemiringAction G T where
  smul g x := (L g) x
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _
  one_smul x := by
    have e : L (1 : G) = RingHom.id T := by
      apply away_ext (B := B) p T
      intro b
      rw [localMap_apply, map_one ρ]
      rfl
    exact DFunLike.congr_fun e x
  mul_smul g h x := by
    have e : L (g*h) = (L g).comp (L h) := by
      apply away_ext (B := B) p T
      intro b
      rw [localMap_apply, RingHom.comp_apply, localMap_apply, localMap_apply, map_mul ρ]
      rfl
    exact DFunLike.congr_fun e x

theorem awayAction_apply (g : G) (b : B) :
    letI := awayAction p T ρ
    g • ι b = ι (ρ g b) := by
  exact localMap_apply p T T (ρ g).toRingEquiv.toRingHom b

/-- The map of generic fibres used for the torsor. -/
@[expose, instance_reducible] def awayAlgebra : Algebra S T := (localMap p S T f).toAlgebra

theorem awayComm (hfix : ∀ g a, ρ g (f a) = f a) :
    letI := awayAlgebra p S T f
    letI := awayAction p T ρ
    SMulCommClass G S T := by
  let := awayAlgebra p S T f
  let := awayAction p T ρ
  have he (g : G) : (L g).comp (localMap p S T f) = localMap p S T f := by
    apply away_ext (B := A) p S
    intro a
    rw [RingHom.comp_apply, localMap_apply, localMap_apply]
    exact congrArg ι (hfix g a)
  constructor
  intro g s x
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
  exact congrArg (· * (g • x)) (DFunLike.congr_fun (he g) s)

theorem awayTorsor [Finite G] (hf : Function.Injective f) (hr : (p : B) ∈ B⁰)
    (hfix : ∀ g a, ρ g (f a) = f a)
    (hinv : ∀ b, (∀ g, ρ g b = b) → ∃ a, f a = b)
    (hfree : ∀ g, g ≠ 1 → ∃ b, IsUnit (ι (ρ g b - b))) :
    letI := awayAlgebra p S T f
    letI := awayAction p T ρ
    letI := awayComm p S T f ρ hfix
    TauCeti.Algebra.IsFiniteEtaleTorsor G S T := by
  let := awayAlgebra p S T f
  let := awayAction p T ρ
  have := awayComm p S T f ρ hfix
  refine TauCeti.Algebra.isFiniteEtaleTorsor_iff.mpr
    ⟨(faithfulSMul_iff_algebraMap_injective _ _).mpr (localMap_injective p S T f hf hr),
      ⟨fun x hx => ?_⟩, fun g hg => ?_⟩
  · obtain ⟨k,b,hb⟩ := IsLocalization.Away.surj (p : B) x
    have h (g : G) : ρ g b = b := by
      apply away_injective T hr
      rw [← awayAction_apply p T ρ, ← hb, smul_mul', hx g, smul_pow',
        awayAction_apply p T ρ, map_natCast]
    obtain ⟨a,ha⟩ := hinv b h
    obtain ⟨y,hy⟩ : algebraMap A S p ^ k ∣ algebraMap A S a :=
      ((IsLocalization.Away.algebraMap_isUnit (S := S) (p : A)).pow k).dvd
    refine ⟨y, ((IsLocalization.Away.algebraMap_isUnit (S := T) (p : B)).pow k).mul_left_inj.mp ?_⟩
    have e := congrArg (localMap p S T f) hy
    rw [localMap_apply, ha, map_mul, map_pow, localMap_apply, map_natCast f] at e
    rw [hb, mul_comm]
    exact e.symm
  · obtain ⟨b,hb⟩ := hfree g hg
    rw [map_sub, ← awayAction_apply p T ρ] at hb
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self (ι b))) hb

end Localize

section Kummer

open AddMonoidAlgebra Multiplicative

variable (p d n : ℕ) [hp : Fact p.Prime] {R : Type} [CommRing R]

local notation "G" => (Fin d → rootsOfUnity (p ^ n) R)
local notation "A" => Torus(p, R, stage p d 0)
local notation "B" => Torus(p, R, stage p d n)
local notation "J" => (Fin d → ZMod (p ^ n))
local notation "f" => transition p d R (Nat.zero_le n)

theorem fixes_base (g : G) (a : A) : finiteAction p n g (f a) = f a := by
  have he : (finiteChar p n g).comp (inc p d (Nat.zero_le n)).toMultiplicative = 1 := by
    apply MonoidHom.ext
    intro x
    obtain ⟨z,hz⟩ := (numerators p d 0).surjective x.toAdd
    have hx : x = ofAdd (numerators p d 0 z) := congrArg ofAdd hz.symm
    rw [hx]
    change finiteChar p n g (ofAdd (inc p d _ (numerators p d 0 z))) = 1
    rw [inc_zero, finiteChar_apply, pairing]
    apply Finset.prod_eq_one
    intro i _
    rw [Pi.smul_apply, nsmul_eq_mul, zpow_mul, zpow_natCast,
      (mem_rootsOfUnity _ _).mp (g i).property, one_zpow]
  rw [finiteAction, MonoidHom.comp_apply, twists_apply, transition, twist_push, he, twist_one]

private def weight (g : G) (j : J) : R :=
  (pairing p g (fun i => (j i).val) : Rˣ)

private def monomial (R : Type) [CommRing R] (j : J) : Torus(p, R, stage p d n) :=
  algebraMap (AddMonoidAlgebra R (stage p d n)) _ (single (rep p d n j) 1)

private theorem diagonal (g : G) (j : J) :
    finiteAction p n g (monomial p d n R j) =
      algebraMap R B (weight p d n g j) * monomial p d n R j := by
  rw [monomial, finiteAction, MonoidHom.comp_apply, twists_apply, twist_single,
    rep, finiteChar_apply, IsScalarTower.algebraMap_apply R (AddMonoidAlgebra R (stage p d n)),
    ← map_mul, coe_algebraMap, Function.comp_apply, single_mul_single, zero_add]
  rfl

private theorem weight_order (g : G) (j : J) : weight p d n g j ^ (p ^ n) = 1 := by
  rw [weight, pairing, ← Units.val_pow_eq_pow_val, ← Finset.prod_pow]
  suffices (∏ i, ((g i).val ^ ((j i).val : ℤ)) ^ (p ^ n)) = 1 by
    rw [this, Units.val_one]
  apply Finset.prod_eq_one
  intro i _
  rw [zpow_natCast, ← pow_mul, mul_comm, pow_mul, (mem_rootsOfUnity _ _).mp (g i).property, one_pow]

private theorem separates {ζ : R} (hz : IsPrimitiveRoot ζ (p ^ n)) (j : J) (hj : j ≠ 0) :
    ∃ g : G, weight p d n g j ≠ 1 := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hj
  let g : G := fun k => if k = i then rootsOfUnity.mkOfPowEq ζ hz.pow_eq_one else 1
  refine ⟨g, ?_⟩
  rw [weight, pairing, Finset.prod_eq_single i (fun k _ hk => by simp [g,hk]) (by simp)]
  simp only [g, ite_true, zpow_natCast, Units.val_pow_eq_pow_val, rootsOfUnity.coe_mkOfPowEq]
  intro he
  have hd := (hz.pow_eq_one_iff_dvd _).mp he
  exact hi (by
    rw [← ZMod.natCast_zmod_val (j i)]
    obtain ⟨m, hm⟩ := hd
    rw [hm, Nat.cast_mul, ZMod.natCast_self, zero_mul]; rfl)

variable [IsDomain R]

private theorem cancel_weight (hr : (p : A) ∈ A⁰) {w : R} (hw : w ^ (p ^ n) = 1)
    (hne : w ≠ 1) (x : A) (hx : x * algebraMap R A w = x) : x = 0 := by
  have hd : algebraMap R A w - 1 ∣ (p : A) ^ n := by
    simpa only [map_sub, map_one, map_natCast, Nat.cast_pow, map_pow] using
      map_dvd (algebraMap R A) (sub_one_dvd_natCast_of_pow_eq_one hw hne)
  obtain ⟨a,ha⟩ := hd
  apply (mem_nonZeroDivisors_iff_right.mp (pow_mem hr n)) x
  rw [ha, ← mul_assoc, mul_sub, hx, mul_one, sub_self, zero_mul]

/-- No nonconstant coset component survives the full finite root action. -/
theorem invariants (hr : (p : A) ∈ A⁰) {ζ : R} (hz : IsPrimitiveRoot ζ (p ^ n))
    (x : B) (hx : ∀ g : G, finiteAction p n g x = x) : ∃ a, f a = x := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let F := fun y : J → A => ∑ j, f (y j) * monomial p d n R j
  have hF : Function.Bijective F := regroupComplete R _ _ p (cosets p d n)
  obtain ⟨y, rfl⟩ := hF.surjective x
  have hzero (j : J) (hj : j ≠ 0) : y j = 0 := by
    obtain ⟨g,hg⟩ := separates p d n hz j hj
    let y' := fun i => y i * algebraMap R A (weight p d n g i)
    have he : F y' = F y := by
      rw [← hx g]
      simp only [F, y', map_sum, map_mul, AlgHom.commutes, fixes_base, diagonal, mul_assoc]
    exact cancel_weight p d n hr (weight_order p d n g j) hg _ (congrFun (hF.1 he) j)
  refine ⟨y 0, ?_⟩
  dsimp only [F]
  rw [Finset.sum_eq_single 0 (fun j _ hj => by rw [hzero j hj, map_zero, zero_mul]) (by simp)]
  have e : rep p d n 0 = 0 := by
    rw [rep, show (fun i : Fin d => (((0 : J) i).val : ℤ)) = 0 by ext; simp, map_zero]
  rw [monomial, e, ← AddMonoidAlgebra.one_def, map_one, mul_one]

theorem coord_unit (i : Fin d) : IsUnit (coord p d R i n) := by
  rw [coord_eq]
  apply IsUnit.map
  refine isUnit_iff_exists_inv.mpr ⟨single (-(numerators p d n (Pi.single i 1))) 1, ?_⟩
  rw [single_mul_single, add_neg_cancel, one_mul, ← AddMonoidAlgebra.one_def]

/-- On the generic fibre the coordinate solves X^(p^n) = t_i with
invertible derivative (p^n) X^(p^n - 1). -/
theorem generic_coord (S T : Type) [CommRing S] [CommRing T] [Algebra A S] [Algebra B T]
    [IsLocalization.Away (p : A) S] [IsLocalization.Away (p : B) T] (i : Fin d) :
    letI := awayAlgebra p S T (AlgHom.toRingHom f)
    let x := algebraMap B T (coord p d R i n)
    x ^ (p ^ n) = algebraMap S T (algebraMap A S (coord p d R i 0)) ∧
      IsUnit ((p : T) ^ n * x ^ (p ^ n - 1)) := by
  let := awayAlgebra p S T (AlgHom.toRingHom f)
  dsimp only
  constructor
  · rw [← map_pow, coord_pow_level]
    exact (localMap_apply p S T (AlgHom.toRingHom f) _).symm
  · have hu : IsUnit (p : T) := by
      rw [← map_natCast (algebraMap B T)]
      exact IsLocalization.Away.algebraMap_isUnit _
    exact (hu.pow n).mul (((coord_unit p d n i).map (algebraMap B T)).pow _)

theorem generic_action_coord (T : Type) [CommRing T] [Algebra B T]
    [IsLocalization.Away (p : B) T] (g : G) (i : Fin d) :
    letI := awayAction p T (finiteAction (d := d) (R := R) p n)
    g • algebraMap B T (coord p d R i n) =
      algebraMap B T (algebraMap R B (g i).val.val) * algebraMap B T (coord p d R i n) := by
  let := awayAction p T (finiteAction (d := d) (R := R) p n)
  rw [awayAction_apply, finiteAction_coord, map_mul]

theorem free_action (T : Type) [CommRing T] [Algebra B T] [IsLocalization.Away (p : B) T]
    (g : G) (hg : g ≠ 1) :
    ∃ b, IsUnit (algebraMap B T (finiteAction p n g b - b)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hg
  have hne : (g i).val.val ≠ 1 := fun h => hi (Subtype.ext (Units.ext h))
  have hd := sub_one_dvd_natCast_of_pow_eq_one
    ((mem_rootsOfUnity' _ _).mp (g i).property) hne
  refine ⟨coord p d R i n, ?_⟩
  rw [finiteAction_coord, ← sub_one_mul, map_mul]
  refine IsUnit.mul (isUnit_of_dvd_unit ?_
    ((IsLocalization.Away.algebraMap_isUnit (S := T) (p : B)).pow n))
      ((coord_unit p d n i).map _)
  simpa only [map_sub, map_one, map_natCast, Nat.cast_pow, map_pow] using
    map_dvd (algebraMap B T) (map_dvd (algebraMap R B) hd)

/-- Paper: BS Theorem 17.2, p. 118. The generic level n is a finite
étale root-group torsor. In particular its Galois map from the relative
tensor square to the product indexed by the group is bijective. -/
theorem torsor {ζ : R} (hz : IsPrimitiveRoot ζ (p ^ n))
    (hr : (p : A) ∈ A⁰) (hr' : (p : B) ∈ B⁰)
    (S T : Type) [CommRing S] [CommRing T] [Algebra A S] [Algebra B T]
    [IsLocalization.Away (p : A) S] [IsLocalization.Away (p : B) T] :
    letI : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    letI := awayAlgebra p S T (AlgHom.toRingHom f)
    letI := awayAction p T (finiteAction (d := d) (R := R) p n)
    letI := awayComm p S T (AlgHom.toRingHom f) (finiteAction p n) (fixes_base p d n)
    TauCeti.Algebra.IsFiniteEtaleTorsor G S T := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  exact awayTorsor p S T (AlgHom.toRingHom f) (finiteAction p n)
    (transition_injective p d R (Nat.zero_le n)) hr' (fixes_base p d n)
    (invariants p d n hr hz) (free_action p d n T)

end Kummer

end Masullo.Foundations.PrismaticSite.KummerTorus
