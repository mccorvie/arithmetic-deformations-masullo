module

public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Summation
import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Coordinates_Imports

/-!
# Finite residues for the standard generators and the weak Witt topology

Paper: Complete I.3.5.3.1, p. 102, BMS Lemma 7.3. The residues of the
Kummer directions are the exponents of the compatible primitive roots.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open Filter Topology CategoryTheory TopRep Ideal KummerTorus EtaleKummerTower EnlargedKummer
open scoped NormedField Valued

section Standard

variable (p r : ℕ) [hp : Fact p.Prime]

local notation "G" => Multiplicative (Fin r → ℤ_[p])

/-- Coordinate generators of the finite product of p-adic integers. -/
@[expose] public def padicDirections (i : Fin r) : G :=
  Multiplicative.ofAdd (fun j => if j = i then 1 else 0)

private def residue (n : ℕ) (i : Fin r) : C(G, ℕ) :=
  ⟨fun x => (PadicInt.toZModPow n (x.toAdd i)).val,
   continuous_of_discreteTopology.comp
    ((PadicInt.continuous_toZModPow n).comp (continuous_apply i))⟩

private theorem residue_cast (n : ℕ) (i : Fin r) (x : G) :
    (residue p r n i x : ZMod (p^n)) = PadicInt.toZModPow n (x.toAdd i) :=
  ZMod.natCast_zmod_val _

/-- The standard coordinates identify the generators with a procyclic basis. -/
public def padicBasis : ProcyclicBasis p (padicDirections p r) where
  digit := residue p r
  compat {m n} h i x := by
    rw [← ZMod.natCast_eq_natCast_iff, residue_cast, ← PadicInt.cast_toZModPow m n h,
      ← residue_cast, ZMod.cast_natCast (pow_dvd_pow p h)]
  step n i j x := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, residue_cast, residue_cast]
    change PadicInt.toZModPow n (x.toAdd i + (if i = j then 1 else 0)) = _
    rw [map_add]
    split <;> simp
  small i := by
    change Tendsto (fun n : ℕ => (padicDirections p r i ^ (p^n)).toAdd) atTop
      (𝓝 (0 : Fin r → ℤ_[p]))
    apply tendsto_pi_nhds.mpr
    intro j
    apply PadicInt.tendsto_of_forall_toZModPow_eq
    intro n
    simp only [toAdd_pow, Pi.smul_apply, Pi.zero_apply, map_mul, map_natCast, map_zero,
      nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  approx x := by
    change Tendsto (fun n : ℕ => (∏ i, padicDirections p r i ^ residue p r n i x).toAdd)
      atTop (𝓝 x.toAdd)
    apply tendsto_pi_nhds.mpr
    intro j
    apply PadicInt.tendsto_of_forall_toZModPow_eq
    intro n
    rw [toAdd_prod, Finset.sum_apply, Finset.sum_eq_single j]
    · rw [toAdd_pow, Pi.smul_apply, nsmul_eq_mul, map_mul, map_natCast, residue_cast]
      change _ * PadicInt.toZModPow n (if j = j then 1 else 0) = _
      rw [ite_eq_left rfl, map_one, mul_one]
    · intro i _ h
      simp [padicDirections, h.symm]
    · simp

/-- Paper: BMS Lemma 7.3(ii), for the group of p-adic integer tuples. -/
public theorem padicKoszul_quasiIso {k : Type} [CommRing k] [TopologicalSpace k]
    (X : TopRep.{0} k G) (h : Continuous fun z : G × X.V => X.ρ z.1 z.2)
    (L : DiscreteLimit p X.V) :
    QuasiIso (continuousKoszulMap (padicDirections p r) X h) :=
  continuousKoszulMap_quasiIso X h (padicBasis p r) L

end Standard

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]

section Coordinates

variable (r : ℕ)

local notation "G" => gamma q r O
local notation "ζ" n:max => Units.val (Subtype.val (root (Cyclo.ε c) (And.left (Cyclo.roots c)) n))

private def coord (n : ℕ) (i : Fin r) : G →* O where
  toFun x := (x.val n i).val.val
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem coord_succ (n : ℕ) (i : Fin r) (x : G) :
    coord c r (n+1) i x ^ q = coord c r n i x :=
  (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val (x.property n i))

private theorem coord_direction (n : ℕ) (i j : Fin r) :
    coord c r n i (direction c r j) = if i = j then ζ n else 1 := by
  change ((direction c r j).val n i).val.val = _
  rw [direction_apply]
  split <;> rfl

private theorem root_step (n : ℕ) : ζ (n+1) ^ q = ζ n := by
  rw [root_val, root_val]
  exact PreTilt.untilt_iterate_frobeniusEquiv_symm_succ_pow c.ε n

private theorem has_power (n : ℕ) (a : rootsOfUnity (q^n) O) :
    ∃ m : ℕ, ζ n ^ m = a.val.val := by
  have : NeZero (q^n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨m, _, h⟩ := (primitive c n).eq_pow_of_pow_eq_one
    ((Units.val_pow_eq_pow_val a.val _).symm.trans (congrArg Units.val a.property))
  exact ⟨m, h⟩

private def exponent (n : ℕ) (i : Fin r) : C(G, ℕ) := by
  have : NeZero (q^n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  exact ⟨fun x => (has_power c n (x.val n i)).choose,
    (show Continuous (fun z : rootsOfUnity (q^n) O => (has_power c n z).choose) from
      continuous_of_discreteTopology).comp (show Continuous (fun x : G => x.val n i) from
        (continuous_apply i).comp ((continuous_apply n).comp continuous_subtypeVal))⟩

private theorem power_low {m n : ℕ} (h : m ≤ n) (i : Fin r) (x : G) :
    ζ m ^ exponent c r n i x = coord c r m i x := by
  induction h using Nat.decreasingInduction with
  | self => exact (has_power c n (x.val n i)).choose_spec
  | of_succ m _ ih =>
    rw [← root_step c m, pow_right_comm, ih, coord_succ]

private theorem congr_power (n a b : ℕ) (h : ζ n ^ a = ζ n ^ b) :
    a ≡ b [MOD q^n] := by
  have ha : ∀ m : ℕ, ζ n ^ (m % (q^n)) = ζ n ^ m := by
    intro m
    exact (congrArg (fun k : ℕ => ζ n ^ (m % k)) (primitive c n).eq_orderOf).trans
      (pow_mod_orderOf _ _)
  exact (primitive c n).pow_inj (Nat.mod_lt _ (pow_pos hp.out.pos _))
    (Nat.mod_lt _ (pow_pos hp.out.pos _)) (by rw [ha, ha, h])

private theorem coord_tendsto (f : ℕ → G) (x : G)
    (h : ∀ m i, ∀ n ≥ m, coord c r m i (f n) = coord c r m i x) :
    Tendsto f atTop (𝓝 x) := by
  rw [tendsto_subtype_rng]
  refine tendsto_pi_nhds.mpr fun m => tendsto_pi_nhds.mpr fun i =>
    tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  exact Subtype.ext (Units.ext (h m i n hn).symm)

/-- Finite exponents for the given system of primitive roots. -/
public def kummerBasis : ProcyclicBasis q (direction c r) where
  digit := exponent c r
  compat {m n} h i x := congr_power c m _ _ (by
    rw [power_low c r h, power_low c r le_rfl])
  step n i j x := congr_power c n _ _ (by
    rw [pow_add, power_low c r le_rfl, power_low c r le_rfl, map_mul, coord_direction]
    split <;> simp)
  small i := coord_tendsto c r _ _ (by
    intro m j n hn
    rw [map_pow, map_one, coord_direction]
    split
    · exact ((primitive c m).pow_eq_one_iff_dvd _).mpr (pow_dvd_pow q hn)
    · rw [one_pow])
  approx x := coord_tendsto c r _ _ (by
    intro m i n hn
    rw [map_prod, Finset.prod_eq_single i]
    · rw [map_pow, coord_direction, ite_eq_left rfl, power_low c r hn]
    · intro j _ hj
      rw [map_pow, coord_direction, ite_eq_right hj.symm, one_pow]
    · simp)

end Coordinates

section WeakWitt

variable (p) (T : Type) [CommRing T] [Fact ¬IsUnit (p.val : T)]

local notation "W" => WittVector q (PreTilt T q)
local notation "Tr" n:max => TruncatedWittVector q (n+1) (ModP T q)

local instance residueTopology : TopologicalSpace (ModP T q) := ⊥
local instance residueDiscrete : DiscreteTopology (ModP T q) := ⟨rfl⟩
local instance weakCoordinates : TopologicalSpace W :=
  TopologicalSpace.induced (fun x : W => fun i j => PreTilt.coeff j (x.coeff i)) inferInstance
local instance truncDiscrete (i : ℕ) : TopologicalSpace (Tr i) := ⊥
local instance truncDiscrete' (i : ℕ) : DiscreteTopology (Tr i) := ⟨rfl⟩

private def wittCut (i j : ℕ) : W →+* Tr i :=
  (WittVector.truncate (i+1)).comp (WittVector.map (PreTilt.coeff j))

private theorem cut_coeff (i j : ℕ) (x : W) (k : Fin (i+1)) :
    (wittCut p T i j x).coeff k = PreTilt.coeff j (x.coeff k.val) := by
  rw [wittCut, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff]

private theorem cut_cont (i j : ℕ) : Continuous (wittCut p T i j) := by
  let a := fun x : W => fun k l => PreTilt.coeff l (x.coeff k)
  have ha : Continuous a := continuous_induced_dom
  have h : Continuous (fun x : W => fun k : Fin (i+1) => a x k j) :=
    continuous_pi fun k => (continuous_apply j).comp ((continuous_apply k.val).comp ha)
  have he : (wittCut p T i j : W → _) =
      TruncatedWittVector.mk q ∘ (fun x : W => fun k : Fin (i+1) => a x k j) := by
    funext x
    apply TruncatedWittVector.ext
    intro k
    rw [cut_coeff, Function.comp_apply, TruncatedWittVector.coeff_mk]
  rw [he]
  exact continuous_of_discreteTopology.comp h

private theorem cut_initial {Y : Type} [TopologicalSpace Y] (f : Y → W)
    (h : ∀ i j, Continuous (fun y => wittCut p T i j (f y))) : Continuous f := by
  apply continuous_induced_rng.mpr
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have e : Continuous (fun y => (wittCut p T i j (f y)).coeff (Fin.last i)) :=
    (show Continuous (fun x : Tr i => x.coeff (Fin.last i)) from
      continuous_of_discreteTopology).comp (h i j)
  simp only [cut_coeff, Fin.val_last] at e
  exact e

private theorem cut_complete (f : ℕ → W)
    (h : ∀ i j, ∃ z, ∀ᶠ n in atTop, wittCut p T i j (f n) = z) :
    ∃ x, ∀ i j, ∀ᶠ n in atTop, wittCut p T i j (f n) = wittCut p T i j x := by
  have ev (i j : ℕ) : ∃ z, ∀ᶠ n in atTop, PreTilt.coeff j ((f n).coeff i) = z := by
    obtain ⟨z,hz⟩ := h i j
    refine ⟨z.coeff (Fin.last i), hz.mono fun n hn => ?_⟩
    rw [← hn, cut_coeff, Fin.val_last]
  choose z hz using ev
  have comp (i j : ℕ) : z i (j+1) ^ q = z i j := by
    obtain ⟨n,h₁,h₂⟩ := ((hz i (j+1)).and (hz i j)).exists
    rw [← h₁, ← h₂, PreTilt.coeff_pow_p]
  let x : W := WittVector.mk q (fun i =>
    (⟨z i, comp i⟩ : Perfection (ModP T q) q))
  refine ⟨x, fun i j => ?_⟩
  have hf : ∀ᶠ n in atTop, ∀ k : Fin (i+1),
      PreTilt.coeff j ((f n).coeff k.val) = z k.val j :=
    eventually_all.mpr fun k => hz k.val j
  filter_upwards [hf] with n hn
  apply TruncatedWittVector.ext
  intro k
  rw [cut_coeff, cut_coeff]
  exact hn k

/-- Truncate in both the Witt and tilt directions. These coordinates
give the actual weak topology, and compatible stabilized values lift
by taking the limit separately in every coordinate. -/
private def wittLimit : DiscreteLimit q W where
  ι := ℕ × ℕ
  Q ij := Tr (Prod.fst ij)
  group _ := inferInstance
  cut ij := (wittCut p T ij.1 ij.2).toAddMonoidHom
  torsion ij := ⟨ij.1+1, fun x => by
    rw [nsmul_eq_mul, CharP.cast_eq_zero _ (q^(ij.1+1)), zero_mul]⟩
  cont ij := cut_cont p T ij.1 ij.2
  initial f h := cut_initial p T f (fun i j => h (i,j))
  sep {x y} h := by
    apply WittVector.ext
    intro i
    apply Perfection.ext
    intro j
    have e : wittCut p T i j x = wittCut p T i j y := h (i,j)
    have he := congrArg (fun w : Tr i => w.coeff (Fin.last i)) e
    simp only [cut_coeff, Fin.val_last] at he
    exact he
  complete f h := by
    obtain ⟨x,hx⟩ := cut_complete p T f (fun i j => h (i,j))
    exact ⟨x, fun ij => hx ij.1 ij.2⟩

end WeakWitt

section Tower

variable {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {r : ℕ} (U : Fin r → Aˣ) [Fact ¬IsUnit (p.val : Completed c b U)]

/-- The weak Witt topology on the normalized tower satisfies the
inverse-limit condition in BMS Lemma 7.3(ii). -/
public def weakWittLimit :
    letI := weakTopology c b U
    DiscreteLimit q (WittVector q (PreTilt (Completed c b U) q)) :=
  wittLimit p (Completed c b U)

end Tower
end Masullo.Foundations.PrismaticSite.AOmega
