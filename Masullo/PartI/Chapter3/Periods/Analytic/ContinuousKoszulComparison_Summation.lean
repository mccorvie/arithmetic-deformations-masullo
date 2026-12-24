module

public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Resolution

/-!
# Discrete integration on a product of procyclic groups

Paper: BMS Lemma 7.3(ii). On coinduced coefficients the difference equation
is ordinary summation along a coordinate. Modulo each discrete quotient
the summands have period p^m, so the sums have period p^(m+k) when p^k
kills the quotient. This gives a continuous primitive without exchanging
cohomology and inverse limits.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open Filter Topology CategoryTheory TopRep

/-- Finite residues of a basis of a product of copies of the p-adic integers,
written multiplicatively. Only approximation by nonnegative powers is used. -/
public structure ProcyclicBasis (p : ℕ) {G : Type} [CommGroup G] [TopologicalSpace G]
    {r : ℕ} (g : Fin r → G) where
  digit : ℕ → Fin r → C(G, ℕ)
  compat : ∀ {m n}, m ≤ n → ∀ i x, digit n i x ≡ digit m i x [MOD p^m]
  step : ∀ n i j x, digit n i (x * g j) ≡ digit n i x + (if i = j then 1 else 0) [MOD p^n]
  small : ∀ i, Tendsto (fun n => g i ^ (p^n)) atTop (𝓝 1)
  approx : ∀ x, Tendsto (fun n => ∏ i, g i ^ digit n i x) atTop (𝓝 x)

/-- A presentation by discrete quotients killed by powers of p. Completeness
is expressed on sequences that stabilize in every quotient. The quotient
maps need neither sections nor a choice of compatible representatives. -/
public structure DiscreteLimit (p : ℕ) (M : Type) [AddCommGroup M] [TopologicalSpace M] where
  ι : Type
  Q : ι → Type
  [group : ∀ i, AddCommGroup (Q i)]
  cut : ∀ i, M →+ Q i
  torsion : ∀ i, ∃ k : ℕ, ∀ x : Q i, p^k • x = 0
  cont : ∀ i, @Continuous M (Q i) _ ⊥ (cut i)
  initial : ∀ {Y : Type} [TopologicalSpace Y] (f : Y → M),
    (∀ i, @Continuous Y (Q i) _ ⊥ (fun y => cut i (f y))) → Continuous f
  sep : ∀ {x y}, (∀ i, cut i x = cut i y) → x = y
  complete : ∀ (f : ℕ → M), (∀ i, ∃ z, ∀ᶠ n in atTop, cut i (f n) = z) →
    ∃ x, ∀ i, ∀ᶠ n in atTop, cut i (f n) = cut i x

attribute [local instance] DiscreteLimit.group

section Sums

variable {Q : Type} [AddCommGroup Q]

private theorem period_sum (f : ℕ → Q) {a b : ℕ} (hf : ∀ n, f (n+a) = f n)
    (hb : ∀ x : Q, b • x = 0) (s t : ℕ) (e : s ≡ t [MOD a*b]) :
    ∑ j ∈ Finset.range s, f j = ∑ j ∈ Finset.range t, f j := by
  let F := fun n => ∑ j ∈ Finset.range n, f j
  have add (n : ℕ) : F (n+a) = F n + F a := by
    dsimp only [F]
    rw [Nat.add_comm, Finset.sum_range_add, add_comm]
    simp only [Nat.add_comm a, hf]
  have aux (n c : ℕ) : F (n+a*c) = F n + c • F a := by
    induction c with
    | zero => simp
    | succ c ih => rw [Nat.mul_succ, ← Nat.add_assoc, add, ih, succ_nsmul, add_assoc]
  have reduce (n : ℕ) : F n = F (n % (a*b)) := by
    have h := aux (n % (a*b)) (b * (n / (a*b)))
    rw [← Nat.mul_assoc, Nat.mod_add_div, mul_smul, hb, add_zero] at h
    exact h
  exact (reduce s).trans ((congrArg F e).trans (reduce t).symm)

variable {p r : ℕ} {G Y M : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Y] [CompactSpace G] [CompactSpace Y]
    [AddCommGroup M] [TopologicalSpace M] {g : Fin r → G}

private theorem period_exists [TopologicalSpace Q] [DiscreteTopology Q]
    (u : G) (hu : Tendsto (fun n : ℕ => u ^ (p^n)) atTop (𝓝 1))
    (f : G × Y → Q) (hf : Continuous f) :
    ∃ n : ℕ, ∀ (x : G) (y : Y), f (x / u ^ (p^n), y) = f (x,y) := by
  have ev : ∀ᶠ v : G in 𝓝 1, ∀ z ∈ (Set.univ : Set (G × Y)), f (z.1 / v, z.2) = f z := by
    refine isCompact_univ.eventually_forall_of_forall_eventually ?_
    intro z _
    have h₁ : Continuous (fun w : G × G × Y => f (w.2.1 / w.1, w.2.2)) :=
      hf.comp (((continuous_fst.comp continuous_snd).div' continuous_fst).prodMk
        (continuous_snd.comp continuous_snd))
    have h₂ : Continuous (fun w : G × G × Y => f w.2) := hf.comp continuous_snd
    have h₀ : {f z} ∈ 𝓝 (f z) := (isOpen_discrete _).mem_nhds rfl
    have h₃ : ∀ᶠ w : G × G × Y in 𝓝 (1,z), f (w.2.1 / w.1, w.2.2) = f z :=
      (h₁.tendsto (1,z)) (by simpa only [div_one, Prod.mk.eta] using h₀)
    have h₄ : ∀ᶠ w : G × G × Y in 𝓝 (1,z), f w.2 = f z := (h₂.tendsto (1,z)) h₀
    filter_upwards [h₃, h₄] with w a b using a.trans b.symm
  obtain ⟨n, hn⟩ := (hu.eventually ev).exists
  exact ⟨n, fun x y => hn (x,y) (Set.mem_univ _)⟩

private def partialSum (u : G) (f : G × Y → M) (z : G × Y) (n : ℕ) : M :=
  ∑ j ∈ Finset.range n, f (z.1 / u^(j+1), z.2)

private theorem partial_step (u : G) (f : G × Y → M) (z : G × Y) (n : ℕ) :
    partialSum u f (z.1*u, z.2) (n+1) = f z + partialSum u f z n := by
  unfold partialSum
  rw [Finset.sum_range_succ']
  rw [add_comm]
  simp only [pow_succ, pow_zero, one_mul, mul_div_cancel_right, mul_div_mul_right_eq_div, Prod.mk.eta]

variable (B : ProcyclicBasis p g) (L : DiscreteLimit p M)
local instance discreteCut (i : L.ι) : TopologicalSpace (L.Q i) := ⊥
local instance discreteCut' (i : L.ι) : DiscreteTopology (L.Q i) := ⟨rfl⟩

private theorem period_cut (i : Fin r) (f : G × Y → M) (hf : Continuous f) (l : L.ι)
    (hu : Tendsto (fun n : ℕ => g i ^ (p^n)) atTop (𝓝 1)) :
    ∃ n : ℕ, ∀ z s t, s ≡ t [MOD p^n] →
      L.cut l (partialSum (g i) f z s) = L.cut l (partialSum (g i) f z t) := by
  obtain ⟨a, ha⟩ := period_exists _ hu _ ((L.cont l).comp hf)
  obtain ⟨b, hb⟩ := L.torsion l
  refine ⟨a+b, fun z s t e => ?_⟩
  rw [pow_add] at e
  unfold partialSum
  rw [map_sum, map_sum]
  refine period_sum _ (a := p^a) ?_ hb s t e
  intro j
  rw [Nat.add_right_comm, pow_add, ← div_div]
  exact ha _ _

private theorem primitive (i : Fin r) (f : G × Y → M) (hf : Continuous f)
    (hfix : ∀ j, j < i → ∀ z : G × Y, f (z.1*g j, z.2) = f z)
    (basis : ProcyclicBasis p g) (lim : DiscreteLimit p M) :
    ∃ F : G × Y → M, Continuous F ∧ (∀ z : G × Y, F (z.1*g i, z.2) = f z + F z) ∧
      ∀ j, j < i → ∀ z : G × Y, F (z.1*g j, z.2) = F z := by
  let A (n : ℕ) (z : G × Y) := partialSum (g i) f z (basis.digit n i z.1)
  have stable (l : lim.ι) : ∃ n, ∀ m ≥ n, ∀ z, lim.cut l (A m z) = lim.cut l (A n z) := by
    obtain ⟨n, hn⟩ := period_cut lim i f hf l (basis.small i)
    exact ⟨n, fun m h z => hn _ _ _ (basis.compat h i z.1)⟩
  have ex (z : G × Y) := lim.complete (fun n => A n z) (fun l => by
    obtain ⟨n, hn⟩ := stable l
    exact ⟨_, (eventually_ge_atTop n).mono fun m h => hn m h z⟩)
  choose F hF using ex
  refine ⟨F, lim.initial F ?_, ?_, ?_⟩
  · intro l
    obtain ⟨n, hn⟩ := stable l
    have he (z) : lim.cut l (F z) = lim.cut l (A n z) := by
      obtain ⟨m, hm, e⟩ := ((eventually_ge_atTop n).and (hF z l)).exists
      exact e.symm.trans (hn m hm z)
    simp_rw [he]
    change Continuous (fun z => lim.cut l (A n z))
    apply continuous_iff_continuousAt.mpr
    intro z
    have ev : ∀ᶠ w : G × Y in 𝓝 z, basis.digit n i w.1 = basis.digit n i z.1 :=
      (((basis.digit n i).continuous.comp continuous_fst).tendsto z)
        ((isOpen_discrete _).mem_nhds (Set.mem_singleton _))
    have h : Continuous (fun w : G × Y => ∑ j ∈ Finset.range (basis.digit n i z.1),
        lim.cut l (f (w.1 / g i^(j+1), w.2))) :=
      continuous_finsetSum _ fun _ _ => (lim.cont l).comp
        (hf.comp ((continuous_fst.div_const _).prodMk continuous_snd))
    exact (h.continuousAt.congr (ev.mono fun w hw => by simp only [A, partialSum, hw, map_sum]))
  · intro z
    apply lim.sep
    intro l
    obtain ⟨n, hn⟩ := period_cut lim i f hf l (basis.small i)
    obtain ⟨m, hm, h₁, h₂⟩ := ((eventually_ge_atTop n).and
      ((hF (z.1*g i,z.2) l).and (hF z l))).exists
    have e := (basis.step m i i z.1).of_dvd (pow_dvd_pow p hm)
    rw [ite_eq_left rfl] at e
    rw [map_add, ← h₁, ← h₂]
    exact (hn (z.1*g i,z.2) _ _ e).trans (by rw [partial_step, map_add])
  · intro j hj z
    apply lim.sep
    intro l
    obtain ⟨n, hn⟩ := period_cut lim i f hf l (basis.small i)
    obtain ⟨m, hm, h₁, h₂⟩ := ((eventually_ge_atTop n).and
      ((hF (z.1*g j,z.2) l).and (hF z l))).exists
    have e := (basis.step m i j z.1).of_dvd (pow_dvd_pow p hm)
    rw [ite_eq_right hj.ne', add_zero] at e
    rw [← h₁, ← h₂]
    refine (hn (z.1*g j,z.2) _ _ e).trans (congrArg (lim.cut l) ?_)
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mul_div_right_comm]
    exact hfix j hj (_, _)

end Sums

section Coinduced

variable {k G : Type} [CommRing k] [TopologicalSpace k] [CommGroup G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p r : ℕ} {g : Fin r → G} (X : TopRep.{0} k G)
local notation "R" i:max => TopRep.V (resolutionX X i)
local notation "Z" i:max => G × (Fin i → G)

private def untwist (b : ℕ) (x : R (b+1)) (z : Z b) : X.V :=
  X.ρ z.1 (resolutionEval X (b+1) x (fun i => z.1⁻¹ * (Fin.cons 1 z.2 : Fin (b+1) → G) i))

private theorem untwist_action (b : ℕ) (x : R (b+1)) (u : G) (z : Z b) :
    untwist X b ((resolutionX X (b+1)).ρ u x) z = untwist X b x (z.1*u,z.2) := by
  rw [untwist, resolutionEval_ρ_apply, ← mul_apply_eq_comp, ← map_mul, untwist]
  simp only [mul_inv_rev, mul_assoc]

private theorem untwist_inj (b : ℕ) : Function.Injective (untwist X b) := by
  intro x y h
  apply resolutionEval_injective
  funext u
  let z : Z b := ((u 0)⁻¹, fun i => (u 0)⁻¹ * u i.succ)
  have he : (fun i => z.1⁻¹ * (Fin.cons 1 z.2 : Fin (b+1) → G) i) = u := by
    funext i
    cases i using Fin.cases <;> simp [z]
  have e := congrArg (X.ρ (u 0)) (congrFun h z)
  rw [untwist, untwist, he] at e
  exact ((X.ρ.apply_inv_apply k X.V (u 0) _).symm.trans e).trans (X.ρ.apply_inv_apply k X.V (u 0) _)

private theorem untwist_diff (b : ℕ) (x : R (b+1)) (i : Fin r) (z : Z b) :
    untwist X b (generatorDiff g (resolutionX X (b+1)) i x) z =
      untwist X b x (z.1*g i,z.2) - untwist X b x z := by
  rw [← untwist_action]
  unfold untwist
  change X.ρ _ (resolutionEval _ _ ((resolutionX X (b+1)).ρ (g i) x - x) _) = _
  rw [map_sub, Pi.sub_apply, map_sub]

private theorem untwist_zero (b : ℕ) : untwist X b 0 = 0 := by
  funext z
  rw [untwist, map_zero, Pi.zero_apply, map_zero]; rfl

private theorem untwist_cont (b : ℕ) (x : R (b+1))
    (hc : Continuous fun z : G × X.V => X.ρ z.1 z.2) :
    Continuous (untwist X b x) := by
  apply hc.comp (f := fun z : Z b => (z.1, resolutionEval X (b+1) x (fun i =>
    z.1⁻¹ * (Fin.cons 1 z.2 : Fin (b+1) → G) i)))
  refine continuous_fst.prodMk ((continuous_resolutionEval X _ x).comp ?_)
  refine continuous_pi fun j => ?_
  cases j using Fin.cases with
  | zero => simp only [Fin.cons_zero, mul_one]; exact continuous_fst.inv
  | succ i =>
    simp only [Fin.cons_succ]
    exact continuous_fst.inv.mul ((continuous_apply i).comp continuous_snd)

private theorem untwist_surj (b : ℕ) (f : Z b → X.V) (hf : Continuous f)
    (hc : Continuous fun z : G × X.V => X.ρ z.1 z.2) :
    ∃ x : R (b+1), untwist X b x = f := by
  let F : C(Fin (b+1) → G, X.V) :=
    ⟨fun u => X.ρ (u 0) (f ((u 0)⁻¹, fun i => (u 0)⁻¹ * u i.succ)),
     by
       apply hc.comp (f := fun u : Fin (b+1) → G =>
         (u 0, f ((u 0)⁻¹, fun i => (u 0)⁻¹ * u i.succ)))
       exact (continuous_apply 0).prodMk (hf.comp ((continuous_apply 0).inv.prodMk
         (continuous_pi fun j : Fin b => (continuous_apply 0).inv.mul (continuous_apply j.succ))))⟩
  refine ⟨resolutionCurry X _ F, funext fun z => ?_⟩
  rw [untwist, resolutionEval_resolutionCurry]
  simp [F]

private theorem coind_solve
    (h : Continuous fun z : G × X.V => X.ρ z.1 z.2)
    (B : ProcyclicBasis p g) (L : DiscreteLimit p X.V) (b : ℕ) (i : Fin r) (x : R (b+1))
    (hf : ∀ j, j < i → generatorDiff g (resolutionX X (b+1)) j x = 0) :
    ∃ y : R (b+1), generatorDiff g (resolutionX X (b+1)) i y = x ∧
      ∀ j, j < i → generatorDiff g (resolutionX X (b+1)) j y = 0 := by
  obtain ⟨F,hF,hs,hj⟩ := primitive i (untwist X b x) (untwist_cont X b x h)
    (fun j hj z => by
      apply sub_eq_zero.mp
      rw [← untwist_diff, hf j hj, untwist_zero, Pi.zero_apply]) B L
  obtain ⟨y, he⟩ := untwist_surj X b F hF h
  refine ⟨y, untwist_inj X b (funext fun z => ?_), fun j lt =>
    untwist_inj X b (funext fun z => ?_)⟩
  · rw [untwist_diff, he, hs, add_sub_cancel_right]
  · rw [untwist_diff, he, hj j lt, sub_self, untwist_zero, Pi.zero_apply]

private theorem coind_fixed
    (h : Continuous fun z : G × X.V => X.ρ z.1 z.2)
    (B : ProcyclicBasis p g) (L : DiscreteLimit p X.V) (b : ℕ) (x : R (b+1))
    (hf : ∀ j, generatorDiff g (resolutionX X (b+1)) j x = 0) (u : G) :
    (resolutionX X (b+1)).ρ u x = x := by
  have fixed (i) : (resolutionX X (b+1)).ρ (g i) x = x := sub_eq_zero.mp (hf i)
  let ρ := (resolutionX X (b+1)).ρ
  have fixed_pow (i : Fin r) (n : ℕ) : ρ (g i ^ n) x = x := by
    induction n with
    | zero => rw [pow_zero, map_one, one_apply_eq_self]
    | succ n ih => rw [pow_succ, map_mul, mul_apply_eq_comp, fixed i, ih]
  have fixed_prod (n : ℕ) (s : Finset (Fin r)) :
      ρ (∏ i ∈ s, g i ^ B.digit n i u) x = x := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, map_one, one_apply_eq_self]
    | @insert i s hi ih => rw [Finset.prod_insert hi, map_mul, mul_apply_eq_comp, ih, fixed_pow]
  apply untwist_inj X b
  funext z
  rw [untwist_action]
  apply L.sep
  intro l
  let : TopologicalSpace (L.Q l) := ⊥
  let : DiscreteTopology (L.Q l) := ⟨rfl⟩
  have hc : Continuous (fun a : G => L.cut l (untwist X b x (z.1*a,z.2))) :=
    (L.cont l).comp ((untwist_cont X b x h).comp
      ((continuous_const.mul continuous_id).prodMk continuous_const))
  apply tendsto_nhds_unique ((hc.tendsto u).comp (B.approx u))
  refine tendsto_const_nhds.congr (fun n => ?_)
  simp only [Function.comp_apply, ← untwist_action]
  exact congrArg (fun t => L.cut l (untwist X b t z)) (fixed_prod n Finset.univ).symm

/-- Paper: BMS Lemma 7.3(ii). The explicit continuous comparison is a
quasi-isomorphism in every degree for a product of procyclic groups with
the indicated finite coordinates and complete discrete-quotient topology. -/
public theorem continuousKoszulMap_quasiIso
    (h : Continuous fun z : G × X.V => X.ρ z.1 z.2)
    (B : ProcyclicBasis p g) (L : DiscreteLimit p X.V) : QuasiIso (continuousKoszulMap g X h) :=
  continuousKoszulMap_quasiIso_of_resolution g X h (coind_fixed X h B L) (coind_solve X h B L)

end Coinduced
end Masullo.Foundations.PrismaticSite.AOmega
