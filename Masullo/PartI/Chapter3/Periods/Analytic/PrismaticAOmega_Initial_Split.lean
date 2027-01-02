module

public import TauCeti.RingTheory.Huber.OpenMapping
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Splitting over a complete Tate ring

Paper: Complete I.3.5.3.1, pp. 102–103.
For a finite module on the overlap, lift small coefficients through the open sum
map. Approximate the chosen generators from the dense side and iterate with a
common pseudouniformizer. Only the coefficient rings need to be complete.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Initial

open TauCeti.Huber Filter Topology
open scoped Pointwise

section
variable {B C D : Type} [CommRing B] [CommRing C] [CommRing D]
  [UniformSpace B] [UniformSpace C] [UniformSpace D]
  [IsUniformAddGroup B] [IsUniformAddGroup C] [IsUniformAddGroup D]
  [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing D]
  [IsTateRing B] [IsTateRing C] [IsTateRing D]
  [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
  {N : Type} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [Module D N] [ContinuousSMul D N] [T2Space N]
  {ι : Type} [Fintype ι]

private theorem sumTerms (f : B →+* D) (hf : Continuous f) {s : B}
    (hs : IsTopologicallyNilpotent s) {U : Set B} (hU : TauCeti.Huber.IsBounded U)
    (t : ι → N) (b : ℕ → ι → B) (hb : ∀ n i, b n i ∈ U) :
    ∃ a : ι → B, HasSum (fun n => (f s) ^ n • (∑ i, f (b n i) • t i))
      (∑ i, f (a i) • t i) := by
  have h (i : ι) : Summable (fun n : ℕ => s ^ n * b n i) := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop]
    exact hU.tendsto_mul hs (Eventually.of_forall fun n => hb n i)
  refine ⟨fun i => ∑' n, s ^ n * b n i, ?_⟩
  have hm (i : ι) := ((h i).hasSum.map f hf).map (LinearMap.toSpanSingleton D N (t i))
    (continuous_id.smul continuous_const)
  simpa only [Function.comp_apply, LinearMap.toSpanSingleton_apply, map_mul, map_pow,
    mul_smul, Finset.smul_sum] using hasSum_sum (s := Finset.univ) (fun i _ => hm i)

private theorem solve (f : B →+* D) (g : C →+* D) (hf : Continuous f) (hg : Continuous g)
    {s : B} {r : C} (hs : IsTopologicallyNilpotent s) (hr : IsTopologicallyNilpotent r)
    (he : f s = g r) {U : Set B} {V : Set C}
    (hu : TauCeti.Huber.IsBounded U) (hv : TauCeti.Huber.IsBounded V)
    (t v : ι → N) (H : Set N)
    (hlim : ∀ z : ℕ → H, Tendsto (fun n => (f s) ^ n • (z n).val) atTop (𝓝 0))
    (step : ∀ z : H, ∃ (b : ι → B) (c : ι → C) (w : H),
      (∀ i, b i ∈ U) ∧ (∀ i, c i ∈ V) ∧
      (∑ i, f (b i) • t i) + (∑ i, g (c i) • v i) = z.val - f s • w.val)
    (x : H) :
    ∃ (b : ι → B) (c : ι → C), (∑ i, f (b i) • t i) + (∑ i, g (c i) • v i) = x.val := by
  choose b c w h using step
  let z (n : ℕ) := Nat.rec (motive := fun _ => H) x (fun _ a => w a) n
  obtain ⟨a, ha⟩ := sumTerms f hf hs hu t (fun n => b (z n)) (fun n => (h (z n)).1)
  obtain ⟨d, hd⟩ := sumTerms g hg hr hv v (fun n => c (z n)) (fun n => (h (z n)).2.1)
  rw [← he] at hd
  refine ⟨a, d, tendsto_nhds_unique (ha.add hd).tendsto_sum_nat ?_⟩
  let y (n : ℕ) := (f s) ^ n • (z n).val
  have ey (n : ℕ) :
      f s ^ n • (∑ i, f (b (z n) i) • t i) + f s ^ n • (∑ i, g (c (z n) i) • v i) =
        y n - y (n + 1) := by
    rw [← smul_add, (h (z n)).2.2, smul_sub, ← mul_smul, ← pow_succ]
  simp only [ey, Finset.sum_range_sub']
  have e0 : y 0 = x.val := by simp [y, z]
  simpa only [e0, sub_zero] using (tendsto_const_nhds (x := y 0)).sub (hlim z)

variable [BaireSpace N]

private theorem comboNhd (t : ι → N) (ht : Submodule.span D (Set.range t) = ⊤)
    {U : Set D} (hu : U ∈ 𝓝 0) :
    {z : N | ∃ d : ι → D, (∀ i, d i ∈ U) ∧ ∑ i, d i • t i = z} ∈ 𝓝 0 := by
  have h : {d : ι → D | ∀ i, d i ∈ U} ∈ 𝓝 0 :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.preimage_mem_nhds hu
  have e := (IsTateRing.isOpenMap_linearCombination t ht).image_mem_nhds h
  rw [map_zero] at e
  exact e

private theorem comboLim (t : ι → N) {U : Set D} (hu : TauCeti.Huber.IsBounded U)
    {s : D} (hs : IsTopologicallyNilpotent s)
    (z : ℕ → {z : N | ∃ d : ι → D, (∀ i, d i ∈ U) ∧ ∑ i, d i • t i = z}) :
    Tendsto (fun n => s ^ n • (z n).val) atTop (𝓝 0) := by
  choose d hd e using fun n => (z n).property
  have h (i : ι) : Tendsto (fun n : ℕ => (s ^ n * d n i) • t i) atTop (𝓝 ((0 : D) • t i)) :=
    (hu.tendsto_mul (b := fun n => d n i) hs
      (Eventually.of_forall fun n => hd n i)).smul tendsto_const_nhds
  simpa only [mul_smul, ← Finset.smul_sum, e, zero_smul, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i _ => h i)

private theorem smallApprox (t : ι → N) (ht : Submodule.span D (Set.range t) = ⊤)
    (R : AddSubgroup N) (hR : Dense (R : Set N)) (s : D) (hs : IsUnit s)
    (W : OpenAddSubgroup D) {K : Set D} (hk : TauCeti.Huber.IsBounded K) :
    ∃ v : ι → R, ∀ a : ι → D, (∀ i, a i ∈ K) →
      ∃ d : ι → D, (∀ j, d j ∈ W) ∧
        (∑ i, a i • (t i - (v i).val)) = s • (∑ j, d j • t j) := by
  obtain ⟨U, hu, hsub⟩ := (isBounded_iff.mp hk) _ (W.isOpen.mem_nhds W.zero_mem)
  have h (i : ι) : ∃ (y : R) (d : ι → D), (∀ j, d j ∈ U) ∧
      t i - y.val = s • (∑ j, d j • t j) := by
    obtain ⟨r, er⟩ := isUnit_iff_exists_inv.mp hs
    have hc : Continuous (fun y => r • (t i - y)) :=
      continuous_const.smul (continuous_const.sub continuous_id)
    have hh := (hc.tendsto (t i))
    rw [sub_self, smul_zero] at hh
    obtain ⟨y, hy, d, hd, ed⟩ := mem_closure_iff_nhds.mp (hR (t i))
      _ (hh (comboNhd t ht hu)) |>.imp fun y h => And.intro h.2 h.1
    refine ⟨⟨y, hy⟩, d, hd, ?_⟩
    rw [ed, smul_smul, er, one_smul]
  choose v d hd e using h
  refine ⟨v, fun a ha => ⟨fun j => ∑ i, d i j * a i,
    fun j => W.sum_mem fun i _ => hsub (Set.mul_mem_mul (hd i j) (ha i)), ?_⟩⟩
  simp only [e, Finset.smul_sum, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp only [← mul_smul]; rw [mul_left_comm, mul_comm (a j) (d j i)]

/-- In a finite module on an overlap, suppose the left relations span, the right
relations are dense and scalar sums are open. Then each relation splits as a sum
from the two sides. The common unit controls the successive approximations. -/
theorem splitModule (f : B →+* D) (g : C →+* D) (hf : Continuous f) (hg : Continuous g)
    (ho : IsOpenMap (fun p : B × C => f p.1 + g p.2))
    {s : B} {r : C} (hs : IsPseudoUniformizer s) (hr : IsPseudoUniformizer r)
    (he : f s = g r)
    (L R : AddSubgroup N)
    (hl : ∀ b : B, ∀ x ∈ L, f b • x ∈ L)
    (hrm : ∀ c : C, ∀ x ∈ R, g c • x ∈ R)
    (t : ι → N) (ht : Submodule.span D (Set.range t) = ⊤) (hlt : ∀ i, t i ∈ L)
    (hR : Dense (R : Set N)) (x : N) :
    ∃ l ∈ L, ∃ y ∈ R, l + y = x := by
  obtain ⟨B₀, hB, hb⟩ := (isTateRing_iff_exists_isOpen_isBounded.mp
    (inferInstance : (IsTateRing B))).1
  obtain ⟨C₀, hC, hc⟩ := (isTateRing_iff_exists_isOpen_isBounded.mp
    (inferInstance : (IsTateRing C))).1
  obtain ⟨D₀, hD, hd⟩ := (isTateRing_iff_exists_isOpen_isBounded.mp
    (inferInstance : (IsTateRing D))).1
  let V := (C₀ : Set C) ∩ g ⁻¹' (D₀ : Set D)
  have hV : V ∈ 𝓝 (0 : C) := (hC.inter (hD.preimage hg)).mem_nhds
    ⟨C₀.zero_mem, by simp⟩
  have hW := ho.image_mem_nhds (prod_mem_nhds (hB.mem_nhds B₀.zero_mem) hV)
  simp only [map_zero, zero_add] at hW
  obtain ⟨W, hw⟩ := NonarchimedeanAddGroup.is_nonarchimedean _
    (inter_mem hW (hD.mem_nhds D₀.zero_mem))
  let H := {z : N | ∃ d : ι → D, (∀ i, d i ∈ W) ∧ ∑ i, d i • t i = z}
  have hH : H ∈ 𝓝 0 := comboNhd t ht (W.isOpen.mem_nhds W.zero_mem)
  obtain ⟨v, hv⟩ := smallApprox t ht R hR (f s) (hs.isUnit.map f) W hd
  have step (z : H) : ∃ (b : ι → B) (c : ι → C) (w : H),
      (∀ i, b i ∈ B₀) ∧ (∀ i, c i ∈ V) ∧
      (∑ i, f (b i) • t i) + (∑ i, g (c i) • (v i).val) = z.val - f s • w.val := by
    obtain ⟨d, h, e⟩ := z.property
    have lifts (i : ι) : ∃ (b : B) (c : C), b ∈ B₀ ∧ c ∈ V ∧ f b + g c = d i := by
      obtain ⟨⟨b, c⟩, ⟨hb, hc⟩, eq⟩ := (hw (h i)).1
      exact ⟨b, c, hb, hc, eq⟩
    choose b c hb hc eq using lifts
    obtain ⟨a, ha, ea⟩ := hv (fun i => g (c i)) (fun i => (hc i).2)
    refine ⟨b, c, ⟨_, a, ha, rfl⟩, hb, hc, ?_⟩
    rw [← e, ← ea, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← eq i, add_smul, smul_sub, add_sub_assoc, sub_sub_cancel]
  have hwlim := hs.isTopologicallyNilpotent.map hf
  have hx : Tendsto (fun n : ℕ => f s ^ n • x) atTop (𝓝 0) := by
    simpa only [zero_smul] using
      (show Tendsto (fun n : ℕ => f s ^ n) atTop (𝓝 0) from hwlim).smul
        (tendsto_const_nhds (x := x))
  obtain ⟨n, hn⟩ := (hx.eventually hH).exists
  obtain ⟨b, c, eq⟩ := solve f g hf hg hs.isTopologicallyNilpotent hr.isTopologicallyNilpotent
    he hb (hc.subset (Set.inter_subset_left (t := g ⁻¹' (D₀ : Set D)))) t (fun i => (v i).val) H
    (comboLim t (hd.subset fun _ h => (hw h).2) hwlim) step ⟨_, hn⟩
  obtain ⟨u, eu⟩ := isUnit_iff_exists_inv.mp (hs.isUnit.pow n)
  obtain ⟨w, ew⟩ := isUnit_iff_exists_inv.mp (hr.isUnit.pow n)
  have e : f u = g w := by
    have e₁ := congrArg f eu
    have e₂ := congrArg g ew
    rw [map_mul, map_pow, map_one, he] at e₁
    rw [map_mul, map_pow, map_one] at e₂
    exact (hr.isUnit.map g |>.pow n).mul_left_cancel (e₁.trans e₂.symm)
  refine ⟨_, hl u (∑ i, f (b i) • t i) (L.sum_mem fun i _ => hl (b i) (t i) (hlt i)),
    _, hrm w (∑ i, g (c i) • (v i).val) (R.sum_mem fun i _ => hrm (c i) _ (v i).property), ?_⟩
  rw [← e, ← smul_add, eq]
  dsimp only
  rw [smul_smul, mul_comm (f u), ← map_pow, ← map_mul, eu, map_one,
    one_smul]

end

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Initial
