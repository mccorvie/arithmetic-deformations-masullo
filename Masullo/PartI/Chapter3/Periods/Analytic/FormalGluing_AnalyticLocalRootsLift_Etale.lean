module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticLocalRootsLift_Level

/-!
# Roots of `X ^ p - c X - f` modulo `p` on étale coverings

Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. Let `X` be a locally noetherian
analytic space in which the nonzero natural numbers are invertible.

* `plus_of_root`: a function `x` is integral if `x ^ q - d x` and `d` are integral.
* `exists_etale_root`: for an integral function `f` on an étale space `W` over `X` and an integral function `c` on
  `X` there is an étale covering of `W` on which the congruence `x ^ p - c x = f` modulo `p` has an integral
  solution.

The solution is the root of `X ^ p - c X - β`, where `β` is the approximation of `f` by a function on a space
`B` finite étale over an affinoid subspace of `X`. The covering is the pullback of the finite étale covering of
`B` defined by this polynomial. There is no condition on `c`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRoots
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TauCeti TauCeti.Huber TauCeti.AdicSpace TauCeti.ValuationSpectrum
open TauCeti.PreAdicSpace (IsOpenImmersion)
open Masullo.Foundations.PrismaticSite.ProEtale Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
open AnalyticCoker
variable {X : AdicSpace.{0}}

section Plus

theorem plusVal_map {Y Z : AdicSpace.{0}} (f : Y ⟶ Z) (x : adicPlus.obj (op Z)) :
    plusVal Y ((adicPlus.map f.op).hom x) = (globalFunctions.map f.op).hom (plusVal Z x) := by
  change _ = f.hom.appTop (show Z.obj.plusSubring ⊤ from x).val
  rw [PreAdicSpace.Hom.appTop_def]
  rfl

theorem plusVal_injective (Y : AdicSpace.{0}) : Function.Injective (plusVal Y) := Subtype.val_injective

/-- The inclusion of the integral functions in the functions, for an object of the étale site. -/
@[expose] def val (P : AnalyticEtale X) :
    (analyticPlus X).obj (op P) →+* globalFunctions.obj (op ((AnalyticEtale.toAdic X).obj P)) :=
  plusVal ((AnalyticEtale.toAdic X).obj P)

theorem val_map {P V : AnalyticEtale X} (a : P ⟶ V) (x : (analyticPlus X).obj (op V)) :
    val P (((analyticPlus X).map a.op).hom x) =
      (globalFunctions.map ((AnalyticEtale.toAdic X).map a).op).hom (val V x) :=
  plusVal_map ((AnalyticEtale.toAdic X).map a) x

theorem val_injective (P : AnalyticEtale X) : Function.Injective (val P) := plusVal_injective _

theorem val_mem {P : AnalyticEtale X} (x : (analyticPlus X).obj (op P)) :
    val P x ∈ ((AnalyticEtale.toAdic X).obj P).obj.plusSubring ⊤ := plusVal_mem _

theorem exists_val {P : AnalyticEtale X} {x : globalFunctions.obj (op ((AnalyticEtale.toAdic X).obj P))}
    (h : x ∈ ((AnalyticEtale.toAdic X).obj P).obj.plusSubring ⊤) : ∃ y, val P y = x := ⟨⟨x, h⟩, rfl⟩

/-- A function `x` is integral if `d` and `x ^ q - d x` are integral. -/
theorem plus_of_root {Y : AdicSpace.{0}} {q : ℕ} (hq : 2 ≤ q) {x d : globalFunctions.obj (op Y)}
    (hd : d ∈ Y.obj.plusSubring ⊤) (h : x ^ q - d * x ∈ Y.obj.plusSubring ⊤) : x ∈ Y.obj.plusSubring ⊤ := by
  refine (mem_plus_iff _).mpr fun y ↦ ?_
  obtain ⟨G, _, v, hv⟩ := exists_valuation Y y
  have hd := (hv _).mpr ((mem_plus_iff _).mp hd y)
  have h := (hv _).mpr ((mem_plus_iff _).mp h y)
  refine (hv _).mp (le_of_not_gt fun hx ↦ ?_)
  have h₁ : v (d * x) < v (x ^ q) := by
    rw [map_mul, map_pow]
    calc v d * v x ≤ 1 * v x := mul_le_mul_left hd _
      _ = v x := one_mul _
      _ < v x ^ q := lt_self_pow₀ hx (by omega)
  have h₂ : v (x ^ q - d * x) = v (x ^ q) := v.map_sub_eq_of_lt_left h₁
  rw [h₂, map_pow] at h
  exact absurd (one_lt_pow₀ hx (by omega : q ≠ 0)) (not_lt_of_ge h)

end Plus

/-- The composition of a finite étale map, a finite étale map and an open immersion is étale. -/
theorem finite_comp_etale (hX : X.IsLocallyNoetherianAnalytic) {L B : TateChart.{0}} {u : L.space ⟶ X}
    (hu : IsOpenImmersion u.hom) {q : B.space ⟶ L.space} (hq : FiniteChart q) (M : TateChart.{0})
    (f : M.space ⟶ B.space) (hf : FiniteChart f) : IsEtaleLocalDescription (f ≫ q ≫ u) := by
  have e : f ≫ q ≫ u = (f ≫ q) ≫ u := (Category.assoc _ _ _).symm
  rw [e]
  exact (IsEtaleLocalDescription.of_isFiniteEtale (hf.comp hq).geom).comp_isOpenImmersion u hX.isAnalytic

/-- The approximation of an integral function by a function on a chart over which all finite étale maps give
objects of the étale site. -/
theorem exists_approximation (hX : X.IsLocallyNoetherianAnalytic) {p : ℕ} (hp : p ≠ 0)
    (hu : ∀ m : ℕ, m ≠ 0 → IsUnit (m : globalFunctions.obj (op X))) (W : AnalyticEtale X)
    (f : (analyticPlus X).obj (op W)) (y : ((AnalyticEtale.toAdic X).obj W).obj)
    {α : globalFunctions.obj (op X)} (hα : IsUnit α) (γ : globalFunctions.obj (op X)) {k : ℕ} (hk : k ≠ 0) :
    ∃ (B : TateChart.{0}) (w : B.space ⟶ X) (β : B.R) (V : AnalyticEtale X)
      (g : V ⟶ W) (r : (AnalyticEtale.toAdic X).obj V ⟶ B.space), IsStronglyNoetherian B.R ∧
      (∀ (M : TateChart.{0}) (f : M.space ⟶ B.space), FiniteChart f → IsEtaleLocalDescription (f ≫ w)) ∧
      y ∈ Set.range ((AnalyticEtale.toAdic X).map g).hom.base ∧ r ≫ w = V.π ∧
      IsUnit (chartPull B w α * β ^ k - chartPull B w γ) ∧
      ∃ h : (analyticPlus X).obj (op V),
        chartEval B r β = val V (((analyticPlus X).map g.op).hom f - (p : (analyticPlus X).obj (op V)) * h) := by
  obtain ⟨L, B, u, q, β, V, g, r, hL, huo, hq, hv, hr, hs, h, hh⟩ := exists_model hX hp hu W (val W f) y hα γ hk
  obtain ⟨h, hh⟩ : ∃ t : (analyticPlus X).obj (op V),
      (globalFunctions.map ((AnalyticEtale.toAdic X).map g).op).hom (val W f) = chartEval B r β + p * val V t :=
    ⟨h, hh⟩
  refine ⟨B, q ≫ u, β, V, g, r, finiteChart_strong hq, finite_comp_etale hX huo hq, hv, hr, hs, h, ?_⟩
  rw [map_sub, map_mul, map_natCast, val_map]
  exact eq_sub_of_add_eq hh.symm

namespace Level
variable {B : TateChart.{0}}

theorem base_π (β : B.R) : (base β).model.π = 𝟙 B.space := comapOfPair_id _ _

theorem value_base_apply (β : B.R) {Y : AdicSpace.{0}} (g : Y ⟶ B.space) (a : B.R) :
    (base β).value g a = chartEval B g a := by
  refine ((base β).value_base g a).trans ?_
  rw [base_π]
  exact congrArg (chartEval B · a) (Category.comp_id g)

end Level

section Root

/-- The separant as the value of `α x ^ k - γ`. -/
theorem separant_eq {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (q : ℕ) (c : A) (x : B) :
    separant q (φ c) x = φ (q ^ q) * x ^ (q - 1) - φ (((1 - q) * c) ^ (q - 1) * c) := by
  simp only [separant, map_mul, map_pow, map_sub, map_one, map_natCast]

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. The finite étale covering defined by
`X ^ q - c X - x`, where `x` is the chosen element of a level, pulled back to a space `V` with a map to this
level. The covering has a root of the polynomial. -/
theorem Level.exists_root (hX : X.IsLocallyNoetherianAnalytic) {B : TateChart.{0}} [IsStronglyNoetherian B.R]
    (w : B.space ⟶ X)
    (hw : ∀ (M : TateChart.{0}) (f : M.space ⟶ B.space), FiniteChart f → IsEtaleLocalDescription (f ≫ w))
    (L : Level B) {q : ℕ} (hq : 2 ≤ q) (c : L.K) (h : IsUnit (separant q c L.x)) (V : AnalyticEtale X)
    (r : V ⟶ L.space w hw) :
    ∃ (P : AnalyticEtale X) (a : P ⟶ V), AffinoidFiniteEtale ((AnalyticEtale.toAdic X).map a) ∧
      Function.Surjective ((AnalyticEtale.toAdic X).map a).hom.base ∧
      ∃ x : globalFunctions.obj (op ((AnalyticEtale.toAdic X).obj P)),
        x ^ q - (globalFunctions.map ((AnalyticEtale.toAdic X).map a).op).hom
            (L.value ((AnalyticEtale.toAdic X).map r) c) * x =
          (globalFunctions.map ((AnalyticEtale.toAdic X).map a).op).hom
            (L.value ((AnalyticEtale.toAdic X).map r) L.x) := by
  have := AnalyticEtale.hasPullbacks hX
  have := AnalyticEtale.toAdic_preservesPullbacks hX
  let d := Level.down w hw (L.step hq c h) (L.step_comp hq c h)
  let b : (AnalyticEtale.toAdic X).obj (pullback r d) ⟶ (L.next hq c h).model.chart.space :=
    (AnalyticEtale.toAdic X).map (pullback.snd r d)
  have hab : (AnalyticEtale.toAdic X).map (pullback.fst r d) ≫ (AnalyticEtale.toAdic X).map r =
      b ≫ Level.downMap (L.step hq c h) (L.step_comp hq c h) := by
    have h := congrArg (AnalyticEtale.toAdic X).map (pullback.condition (f := r) (g := d))
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h
  have hval (m : L.K) : (L.next hq c h).value b (L.step hq c h m) =
      (globalFunctions.map ((AnalyticEtale.toAdic X).map (pullback.fst r d)).op).hom
        (L.value ((AnalyticEtale.toAdic X).map r) m) := by
    refine (Level.value_down _ (L.step_comp hq c h) b m).trans ?_
    exact (congrArg (L.value · m) hab.symm).trans (L.value_comp _ _ m)
  refine ⟨pullback r d, pullback.fst r d, (Level.downMap_finite (L.step hq c h) (L.step_comp hq c h)).baseChange
    ((IsPullback.of_hasPullback r d).map (AnalyticEtale.toAdic X)), fun v ↦ ?_, (L.next hq c h).value b
        (L.next hq c h).x, ?_⟩
  · obtain ⟨n, hn⟩ := Level.downMap_surjective (L.step hq c h) (L.step_comp hq c h)
      (L.step_faithfullyFlat hq c h) (((AnalyticEtale.toAdic X).map r).hom.base v)
    obtain ⟨z, hz, -⟩ := exists_pullback_point
      ((IsPullback.of_hasPullback r d).map (AnalyticEtale.toAdic X))
      (V.etale.isLocallyNoetherianAnalytic_source hX) (AnalyticEtale.etale_map hX d) v n hn.symm
    exact ⟨z, hz⟩
  · rw [← hval, ← hval, ← map_pow, ← map_mul, ← map_sub]
    exact congrArg _ (L.next_root hq c h)

/-- An integral function on `X` as an integral function on an étale space over `X`. -/
@[expose] def pullScalar (c : adicPlus.obj (op X)) (P : AnalyticEtale X) : (analyticPlus X).obj (op P) :=
  (adicPlus.map P.π.op).hom c

theorem pullScalar_map (c : adicPlus.obj (op X)) {P V : AnalyticEtale X} (a : P ⟶ V) :
    ((analyticPlus X).map a.op).hom (pullScalar c V) = pullScalar c P := by
  rw [pullScalar, pullScalar, ← AnalyticEtale.w a]
  exact (ConcreteCategory.congr_hom (adicPlus.map_comp V.π.op ((AnalyticEtale.toAdic X).map a).op) c).symm

/-- A map to the space of a chart as a map to the lowest level. -/
@[expose] def baseMap {B : TateChart.{0}} (w : B.space ⟶ X)
    (hw : ∀ (M : TateChart.{0}) (f : M.space ⟶ B.space), FiniteChart f → IsEtaleLocalDescription (f ≫ w))
    (β : B.R) {V : AnalyticEtale X} (r : (AnalyticEtale.toAdic X).obj V ⟶ B.space) (hr : r ≫ w = V.π) :
    V ⟶ (Level.base β).space w hw :=
  AnalyticEtale.homMk (U := V) (V := (Level.base β).space w hw) r (by
    rw [Level.space_π, Level.base_π]
    exact (congrArg (r ≫ ·) (Category.id_comp _)).trans hr)

theorem value_baseMap {B : TateChart.{0}} (w : B.space ⟶ X)
    (hw : ∀ (M : TateChart.{0}) (f : M.space ⟶ B.space), FiniteChart f → IsEtaleLocalDescription (f ≫ w))
    (β : B.R) {V : AnalyticEtale X} (r : (AnalyticEtale.toAdic X).obj V ⟶ B.space) (hr : r ≫ w = V.π) (a : B.R) :
    (Level.base β).value ((AnalyticEtale.toAdic X).map (baseMap w hw β r hr)) a = chartEval B r a :=
  Level.value_base_apply β r a

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. An étale neighbourhood of a
point with an integral solution of `x ^ p - c x = f` modulo `p`. -/
theorem exists_etale_root_at (hX : X.IsLocallyNoetherianAnalytic) {p : ℕ} (hp : 2 ≤ p)
    (hu : ∀ m : ℕ, m ≠ 0 → IsUnit (m : globalFunctions.obj (op X))) (c : adicPlus.obj (op X))
    (W : AnalyticEtale X) (f : (analyticPlus X).obj (op W)) (y : ((AnalyticEtale.toAdic X).obj W).obj) :
    ∃ (P : AnalyticEtale X) (g : P ⟶ W), y ∈ Set.range ((AnalyticEtale.toAdic X).map g).hom.base ∧
      ∃ x : (analyticPlus X).obj (op P), (p : (analyticPlus X).obj (op P)) ∣
        x ^ p - pullScalar c P * x - ((analyticPlus X).map g.op).hom f := by
  have hp₀ : p ≠ 0 := by omega
  obtain ⟨B, w, β, V, g, r, hB, hw, ⟨v, hv⟩, hr, hs, h, hf⟩ :=
    exists_approximation hX hp₀ hu W f y (α := p ^ p) ((hu p hp₀).pow p)
      (((1 - p) * plusVal X c) ^ (p - 1) * plusVal X c) (k := p - 1) (by omega)
  have hs : IsUnit (separant p (chartPull B w (plusVal X c)) β) := by rwa [separant_eq]
  obtain ⟨P, a, -, ha, x, hx⟩ := Level.exists_root hX w hw (.base β) hp (chartPull B w (plusVal X c)) hs V
    (baseMap _ hw β r hr)
  rw [value_baseMap] at hx
  have hx := hx.trans (congrArg (globalFunctions.map ((AnalyticEtale.toAdic X).map a).op).hom
    (value_baseMap w hw β r hr β))
  have hc : chartEval B r (chartPull B w (plusVal X c)) = val V (pullScalar c V) := by
    rw [chartEval_pull, hr]
    exact (plusVal_map V.π c).symm
  have hf' : ((analyticPlus X).map a.op).hom (((analyticPlus X).map g.op).hom f - (p : (analyticPlus X).obj (op V)) *
      h) =
      ((analyticPlus X).map (a ≫ g).op).hom f - (p : (analyticPlus X).obj (op P)) * ((analyticPlus X).map a.op).hom h
          := by
    rw [map_sub, map_mul, map_natCast, op_comp, Functor.map_comp]
    rfl
  rw [hc, hf, ← val_map, ← val_map, pullScalar_map, hf'] at hx
  obtain ⟨x, rfl⟩ := exists_val (plus_of_root hp (val_mem _) (hx ▸ val_mem _))
  rw [← map_pow, ← map_mul, ← map_sub] at hx
  refine ⟨P, a ≫ g, ?_, x, -((analyticPlus X).map a.op).hom h, ?_⟩
  · obtain ⟨z, hz⟩ := ha v
    refine ⟨z, ?_⟩
    rw [Functor.map_comp, comp_hom_base_apply, hz, hv]
  · rw [val_injective P hx]
    ring

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 §3 and Theorem 9.3. **Roots modulo `p` on an étale
covering.** Let `f` be an integral function on a space `W` étale over `X` and let `c` be an integral function
on `X`. There is an étale covering of `W` on which `x ^ p - c x = f` modulo `p` has an integral solution. -/
theorem exists_etale_root (hX : X.IsLocallyNoetherianAnalytic) {p : ℕ} (hp : 2 ≤ p)
    (hu : ∀ m : ℕ, m ≠ 0 → IsUnit (m : globalFunctions.obj (op X))) (c : adicPlus.obj (op X))
    (W : AnalyticEtale X) (f : (analyticPlus X).obj (op W)) :
    ∃ R ∈ AnalyticEtale.topology X W, ∀ ⦃P : AnalyticEtale X⦄ (g : P ⟶ W), R g →
      ∃ x : (analyticPlus X).obj (op P), (p : (analyticPlus X).obj (op P)) ∣
        x ^ p - pullScalar c P * x - ((analyticPlus X).map g.op).hom f := by
  let R : Sieve W :=
    { arrows := fun P g ↦ ∃ x : (analyticPlus X).obj (op P), (p : (analyticPlus X).obj (op P)) ∣
        x ^ p - pullScalar c P * x - ((analyticPlus X).map g.op).hom f
      downward_closed := by
        rintro V P g ⟨x, hx⟩ a
        refine ⟨((analyticPlus X).map a.op).hom x, ?_⟩
        have h := map_dvd ((analyticPlus X).map a.op).hom hx
        rw [map_natCast, map_sub, map_sub, map_mul, map_pow, pullScalar_map] at h
        rw [op_comp, Functor.map_comp]
        exact h }
  refine ⟨R, (AnalyticEtale.mem_topology hX).mpr fun y ↦ ?_, fun _ _ h ↦ h⟩
  obtain ⟨P, g, hg, hx⟩ := exists_etale_root_at hX hp hu c W f y
  exact ⟨P, g, hx, hg⟩

end Root
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRoots
