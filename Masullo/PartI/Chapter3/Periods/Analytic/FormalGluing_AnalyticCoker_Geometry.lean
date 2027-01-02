module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker_Tilt
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Functions
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Descent
public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Projection
import TauCeti.AlgebraicGeometry.AdicSpace.Cont.DominatingUnit
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Hom.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.Basic

/-!
# Loci of integral functions on étale spaces over an affinoid

Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; Sch1 Theorem 9.3. Let `D` be the adic spectrum of a
strongly noetherian Tate ring in which the prime `p` is a pseudouniformizer.

* `isOpen_le_one`: the set of points of an adic space at which a global function has value at most
  one is open.
* `prime_split`: let `f` and `s` be integral functions on an étale space over `D` such that `p`
  divides `f (s - f)`. The space is covered by two open subspaces. On the first `p` divides `f s`, on
  the second `p` divides `(s - f) s`.
* `prime_empty`: if `p` is invertible in the integral functions, the étale space is empty.
* `analytic_stageGeometry`: the integral functions on the étale site of `D` have all the properties
  of `StageGeometry`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCoker
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TauCeti TauCeti.Huber TauCeti.AdicSpace TauCeti.ValuationSpectrum
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.Analytification Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.AOmega Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
open scoped NormedField Valued nonZeroDivisors
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Points

/-- A global function on an adic space has value at most one at a point. -/
@[expose] def LeOne (X : AdicSpace.{0}) (x : X.obj) (g : globalFunctions.obj (op X)) : Prop :=
  (X.obj.stalkValuation x).toValuativeRel.vle
    (X.obj.toRingPresheafedSpace.presheaf.germ ⊤ x trivial g) 1

theorem mem_plus_iff {X : AdicSpace.{0}} (g : globalFunctions.obj (op X)) :
    g ∈ X.obj.plusSubring ⊤ ↔ ∀ x, LeOne X x g :=
  PreAdicSpace.mem_plusSubring_iff.trans ⟨fun h x ↦ h x trivial, fun h x _ ↦ h x⟩

/-- The condition is given by a valuation of the ring of global functions. -/
theorem exists_valuation (X : AdicSpace.{0}) (x : X.obj) :
    ∃ (G : Type) (_ : LinearOrderedCommGroupWithZero G)
      (v : Valuation (globalFunctions.obj (op X)) G), ∀ g, v g ≤ 1 ↔ LeOne X x g := by
  let w := X.obj.stalkValuation x
  refine ⟨_, _, w.valuation.comap
    (X.obj.toRingPresheafedSpace.presheaf.germ ⊤ x trivial).hom, fun g ↦ ?_⟩
  rw [← map_one w.valuation]
  exact w.valuation_le_iff _ _

/-- The condition is compatible with pullback. -/
theorem leOne_pull {X Y : AdicSpace.{0}} (f : Y ⟶ X) (y : Y.obj) (g : globalFunctions.obj (op X)) :
    LeOne Y y (globalFunctions.map f.op g) ↔ LeOne X (f.hom.base y) g := by
  unfold LeOne
  rw [f.hom.stalkValuation_eq_comap y, ValuationSpectrum.comap_vle, map_one,
    PreAdicSpace.Hom.stalkMap_def]
  convert Iff.rfl using 2
  refine (AlgebraicGeometry.PresheafedSpace.stalkMap_germ_apply
    (PreAdicSpace.toRingPresheafedSpaceHom f.hom.toHom) ⊤ y trivial g).trans ?_
  change _ = Y.obj.toRingPresheafedSpace.presheaf.germ ⊤ y trivial (f.hom.appTop g)
  rw [PreAdicSpace.Hom.appTop_def]
  rfl

open scoped Classical in
private theorem mem_basic (B : Test) (a : B.R) (w : spa B.pair.plus) :
    w ∈ (spaBasicOpen B.pair.plus {1, a} 1 : Set (spa B.pair.plus)) ↔
      w.val.toValuativeRel.vle a 1 := by
  rw [SetLike.mem_coe, mem_spaBasicOpen, mem_rationalSubset_iff]
  refine ⟨fun hx ↦ hx.2.1 a (by simp), fun hx ↦ ⟨w.property, fun r hr ↦ ?_, ?_⟩⟩
  · rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ((mem_spa_iff _ _).mp w.property).2 1 (one_mem _)
    · exact Finset.mem_singleton.mp hr ▸ hx
  · exact @TauCeti.ValuativeRel.not_vle_zero_of_isUnit _ _ w.val.toValuativeRel _ isUnit_one

/-- A global function on an affinoid space has value at most one on an open subset. The function is
an element of the ring, and the subset is a rational subset of the adic spectrum. -/
private theorem isOpen_test (B : Test) (g : globalFunctions.obj (op B.space)) :
    IsOpen {x | LeOne B.space x g} := by
  classical
  let P := B.sheaf.exists_compatible_isSheaf.choose
  have h : P.ringOfDefinition ≤ B.pair.plus := B.sheaf.exists_compatible_isSheaf.choose_spec.1
  have hb := B.pair.isRingOfIntegralElements.isPowerBounded_of_mem
  let e := ofPairIsoOfPresentation B.pair B.sheaf P h
  let f : B.space.obj ⟶ presentationLimitPreAdicSpace P B.pair.plus hb h := e.hom.hom
  let t := presentationLimitPreAdicSpaceTopIso P B.pair.plus hb h
  obtain ⟨a, rfl⟩ : ∃ a : B.R, presentationLimitAppTop P B.pair.plus hb h f a = g := by
    let y : globalFunctions.obj (op (ofPresentation B.pair P h (B.sheaf.isSheaf P h))) :=
      globalFunctions.map e.inv.op g
    refine ⟨t.hom.val y, ?_⟩
    rw [presentationLimitAppTop_eq_appTop_comp]
    refine (congrArg f.appTop (presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply P B.pair.plus
      hb h y)).trans ?_
    exact ConcreteCategory.congr_hom (globalFunctions.mapIso e.op).inv_hom_id g
  have hs : {x | LeOne B.space x (presentationLimitAppTop P B.pair.plus hb h f a)} =
      f.base ⁻¹' (spaBasicOpen B.pair.plus {1, a} 1 : Set (spa B.pair.plus)) := by
    ext x
    exact (base_vle_one_iff_germ_presentationLimitAppTop P B.pair.plus hb h f x a).symm.trans
      (mem_basic B a (f.base x)).symm
  rw [hs]
  exact (spaBasicOpen B.pair.plus {1, a} 1).isOpen.preimage f.base.hom.continuous

/-- The set of points of an adic space at which a global function has value at most one is open. -/
theorem isOpen_leOne {X : AdicSpace.{0}} (g : globalFunctions.obj (op X)) :
    IsOpen {x | LeOne X x g} := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  obtain ⟨B, u, hu, ⟨y, rfl⟩, -⟩ := Local.near X.property isOpen_univ (Set.mem_univ x)
  let u' : B.space ⟶ X := ObjectProperty.homMk u
  refine ⟨u.base '' {y | LeOne B.space y (globalFunctions.map u'.op g)}, ?_,
    u.isOpenEmbedding.isOpenMap _ (isOpen_test B _), y, (leOne_pull u' y g).mpr hx, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (leOne_pull u' z g).mp hz

end Points

section Split
variable {X : AdicSpace.{0}}

/-- The inclusion of the integral functions in the functions. -/
@[expose] def plusVal (Y : AdicSpace.{0}) : adicPlus.obj (op Y) →+* globalFunctions.obj (op Y) :=
  (Y.obj.plusSubring ⊤).subtype

theorem plusVal_mem {Y : AdicSpace.{0}} (x : adicPlus.obj (op Y)) :
    plusVal Y x ∈ Y.obj.plusSubring ⊤ :=
  (show Y.obj.plusSubring ⊤ from x).property

private theorem plus_map {Y Z : AdicSpace.{0}} (f : Y ⟶ Z) (x : adicPlus.obj (op Z)) :
    plusVal Y (adicPlus.map f.op x) =
      globalFunctions.map f.op (plusVal Z x) := by
  change _ = f.hom.appTop (show Z.obj.plusSubring ⊤ from x).val
  rw [PreAdicSpace.Hom.appTop_def]
  rfl

/-- On the open subspace where `g` has value at most one, `l g` is divisible by `l` in the integral
functions. -/
private theorem dvd_restrict {W : AdicSpace.{0}} (l : ℕ) (g : globalFunctions.obj (op W))
    (x : adicPlus.obj (op W)) (hx : plusVal W x = l * g)
    {Y : AdicSpace.{0}} (f : Y ⟶ W) (hf : ∀ y, LeOne W (f.hom.base y) g) :
    (l : adicPlus.obj (op Y)) ∣ adicPlus.map f.op x := by
  refine ⟨⟨globalFunctions.map f.op g, (mem_plus_iff _).mpr fun y ↦ (leOne_pull f y g).mpr (hf y)⟩,
    Subtype.ext ?_⟩
  refine (plus_map f x).trans ((congrArg _ hx).trans ?_)
  exact (map_mul (globalFunctions.map f.op).hom _ _).trans
    (congrArg (· * _) (map_natCast (globalFunctions.map f.op).hom l))

/-- Of the two functions `f s / l` and `(s - f) s / l` one has value at most one at any given point,
if `f (s - f) / l` has. -/
private theorem leOne_or {W : AdicSpace.{0}} (x : W.obj) (f s q : globalFunctions.obj (op W))
    (h : LeOne W x (f * (s - f) * q)) : LeOne W x (f * s * q) ∨ LeOne W x ((s - f) * s * q) := by
  obtain ⟨G, _, v, hv⟩ := exists_valuation W x
  rw [← hv] at h ⊢
  rw [← hv]
  rw [map_mul, map_mul] at h
  rcases le_or_gt (v s) (v (s - f)) with hs | hs
  · refine Or.inl ?_
    rw [map_mul, map_mul]
    exact (mul_le_mul_left (mul_le_mul_right hs _) _).trans h
  · refine Or.inr ?_
    have e : v f = v s := by
      have e' := v.map_sub_eq_of_lt_right hs
      rw [← e', ← v.map_neg]
      congr 1
      ring
    rw [map_mul, map_mul, ← e, mul_comm (v (s - f))]
    exact h

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. Let `f` and `s` be integral
functions on an étale space such that the invertible number `l` divides `f (s - f)`. The space has a
covering by objects on which `l` divides `f s` or `(s - f) s`. -/
theorem prime_split (hX : X.IsLocallyNoetherianAnalytic) (l : ℕ) (W : AnalyticEtale X)
    (hl : IsUnit (l : globalFunctions.obj (op ((AnalyticEtale.toAdic X).obj W))))
    (f s : (analyticPlus X).obj (op W)) (h : (l : (analyticPlus X).obj (op W)) ∣ f * (s - f)) :
    ∃ R ∈ AnalyticEtale.topology X W, ∀ ⦃V : AnalyticEtale X⦄ (g : V ⟶ W), R g →
      (l : (analyticPlus X).obj (op V)) ∣ ((analyticPlus X).map g.op).hom (f * s) ∨
        (l : (analyticPlus X).obj (op V)) ∣ ((analyticPlus X).map g.op).hom ((s - f) * s) := by
  let Y := (AnalyticEtale.toAdic X).obj W
  let R : Sieve W :=
    { arrows := fun V g ↦ (l : (analyticPlus X).obj (op V)) ∣
          ((analyticPlus X).map g.op).hom (f * s) ∨
        (l : (analyticPlus X).obj (op V)) ∣ ((analyticPlus X).map g.op).hom ((s - f) * s)
      downward_closed := by
        intro V V' g hg k
        have move (x : (analyticPlus X).obj (op W))
            (hx : (l : (analyticPlus X).obj (op V)) ∣ ((analyticPlus X).map g.op).hom x) :
            (l : (analyticPlus X).obj (op V')) ∣ ((analyticPlus X).map (k ≫ g).op).hom x := by
          have h := map_dvd ((analyticPlus X).map k.op).hom hx
          rw [map_natCast] at h
          exact h.trans (dvd_of_eq
            (ConcreteCategory.congr_hom ((analyticPlus X).map_comp g.op k.op) x).symm)
        exact hg.imp (move _) (move _) }
  refine ⟨R, (AnalyticEtale.mem_topology hX).mpr fun x ↦ ?_, fun _ _ h ↦ h⟩
  obtain ⟨q, hq⟩ := hl.exists_right_inv
  let f₀ : globalFunctions.obj (op Y) := plusVal Y f
  let s₀ : globalFunctions.obj (op Y) := plusVal Y s
  obtain ⟨t, ht⟩ := h
  have ht₀ : f₀ * (s₀ - f₀) = l * plusVal Y t := congrArg (plusVal Y) ht
  have hx : LeOne Y x (f₀ * (s₀ - f₀) * q) := by
    have e : f₀ * (s₀ - f₀) * q = plusVal Y t := by
      rw [ht₀, mul_right_comm, hq, one_mul]
    rw [e]
    exact (mem_plus_iff _).mp (plusVal_mem t) x
  have cover (g : globalFunctions.obj (op Y)) (z : (analyticPlus X).obj (op W))
      (hz : plusVal Y z = l * g) (hg : LeOne Y x g) :
      ∃ (V : AnalyticEtale X) (k : V ⟶ W), (l : (analyticPlus X).obj (op V)) ∣
        ((analyticPlus X).map k.op).hom z ∧
          x ∈ Set.range ((AnalyticEtale.toAdic X).map k).hom.base := by
    let U : Opens Y.obj := ⟨_, isOpen_leOne g⟩
    let V : AnalyticEtale X := AnalyticEtale.mk (Y.ofRestrict U ≫ W.π)
      (W.etale.isOpenImmersion_comp _)
    let k : V ⟶ W := AnalyticEtale.homMk (Y.ofRestrict U) rfl
    refine ⟨V, k, dvd_restrict l g z hz (Y.ofRestrict U) fun y ↦ ?_, ⟨x, hg⟩, ?_⟩
    · rw [ofRestrict_base_apply]
      exact y.property
    · exact ofRestrict_base_apply Y U _
  rcases leOne_or x f₀ s₀ q hx with h | h
  · obtain ⟨V, k, hk, hr⟩ := cover _ (f * s) (by
      change f₀ * s₀ = _
      rw [mul_left_comm, hq, mul_one]) h
    exact ⟨V, k, Or.inl hk, hr⟩
  · obtain ⟨V, k, hk, hr⟩ := cover _ ((s - f) * s) (by
      change (s₀ - f₀) * s₀ = _
      rw [mul_left_comm, hq, mul_one]) h
    exact ⟨V, k, Or.inr hk, hr⟩

/-- The integral functions are root closed for invertible functions. -/
theorem dvd_of_pow_dvd {Y : AdicSpace.{0}} (d z : adicPlus.obj (op Y)) {n : ℕ} (hn : n ≠ 0)
    (hd : IsUnit (plusVal Y d))
    (h : d ^ n ∣ z ^ n) : d ∣ z := by
  let d₀ : globalFunctions.obj (op Y) := plusVal Y d
  let z₀ : globalFunctions.obj (op Y) := plusVal Y z
  obtain ⟨t, ht⟩ : d₀ ∣ z₀ := hd.dvd
  obtain ⟨w, hw⟩ := h
  have hw₀ : z₀ ^ n = d₀ ^ n * plusVal Y w := congrArg (plusVal Y) hw
  have e : t ^ n = plusVal Y w := by
    rw [ht, mul_pow] at hw₀
    exact (hd.pow n).mul_left_cancel hw₀
  have hm : t ∈ Y.obj.plusSubring ⊤ := (mem_plus_iff t).mpr fun x ↦ by
    obtain ⟨G, _, v, hv⟩ := exists_valuation Y x
    have h₁ : v (t ^ n) ≤ 1 := by
      rw [hv, e]
      exact (mem_plus_iff _).mp (plusVal_mem w) x
    rw [map_pow] at h₁
    rw [← hv]
    exact (pow_le_one_iff hn).mp h₁
  exact ⟨⟨t, hm⟩, Subtype.ext ht⟩

end Split

section Base
variable (D : Test) {p : ℕ}

/-- A pseudouniformizer is invertible on every space over the affinoid space. -/
theorem prime_isUnit (hp : IsPseudoUniformizer (p : D.R)) {Y : AdicSpace.{0}} (f : Y ⟶ D.space) :
    IsUnit (p : globalFunctions.obj (op Y)) := by
  have h := hp.isUnit.map ((testFunctions D).inv ≫ globalFunctions.map f.op).hom
  rwa [map_natCast] at h

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104. If a pseudouniformizer `p` is invertible in the
integral functions of a space over the affinoid space, this space is empty. -/
theorem prime_empty (hp : IsPseudoUniformizer (p : D.R)) {Y : AdicSpace.{0}} (f : Y ⟶ D.space)
    (h : IsUnit (p : adicPlus.obj (op Y))) : IsEmpty Y.obj := by
  refine ⟨fun y ↦ ?_⟩
  let P := D.sheaf.exists_compatible_isSheaf.choose
  have hP : P.ringOfDefinition ≤ D.pair.plus := D.sheaf.exists_compatible_isSheaf.choose_spec.1
  have hb := D.pair.isRingOfIntegralElements.isPowerBounded_of_mem
  let k : Y.obj ⟶ presentationLimitPreAdicSpace P D.pair.plus hb hP :=
    (f ≫ (ofPairIsoOfPresentation D.pair D.sheaf P hP).hom).hom
  let φ : D.R →+* globalFunctions.obj (op Y) := presentationLimitAppTop P D.pair.plus hb hP k
  let w : spa D.pair.plus := k.base y
  obtain ⟨a, ha⟩ := hp.isUnit.exists_right_inv
  obtain ⟨b, hb'⟩ := h.exists_right_inv
  let b₀ : globalFunctions.obj (op Y) := plusVal Y b
  have hb₀ : (p : globalFunctions.obj (op Y)) * b₀ = 1 := congrArg (plusVal Y) hb'
  have e : φ a = b₀ := by
    have h₁ : (p : globalFunctions.obj (op Y)) * φ a = 1 := by
      rw [← map_natCast φ, ← map_mul, ha, map_one]
    exact (prime_isUnit D hp f).mul_left_cancel (h₁.trans hb₀.symm)
  have hle : w.val.toValuativeRel.vle a 1 := by
    refine (base_vle_one_iff_germ_presentationLimitAppTop P D.pair.plus hb hP k y a).mpr ?_
    change LeOne Y y (φ a)
    rw [e]
    exact (mem_plus_iff _).mp (plusVal_mem b) y
  have hc := ((mem_spa_iff _ _).mp w.property).1
  obtain ⟨n, hn⟩ := hc.exists_pow_vlt_of_isTopologicallyNilpotent hp.isTopologicallyNilpotent
    (f := 1) (fun h ↦ @TauCeti.ValuativeRel.not_vle_zero_of_isUnit _ _ w.val.toValuativeRel _
      isUnit_one ((ValuationSpectrum.mem_supp_iff _ _).mp h))
  let v := w.val.valuation
  have h₁ : v a ≤ 1 := by
    rw [← map_one v]
    exact (w.val.valuation_le_iff _ _).mpr hle
  have h₂ : v (p ^ n) < 1 := by
    rw [← map_one v]
    exact (w.val.valuation_lt_iff _ _).mpr hn
  have h₃ : v (p ^ n) * v (a ^ n) = 1 := by rw [← map_mul, ← mul_pow, ha, one_pow, map_one]
  refine absurd h₃ (ne_of_lt ?_)
  rw [map_pow v a]
  exact mul_lt_one_of_lt_of_le h₂ (pow_le_one' h₁ n)

/-- Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; Sch1 Theorem 9.3. **The integral functions on the
étale site of an affinoid space.** Let `D` be the adic spectrum of a strongly noetherian Tate ring in
which `p` is a pseudouniformizer. The integral functions on the étale spaces over `D` have the
properties of `StageGeometry`, for any map from the integers of `C` to the integral functions. -/
theorem analytic_stageGeometry [IsTateRing D.R] [IsStronglyNoetherian D.R]
    [HasFiniteLimits (AnalyticEtale D.space)] {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    (hp : IsPseudoUniformizer (p.val : D.R))
    (b : 𝒪[c.C] →+* (analyticPlus D.space).obj (op (⊤_ (AnalyticEtale D.space)))) :
    StageGeometry (analyticData D.space (test_noetherian D)) (analyticPlus D.space) c b where
  testable := fun U R hR f h ↦
    dvd_of_cover (test_noetherian D) hR _ (prime_isUnit D hp (⊤_ (AnalyticEtale D.space)).π) f h
  regular := fun i ↦ adicPlus_regular p.val (op ((AnalyticEtale.toAdic D.space).obj i.unop))
    (prime_isUnit D hp i.unop.π)
  root := by
    intro W z x q hx hq h
    refine dvd_of_pow_dvd _ z hq ?_ h
    obtain ⟨k, y, hy⟩ := hx
    have e := congrArg ((plusVal ((AnalyticEtale.toAdic D.space).obj W)).comp
      (stageScalar (analyticPlus D.space) c b W)) hy
    rw [map_pow, map_natCast, map_mul] at e
    exact isUnit_of_mul_isUnit_left (e ▸ (prime_isUnit D hp W.π).pow k)
  split := by
    intro W f x h
    rw [analyticEtaleSite_eq D.space (test_noetherian D)]
    exact prime_split (test_noetherian D) p.val W (prime_isUnit D hp W.π) f _ h
  empty := by
    intro W h
    rw [analyticEtaleSite_eq D.space (test_noetherian D)]
    have := prime_empty D hp W.π h
    exact (AnalyticEtale.mem_topology (test_noetherian D)).mpr fun x ↦ isEmptyElim x

end Base

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCoker
