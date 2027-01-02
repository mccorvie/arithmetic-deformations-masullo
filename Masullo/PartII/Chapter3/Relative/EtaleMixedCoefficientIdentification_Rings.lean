module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower
public import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.EffectivityUncompleted
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality
import StacksFrontier.RingTheory.AdicCompletion.LiftToComplete
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Reduction

/-!
# The two descriptions of the completed coefficients

Complete (2026-12-13), Part II, (II.3.5.2.3), p. 188.
The comparison uses Proposition II.1.5.3.1 at each positive adic order.
The factorial levels themselves need not be torsion free. The colon bound
identifies the kernel on compatible families, including for the zero ideal.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.CoefficientIdentification

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 PerfectTower EffectivityUncompleted

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)
variable (C : Chart g) (a : SimplexCategory)

section Completion

variable {R S : Type u} [CommRing R] [CommRing S]

private theorem injective_of_regular (φ : R →+* S) (s : R)
    [IsHausdorff (Ideal.span {s}) R] (hs : s = 0 ∨ IsRegular (φ s))
    (hk : RingHom.ker φ ≤ Ideal.span {s}) : Function.Injective φ := by
  refine (injective_iff_map_eq_zero φ).mpr fun x hx => ?_
  rcases hs with rfl | hs
  · simpa only [Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] using
      hk (RingHom.mem_ker.mpr hx)
  refine IsHausdorff.haus (I := Ideal.span {s}) inferInstance x fun n => ?_
  rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top]
  induction n generalizing x with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp (hk (RingHom.mem_ker.mpr hx))
    rw [map_mul] at hx
    rw [pow_succ']
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self s)
      (ih y (hs.left (hx.trans (mul_zero _).symm)))

private theorem model (I : Ideal R) (hI : I.FG) (φ : R →+* S) (q : S →+* R ⧸ I)
    (hq : q.comp φ = Ideal.Quotient.mk I) (hk : RingHom.ker q = I.map φ)
    (hc : IsAdicComplete (I.map φ) S)
    (hr : ∃ s, I = Ideal.span {s} ∧ (s = 0 ∨ IsRegular (φ s))) :
    ∃ e : AdicCompletion I R ≃+* S, ∀ x, e (AdicCompletion.of I R x) = φ x := by
  let := φ.toAlgebra
  obtain ⟨f, hf⟩ := AdicCompletion.exists_algHom_of_isAdicComplete I (I.map φ)
    (Algebra.ofId R S) le_rfl
  let J := I.map (algebraMap R (AdicCompletion I R))
  have hcJ : IsAdicComplete J (AdicCompletion I R) :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr (AdicCompletion.isAdicComplete hI)
  have he : J.map f.toRingHom = I.map φ := by
    dsimp only [J]
    rw [Ideal.map_map]
    exact congrArg (fun t => I.map t) (RingHom.ext hf)
  have surj : Function.Surjective f.toRingHom := by
    have : IsAdicComplete (J.map f.toRingHom) S := he.symm ▸ hc
    apply surjective_of_mk_map_comp_surjective (I := J)
    intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (q y)
    refine ⟨AdicCompletion.of I R x, Ideal.Quotient.eq.mpr ?_⟩
    rw [he, ← hk, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact (congrArg q (hf x)).trans ((RingHom.congr_fun hq x).trans hx)
  have ker : RingHom.ker f.toRingHom ≤ J := by
    intro z hz
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ I z)
    have hd : AdicCompletion.of I R x - z ∈ J := by
      rw [show J = RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom from
        (AdicCompletion.ker_evalOneₐ_eq_map I hI).symm, RingHom.mem_ker, map_sub, sub_eq_zero]
      exact hx
    have hy := Ideal.mem_map_of_mem f.toRingHom hd
    rw [he, map_sub, RingHom.mem_ker.mp hz, sub_zero, ← hk, RingHom.mem_ker] at hy
    have hx0 := (RingHom.congr_fun hq x).symm.trans ((congrArg q (hf x)).symm.trans hy)
    exact (sub_sub_cancel (AdicCompletion.of I R x) z) ▸
      J.sub_mem (Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp hx0)) hd
  obtain ⟨s, hs, h⟩ := hr
  have hJ : J = Ideal.span {algebraMap R (AdicCompletion I R) s} := by
    dsimp only [J]
    rw [hs, Ideal.map_span, Set.image_singleton]
  have inj : Function.Injective f.toRingHom := by
    have : IsAdicComplete (Ideal.span {algebraMap R (AdicCompletion I R) s})
        (AdicCompletion I R) := hJ ▸ hcJ
    apply injective_of_regular _ _ _ (ker.trans hJ.le)
    rcases h with rfl | h
    · exact Or.inl (map_zero _)
    · exact Or.inr ((show f.toRingHom (algebraMap R _ s) = φ s from hf s).symm ▸ h)
  exact ⟨RingEquiv.ofBijective f.toRingHom ⟨inj, surj⟩, hf⟩

end Completion

private theorem model_exists [Smooth g] :
    ∃ e : AdicCompletion (baseIdeal N k C a) (baseRing N k C a) ≃+* completedBaseRing N k C a,
      ∀ x, e (AdicCompletion.of _ _ x) = toCompleted N k C a x :=
  model _ (baseIdeal_fg N k C a) _ _ (completedEvaluation_toCompleted N k C a)
    ((completedEvaluation_ker N k C a).trans (completedIdeal_eq N k C a))
    (by rw [← completedIdeal_eq]; exact completedBaseRing_isAdicComplete N k C a) (by
      obtain ⟨s, hs, h⟩ := exists_regular_generator N k C a
      exact ⟨s, hs, h.imp_right And.right⟩)

/-- The canonical identification of the ordinary adic model with the perfect tower ring. -/
def adicModel [Smooth g] :
    AdicCompletion (baseIdeal N k C a) (baseRing N k C a) ≃+* completedBaseRing N k C a :=
  (model_exists N k C a).choose

/-- The comparison extends the given map from the factorial limit. -/
theorem adicModel_of [Smooth g] (x : baseRing N k C a) :
    adicModel N k C a (AdicCompletion.of _ _ x) = toCompleted N k C a x :=
  (model_exists N k C a).choose_spec x

section AdicMaps

private theorem adic_ext {R S : Type u} [CommRing R] [CommRing S]
    (I : Ideal R) (fg : I.FG) (J : Ideal S) (hc : IsAdicComplete J S)
    (u v : AdicCompletion I R →+* S)
    (eq : ∀ x, u (AdicCompletion.of I R x) = v (AdicCompletion.of I R x))
    (hi : ∀ x ∈ I, u (AdicCompletion.of I R x) ∈ J) : u = v :=
  congrArg AlgHom.toRingHom
    (AdicCompletion.algHom_ext_of_isHausdorff I fg J u.toIntAlgHom v.toIntAlgHom eq hi)

variable [Smooth g] {C a} {C₁ : Chart g} {b : SimplexCategory}

/-- On the ordinary adic model the given tower substitution is the canonical
map of adic completions of the original chart substitution. -/
theorem adicModel_map (t : C ⟶ C₁) (θ : a ⟶ b) :
    (completedBaseMap N k t θ).comp (adicModel N k C a).toRingHom =
      (adicModel N k C₁ b).toRingHom.comp
        (adicCompletionMap (baseMap N k t θ).hom.toRingHom _ _ (baseIdeal_map N k t θ)) := by
  apply adic_ext _ (baseIdeal_fg N k C a) _ (completedBaseRing_isAdicComplete N k C₁ b)
  · intro x
    refine (congrArg (completedBaseMap N k t θ) (adicModel_of N k C a x)).trans ?_
    refine (RingHom.congr_fun (completedBaseMap_toCompleted N k t θ) x).trans ?_
    exact (adicModel_of N k C₁ b _).symm.trans (congrArg (adicModel N k C₁ b)
      (RingHom.congr_fun (adicCompletionMap_comp_algebraMap _ _ _ (baseIdeal_map N k t θ)) x).symm)
  · intro x hx
    change completedBaseMap N k t θ (adicModel N k C a _) ∈ _
    rw [adicModel_of]
    apply completedIdeal_map N k t θ
    apply Ideal.mem_map_of_mem
    rw [completedIdeal_eq]
    exact Ideal.mem_map_of_mem _ hx

end AdicMaps

local notation "F" => ADIV.AllOrders.adams N (C.Variables a.len) k (C.kernel a.len)
local notation "J" => N.factorialLevel k (C.ideal_le_kernel a.len)
local notation "P" => Functor.obj (Functor.curry.obj (levelFunctor g N k)) (C, a)
local notation "D" => baseRing N k C a
local notation "𝓘" => baseIdeal N k C a
local notation "π₀" => baseProjectionLevel N k C a

section Rows

private theorem preserve : PreservesLimitsOfShape ℕ+ᵒᵈ (forget (CommAlgCat.{u} A)) :=
  inferInstanceAs (PreservesLimitsOfShape ℕ+ᵒᵈ
    ((commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙ Under.forget _ ⋙ forget CommRingCat.{u}))

private theorem level_mk {r s : ℕ+} (h : r ≤ s) (x : F) :
    (Chart.levelMap N k (𝟙 C) (𝟙 a) h).hom (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk (J r) x := by
  refine (Chart.levelMap_mk N k _ _ _ x).trans (congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_))
  exact RingHom.congr_fun (N.renameLocalization_id (σ := C.Variables a.len)) x.val

private theorem level_compat {r s : ℕ+} (h : r ≤ s) (x : D) :
    (Chart.levelMap N k (𝟙 C) (𝟙 a) h).hom ((π₀ s).hom x) = (π₀ r).hom x :=
  ConcreteCategory.congr_hom (limit.w P (homOfLE h : OrderDual.toDual s ⟶ OrderDual.toDual r)) x

variable [Smooth g]

private def orders : Masullo.System F where
  level n := J n.succPNat
  anti := by
    intro i j h
    let U := chartPresentation C a.len
    exact (U.weighted_eq_factorialLevel N k j.succPNat).ge.trans
      ((U.system N k).anti h |>.trans (U.weighted_eq_factorialLevel N k i.succPNat).le)

local notation "T" => orders N k C a

private theorem hypotheses (m : ℕ+) :
    ADIV.FactorialLimit.ReductionHypotheses T (G.I ^ m.val) := by
  have e : T = (chartPresentation C a.len).system N k := by
    have h : (T).level = ((chartPresentation C a.len).system N k).level :=
      funext fun n => ((chartPresentation C a.len).weighted_eq_factorialLevel N k n.succPNat).symm
    exact (show ∀ t u : Masullo.System F, t.level = u.level → t = u from
      fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl) _ _ h
  rw [e]
  exact (chartPresentation C a.len).fac_reduction_hypotheses N k m

private def coordinates : D →+* (T).limit where
  toFun x := ⟨fun n => (π₀ n.succPNat).hom x, by
    refine (TauCeti.mem_ringTowerLimit (A := fun n => F ⧸ (T).level n) (τ := (T).step)).mpr ?_
    intro n
    let h := Nat.succPNat_le_succPNat.mpr (Nat.le_succ n)
    refine Eq.trans ?_ (level_compat N k C a h x)
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (I := J (n+1).succPNat)
      ((π₀ (n+1).succPNat).hom x)
    change (T).step n ((π₀ (n+1).succPNat).hom x) = _
    rw [← hz, level_mk]
    rfl⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

private theorem coordinates_bijective : Function.Bijective (coordinates N k C a) := by
  have := preserve (A := A)
  constructor
  · intro x y h
    refine Concrete.limit_ext P x y fun r => ?_
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n.succPNat = OrderDual.ofDual r :=
      ⟨_, PNat.succPNat_natPred _⟩
    change (π₀ (OrderDual.ofDual r)).hom x = (π₀ (OrderDual.ofDual r)).hom y
    rw [← hn]
    exact congrArg (fun z : (T).limit => z.val n) h
  · intro x
    choose z hz using fun n => Ideal.Quotient.mk_surjective (x.val n)
    let y (r : ℕ+ᵒᵈ) : (P).obj r := Ideal.Quotient.mk (J (OrderDual.ofDual r))
      (z (OrderDual.ofDual r).natPred)
    have hy : ∀ {r s : ℕ+ᵒᵈ} (t : r ⟶ s), ((P).map t).hom (y r) = y s := by
      intro r s t
      let i := OrderDual.ofDual r
      let j := OrderDual.ofDual s
      have h : j ≤ i := leOfHom t
      refine (level_mk N k C a h (z i.natPred)).trans (Ideal.Quotient.eq.mpr ?_)
      have e := (T).compat x (PNat.natPred_monotone h)
      rw [← hz, ← hz, Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at e
      have hj : (T).level j.natPred = J j := congrArg J (PNat.succPNat_natPred j)
      exact hj.le e
    let t : (P ⋙ forget (CommAlgCat.{u} A)).sections := ⟨y, fun {_ _} s => hy s⟩
    let L := isLimitOfPreserves (forget (CommAlgCat.{u} A)) (limit.isLimit P)
    refine ⟨(Types.isLimitEquivSections L).symm t, Subtype.ext (funext fun n => ?_)⟩
    exact (Types.isLimitEquivSections_symm_apply L t (OrderDual.toDual n.succPNat)).trans (hz n)

local notation "L(" m ")" => Ideal.map (algebraMap A F) (G.I ^ PNat.val m)

private theorem shifted_ker (m : ℕ+) :
    RingHom.ker ((T).addIdealMap L(m)) = (L(m)).map (T).of := by
  rcases hypotheses N k C a m with h | ⟨s, _, h, hs⟩
  · rw [h, Ideal.map_bot, ADIV.FactorialLimit.ker_zero, Ideal.map_bot]
  · rw [h, Ideal.map_span, Set.image_singleton, Masullo.System.ker_addIdealMap_span _ _ hs,
      Ideal.map_span, Set.image_singleton]

private theorem mapped (m : ℕ+) :
    (𝓘 ^ m.val).map (coordinates N k C a) = (L(m)).map (T).of := by
  rw [baseIdeal, ← Ideal.map_pow, Ideal.map_map, Ideal.map_map]
  refine congrArg (fun t => Ideal.map t (G.I ^ m.val)) (RingHom.ext fun x => ?_)
  refine Subtype.ext (funext fun n => ?_)
  exact (π₀ n.succPNat).hom.commutes x

private theorem shifted_level (m : ℕ+) (n : ℕ) :
    ((T).addIdeal L(m)).level n = RingHom.ker (truncationMk N k C a.len m n.succPNat) :=
  (sup_comm _ _).trans (truncationMk_ker N k C a.len m n.succPNat).symm

end Rows

/-- The finite projection on the factorial limit, before adic completion. -/
def baseFinite (m r : ℕ+) : D →+* truncation N k C a.len m r :=
  (Ideal.Quotient.mk ((G.I ^ m.val).map (algebraMap A (C.Level N k a.len r)))).comp
    (π₀ r).hom.toRingHom

/-- The finite maps are the quotient maps applied to the factorial coordinates. -/
theorem baseFinite_apply (m r : ℕ+) (x : D) :
    baseFinite N k C a m r x = Ideal.Quotient.mk _ ((π₀ r).hom x) := by rfl

/-- Compatibility before completion in both indices. -/
theorem baseFinite_transition {m n r s : ℕ+} (hm : n ≤ m) (hr : s ≤ r) (x : D) :
    (truncationMap N k C a.len hm hr).hom (baseFinite N k C a m r x) =
      baseFinite N k C a n s x :=
  congrArg (Ideal.Quotient.mk _) (level_compat N k C a hr x)

local notation "B" => completedBaseRing N k C a
local notation "E" => completedRing N k C a.len
local notation "p" => completedProjection N k C a.len

/-- The coordinates of a section of the completed coefficient ring are compatible. -/
theorem projection_transition {m n r s : ℕ+} (hm : n ≤ m) (hr : s ≤ r) (y : E) :
    (truncationMap N k C a.len hm hr).hom (p m r y) = p n s y :=
  by
    let t : op (m, r) ⟶ op (n, s) := Quiver.Hom.op (X := (n, s)) (Y := (m, r))
      (homOfLE hm, homOfLE hr)
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (limit.w (chartTower N k C a.len) t)) y

/-- Equality can be checked at each finite pair of orders. -/
theorem projection_ext {x y : E} (h : ∀ m r, p m r x = p m r y) : x = y :=
  (completedRing_existsUnique N k C a.len (fun m r => p m r y)
    (fun hm hr => projection_transition N k C a hm hr y)).unique h (fun _ _ => rfl)

section RowComparison
variable [Smooth g]
local notation "T" => orders N k C a
local notation "L(" m ")" => Ideal.map (algebraMap A F) (G.I ^ PNat.val m)

private theorem finite_ker (m : ℕ+) (x : D) :
    (∀ r, baseFinite N k C a m r x = 0) ↔ x ∈ 𝓘 ^ m.val := by
  have e : x ∈ 𝓘 ^ m.val ↔ (T).addIdealMap L(m) (coordinates N k C a x) = 0 := by
    rw [← RingHom.mem_ker, shifted_ker, ← mapped, ← Ideal.mem_comap,
      Ideal.comap_map_of_bijective _ (coordinates_bijective N k C a)]
  rw [e]
  have step (n : ℕ) :
      ((T).addIdealMap L(m) (coordinates N k C a x)).val n = 0 ↔
        baseFinite N k C a m n.succPNat x = 0 := by
    rw [Masullo.System.addIdealMap_apply, baseFinite_apply]
    change Ideal.Quotient.factor _ ((π₀ n.succPNat).hom x) = 0 ↔ _
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (I := J n.succPNat) ((π₀ n.succPNat).hom x)
    rw [← hz]
    change Ideal.Quotient.mk (((T).addIdeal L(m)).level n) z = 0 ↔
      truncationMk N k C a.len m n.succPNat z = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (show z ∈ ((T).addIdeal L(m)).level n ↔ _ from by
      rw [shifted_level, RingHom.mem_ker])
  constructor
  · exact fun h => Subtype.ext (funext fun n => (step n).mpr (h _))
  · intro h r
    rw [← PNat.succPNat_natPred r, ← step, h]
    rfl

private theorem finite_lift (m : ℕ+) (y : completedRing N k C a.len) :
    ∃ x : D, ∀ r, baseFinite N k C a m r x = completedProjection N k C a.len m r y := by
  choose z hz using fun n : ℕ => truncationMk_surjective N k C a.len m n.succPNat
    (completedProjection N k C a.len m n.succPNat y)
  let U := (T).addIdeal L(m)
  have comp (n : ℕ) : z (n + 1) - z n ∈ U.level n := by
    rw [show U.level n = _ from shifted_level N k C a m n, RingHom.sub_mem_ker_iff, hz]
    let h := Nat.succPNat_le_succPNat.mpr (Nat.le_succ n)
    rw [← truncationMap_mk N k C a.len (le_refl m) h, hz]
    exact projection_transition N k C a (le_refl m) h y
  let u : U.limit := ⟨fun n => Ideal.Quotient.mk _ (z n), by
    rw [Masullo.System.limit, TauCeti.mem_ringTowerLimit]
    exact fun n => Ideal.Quotient.eq.mpr (comp n)⟩
  obtain ⟨v, hv⟩ := (T).addIdealMap_surjective L(m) u
  obtain ⟨x, rfl⟩ := (coordinates_bijective N k C a).surjective v
  refine ⟨x, fun r => ?_⟩
  suffices ∀ n : ℕ, baseFinite N k C a m n.succPNat x =
      completedProjection N k C a.len m n.succPNat y by
    rw [← PNat.succPNat_natPred r]
    exact this _
  intro n
  have e := congrArg (fun w : U.limit => w.val n) hv
  rw [Masullo.System.addIdealMap_apply] at e
  change Ideal.Quotient.factor _ ((π₀ n.succPNat).hom x) = Ideal.Quotient.mk (U.level n) (z n) at e
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := J n.succPNat) ((π₀ n.succPNat).hom x)
  rw [← hb] at e
  change Ideal.Quotient.mk (U.level n) b = Ideal.Quotient.mk _ (z n) at e
  rw [Ideal.Quotient.eq, show U.level n = _ from
    shifted_level N k C a m n, RingHom.sub_mem_ker_iff] at e
  rw [baseFinite_apply, ← hb, ← hz]
  exact e

end RowComparison
variable [Smooth g]

section Limit

local notation "W" => AdicCompletion 𝓘 D

private def residue (m r : ℕ+) : (D ⧸ 𝓘 ^ m.val) →+* truncation N k C a.len m r :=
  Ideal.Quotient.lift _ (baseFinite N k C a m r)
    (fun x hx => (finite_ker N k C a m x).mpr hx r)

private theorem residue_mk (m r : ℕ+) (x : D) :
    residue N k C a m r (Ideal.Quotient.mk _ x) = baseFinite N k C a m r x := rfl

private theorem residue_ext (m : ℕ+) {x y : D ⧸ 𝓘 ^ m.val}
    (h : ∀ r, residue N k C a m r x = residue N k C a m r y) : x = y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine Ideal.Quotient.eq.mpr ((finite_ker N k C a m _).mp fun r => ?_)
  rw [map_sub, sub_eq_zero]
  exact h r

private def adicFinite (m r : ℕ+) : W →+* truncation N k C a.len m r :=
  (residue N k C a m r).comp (AdicCompletion.evalₐ 𝓘 m.val).toRingHom

private theorem adicFinite_apply (m r : ℕ+) (w : W) (x : D)
    (hx : Ideal.Quotient.mk _ x = AdicCompletion.evalₐ 𝓘 m.val w) :
    adicFinite N k C a m r w = baseFinite N k C a m r x :=
  (congrArg (residue N k C a m r) hx.symm).trans (residue_mk N k C a m r x)

private theorem smaller {m n : ℕ+} (h : n ≤ m) (w : W) (x : D)
    (hx : Ideal.Quotient.mk _ x = AdicCompletion.evalₐ 𝓘 m.val w) :
    Ideal.Quotient.mk _ x = AdicCompletion.evalₐ 𝓘 n.val w := by
  rw [← AdicCompletion.factorₐ_evalₐ (A := D) 𝓘 (show n.val ≤ m.val from h), ← hx]
  rfl

private theorem compatible (w : W) {m n r s : ℕ+} (hm : n ≤ m) (hr : s ≤ r) :
    (truncationMap N k C a.len hm hr).hom (adicFinite N k C a m r w) =
      adicFinite N k C a n s w := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ 𝓘 m.val w)
  rw [adicFinite_apply N k C a m r w x hx, adicFinite_apply N k C a n s w x
    (smaller N k C a hm w x hx), baseFinite_transition]

private def assemblyCone : Cone (chartTower N k C a.len) :=
    { pt := CommRingCat.of W
      π :=
        { app := fun i => CommRingCat.ofHom (adicFinite N k C a i.unop.1 i.unop.2)
          naturality := fun _ _ t => CommRingCat.hom_ext (RingHom.ext fun w =>
            (compatible N k C a w (leOfHom t.unop.1) (leOfHom t.unop.2)).symm) } }

private def assemble : W →+* E :=
  (limit.lift _ (assemblyCone N k C a)).hom

private theorem assemble_apply (m r : ℕ+) (w : W) :
    p m r (assemble N k C a w) = adicFinite N k C a m r w := by
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (limit.lift_π (assemblyCone N k C a) (op (m, r)))) w

private theorem assemble_injective : Function.Injective (assemble N k C a) := by
  intro x y h
  apply AdicCompletion.ext_evalₐ
  intro n
  cases n with
  | zero =>
    have : Subsingleton (D ⧸ 𝓘 ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]
      infer_instance
    exact Subsingleton.elim _ _
  | succ n =>
    refine residue_ext N k C a n.succPNat fun r => ?_
    exact (assemble_apply N k C a n.succPNat r x).symm.trans
      ((congrArg (p n.succPNat r) h).trans (assemble_apply N k C a n.succPNat r y))

private theorem lift_diff (y : E) (x : ℕ+ → D)
    (hx : ∀ m r, baseFinite N k C a m r (x m) = p m r y)
    {m n : ℕ+} (h : m ≤ n) : x m - x n ∈ 𝓘 ^ m.val := by
  refine (finite_ker N k C a m _).mp fun r => ?_
  rw [map_sub, sub_eq_zero, ← baseFinite_transition N k C a h (le_refl r) (x n),
    hx, hx, projection_transition]

private theorem assemble_surjective : Function.Surjective (assemble N k C a) := by
  intro y
  choose x hx using fun m => finite_lift N k C a m y
  let z : AdicCompletion.AdicCauchySequence 𝓘 D := ⟨fun n => x n.succPNat, by
    intro i j h
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    exact Ideal.pow_le_pow_right (Nat.le_succ i)
      (lift_diff N k C a y x hx (Nat.succPNat_le_succPNat.mpr h))⟩
  refine ⟨AdicCompletion.mk _ _ z, projection_ext N k C a fun m r => ?_⟩
  rw [assemble_apply]
  refine (adicFinite_apply N k C a m r _ (x m) ?_).trans (hx m r)
  rw [AdicCompletion.evalₐ_mk, Ideal.Quotient.eq]
  exact lift_diff N k C a y x hx (show m ≤ m.val.succPNat from Nat.le_succ _)

end Limit

/-- Paper: Complete (II.3.5.2.3), p. 188. The coefficient ring of the perfect tower
is the inverse limit of the finite coefficient rings of Lemma II.3.4.1.2. -/
def coefficientEquiv : B ≃+* E :=
  (adicModel N k C a).symm.trans (RingEquiv.ofBijective (assemble N k C a)
    ⟨assemble_injective N k C a, assemble_surjective N k C a⟩)

/-- Paper: Complete (II.3.5.2.3), p. 188. The projection from the perfect tower
ring obtained by evaluation modulo the adic power and then at factorial order. -/
def finiteProjection (m r : ℕ+) : B →+* truncation N k C a.len m r :=
  (adicFinite N k C a m r).comp (adicModel N k C a).symm.toRingHom

/-- The two constructions have identical finite coordinates. -/
theorem coefficientEquiv_projection (m r : ℕ+) (x : B) :
    p m r (coefficientEquiv N k C a x) = finiteProjection N k C a m r x :=
  assemble_apply N k C a m r _

/-- In the inverse direction the identification also preserves every projection. -/
theorem coefficientEquiv_symm_projection (m r : ℕ+) (y : E) :
    finiteProjection N k C a m r ((coefficientEquiv N k C a).symm y) = p m r y := by
  rw [← coefficientEquiv_projection, RingEquiv.apply_symm_apply]

/-- A representative of the adic coordinate at m computes every finite
projection with that adic order, independently of the representative. -/
theorem adicModel_projection (m r : ℕ+) (w : AdicCompletion 𝓘 D) (x : D)
    (hx : Ideal.Quotient.mk _ x = AdicCompletion.evalₐ 𝓘 m.val w) :
    finiteProjection N k C a m r (adicModel N k C a w) = baseFinite N k C a m r x := by
  change adicFinite N k C a m r ((adicModel N k C a).symm _) = _
  rw [RingEquiv.symm_apply_apply]
  exact adicFinite_apply N k C a m r w x hx

/-- The finite projection extends the specified quotient of the factorial limit. -/
theorem finiteProjection_unit (m r : ℕ+) (x : D) :
    finiteProjection N k C a m r (toCompleted N k C a x) = baseFinite N k C a m r x := by
  rw [← adicModel_of]
  exact adicModel_projection N k C a m r _ x (AdicCompletion.evalₐ_of _ _ _).symm

/-- Compatibility with every reduction of the two orders. -/
theorem finiteProjection_transition {m n r s : ℕ+} (hm : n ≤ m) (hr : s ≤ r) (x : B) :
    (truncationMap N k C a.len hm hr).hom (finiteProjection N k C a m r x) =
      finiteProjection N k C a n s x := by
  rw [← coefficientEquiv_projection, ← coefficientEquiv_projection, projection_transition]

/-- The unit of the completed coefficient ring. -/
def coefficientUnit : D →+* E :=
  (coefficientEquiv N k C a).toRingHom.comp (toCompleted N k C a)

/-- The equivalence carries the tower unit to the coefficient unit. -/
theorem coefficientUnit_apply (x : D) :
    coefficientUnit N k C a x = coefficientEquiv N k C a (toCompleted N k C a x) := by rfl

/-- The unit is characterized on all the finite coefficients. -/
theorem coefficientUnit_projection (m r : ℕ+) (x : D) :
    p m r (coefficientUnit N k C a x) = baseFinite N k C a m r x := by
  rw [coefficientUnit_apply, coefficientEquiv_projection, finiteProjection_unit]

end Masullo.PartII.Chapter3.EtaleMixed.CoefficientIdentification
