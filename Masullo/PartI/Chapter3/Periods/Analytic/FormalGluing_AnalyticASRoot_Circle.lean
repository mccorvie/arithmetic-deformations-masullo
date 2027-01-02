module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Stages
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Descent
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Rigid
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_TorsorDescent

/-!
# The ring of the perfectoid circle is the limit ring of the Kummer tower

Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. Let `Bₘ` be the levels of the Kummer
tower of the circle and `B∞ = TorusRing c 1`. The maps `Bₘ → B∞` are compatible with integral
elements in both directions, they have retractions, and the union of their images is dense for the
`p`-adic topology of the power-bounded elements. This is the instance `circleLimitRing` of
`LimitRing`. The integral elements of the levels are the elements integral over the ring of
integral elements of the pair of the circle, and the integral elements of `B∞` are the
power-bounded elements.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
open CategoryTheory TauCeti TauCeti.Huber TauCeti.Perfectoid
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.KummerTorus
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.ADIV.Interpolation.NearbyCycles.Descent ArcSupport
open KummerCircle TorsorDescent ArtinSchreier
open scoped TensorProduct NormedField Valued nonZeroDivisors
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] KummerTorus.nonunit cycloGeometry

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

local notation "O" => 𝒪[Cyclo.C c]
local notation "q" => (p : ℕ)
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) circleRing)
local notation "A" n:max => Torus(q, O, stage q 1 n)
local notation "B" => Torus(q, O, lattice q 1)
local notation "L" n:max => Localization.Away (q : A n)
local notation "Dc" => fibreTest c circleRing

section Base

private theorem loc_id {S : Type} [CommRing S] (f : S →+* S) (h : f = RingHom.id S)
    (x : Localization.Away (q : S)) : loc q f x = x := by
  subst h
  have e : loc q (RingHom.id S) = RingHom.id (Localization.Away (q : S)) :=
    IsLocalization.ringHom_ext (Submonoid.powers (q : S)) (RingHom.ext fun x ↦ loc_eq q _ x)
  exact DFunLike.congr_fun e x

private theorem loc_loc {S T : Type} [CommRing S] [CommRing T] (e : S ≃+* T)
    (x : Localization.Away (q : T)) :
    loc q (e : S →+* T) (loc q (e.symm : T →+* S) x) = x := by
  have h : (loc q (e : S →+* T)).comp (loc q (e.symm : T →+* S)) =
      RingHom.id (Localization.Away (q : T)) :=
    IsLocalization.ringHom_ext (Submonoid.powers (q : T)) (RingHom.ext fun x ↦
      (congrArg (loc q (e : S →+* T)) (loc_eq q _ x)).trans ((loc_eq q _ _).trans
        (congrArg (algebraMap T (Localization.Away (q : T))) (e.apply_symm_apply x))))
  exact DFunLike.congr_fun h x

private theorem exists_coordinate :
    ∃ t : stage q 1 0, ∀ m : stage q 1 0, (q + 1) • m ≠ t := by
  refine ⟨numerators q 1 0 fun _ ↦ 1, fun m hm ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (numerators q 1 0).surjective m
  rw [← map_nsmul] at hm
  have h := congrFun ((numerators q 1 0).injective hm) 0
  rw [Pi.smul_apply, nsmul_eq_mul] at h
  have h' := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ h)
  have := hp.out.two_le
  omega

private theorem isomorphism_range (θ : Localization.Away (q : Model) ≃+* L 0) (y : Model) :
    θ (algebraMap Model (Localization.Away (q : Model)) y) ∈ (algebraMap (A 0) (L 0)).range := by
  obtain ⟨t, ht⟩ := exists_coordinate (p := p)
  let g : L 0 →+* Localization.Away (q : Model) := loc q ((circleModel c).symm : A 0 →+* Model)
  have hg : Function.Surjective g := fun x ↦ ⟨loc q (circleModel c : Model →+* A 0) x,
    loc_loc (circleModel c).symm x⟩
  have h := generic_map_range c 1 (stage q 1 0) t ht (θ.toRingHom.comp g)
    (θ.surjective.comp hg) (algebraMap (A 0) (L 0) (circleModel c y)) ⟨_, rfl⟩
  have e : g (algebraMap (A 0) (L 0) (circleModel c y)) =
      algebraMap Model (Localization.Away (q : Model)) y :=
    (loc_eq q _ _).trans (congrArg _ ((circleModel c).symm_apply_apply y))
  exact (congrArg (· ∈ (algebraMap (A 0) (L 0)).range) (congrArg θ e)).mp h

private theorem isomorphism_range_symm (θ : Localization.Away (q : Model) ≃+* L 0) (z : A 0) :
    θ.symm (algebraMap (A 0) (L 0) z) ∈
      (algebraMap Model (Localization.Away (q : Model))).range := by
  obtain ⟨t, ht⟩ := exists_coordinate (p := p)
  let g : Localization.Away (q : Model) →+* L 0 := loc q (circleModel c : Model →+* A 0)
  let g' : L 0 →+* Localization.Away (q : Model) := loc q ((circleModel c).symm : A 0 →+* Model)
  have hg : Function.Surjective g := fun x ↦ ⟨g' x, loc_loc (circleModel c) x⟩
  obtain ⟨z', h⟩ := generic_map_range c 1 (stage q 1 0) t ht (g.comp θ.symm.toRingHom)
    (hg.comp θ.symm.surjective) (algebraMap (A 0) (L 0) z) ⟨_, rfl⟩
  refine ⟨(circleModel c).symm z', ?_⟩
  exact (loc_eq q ((circleModel c).symm : A 0 →+* Model) z').symm.trans
    ((congrArg g' h).trans (loc_loc (circleModel c).symm _))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The identification of the ring of the circle with the
level zero of the generic Kummer tower takes the integral model into the integral level zero. -/
theorem circleBase_range (y : Model) :
    ∃ z : A 0, circleBase c (algebraMap Model (GenericRing q Model) y) =
      algebraMap (A 0) (L 0) z := by
  obtain ⟨z, h⟩ := isomorphism_range c (circleBase c) y
  exact ⟨z, h.symm⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The inverse identification takes the integral level
zero into the integral model. -/
theorem circleBase_symm_range (z : A 0) :
    ∃ y : Model, (circleBase c).symm (algebraMap (A 0) (L 0) z) =
      algebraMap Model (GenericRing q Model) y := by
  obtain ⟨y, h⟩ := isomorphism_range_symm c (circleBase c) z
  exact ⟨y, h.symm⟩

end Base

section Into

/-- The map from a level of the integral tower to the limit, after inverting `p`. -/
theorem circleLevelMap_algebraMap (n : ℕ) (x : A n) :
    circleLevelMap c n (algebraMap (A n) (L n) x) =
      algebraMap B (TorusRing c 1) (toLimit q 1 O n x) := by
  refine (congrArg (loc q (unionToLimit q 1 O).hom) (loc_eq q (toUnion q 1 O n) x)).trans ?_
  exact (loc_eq q (unionToLimit q 1 O).hom _).trans
    (congrArg (algebraMap B (Localization.Away (q : B))) (toUnion_val q 1 O n x))

/-- The map from a level to the limit is the localization of the map of integral tori. -/
theorem circleLevelMap_eq (n : ℕ) (x : L n) :
    circleLevelMap c n x =
      localMap q (L n) (Localization.Away (q : B)) (toLimit q 1 O n).toRingHom x := by
  let f : L n →+* Localization.Away (q : B) := circleLevelMap c n
  have h : f = localMap q (L n) (Localization.Away (q : B)) (toLimit q 1 O n).toRingHom :=
    IsLocalization.ringHom_ext (Submonoid.powers (q : A n)) (RingHom.ext fun x ↦
      (circleLevelMap_algebraMap c n x).trans
        (localMap_apply q (L n) (Localization.Away (q : B)) (toLimit q 1 O n).toRingHom x).symm)
  exact DFunLike.congr_fun h x

/-- The maps from the levels to the limit are compatible with the transition maps. -/
theorem circleLevelMap_step {m n : ℕ} (h : m ≤ n) (x : (circleTower c).level m) :
    circleLevelMap c n ((circleTower c).levelHom h x) = circleLevelMap c m x :=
  ConcreteCategory.congr_hom ((circleCocone c).w (homOfLE h)) x

end Into

section Integral

local notation "T" => TorusRing c 1

private theorem prime_regular (H : AddSubgroup (Fin 1 → ℚ)) :
    (q : Torus(q, O, H)) ∈ (Torus(q, O, H))⁰ := by
  have : UniqueSums H :=
    UniqueSums.of_injective_addHom H.subtype.toAddHom Subtype.val_injective inferInstance
  exact regular _ (prime_norm c).1

/-- The integral elements of the circle pair go to power-bounded elements. -/
private theorem base_plus (r : (fibreTest c circleRing).R)
    (hr : r ∈ (fibreTest c circleRing).pair.plus) :
    circleLevelMap c 0 (circleBase c r) ∈ (Pair.powerBounded T).plus := by
  let g : GenericRing q Model →+* T := (circleLevelMap c 0).comp (circleBase c).toRingHom
  have h : r ∈ (affinePair c circleRing).plus := hr
  rw [affinePair_plus] at h
  have hS : ∀ x ∈ (algebraMap Model (GenericRing q Model)).range,
      g x ∈ (Pair.powerBounded T).plus := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := circleBase_range c y
    rw [Pair.powerBounded_plus]
    refine (TorusRing.mem_powerBounded_iff c 1 _).mpr ⟨toLimit q 1 O 0 z, ?_⟩
    exact (circleLevelMap_algebraMap c 0 z).symm.trans (congrArg (circleLevelMap c 0) hz).symm
  have hi : IsIntegral (algebraMap Model (GenericRing q Model)).range
      (show GenericRing q Model from r) := h
  exact Subring.isIntegrallyClosedIn_iff.mp
    (Pair.powerBounded T).isRingOfIntegralElements.isIntegrallyClosedIn
    (hi.map_of_comp_eq (g.restrict _ (Pair.powerBounded T).plus hS) g (RingHom.ext fun _ ↦ rfl))

private theorem into_plus (n : ℕ) (x : (circleTower c).level n)
    (hx : x ∈ integralPart Dc ((circleTower c).level n)) :
    circleLevelMap c n x ∈ (Pair.powerBounded T).plus := by
  let g : (circleTower c).level n →+* T := circleLevelMap c n
  have e (r : (Dc).R) : g (algebraMap (Dc).R ((circleTower c).level n) r) =
      circleLevelMap c 0 (circleBase c r) :=
    ConcreteCategory.congr_hom ((circleCocone c).w (homOfLE n.zero_le)) (circleBase c r)
  let k : (Dc).pair.plus →+* (Pair.powerBounded T).plus :=
    ((circleLevelMap c 0).comp (circleBase c).toRingHom).restrict _ _ (base_plus c)
  have hi : IsIntegral (Dc).pair.plus x := hx
  exact Subring.isIntegrallyClosedIn_iff.mp
    (Pair.powerBounded T).isRingOfIntegralElements.isIntegrallyClosedIn
    (hi.map_of_comp_eq k g (RingHom.ext fun r ↦ (e r.val).symm))

private theorem level_integral (n : ℕ) (a : A n) :
    (transition q 1 O n.zero_le).toRingHom.IsIntegralElem a := by
  let V := Localization.Away (q : levels q 1 O)
  let g : A n →+* V := (algebraMap (levels q 1 O) V).comp (toUnion q 1 O n)
  have hg : Function.Injective g :=
    (KummerTorus.away_injective V (levels_regular q 1 O (prime_regular c _))).comp
      (toUnion_injective q 1 O n)
  refine integral_of_map _ g hg ?_
  have e : g.comp (transition q 1 O n.zero_le).toRingHom =
      (algebraMap (levels q 1 O) V).comp (toUnion q 1 O 0) :=
    RingHom.ext fun x ↦ congrArg (algebraMap (levels q 1 O) V) (Subtype.ext
      ((toUnion_val q 1 O n _).trans ((toLimit_transition q 1 O n.zero_le x).trans
        (toUnion_val q 1 O 0 x).symm)))
  rw [e]
  exact integral_level q 1 O n a

private theorem level_plus (n : ℕ) (a : A n) :
    (show (circleTower c).level n from algebraMap (A n) (L n) a) ∈
      integralPart Dc ((circleTower c).level n) := by
  let k : A 0 →+* (Dc).pair.plus :=
    ((circleBase c).symm.toRingHom.comp (algebraMap (A 0) (L 0))).codRestrict _ fun z ↦ by
      obtain ⟨y, hy⟩ := circleBase_symm_range c z
      exact (congrArg (· ∈ (affinePair c circleRing).plus) hy).mpr
        (GenericRing.map_mem q Model y)
  let F : L 0 →+* L n := loc q (transition q 1 O n.zero_le).toRingHom
  have h : ((algebraMap (A n) (L n)).comp (transition q 1 O n.zero_le).toRingHom).IsIntegralElem
      (algebraMap (A n) (L n) a) := integral_map _ _ (level_integral c n a)
  have e : (algebraMap (A n) (L n)).comp (transition q 1 O n.zero_le).toRingHom =
      (algebraMap (Dc).pair.plus ((circleTower c).level n)).comp k :=
    RingHom.ext fun z ↦ (loc_eq q (transition q 1 O n.zero_le).toRingHom z).symm.trans
      (congrArg F ((circleBase c).apply_symm_apply (algebraMap (A 0) (L 0) z)).symm)
  rw [e] at h
  exact integral_of_comp k _ h

end Integral

section Limit

local notation "T" => TorusRing c 1

/-- The retraction of `B∞` onto a level. -/
def circleBack (n : ℕ) : T →+ L n :=
  localAdd q (L n) (Localization.Away (q : B)) (prime_regular c _) (prime_regular c _)
    (pull q O (into q 1 n) (into_injective q 1 n))

private theorem back_algebraMap (n : ℕ) (b : B) :
    circleBack c n (algebraMap B T b) =
      algebraMap (A n) (L n) (pull q O (into q 1 n) (into_injective q 1 n) b) :=
  localAdd_apply q (L n) (Localization.Away (q : B)) _ _ _ b

private theorem back_linear (n : ℕ) (a : L n) (x : T) :
    circleBack c n (circleLevelMap c n a * x) = a * circleBack c n x :=
  (congrArg (fun y : T ↦ circleBack c n (y * x)) (circleLevelMap_eq c n a)).trans
    (localAdd_mul q (L n) (Localization.Away (q : B)) _ _ _ (toLimit q 1 O n).toRingHom
      (pull_mul q O (into q 1 n) (into_injective q 1 n)) a x)

private theorem back_unit (n : ℕ) : circleBack c n 1 = 1 := by
  rw [← map_one (algebraMap B T), back_algebraMap, pull_one, map_one]

private theorem limit_approx (k : ℕ) (t : T) : ∃ (n : ℕ) (x : L n),
    ∃ w ∈ (Pair.powerBounded T).plus, t - circleLevelMap c n x = (q : T) ^ k * w := by
  obtain ⟨M, b, hb⟩ := IsLocalization.Away.surj (S := Localization.Away (q : B)) (q : B) t
  rw [map_natCast] at hb
  obtain ⟨n, y, w, hw⟩ := levels_approx q 1 O (k + M) b
  have hu : IsUnit ((q : L n) ^ M) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := L n) (q : A n)
    rw [map_natCast] at h
    exact h.pow M
  let F : L n →+* T := circleLevelMap c n
  have hu' : IsUnit ((q : T) ^ M) := by
    have h := hu.map F
    rwa [map_pow, map_natCast] at h
  obtain ⟨x, hx⟩ : ∃ x : L n, (q : L n) ^ M * x = algebraMap (A n) (L n) y :=
    ⟨↑hu.unit⁻¹ * algebraMap (A n) (L n) y, by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩
  refine ⟨n, x, algebraMap B T w, ?_, ?_⟩
  · rw [Pair.powerBounded_plus]
    exact (TorusRing.mem_powerBounded_iff c 1 _).mpr ⟨w, rfl⟩
  · have hx' : (q : T) ^ M * F x = algebraMap B T (toLimit q 1 O n y) := by
      have h := (congrArg F hx).trans (circleLevelMap_algebraMap c n y)
      rwa [map_mul, map_pow, map_natCast] at h
    have hb' : (q : T) ^ M * t = algebraMap B T b := (mul_comm _ _).trans hb
    refine hu'.mul_left_cancel ?_
    change (q : T) ^ M * (t - F x) = _
    rw [mul_sub, hx', hb', ← map_sub, hw, map_mul, map_pow, map_natCast, pow_add]
    ring

private theorem base_bounded (r : GenericRing q Model) :
    ∃ k : ℕ, (q : GenericRing q Model) ^ k * r ∈ (affinePair c circleRing).plus := by
  obtain ⟨k, y, h⟩ := IsLocalization.Away.surj (S := Localization.Away (q : Model)) (q : Model) r
  refine ⟨k, ?_⟩
  have e : (q : GenericRing q Model) ^ k * r = algebraMap Model (GenericRing q Model) y := by
    rw [map_natCast] at h
    exact (mul_comm _ _).trans h
  rw [e]
  exact GenericRing.map_mem q Model y

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. **The ring of the perfectoid circle
is the completed limit of the Kummer tower.** The integral elements of `B∞ = TorusRing c 1` are the
power-bounded elements, and the maps from the levels are the maps `circleLevelMap`. -/
@[expose] def circleLimitRing : LimitRing (circleTower c) q T where
  into n := circleLevelMap c n
  into_step h x := circleLevelMap_step c h x
  plus := (Pair.powerBounded T).plus
  into_mem n x h := by exact into_plus c n x h
  back n := circleBack c n
  back_mul n a x := by exact back_linear c n a x
  back_one n := by exact back_unit c n
  back_mem n x h := by
    rw [Pair.powerBounded_plus] at h
    obtain ⟨b, rfl⟩ := (TorusRing.mem_powerBounded_iff c 1 x).mp h
    exact (congrArg (· ∈ integralPart Dc ((circleTower c).level n))
      (back_algebraMap c n b)).mpr (level_plus c n _)
  isUnit := (fibreTest_uniformizer c circleRing).isUnit
  bounded r := by exact base_bounded c r
  approx k t := by exact limit_approx c k t

end Limit

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticASRoot
