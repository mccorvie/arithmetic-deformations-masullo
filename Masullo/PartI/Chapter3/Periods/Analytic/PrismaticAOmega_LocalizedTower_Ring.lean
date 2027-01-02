module

public import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Basic
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower_Basis
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Completed localizations of rings

Paper: BMS Proposition 9.14, pp. 77–80; Complete Theorem I.3.5.3.1, pp. 102–103. For a ring `T`
and `f : T` we study the `p`-completion of `T[1/f]`. Modulo `pᵏ` it is the localization of
`T/pᵏ` at the image of `f`. For `f` and `g` generating the unit ideal we prove the exactness of
`0 ⟶ T ⟶ T[1/f] × T[1/g] ⟶ T[1/(fg)] ⟶ 0`, for ordinary localizations and then for complete
rings from the reductions modulo all `pᵏ`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open Ideal KummerTorus EtaleKummerTower

local notation "Done(" p "," T ")" => IsAdicComplete (span {((p : ℕ) : T)}) T

section Away

variable (p : ℕ) {T : Type} [CommRing T] (f : T)

/-- The `p`-completion of `T[1/f]`. -/
@[expose] def AwayRing : Type := PComp(p, Localization.Away f)

instance awayRingCommRing : CommRing (AwayRing p f) :=
  inferInstanceAs (CommRing PComp(p, Localization.Away f))

instance awayRingComplete : Done(p, AwayRing p f) := complete p (Localization.Away f)

/-- The canonical map from `T` to the completion of `T[1/f]`. -/
def toAway : T →+* AwayRing p f :=
  (algebraMap (Localization.Away f) PComp(p, Localization.Away f)).comp
    (algebraMap T (Localization.Away f))

theorem toAway_def (x : T) : toAway p f x =
    algebraMap (Localization.Away f) PComp(p, Localization.Away f)
      (algebraMap T (Localization.Away f) x) := by rfl

theorem toAway_unit : IsUnit (toAway p f f) :=
  (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f).map
    (algebraMap (Localization.Away f) PComp(p, Localization.Away f))

variable {p f} {C : Type} [CommRing C]

/-- Maps from the completed localization to a complete ring are determined on `T`. -/
theorem away_ext [Done(p, C)] {u v : AwayRing p f →+* C}
    (h : ∀ x, u (toAway p f x) = v (toAway p f x)) : u = v := by
  refine completion_ext p fun a => ?_
  exact DFunLike.congr_fun (IsLocalization.ringHom_ext (.powers f) (RingHom.ext h) :
    RingHom.comp u (algebraMap (Localization.Away f) PComp(p, Localization.Away f)) =
      RingHom.comp v (algebraMap (Localization.Away f) PComp(p, Localization.Away f))) a

/-- A map to a complete ring extends to the completed localization at `f` if it sends `f` to
a unit. -/
def awayDesc [Done(p, C)] (u : T →+* C) (h : IsUnit (u f)) : AwayRing p f →+* C :=
  extendTo p (IsLocalization.Away.lift (S := Localization.Away f) f h)

theorem awayDesc_apply [Done(p, C)] (u : T →+* C) (h : IsUnit (u f)) (x : T) :
    awayDesc (p := p) u h (toAway p f x) = u x :=
  (extendTo_apply p _ _).trans (IsLocalization.Away.lift_eq (S := Localization.Away f) f h x)

/-- A complete ring in which `p` is a unit is zero. -/
theorem subsingleton_of_unit [Done(p, C)] (h : IsUnit (p : C)) : Subsingleton C := by
  refine subsingleton_of_zero_eq_one (eq_of_dvd p fun n => ?_)
  exact (h.pow n).dvd

/-- The completed localization at an element which is nilpotent modulo `p` is zero. -/
theorem away_subsingleton (n : ℕ) (h : (p : T) ∣ f ^ n) : Subsingleton (AwayRing p f) := by
  apply subsingleton_of_unit (p := p)
  have h' := map_dvd (toAway p f) h
  rw [map_natCast, map_pow] at h'
  exact isUnit_of_dvd_unit h' ((toAway_unit p f).pow n)

/-- The empty open: the completed localization at zero is the zero ring. -/
theorem awayZero_subsingleton : Subsingleton (AwayRing p (0 : T)) := by
  have h := toAway_unit p (0 : T)
  rw [map_zero, isUnit_zero_iff] at h
  exact subsingleton_of_zero_eq_one h

/-- If `f` is a unit in a complete ring `T`, then completed localization at `f` changes
nothing. -/
theorem toAway_bijective [Done(p, T)] (h : IsUnit f) : Function.Bijective (toAway p f) := by
  let r := awayDesc (p := p) (RingHom.id T) (f := f) h
  have hr (x : T) : r (toAway p f x) = x := awayDesc_apply (RingHom.id T) h x
  refine Function.bijective_iff_has_inverse.mpr ⟨r, hr, ?_⟩
  exact DFunLike.congr_fun (away_ext (u := (toAway p f).comp r) (v := RingHom.id _) fun x =>
    congrArg (toAway p f) (hr x))

end Away

section Change

variable {p : ℕ} {T T' T'' : Type} [CommRing T] [CommRing T'] [CommRing T'']
  {f : T} {f' : T'} {f'' : T''}

/-- Functoriality of completed localizations. The element `f` has to become invertible. -/
def awayChange (u : T →+* T') (h : IsUnit (toAway p f' (u f))) :
    AwayRing p f →+* AwayRing p f' :=
  awayDesc ((toAway p f').comp u) h

theorem awayChange_apply (u : T →+* T') (h : IsUnit (toAway p f' (u f))) (x : T) :
    awayChange u h (toAway p f x) = toAway p f' (u x) :=
  awayDesc_apply ((toAway p f').comp u) h x

theorem awayChange_id (h : IsUnit (toAway p f (RingHom.id T f))) :
    awayChange (RingHom.id T) h = RingHom.id (AwayRing p f) :=
  away_ext fun x => awayChange_apply _ h x

theorem awayChange_comp (u : T →+* T') (h : IsUnit (toAway p f' (u f))) (v : T' →+* T'')
    (k : IsUnit (toAway p f'' (v f'))) (l : IsUnit (toAway p f'' (v.comp u f))) :
    (awayChange v k).comp (awayChange u h) = awayChange (v.comp u) l :=
  away_ext fun x => by
    rw [RingHom.comp_apply, awayChange_apply, awayChange_apply, awayChange_apply,
      RingHom.comp_apply]

/-- A ring map sending `f` to `f'` induces a map of completed localizations. -/
theorem toAway_map_unit {u : T →+* T'} (h : u f = f') : IsUnit (toAway p f' (u f)) := by
  rw [h]; exact toAway_unit p f'

/-- Completed localization is a completed base change along `S ⟶ S[1/f]`. -/
theorem awaySquare {S : Type} [CommRing S] (σ : S →+* T) (s : S) :
    Square p σ (toAway p s) (toAway p (σ s)) (awayChange σ (toAway_unit p (σ s))) where
  comm x := (awayChange_apply _ _ x).symm
  lift u v h := by
    have hs : IsUnit (u (σ s)) := (h s) ▸ (toAway_unit p s).map v
    refine ⟨awayDesc u hs, awayDesc_apply u hs, fun b => ?_⟩
    refine DFunLike.congr_fun (away_ext (p := p) (f := s) (u := (awayDesc u hs).comp
      (awayChange σ (toAway_unit p (σ s)))) (v := v) fun x => ?_) b
    rw [RingHom.comp_apply, awayChange_apply, awayDesc_apply, h]
  ext hu _ := away_ext hu

/-- Localizing the base of a completed pushout localizes the whole square. -/
theorem square_away {D A R B : Type} [CommRing D] [CommRing A] [CommRing R] [CommRing B]
    {a : D →+* A} {b : D →+* R} {l : A →+* B} {r : R →+* B} (s : Square p a b l r) (z : A)
    {w : B} (h : l z = w) :
    Square p ((toAway p z).comp a) b (awayChange l (toAway_map_unit h)) ((toAway p w).comp r) where
  comm x := by
    rw [RingHom.comp_apply, awayChange_apply, s.comm, RingHom.comp_apply]
  lift := by
    intro C _ _ u v e
    obtain ⟨t, ht, ht'⟩ := s.lift (u.comp (toAway p z)) v e
    have hz : IsUnit (t w) := by
      rw [← h, ht]; exact (toAway_unit p z).map u
    refine ⟨awayDesc t hz, fun x => ?_, fun x => ?_⟩
    · refine DFunLike.congr_fun (away_ext (p := p) (f := z)
        (u := (awayDesc t hz).comp (awayChange l (toAway_map_unit h))) (v := u) fun y => ?_) x
      rw [RingHom.comp_apply, awayChange_apply, awayDesc_apply, ht, RingHom.comp_apply]
    · rw [RingHom.comp_apply, awayDesc_apply, ht']
  ext := by
    intro C _ _ u v hu hv
    refine away_ext fun x => DFunLike.congr_fun (s.ext
      (u := u.comp (toAway p w)) (v := v.comp (toAway p w)) (fun y => ?_) hv) x
    have e := hu (toAway p z y)
    rwa [awayChange_apply] at e

end Change

section Reduction

variable {p : ℕ} {T : Type} [CommRing T] (f : T) (k : ℕ)

local notation "R" => Localization.Away (Ideal.Quotient.mk (span {(p : T) ^ k}) f)

private theorem quotient_pow (B : Type) [CommRing B] : (p : ModK(p, k, B)) ^ k = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact mem_span_singleton_self _

private theorem reduced_pow : (p : R) ^ k = 0 := by
  simpa only [map_pow, map_natCast, map_zero] using
    congrArg (algebraMap ModK(p, k, T) R) (quotient_pow (p := p) k T)

private theorem reduced_unit : IsUnit (((algebraMap ModK(p, k, T) R).comp (Ideal.Quotient.mk _)) f) :=
  IsLocalization.Away.algebraMap_isUnit (S := R) (Ideal.Quotient.mk (span {(p : T) ^ k}) f)

private def reduceOut : ModK(p, k, AwayRing p f) →+* R :=
  letI : Done(p, R) := nil_complete (reduced_pow f k)
  Ideal.Quotient.lift _ (awayDesc (p := p) (f := f) ((algebraMap ModK(p, k, T) R).comp
      (Ideal.Quotient.mk _)) (reduced_unit f k)) (by
    intro b hb
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hb
    rw [map_mul, map_pow, map_natCast, reduced_pow, zero_mul])

private theorem reduceOut_apply (x : T) :
    reduceOut f k (Ideal.Quotient.mk _ (toAway p f x)) =
      algebraMap ModK(p, k, T) R (Ideal.Quotient.mk _ x) :=
  letI : Done(p, R) := nil_complete (reduced_pow f k)
  (Ideal.Quotient.lift_mk _ _ _).trans (awayDesc_apply (p := p) (f := f)
    ((algebraMap ModK(p, k, T) R).comp (Ideal.Quotient.mk _))
      (reduced_unit f k) x)

private theorem reduceUnit : IsUnit (modMap p k (toAway p f) (Ideal.Quotient.mk _ f)) := by
  rw [modMap_apply]
  exact (toAway_unit p f).map _

private def reduceIn : R →+* ModK(p, k, AwayRing p f) :=
  IsLocalization.Away.lift _ (reduceUnit f k)

private theorem reduceIn_apply (x : T) :
    reduceIn f k (algebraMap ModK(p, k, T) R (Ideal.Quotient.mk _ x)) =
      Ideal.Quotient.mk _ (toAway p f x) :=
  (IsLocalization.Away.lift_eq _ (reduceUnit f k) _).trans (modMap_apply _ _ _ _)

/-- Paper: BMS Proposition 9.14, pp. 77–80. Modulo `pᵏ` the completed localization of `T` at `f`
is the localization of `T/pᵏ` at the image of `f`. -/
def awayReduction : ModK(p, k, AwayRing p f) ≃+*
    Localization.Away (Ideal.Quotient.mk (span {(p : T) ^ k}) f) :=
  RingEquiv.ofRingHom (reduceOut f k) (reduceIn f k)
    (by
      apply IsLocalization.ringHom_ext (.powers (Ideal.Quotient.mk (span {(p : T) ^ k}) f))
      apply Ideal.Quotient.ringHom_ext
      ext x
      exact (congrArg (reduceOut f k) (reduceIn_apply f k x)).trans (reduceOut_apply f k x))
    (by
      apply Ideal.Quotient.ringHom_ext
      have : Done(p, ModK(p, k, AwayRing p f)) := nil_complete (quotient_pow k _)
      refine away_ext fun x => ?_
      exact (congrArg (reduceIn f k) (reduceOut_apply f k x)).trans (reduceIn_apply f k x))

theorem awayReduction_apply (x : T) :
    awayReduction f k (Ideal.Quotient.mk _ (toAway p f x)) =
      algebraMap ModK(p, k, T) (Localization.Away (Ideal.Quotient.mk (span {(p : T) ^ k}) f))
        (Ideal.Quotient.mk _ x) := reduceOut_apply f k x

/-- The reduction of the completed localization is a localization of `T/pᵏ` at `f`. -/
theorem awayReduction_isLocalization :
    letI := (modMap p k (toAway p f)).toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk (span {(p : T) ^ k}) f) ModK(p, k, AwayRing p f) := by
  let := (modMap p k (toAway p f)).toAlgebra
  refine IsLocalization.isLocalization_of_algEquiv (.powers _)
    (AlgEquiv.ofCommutes (awayReduction (p := p) f k).symm fun x => ?_)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (reduceIn_apply f k x).trans (modMap_apply _ _ _ _).symm

/-- Every element of the completed localization is, modulo `pᵏ`, a fraction with numerator in
`T` and denominator a power of `f`. -/
theorem away_fraction (x : AwayRing p f) : ∃ (n : ℕ) (a : T),
    (p : AwayRing p f) ^ k ∣ x * toAway p f f ^ n - toAway p f a := by
  let := (modMap p k (toAway p f)).toAlgebra
  have := awayReduction_isLocalization (p := p) f k
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk (span {(p : T) ^ k}) f)
    (Ideal.Quotient.mk (span {(p : AwayRing p f) ^ k}) x)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨n, a, mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)⟩
  rw [map_mul, map_pow]
  have e (y : T) : algebraMap ModK(p, k, T) ModK(p, k, AwayRing p f) (Ideal.Quotient.mk _ y) =
    Ideal.Quotient.mk _ (toAway p f y) := modMap_apply _ _ _ _
  rwa [e, e] at h

/-- Divisibility by `pᵏ` in the completed localization can be tested in `T` after
multiplication by a power of `f`. -/
theorem toAway_dvd_iff (x : T) :
    (p : AwayRing p f) ^ k ∣ toAway p f x ↔ ∃ n : ℕ, (p : T) ^ k ∣ f ^ n * x := by
  let := (modMap p k (toAway p f)).toAlgebra
  have := awayReduction_isLocalization (p := p) f k
  have e : algebraMap ModK(p, k, T) ModK(p, k, AwayRing p f) (Ideal.Quotient.mk _ x) =
    Ideal.Quotient.mk _ (toAway p f x) := modMap_apply _ _ _ _
  rw [← mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← e,
    IsLocalization.map_eq_zero_iff (.powers (Ideal.Quotient.mk (span {(p : T) ^ k}) f))]
  constructor
  · rintro ⟨⟨_, n, rfl⟩, h⟩
    refine ⟨n, mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
    rw [map_mul, map_pow]
    exact h
  · rintro ⟨n, h⟩
    refine ⟨⟨_, n, rfl⟩, ?_⟩
    have h' := Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton.mpr h)
    rwa [map_mul, map_pow] at h'

end Reduction

section Exact

variable {B C₁ C₂ C₃ : Type} [CommRing B] [CommRing C₁] [CommRing C₂] [CommRing C₃]

/-- Exactness of `0 ⟶ B ⟶ C₁ × C₂ ⟶ C₃ ⟶ 0`, where the second map is the difference. This is
descent for functions on a covering by two opens with intersection `C₃`. -/
structure PairExact (r₁ : B →+* C₁) (r₂ : B →+* C₂) (s₁ : C₁ →+* C₃) (s₂ : C₂ →+* C₃) : Prop where
  comm : ∀ b, s₁ (r₁ b) = s₂ (r₂ b)
  injective : ∀ b, r₁ b = 0 → r₂ b = 0 → b = 0
  glue : ∀ x y, s₁ x = s₂ y → ∃ b, r₁ b = x ∧ r₂ b = y
  split : ∀ z, ∃ x y, s₁ x - s₂ y = z

/-- A ring map which is a localization at the powers of one element. -/
@[expose] def LocalizesAt (r : B →+* C₁) (f : B) : Prop :=
  letI := r.toAlgebra
  IsLocalization.Away f C₁

namespace LocalizesAt

variable {r : B →+* C₁} {f : B}

theorem unit (h : LocalizesAt r f) : IsUnit (r f) := by
  let := r.toAlgebra
  have : IsLocalization.Away f C₁ := h
  exact IsLocalization.Away.algebraMap_isUnit (S := C₁) f

theorem surj (h : LocalizesAt r f) (x : C₁) : ∃ (n : ℕ) (a : B), x * r f ^ n = r a := by
  let := r.toAlgebra
  have : IsLocalization.Away f C₁ := h
  exact IsLocalization.Away.surj f x

theorem eq_zero (h : LocalizesAt r f) {a : B} (ha : r a = 0) : ∃ n : ℕ, f ^ n * a = 0 := by
  let := r.toAlgebra
  have : IsLocalization.Away f C₁ := h
  obtain ⟨⟨_, n, rfl⟩, e⟩ := (IsLocalization.map_eq_zero_iff (.powers f) C₁ a).mp ha
  exact ⟨n, e⟩

theorem of_fractions (hu : IsUnit (r f)) (hs : ∀ x, ∃ (n : ℕ) (a : B), x * r f ^ n = r a)
    (hz : ∀ a, r a = 0 → ∃ n : ℕ, f ^ n * a = 0) : LocalizesAt r f := by
  let := r.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    exact (map_pow r f n).symm ▸ hu.pow n
  · intro x
    obtain ⟨n, a, h⟩ := hs x
    exact ⟨⟨a, ⟨_, n, rfl⟩⟩, (congrArg (x * ·) (map_pow r f n)).trans h⟩
  · intro x y h
    obtain ⟨n, e⟩ := hz (x - y) (by rw [map_sub]; exact sub_eq_zero.mpr h)
    exact ⟨⟨_, n, rfl⟩, by rwa [mul_sub, sub_eq_zero] at e⟩

/-- If `C₁` and `C₂` are the localizations of `B` at `h` and at `f` and there is a map from `C₁`
to `C₂` over `B`, then `C₂` is the localization of `C₁` at `f`. -/
theorem of_comp {a : B →+* C₁} {c : B →+* C₂} {h f : B} (ha : LocalizesAt a h)
    (hc : LocalizesAt c f) (u : C₁ →+* C₂) (hu : ∀ x, u (a x) = c x) :
    LocalizesAt u (a f) := by
  refine of_fractions (by rw [hu]; exact hc.unit) ?_ ?_
  · intro x
    obtain ⟨n, y, e⟩ := hc.surj x
    exact ⟨n, a y, by rw [hu, hu, e]⟩
  · intro x hx
    obtain ⟨n, y, e⟩ := ha.surj x
    have hy : c y = 0 := by rw [← hu, ← e, map_mul, hx, zero_mul]
    obtain ⟨m, hm⟩ := hc.eq_zero hy
    refine ⟨m, (ha.unit.pow n).mul_left_injective ?_⟩
    change a f ^ m * x * a h ^ n = 0 * a h ^ n
    rw [zero_mul, mul_assoc, e, ← map_pow, ← map_mul, hm, map_zero]

end LocalizesAt

/-- Paper: BMS Proposition 9.14, pp. 77–80. If `f` and `g` generate the unit ideal of `B`, then
`0 ⟶ B ⟶ B[1/f] × B[1/g] ⟶ B[1/(fg)] ⟶ 0` is exact. -/
theorem PairExact.of_localization {r₁ : B →+* C₁} {r₂ : B →+* C₂} {s₁ : C₁ →+* C₃}
    {s₂ : C₂ →+* C₃} {f g : B} (h₁ : LocalizesAt r₁ f) (h₂ : LocalizesAt r₂ g)
    (h₃ : LocalizesAt (s₁.comp r₁) (f * g)) (hc : ∀ b, s₁ (r₁ b) = s₂ (r₂ b))
    (hfg : IsCoprime f g) : PairExact r₁ r₂ s₁ s₂ where
  comm := hc
  injective b hb hb' := by
    obtain ⟨n, hn⟩ := h₁.eq_zero hb
    obtain ⟨m, hm⟩ := h₂.eq_zero hb'
    obtain ⟨u, v, e⟩ := hfg.pow (m := n) (n := m)
    linear_combination (-b) * e + u * hn + v * hm
  glue x y hxy := by
    obtain ⟨n, a, ha⟩ := h₁.surj x
    obtain ⟨m, b, hb⟩ := h₂.surj y
    have hz : (s₁.comp r₁) (a * g ^ m - b * f ^ n) = 0 := by
      simp only [RingHom.comp_apply, map_sub, map_mul, map_pow]
      rw [← ha, hc b, ← hb, hc g, hc f]
      simp only [map_mul, map_pow, hxy, hc]
      ring
    obtain ⟨N, hN⟩ := h₃.eq_zero hz
    obtain ⟨u, v, e⟩ := hfg.pow (m := n + N) (n := m + N)
    refine ⟨u * (a * f ^ N) + v * (b * g ^ N), ?_, ?_⟩
    · apply (h₁.unit.pow (n + N)).mul_left_injective
      change _ * r₁ f ^ (n + N) = x * r₁ f ^ (n + N)
      rw [pow_add (r₁ f), ← mul_assoc x, ha, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul]
      congr 1
      linear_combination (a * f ^ N) * e - v * hN
    · apply (h₂.unit.pow (m + N)).mul_left_injective
      change _ * r₂ g ^ (m + N) = y * r₂ g ^ (m + N)
      rw [pow_add (r₂ g), ← mul_assoc y, hb, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul]
      congr 1
      linear_combination (b * g ^ N) * e + u * hN
  split z := by
    obtain ⟨n, b, hb⟩ := h₃.surj z
    obtain ⟨u, v, e⟩ := hfg.pow (m := n) (n := n)
    obtain ⟨f', hf⟩ := (h₁.unit.pow n).exists_right_inv
    obtain ⟨g', hg⟩ := (h₂.unit.pow n).exists_right_inv
    refine ⟨r₁ (b * v) * f', -(r₂ (b * u) * g'), ?_⟩
    apply (h₃.unit.pow n).mul_left_injective
    change _ * _ = z * _
    rw [hb]
    have hf' := congrArg s₁ hf
    have hg' := congrArg s₂ hg
    have he := congrArg (s₁.comp r₁) e
    simp only [RingHom.comp_apply, map_mul, map_pow, map_one, map_add, map_neg] at hf' hg' he ⊢
    simp only [← hc] at hg' ⊢
    linear_combination (s₁ (r₁ b)) * he + s₁ (r₁ b) * s₁ (r₁ v) * s₁ (r₁ g) ^ n * hf' +
      s₁ (r₁ b) * s₁ (r₁ u) * s₁ (r₁ f) ^ n * hg'

end Exact

section Complete

variable {p : ℕ} {B C₁ C₂ C₃ : Type} [CommRing B] [CommRing C₁] [CommRing C₂] [CommRing C₃]
  {r₁ : B →+* C₁} {r₂ : B →+* C₂} {s₁ : C₁ →+* C₃} {s₂ : C₂ →+* C₃}

/-- Limits of Cauchy sequences in a complete ring. -/
theorem exists_limit [Done(p, B)] (x : ℕ → B) (hx : ∀ n, (p : B) ^ n ∣ x (n + 1) - x n) :
    ∃ a, ∀ n, (p : B) ^ n ∣ a - x n := by
  have h (m n : ℕ) (hm : m ≤ n) : (p : B) ^ m ∣ x m - x n := by
    induction n, hm using Nat.le_induction with
    | base => rw [sub_self]; exact dvd_zero _
    | succ n hn ih =>
      have := dvd_sub ih ((pow_dvd_pow _ hn).trans (hx n))
      rwa [sub_sub, add_sub_cancel] at this
  obtain ⟨a, ha⟩ := IsPrecomplete.prec (I := span {(p : B)}) inferInstance (f := x)
    (fun {m n} hm => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, span_singleton_pow, mem_span_singleton]
      exact h m n hm)
  refine ⟨a, fun n => (dvd_sub_comm).mp ?_⟩
  simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, span_singleton_pow,
    mem_span_singleton] using ha n

private theorem mod_eq_iff (k : ℕ) (x y : B) : (Ideal.Quotient.mk (span {(p : B) ^ k}) x =
    Ideal.Quotient.mk _ y) ↔ (p : B) ^ k ∣ x - y :=
  Ideal.Quotient.eq.trans mem_span_singleton

/-- A divisibility form of injectivity modulo `pᵏ`. -/
private theorem mod_dvd {k : ℕ}
    (h : PairExact (modMap p k r₁) (modMap p k r₂) (modMap p k s₁) (modMap p k s₂)) (b : B)
    (h₁ : (p : C₁) ^ k ∣ r₁ b) (h₂ : (p : C₂) ^ k ∣ r₂ b) : (p : B) ^ k ∣ b := by
  apply mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply h.injective
  · rw [modMap_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton.mpr h₁)
  · rw [modMap_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton.mpr h₂)

private theorem mod_split
    (h : PairExact (modMap p 1 r₁) (modMap p 1 r₂) (modMap p 1 s₁) (modMap p 1 s₂)) (z : C₃) :
    ∃ x y w, z = s₁ x - s₂ y + p * w := by
  obtain ⟨x, y, e⟩ := h.split (Ideal.Quotient.mk _ z)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [modMap_apply, modMap_apply, ← map_sub, eq_comm, mod_eq_iff, pow_one] at e
  obtain ⟨w, hw⟩ := e
  exact ⟨x, y, w, by rw [← hw, add_sub_cancel]⟩

private theorem complete_split [Done(p, C₁)] [Done(p, C₂)] [Done(p, C₃)]
    (h : PairExact (modMap p 1 r₁) (modMap p 1 r₂) (modMap p 1 s₁) (modMap p 1 s₂)) (z : C₃) :
    ∃ x y, s₁ x - s₂ y = z := by
  choose X Y W hW using mod_split h
  let t : ℕ → C₁ × C₂ × C₃ := fun n => Nat.rec (0, 0, z)
    (fun n a => (a.1 + p ^ n * X a.2.2, a.2.1 + p ^ n * Y a.2.2, W a.2.2)) n
  have ht (n : ℕ) : t (n + 1) = ((t n).1 + p ^ n * X (t n).2.2,
    (t n).2.1 + p ^ n * Y (t n).2.2, W (t n).2.2) := rfl
  have key (n : ℕ) : z = s₁ (t n).1 - s₂ (t n).2.1 + p ^ n * (t n).2.2 := by
    induction n with
    | zero => change z = s₁ 0 - s₂ 0 + (p : C₃) ^ 0 * z; rw [map_zero, map_zero]; ring
    | succ n ih =>
      rw [ht]
      simp only [map_add, map_mul, map_pow, map_natCast]
      have := hW (t n).2.2
      linear_combination ih + (p : C₃) ^ n * this
  obtain ⟨x, hx⟩ := exists_limit (p := p) (fun n => (t n).1) fun n => by
    rw [ht, add_sub_cancel_left]; exact dvd_mul_right _ _
  obtain ⟨y, hy⟩ := exists_limit (p := p) (fun n => (t n).2.1) fun n => by
    rw [ht, add_sub_cancel_left]; exact dvd_mul_right _ _
  refine ⟨x, y, eq_of_dvd p fun n => ?_⟩
  have hx' := map_dvd s₁ (hx n)
  have hy' := map_dvd s₂ (hy n)
  rw [map_pow, map_natCast, map_sub] at hx' hy'
  have := dvd_sub (dvd_sub hx' hy') (dvd_mul_right ((p : C₃) ^ n) (t n).2.2)
  convert this using 1
  linear_combination -(key n)

/-- For complete rings the exact sequence follows from its reductions modulo all powers of
`p`. No regularity of `p` is needed. -/
theorem PairExact.of_reductions [Done(p, B)] [Done(p, C₁)] [Done(p, C₂)] [Done(p, C₃)]
    (h : ∀ k, PairExact (modMap p k r₁) (modMap p k r₂) (modMap p k s₁) (modMap p k s₂)) :
    PairExact r₁ r₂ s₁ s₂ where
  comm b := by
    refine eq_of_dvd p fun k => (mod_eq_iff k _ _).mp ?_
    have e := (h k).comm (Ideal.Quotient.mk _ b)
    rwa [modMap_apply, modMap_apply, modMap_apply, modMap_apply] at e
  injective b hb hb' := by
    refine eq_of_dvd p fun k => ?_
    rw [sub_zero]
    exact mod_dvd (h k) b (hb ▸ dvd_zero _) (hb' ▸ dvd_zero _)
  glue x y hxy := by
    have H (k : ℕ) : ∃ b, (p : C₁) ^ k ∣ r₁ b - x ∧ (p : C₂) ^ k ∣ r₂ b - y := by
      obtain ⟨b, hb, hb'⟩ := (h k).glue (Ideal.Quotient.mk _ x) (Ideal.Quotient.mk _ y)
        (by rw [modMap_apply, modMap_apply, hxy])
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [modMap_apply, mod_eq_iff] at hb hb'
      exact ⟨b, hb, hb'⟩
    choose b hb hb' using H
    obtain ⟨a, ha⟩ := exists_limit (p := p) b fun n => by
      refine mod_dvd (h n) _ ?_ ?_
      · have := dvd_sub ((pow_dvd_pow _ n.le_succ).trans (hb (n + 1))) (hb n)
        rwa [sub_sub_sub_cancel_right, ← map_sub] at this
      · have := dvd_sub ((pow_dvd_pow _ n.le_succ).trans (hb' (n + 1))) (hb' n)
        rwa [sub_sub_sub_cancel_right, ← map_sub] at this
    refine ⟨a, eq_of_dvd p fun n => ?_, eq_of_dvd p fun n => ?_⟩
    · have := map_dvd r₁ (ha n)
      rw [map_pow, map_natCast, map_sub] at this
      simpa only [sub_add_sub_cancel] using dvd_add this (hb n)
    · have := map_dvd r₂ (ha n)
      rw [map_pow, map_natCast, map_sub] at this
      simpa only [sub_add_sub_cancel] using dvd_add this (hb' n)
  split := complete_split (h 1)

end Complete

/-- Exactness is not affected by an isomorphism of the last term. -/
theorem PairExact.comp_bijective {B C₁ C₂ C₃ D : Type} [CommRing B] [CommRing C₁] [CommRing C₂]
    [CommRing C₃] [CommRing D] {r₁ : B →+* C₁} {r₂ : B →+* C₂} {s₁ : C₁ →+* C₃} {s₂ : C₂ →+* C₃}
    (h : PairExact r₁ r₂ s₁ s₂) (e : C₃ →+* D) (he : Function.Bijective e) {t₁ : C₁ →+* D}
    {t₂ : C₂ →+* D} (h₁ : e.comp s₁ = t₁) (h₂ : e.comp s₂ = t₂) : PairExact r₁ r₂ t₁ t₂ := by
  subst h₁ h₂
  refine ⟨fun b => congrArg e (h.comm b), h.injective, fun x y hxy => h.glue x y (he.1 hxy), ?_⟩
  intro z
  obtain ⟨z, rfl⟩ := he.2 z
  obtain ⟨x, y, hz⟩ := h.split z
  exact ⟨x, y, by rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub, hz]⟩

theorem modMap_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (p k : ℕ)
    (v : B →+* C) (u : A →+* B) :
    (modMap p k v).comp (modMap p k u) = modMap p k (v.comp u) := by
  apply Ideal.Quotient.ringHom_ext
  ext x
  simp only [RingHom.comp_apply, modMap_apply]

theorem modMap_id (p k : ℕ) (A : Type) [CommRing A] :
    modMap p k (RingHom.id A) = RingHom.id ModK(p, k, A) := by
  apply Ideal.Quotient.ringHom_ext
  ext x
  simp only [RingHom.comp_apply, modMap_apply, RingHom.id_apply]

section Covering

variable {p : ℕ} {T : Type} [CommRing T]

theorem reduction_localizesAt (f : T) (k : ℕ) :
    LocalizesAt (modMap p k (toAway p f)) (Ideal.Quotient.mk (span {(p : T) ^ k}) f) :=
  awayReduction_isLocalization f k

/-- Restriction between completed localizations of the same ring. -/
@[expose] def restrict {h f : T} (u : IsUnit (toAway p f h)) : AwayRing p h →+* AwayRing p f :=
  awayChange (RingHom.id T) u

theorem restrict_apply {h f : T} (u : IsUnit (toAway p f h)) (x : T) :
    restrict u (toAway p h x) = toAway p f x := awayChange_apply _ _ x

theorem restrict_toAway {h f : T} (u : IsUnit (toAway p f h)) :
    (restrict u).comp (toAway p h) = toAway p f := RingHom.ext (restrict_apply u)

theorem restrict_id {h : T} (u : IsUnit (toAway p h h)) :
    restrict u = RingHom.id (AwayRing p h) := awayChange_id u

theorem restrict_comp {h f e : T} (u : IsUnit (toAway p f h)) (v : IsUnit (toAway p e f))
    (w : IsUnit (toAway p e h)) : (restrict v).comp (restrict u) = restrict w :=
  awayChange_comp _ u _ v w

/-- Elements invertible in each other's localization have the same localization. -/
theorem restrict_bijective {h f : T} (u : IsUnit (toAway p f h)) (v : IsUnit (toAway p h f)) :
    Function.Bijective (restrict u) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨restrict v, ?_, ?_⟩
  · exact DFunLike.congr_fun ((restrict_comp u v (toAway_unit p h)).trans (restrict_id _))
  · exact DFunLike.congr_fun ((restrict_comp v u (toAway_unit p f)).trans (restrict_id _))

/-- Paper: BMS Proposition 9.14, pp. 77–80. Restriction from `D(h)` to `D(f)` is, modulo `pᵏ`, the
localization at the image of `f`. -/
theorem restrict_localizesAt {h f : T} (u : IsUnit (toAway p f h)) (k : ℕ) :
    LocalizesAt (modMap p k (restrict u)) (Ideal.Quotient.mk _ (toAway p h f)) := by
  have e := (reduction_localizesAt (p := p) h k).of_comp (reduction_localizesAt (p := p) f k)
    (modMap p k (restrict u)) (fun x => by
      rw [← RingHom.comp_apply, modMap_comp, restrict_toAway])
  rwa [modMap_apply] at e

/-- Paper: BMS Proposition 9.14, pp. 77–80. Two-open descent on the reduced rings modulo `pᵏ`. Here
`D(f)` and `D(g)` are contained in `D(h)` and cover it, and `D(e)` is their intersection. -/
theorem away_pairExact_mod {h f g e : T} (hf : IsUnit (toAway p f h)) (hg : IsUnit (toAway p g h))
    (ef : IsUnit (toAway p e f)) (eg : IsUnit (toAway p e g))
    (he : IsUnit (toAway p (f * g) e)) (hc : IsCoprime (toAway p h f) (toAway p h g)) (k : ℕ) :
    PairExact (modMap p k (restrict hf)) (modMap p k (restrict hg)) (modMap p k (restrict ef))
      (modMap p k (restrict eg)) := by
  have m := toAway_unit p (f * g)
  rw [map_mul] at m
  have mf := isUnit_of_mul_isUnit_left m
  have mg := isUnit_of_mul_isUnit_right m
  have mh : IsUnit (toAway p (f * g) h) := by
    have := hf.map (restrict mf)
    rwa [restrict_apply] at this
  have me : IsUnit (toAway p e (f * g)) := by rw [map_mul]; exact ef.mul eg
  have H : PairExact (modMap p k (restrict hf)) (modMap p k (restrict hg))
      (modMap p k (restrict mf)) (modMap p k (restrict mg)) := by
    refine .of_localization (restrict_localizesAt hf k) (restrict_localizesAt hg k) ?_ ?_
      (hc.map (Ideal.Quotient.mk _))
    · rw [modMap_comp, restrict_comp hf mf mh, ← map_mul, ← map_mul]
      exact restrict_localizesAt mh k
    · intro b
      rw [← RingHom.comp_apply, ← RingHom.comp_apply, modMap_comp, modMap_comp,
        restrict_comp hf mf mh, restrict_comp hg mg mh]
  refine H.comp_bijective (modMap p k (restrict me)) ?_ ?_ ?_
  · refine Function.bijective_iff_has_inverse.mpr ⟨modMap p k (restrict he), ?_, ?_⟩
    · refine DFunLike.congr_fun (?_ : (modMap p k (restrict he)).comp _ = RingHom.id _)
      rw [modMap_comp, restrict_comp me he (toAway_unit p _), restrict_id, modMap_id]
    · refine DFunLike.congr_fun (?_ : (modMap p k (restrict me)).comp _ = RingHom.id _)
      rw [modMap_comp, restrict_comp he me (toAway_unit p _), restrict_id, modMap_id]
  · rw [modMap_comp, restrict_comp mf me ef]
  · rw [modMap_comp, restrict_comp mg me eg]

/-- Two-open descent on the completed rings. -/
theorem away_pairExact {h f g e : T} (hf : IsUnit (toAway p f h)) (hg : IsUnit (toAway p g h))
    (ef : IsUnit (toAway p e f)) (eg : IsUnit (toAway p e g))
    (he : IsUnit (toAway p (f * g) e)) (hc : IsCoprime (toAway p h f) (toAway p h g)) :
    PairExact (restrict hf) (restrict hg) (restrict ef) (restrict eg) :=
  .of_reductions (p := p) (away_pairExact_mod hf hg ef eg he hc)

end Covering

section Double

variable {p : ℕ} {T : Type} [CommRing T] (f g : T)

theorem away_mul_left : IsUnit (toAway p (f * g) f) :=
  isUnit_of_mul_isUnit_left (map_mul (toAway p (f * g)) f g ▸ toAway_unit p (f * g))

theorem away_mul_right : IsUnit (toAway p (f * g) g) :=
  isUnit_of_mul_isUnit_right (map_mul (toAway p (f * g)) f g ▸ toAway_unit p (f * g))

/-- The completed localization at `f` and then at the image of `g`. -/
@[expose] def DoubleAway : Type := AwayRing p (toAway p f g)

instance doubleAwayCommRing : CommRing (DoubleAway (p := p) f g) :=
  inferInstanceAs (CommRing (AwayRing p (toAway p f g)))

instance doubleAwayComplete : Done(p, DoubleAway (p := p) f g) :=
  inferInstanceAs (Done(p, AwayRing p (toAway p f g)))

/-- The map from `T[1/f]` to its further localization. -/
@[expose] def intoDouble : AwayRing p f →+* DoubleAway (p := p) f g := toAway p (toAway p f g)

private theorem double_unit : IsUnit (intoDouble (p := p) f g (toAway p f (f * g))) := by
  rw [map_mul, map_mul]
  exact ((toAway_unit p f).map _).mul (toAway_unit p (toAway p f g))

private theorem restrict_double_unit :
    IsUnit (restrict (away_mul_left (p := p) f g) (toAway p f g)) := by
  rw [restrict_apply]; exact away_mul_right f g

private def doubleOut : DoubleAway (p := p) f g →+* AwayRing p (f * g) :=
  awayDesc (restrict (away_mul_left f g)) (restrict_double_unit f g)

private def doubleIn : AwayRing p (f * g) →+* DoubleAway (p := p) f g :=
  awayDesc ((intoDouble f g).comp (toAway p f)) (double_unit f g)

/-- Paper: BMS Proposition 9.14, pp. 77–80. Restricting to `D(f)` and then to `D(g)` is restricting
to `D(fg)`. -/
def doubleEquiv : DoubleAway (p := p) f g ≃+* AwayRing p (f * g) :=
  RingEquiv.ofRingHom (doubleOut f g) (doubleIn f g)
    (away_ext fun x => by
      rw [RingHom.comp_apply, doubleIn, awayDesc_apply, RingHom.id_apply]
      exact (awayDesc_apply _ (restrict_double_unit f g) _).trans (restrict_apply _ x))
    (away_ext (C := DoubleAway (p := p) f g) fun y => by
      have e : (doubleIn (p := p) f g).comp (restrict (away_mul_left f g)) = intoDouble f g :=
        away_ext fun x => by
          rw [RingHom.comp_apply, restrict_apply]
          exact awayDesc_apply ((intoDouble f g).comp (toAway p f)) (double_unit f g) x
      exact (congrArg (doubleIn f g) (awayDesc_apply _ (restrict_double_unit f g) y)).trans
        (DFunLike.congr_fun e y))

theorem doubleEquiv_apply (x : AwayRing p f) :
    doubleEquiv f g (intoDouble f g x) = restrict (away_mul_left f g) x :=
  awayDesc_apply _ (restrict_double_unit f g) x

theorem doubleEquiv_symm_restrict (x : AwayRing p f) :
    (doubleEquiv f g).symm (restrict (away_mul_left f g) x) = intoDouble f g x := by
  rw [← doubleEquiv_apply, RingEquiv.symm_apply_apply]

/-- The two orders of restriction to `D(f) ∩ D(g)`, identified through `D(fg)` and `D(gf)`. -/
def doubleSwap : DoubleAway (p := p) f g ≃+* DoubleAway (p := p) g f :=
  (doubleEquiv f g).trans
    ((RingEquiv.ofBijective (restrict (p := p) (h := f * g) (f := g * f)
      (by rw [mul_comm]; exact toAway_unit p _))
        (restrict_bijective _ (by rw [mul_comm]; exact toAway_unit p _))).trans
      (doubleEquiv g f).symm)

/-- The two ways of restricting a function from `T` to `D(f) ∩ D(g)` agree. -/
theorem doubleSwap_apply (x : T) :
    doubleSwap (p := p) f g (intoDouble f g (toAway p f x)) = intoDouble g f (toAway p g x) := by
  rw [doubleSwap, RingEquiv.trans_apply, doubleEquiv_apply, restrict_apply, RingEquiv.trans_apply,
    RingEquiv.ofBijective_apply, restrict_apply, ← restrict_apply (away_mul_left g f),
    doubleEquiv_symm_restrict]

end Double

section ReductionMaps

variable {p : ℕ} {T T' : Type} [CommRing T] [CommRing T'] {f : T} {f' : T'}

/-- The map on localizations of the reductions modulo `pᵏ` induced by a ring map. -/
def reducedMap (u : T →+* T') (h : u f = f') (k : ℕ) :
    Localization.Away (Ideal.Quotient.mk (span {(p : T) ^ k}) f) →+*
      Localization.Away (Ideal.Quotient.mk (span {(p : T') ^ k}) f') :=
  IsLocalization.Away.lift (Ideal.Quotient.mk (span {(p : T) ^ k}) f)
    (g := (algebraMap ModK(p, k, T') _).comp (modMap p k u)) (by
      rw [RingHom.comp_apply, modMap_apply, h]
      exact IsLocalization.Away.algebraMap_isUnit _)

theorem reducedMap_apply (u : T →+* T') (h : u f = f') (k : ℕ) (x : T) :
    reducedMap (p := p) u h k (algebraMap ModK(p, k, T) _ (Ideal.Quotient.mk _ x)) =
      algebraMap ModK(p, k, T') _ (Ideal.Quotient.mk _ (u x)) := by
  refine (IsLocalization.Away.lift_eq _ _ _).trans ?_
  rw [RingHom.comp_apply, modMap_apply]

/-- Paper: BMS Proposition 9.14, pp. 77–80. The identification of the reductions modulo `pᵏ` with
localizations is compatible with maps of rings. -/
theorem awayReduction_change (u : T →+* T') (h : u f = f') (k : ℕ)
    (x : ModK(p, k, AwayRing p f)) :
    awayReduction f' k (modMap p k (awayChange u (toAway_map_unit h)) x) =
      reducedMap u h k (awayReduction f k x) := by
  obtain ⟨y, rfl⟩ := (awayReduction (p := p) f k).symm.surjective x
  rw [RingEquiv.apply_symm_apply]
  refine DFunLike.congr_fun (IsLocalization.ringHom_ext
    (.powers (Ideal.Quotient.mk (span {(p : T) ^ k}) f)) (?_ :
      (((awayReduction (p := p) f' k).toRingHom.comp (modMap p k (awayChange u _))).comp
        (awayReduction (p := p) f k).symm.toRingHom).comp (algebraMap ModK(p, k, T) _) =
          (reducedMap u h k).comp (algebraMap ModK(p, k, T) _))) y
  apply Ideal.Quotient.ringHom_ext
  ext x
  change awayReduction f' k (modMap p k _ ((awayReduction f k).symm _)) = reducedMap u h k _
  rw [← awayReduction_apply, RingEquiv.symm_apply_apply, modMap_apply, awayChange_apply,
    awayReduction_apply, awayReduction_apply, reducedMap_apply]

end ReductionMaps

section Action

variable {p : ℕ} {T : Type} [CommRing T] {f : T} {G : Type} [Group G]
  (ρ : G →* (T ≃ₐ[ℤ] T))

private def actMap (h : ∀ t, ρ t f = f) (t : G) : AwayRing p f →+* AwayRing p f :=
  awayChange (ρ t).toAlgHom.toRingHom (toAway_map_unit (h t))

private theorem actMap_apply (h : ∀ t, ρ t f = f) (t : G) (x : T) :
    actMap (p := p) ρ h t (toAway p f x) = toAway p f (ρ t x) := awayChange_apply _ _ x

private theorem actMap_one (h : ∀ t, ρ t f = f) : actMap (p := p) ρ h 1 = RingHom.id _ :=
  away_ext fun x => by rw [actMap_apply, map_one]; rfl

private theorem actMap_mul (h : ∀ t, ρ t f = f) (t s : G) :
    actMap (p := p) ρ h (t * s) = (actMap ρ h t).comp (actMap ρ h s) :=
  away_ext fun x => by
    rw [RingHom.comp_apply, actMap_apply, actMap_apply, actMap_apply, map_mul]; rfl

/-- A group action on `T` fixing `f` extends to the completed localization at `f`. -/
def localizedAction (h : ∀ t, ρ t f = f) : G →* (AwayRing p f ≃ₐ[ℤ] AwayRing p f) where
  toFun t := (RingEquiv.ofRingHom (actMap ρ h t) (actMap ρ h t⁻¹)
    (by rw [← actMap_mul, mul_inv_cancel, actMap_one])
    (by rw [← actMap_mul, inv_mul_cancel, actMap_one])).toIntAlgEquiv
  map_one' := AlgEquiv.ext fun x => DFunLike.congr_fun (actMap_one ρ h) x
  map_mul' t s := AlgEquiv.ext fun x => DFunLike.congr_fun (actMap_mul ρ h t s) x

theorem localizedAction_eq (h : ∀ t, ρ t f = f) (t : G) :
    (localizedAction (p := p) ρ h t).toAlgHom.toRingHom =
    awayChange (ρ t).toAlgHom.toRingHom (toAway_map_unit (h t)) := by rfl

theorem localizedAction_apply (h : ∀ t, ρ t f = f) (t : G) (x : T) :
    localizedAction (p := p) ρ h t (toAway p f x) = toAway p f (ρ t x) := actMap_apply ρ h t x

/-- The identification of the reductions modulo `pᵏ` with localizations is equivariant. -/
theorem awayReduction_action (h : ∀ t, ρ t f = f) (k : ℕ) (t : G) (x : ModK(p, k, AwayRing p f)) :
    awayReduction f k (modMap p k (localizedAction ρ h t).toAlgHom.toRingHom x) =
      reducedMap (ρ t).toAlgHom.toRingHom (h t) k (awayReduction f k x) := by
  rw [localizedAction_eq]
  exact awayReduction_change _ (h t) k x

end Action

section Etale

open scoped nonZeroDivisors

variable {p : ℕ} {T : Type} [CommRing T] (f : T)

theorem localization_etale : (algebraMap T (Localization.Away f)).Etale :=
  RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway f)

/-- The prime `p` stays regular in the completed localization. -/
theorem away_regular [Fact p.Prime] (h : (p : T) ∈ T⁰) :
    (p : AwayRing p f) ∈ (AwayRing p f)⁰ :=
  completion_regular (etale_regular _ (localization_etale f) h)

open TauCeti.Perfectoid in
/-- The completed localization of an integral perfectoid ring is integral perfectoid. -/
theorem away_perfectoid [Fact p.Prime] [IsIntegralPerfectoid p T] [Done(p, T)]
    (h : (p : T) ∈ T⁰) (a : T) (ha : a ^ p = p) : IsIntegralPerfectoid p (AwayRing p f) :=
  etale_perfectoid h a ha _ (localization_etale f)

end Etale

end Masullo.Foundations.PrismaticSite.LocalizedTower
