module

public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Integral
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTower_Ring
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTilt_Frobenius

/-!
# The tilt of a ring, allowing the zero ring

Paper: BMS Definition 5.4(v), p. 46, and Proposition 9.14, pp. 77–80; Complete Theorem I.3.5.3.1,
pp. 102–103. The tilt of a ring `R` is the inverse limit of `R/p` along Frobenius. We use the
Frobenius `specialFrob` of the tilted sheaf, which is defined for every ring. In particular no
assumption on the characteristic of `R/p` is made, and the tilt of the zero ring is zero. If `p` is
not a unit in `R`, the tilt is `PreTilt R p`.

A sequence `0 ⟶ B ⟶ C₁ × C₂ ⟶ C₃ ⟶ 0` which is exact modulo `p` stays exact after tilting if
Frobenius is surjective on `B/p`. Surjectivity on the right uses that the kernels form a tower with
surjective transition maps.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory CategoryTheory.Limits Opposite Ideal KummerTorus EtaleKummerTower TauCeti AOmega

section Towers

variable {B C₁ C₂ C₃ : ℕ → Type} [∀ n, CommRing (B n)] [∀ n, CommRing (C₁ n)]
  [∀ n, CommRing (C₂ n)] [∀ n, CommRing (C₃ n)]
  {r₁ : ∀ n, B n →+* C₁ n} {r₂ : ∀ n, B n →+* C₂ n} {s₁ : ∀ n, C₁ n →+* C₃ n}
  {s₂ : ∀ n, C₂ n →+* C₃ n}

/-- Paper: BMS Proposition 9.14, pp. 77–80. The Mittag-Leffler argument for a tower of exact
sequences `0 ⟶ B ⟶ C₁ × C₂ ⟶ C₃ ⟶ 0`. If the transition maps of `B` are surjective, then a
compatible family in `C₃` is the difference of compatible families in `C₁` and `C₂`. -/
theorem PairExact.tower_split (h : ∀ n, PairExact (r₁ n) (r₂ n) (s₁ n) (s₂ n))
    (tB : ∀ n, B (n + 1) →+* B n) (t₁ : ∀ n, C₁ (n + 1) →+* C₁ n) (t₂ : ∀ n, C₂ (n + 1) →+* C₂ n)
    (t₃ : ∀ n, C₃ (n + 1) →+* C₃ n) (hB : ∀ n, Function.Surjective (tB n))
    (e₁ : ∀ n b, t₁ n (r₁ (n + 1) b) = r₁ n (tB n b))
    (e₂ : ∀ n b, t₂ n (r₂ (n + 1) b) = r₂ n (tB n b))
    (f₁ : ∀ n x, t₃ n (s₁ (n + 1) x) = s₁ n (t₁ n x))
    (f₂ : ∀ n y, t₃ n (s₂ (n + 1) y) = s₂ n (t₂ n y))
    (z : ∀ n, C₃ n) (hz : ∀ n, t₃ n (z (n + 1)) = z n) :
    ∃ (x : ∀ n, C₁ n) (y : ∀ n, C₂ n), (∀ n, t₁ n (x (n + 1)) = x n) ∧
      (∀ n, t₂ n (y (n + 1)) = y n) ∧ ∀ n, s₁ n (x n) - s₂ n (y n) = z n := by
  have step (n : ℕ) (v : {v : C₁ n × C₂ n // s₁ n v.1 - s₂ n v.2 = z n}) :
      ∃ w : {v : C₁ (n + 1) × C₂ (n + 1) // s₁ (n + 1) v.1 - s₂ (n + 1) v.2 = z (n + 1)},
        t₁ n w.1.1 = v.1.1 ∧ t₂ n w.1.2 = v.1.2 := by
    obtain ⟨⟨x, y⟩, hv⟩ := v
    obtain ⟨x', y', hw⟩ := (h (n + 1)).split (z (n + 1))
    have hd : s₁ n (x - t₁ n x') = s₂ n (y - t₂ n y') := by
      have e := congrArg (t₃ n) hw
      rw [map_sub, f₁, f₂, hz, ← hv] at e
      rw [map_sub, map_sub]
      linear_combination -e
    obtain ⟨b, hb₁, hb₂⟩ := (h n).glue _ _ hd
    obtain ⟨a, rfl⟩ := hB n b
    refine ⟨⟨(x' + r₁ (n + 1) a, y' + r₂ (n + 1) a), ?_⟩, ?_, ?_⟩
    · rw [map_add, map_add, (h (n + 1)).comm, ← hw]
      ring
    · rw [map_add, e₁, hb₁, add_sub_cancel]
    · rw [map_add, e₂, hb₂, add_sub_cancel]
  choose next h₁ h₂ using step
  obtain ⟨x₀, y₀, h₀⟩ := (h 0).split (z 0)
  let v : ∀ n, {v : C₁ n × C₂ n // s₁ n v.1 - s₂ n v.2 = z n} :=
    fun n => Nat.rec ⟨(x₀, y₀), h₀⟩ next n
  exact ⟨fun n => (v n).1.1, fun n => (v n).1.2, fun n => h₁ n (v n), fun n => h₂ n (v n),
    fun n => (v n).2⟩

end Towers

section ModP

variable {p : ℕ} {B C₁ C₂ C₃ : Type} [CommRing B] [CommRing C₁] [CommRing C₂] [CommRing C₃]
  {r₁ : B →+* C₁} {r₂ : B →+* C₂} {s₁ : C₁ →+* C₃} {s₂ : C₂ →+* C₃}

private def firstMod (p : ℕ) (A : Type) [CommRing A] : ModK(p, 1, A) ≃+* ModP A p :=
  Ideal.quotEquivOfEq (by rw [pow_one])

private theorem firstMod_map {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A')
    (x : ModK(p, 1, A)) : firstMod p A' (modMap p 1 f x) = ModP.map p f (firstMod p A x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [modMap_apply, firstMod, firstMod, Ideal.quotEquivOfEq_mk, Ideal.quotEquivOfEq_mk, ModP.map_mk]

/-- Exactness modulo the first power of `p`, on the quotients `ModP`. -/
theorem PairExact.modP
    (h : PairExact (modMap p 1 r₁) (modMap p 1 r₂) (modMap p 1 s₁) (modMap p 1 s₂)) :
    PairExact (ModP.map p r₁) (ModP.map p r₂) (ModP.map p s₁) (ModP.map p s₂) where
  comm b := by
    obtain ⟨b, rfl⟩ := (firstMod p B).surjective b
    simp only [← firstMod_map, h.comm]
  injective b h₁ h₂ := by
    obtain ⟨b, rfl⟩ := (firstMod p B).surjective b
    rw [← firstMod_map, map_eq_zero_iff _ (firstMod p _).injective] at h₁ h₂
    rw [h.injective b h₁ h₂, map_zero]
  glue x y e := by
    obtain ⟨x, rfl⟩ := (firstMod p C₁).surjective x
    obtain ⟨y, rfl⟩ := (firstMod p C₂).surjective y
    rw [← firstMod_map, ← firstMod_map] at e
    obtain ⟨b, hb₁, hb₂⟩ := h.glue x y ((firstMod p C₃).injective e)
    exact ⟨firstMod p B b, by rw [← firstMod_map, hb₁], by rw [← firstMod_map, hb₂]⟩
  split z := by
    obtain ⟨z, rfl⟩ := (firstMod p C₃).surjective z
    obtain ⟨x, y, e⟩ := h.split z
    exact ⟨firstMod p C₁ x, firstMod p C₂ y, by
      rw [← firstMod_map, ← firstMod_map, ← map_sub, e]⟩

end ModP

section Tilt

variable (p : ℕ) [hp : Fact p.Prime]

/-- The compatible sequences for the Frobenius `specialFrob` on `R/p`, as a subring of the
product. -/
@[expose] def specialSequences (R : CommRingCat.{0}) : Subring (ℕ → ModP R p) where
  carrier := {x | ∀ n, ((specialFrob p).app R).hom (x (n + 1)) = x n}
  mul_mem' ha hb n := (map_mul ((specialFrob p).app R).hom _ _).trans
    (congrArg₂ (· * ·) (ha n) (hb n))
  one_mem' _ := map_one ((specialFrob p).app R).hom
  add_mem' ha hb n := (map_add ((specialFrob p).app R).hom _ _).trans
    (congrArg₂ (· + ·) (ha n) (hb n))
  zero_mem' _ := map_zero ((specialFrob p).app R).hom
  neg_mem' ha n := (map_neg ((specialFrob p).app R).hom _).trans (congrArg (- ·) (ha n))

/-- Paper: BMS Definition 5.4(v), p. 46. The tilt of a ring, as the inverse limit of `R/p` along
`specialFrob`. The ring `R` is arbitrary and can be zero. -/
@[expose] def SpecialTilt (R : Type) [CommRing R] : Type := specialSequences p (CommRingCat.of R)

instance specialTiltCommRing (R : Type) [CommRing R] : CommRing (SpecialTilt p R) :=
  inferInstanceAs (CommRing (specialSequences p (CommRingCat.of R)))

variable {p} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

/-- The components of an element of the tilt. -/
@[expose] def tiltCoeff (n : ℕ) : SpecialTilt p R →+* ModP R p :=
  (Pi.evalRingHom (fun _ : ℕ => ModP R p) n).comp (specialSequences p (CommRingCat.of R)).subtype

theorem tilt_ext {x y : SpecialTilt p R} (h : ∀ n, tiltCoeff n x = tiltCoeff n y) : x = y :=
  Subtype.ext (funext h)

theorem tiltCoeff_frob (n : ℕ) (x : SpecialTilt p R) :
    ((specialFrob p).app (CommRingCat.of R)).hom (tiltCoeff (n + 1) x) = tiltCoeff n x :=
  x.property n

theorem tiltCoeff_pow (n : ℕ) (x : SpecialTilt p R) : tiltCoeff (n + 1) x ^ p = tiltCoeff n x :=
  (specialFrob_apply p (CommRingCat.of R) _).symm.trans (tiltCoeff_frob n x)

/-- An element of the tilt with prescribed components. -/
def tiltMk (x : ℕ → ModP R p) (h : ∀ n, x (n + 1) ^ p = x n) : SpecialTilt p R :=
  ⟨x, fun n => (specialFrob_apply p (CommRingCat.of R) _).trans (h n)⟩

theorem tiltCoeff_mk (x : ℕ → ModP R p) (h : ∀ n, x (n + 1) ^ p = x n) (n : ℕ) :
    tiltCoeff n (tiltMk x h) = x n := by rfl

/-- The tilt of a ring in which `p` is a unit is the zero ring. -/
theorem specialTilt_subsingleton (h : IsUnit (p : R)) : Subsingleton (SpecialTilt p R) := by
  have : Subsingleton (ModP R p) :=
    Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr h)
  exact ⟨fun _ _ => tilt_ext fun _ => Subsingleton.elim _ _⟩

instance specialTilt_zero [Subsingleton R] : Subsingleton (SpecialTilt p R) :=
  specialTilt_subsingleton (isUnit_of_subsingleton _)

/-- The prime `p` vanishes in the tilt. This also holds for the zero ring, where it does not say
that the characteristic is `p`. -/
theorem specialTilt_prime : (p : SpecialTilt p R) = 0 := tilt_ext fun n => by
  rw [map_natCast, map_zero, ← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : R)}))]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

/-- The tilt is perfect: the `p`-th power map is bijective. -/
theorem specialTilt_perfect : Function.Bijective (fun x : SpecialTilt p R => x ^ p) := by
  have hc (n : ℕ) (x : SpecialTilt p R) : tiltCoeff (n + 1) (x ^ p) = tiltCoeff n x := by
    rw [map_pow, tiltCoeff_pow]
  constructor
  · intro x y h
    exact tilt_ext fun n => by rw [← hc n x, ← hc n y]; exact congrArg (tiltCoeff (n + 1)) h
  · intro x
    refine ⟨tiltMk (fun n => tiltCoeff (n + 1) x) fun n => tiltCoeff_pow _ x, tilt_ext fun n => ?_⟩
    change tiltCoeff n (_ ^ p) = _
    rw [map_pow, tiltCoeff_mk, tiltCoeff_pow]

variable (p) in
/-- Functoriality of the tilt. -/
def tiltMap (f : R →+* R') : SpecialTilt p R →+* SpecialTilt p R' where
  toFun x := tiltMk (fun n => ModP.map p f (tiltCoeff n x)) fun n => by
    rw [← map_pow, tiltCoeff_pow]
  map_one' := tilt_ext fun n => by rw [tiltCoeff_mk, map_one, map_one, map_one]
  map_mul' x y := tilt_ext fun n => by
    rw [tiltCoeff_mk, map_mul, map_mul, map_mul, tiltCoeff_mk, tiltCoeff_mk]
  map_zero' := tilt_ext fun n => by rw [tiltCoeff_mk, map_zero, map_zero, map_zero]
  map_add' x y := tilt_ext fun n => by
    rw [tiltCoeff_mk, map_add, map_add, map_add, tiltCoeff_mk, tiltCoeff_mk]

theorem tiltCoeff_map (f : R →+* R') (n : ℕ) (x : SpecialTilt p R) :
    tiltCoeff n (tiltMap p f x) = ModP.map p f (tiltCoeff n x) := by rfl

theorem tiltMap_id : tiltMap p (RingHom.id R) = RingHom.id (SpecialTilt p R) :=
  RingHom.ext fun x => tilt_ext fun n => by
    rw [tiltCoeff_map, ModP.map_id, RingHom.id_apply, RingHom.id_apply]

theorem tiltMap_comp (g : R' →+* R'') (f : R →+* R') :
    tiltMap p (g.comp f) = (tiltMap p g).comp (tiltMap p f) :=
  RingHom.ext fun x => tilt_ext fun n => by
    rw [tiltCoeff_map, ModP.map_comp, RingHom.comp_apply, RingHom.comp_apply, tiltCoeff_map,
      tiltCoeff_map]

variable (p) in
/-- The tilt as a functor on all rings. -/
@[expose] def specialTilt : CommRingCat.{0} ⥤ CommRingCat.{0} where
  obj R := CommRingCat.of (SpecialTilt p R)
  map f := CommRingCat.ofHom (tiltMap p f.hom)
  map_id _ := CommRingCat.hom_ext tiltMap_id
  map_comp f g := CommRingCat.hom_ext (tiltMap_comp g.hom f.hom)

section Limit

variable (p)

/-- The tower of reductions modulo `p` with transition maps `specialFrob`, before
sheafification. -/
@[expose] def specialTower : ℕᵒᵖ ⥤ CommRingCat.{0} ⥤ CommRingCat.{0} :=
  Functor.ofOpSequence (X := fun _ => reduction p) (fun _ => specialFrob p)

/-- The projections from the tilt to the reductions modulo `p`. -/
def tiltProjection (n : ℕ) : specialTilt p ⟶ reduction p where
  app R := CommRingCat.ofHom (tiltCoeff (R := R) n)
  naturality _ _ f := CommRingCat.hom_ext (RingHom.ext fun x => tiltCoeff_map f.hom n x)

theorem tiltProjection_apply (n : ℕ) (R : CommRingCat.{0}) (x : SpecialTilt p R) :
    ((tiltProjection p n).app R).hom x = tiltCoeff n x := by rfl

theorem specialTower_step (n : ℕ) :
    (specialTower p).map (homOfLE n.le_succ).op = specialFrob p :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

theorem tiltProjection_frob (n : ℕ) :
    tiltProjection p (n + 1) ≫ specialFrob p = tiltProjection p n :=
  NatTrans.ext (funext fun _ => CommRingCat.hom_ext (RingHom.ext fun x => tiltCoeff_frob n x))

/-- The cone of the projections from the tilt. -/
@[expose] def tiltCone : Cone (specialTower p) where
  pt := specialTilt p
  π := NatTrans.ofOpSequence (G := specialTower p) (tiltProjection p) (fun n => by
    refine (Category.id_comp _).trans ((tiltProjection_frob p n).symm.trans ?_)
    exact congrArg (tiltProjection p (n + 1) ≫ ·) (specialTower_step p n).symm)

private def coneMap (s : Cone (specialTower p)) (n : ℕ) : s.pt ⟶ reduction p := s.π.app (op n)

private theorem coneMap_frob (s : Cone (specialTower p)) (n : ℕ) :
    coneMap p s (n + 1) ≫ specialFrob p = coneMap p s n :=
  (congrArg (coneMap p s (n + 1) ≫ ·) (specialTower_step p n).symm).trans
    (s.w (homOfLE n.le_succ).op)

private theorem coneMap_pow (s : Cone (specialTower p)) (R : CommRingCat.{0}) (x : s.pt.obj R)
    (n : ℕ) : ((specialFrob p).app R).hom (((coneMap p s (n + 1)).app R).hom x) =
      ((coneMap p s n).app R).hom x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (coneMap_frob p s n) R) x

/-- Paper: BMS Definition 5.4(v), p. 46. The functor `specialTilt` is the inverse limit of the
reductions modulo `p` along `specialFrob`, in the category of functors on all rings. -/
def tiltConeLimit : IsLimit (tiltCone p) where
  lift s :=
    { app := fun R => CommRingCat.ofHom (RingHom.codRestrict
        (RingHom.pi fun n => ((coneMap p s n).app R).hom) (specialSequences p R)
        (coneMap_pow p s R))
      naturality := fun _ _ f => CommRingCat.hom_ext (RingHom.ext fun x => tilt_ext fun n =>
        ConcreteCategory.congr_hom ((coneMap p s n).naturality f) x) }
  fac _ _ := NatTrans.ext (funext fun _ => CommRingCat.hom_ext (RingHom.ext fun _ => rfl))
  uniq _ _ h := NatTrans.ext (funext fun R => CommRingCat.hom_ext (RingHom.ext fun x =>
    tilt_ext fun n => ConcreteCategory.congr_hom (NatTrans.congr_app (h (op n)) R) x))

end Limit

/-- Exactness is inherited by the tilt if Frobenius is surjective on `B/p`. -/
theorem PairExact.tilt {B C₁ C₂ C₃ : Type} [CommRing B] [CommRing C₁] [CommRing C₂] [CommRing C₃]
    {r₁ : B →+* C₁} {r₂ : B →+* C₂} {s₁ : C₁ →+* C₃} {s₂ : C₂ →+* C₃}
    (h : PairExact (ModP.map p r₁) (ModP.map p r₂) (ModP.map p s₁) (ModP.map p s₂))
    (hB : Function.Surjective fun x : ModP B p => x ^ p) :
    PairExact (tiltMap p r₁) (tiltMap p r₂) (tiltMap p s₁) (tiltMap p s₂) where
  comm b := tilt_ext fun n => by simp only [tiltCoeff_map, h.comm]
  injective b h₁ h₂ := tilt_ext fun n => by
    rw [map_zero]
    exact h.injective _ (by rw [← tiltCoeff_map, h₁, map_zero])
      (by rw [← tiltCoeff_map, h₂, map_zero])
  glue x y e := by
    have hn (n : ℕ) : ∃ b, ModP.map p r₁ b = tiltCoeff n x ∧ ModP.map p r₂ b = tiltCoeff n y :=
      h.glue _ _ (by rw [← tiltCoeff_map, ← tiltCoeff_map, e])
    choose b hb₁ hb₂ using hn
    refine ⟨tiltMk b fun n => ?_, tilt_ext fun n => ?_, tilt_ext fun n => ?_⟩
    · refine sub_eq_zero.mp (h.injective _ ?_ ?_)
      · rw [map_sub, map_pow, hb₁, hb₁, tiltCoeff_pow, sub_self]
      · rw [map_sub, map_pow, hb₂, hb₂, tiltCoeff_pow, sub_self]
    · rw [tiltCoeff_map, tiltCoeff_mk, hb₁]
    · rw [tiltCoeff_map, tiltCoeff_mk, hb₂]
  split z := by
    let φ (A : Type) [CommRing A] : ModP A p →+* ModP A p :=
      ((specialFrob p).app (CommRingCat.of A)).hom
    have hφ (A : Type) [CommRing A] (x : ModP A p) : φ A x = x ^ p :=
      specialFrob_apply p (CommRingCat.of A) x
    have nat {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (x : ModP A p) :
        φ A' (ModP.map p f x) = ModP.map p f (φ A x) := by rw [hφ, hφ, map_pow]
    obtain ⟨x, y, hx, hy, hz⟩ := PairExact.tower_split (fun _ => h) (fun _ => φ B) (fun _ => φ C₁)
      (fun _ => φ C₂) (fun _ => φ C₃) (fun _ b => (hB b).imp fun a ha => (hφ B a).trans ha)
      (fun _ => nat r₁) (fun _ => nat r₂) (fun _ => nat s₁) (fun _ => nat s₂)
      (fun n => tiltCoeff n z) (fun n => tiltCoeff_frob n z)
    exact ⟨tiltMk x fun n => (hφ C₁ _).symm.trans (hx n),
      tiltMk y fun n => (hφ C₂ _).symm.trans (hy n), tilt_ext fun n => by
        rw [map_sub, tiltCoeff_map, tiltCoeff_map, tiltCoeff_mk, tiltCoeff_mk]
        exact hz n⟩

end Tilt

section Nonunit

variable {p : ℕ} [hp : Fact p.Prime] {R R' : Type} [CommRing R] [CommRing R']
  [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : R')]

/-- Paper: BMS Definition 5.4(v), p. 46. If `p` is not a unit in `R`, then the tilt is Mathlib's
`PreTilt R p`. -/
def tiltEquiv (p : ℕ) [hp : Fact p.Prime] (R : Type) [CommRing R] [Fact ¬IsUnit (p : R)] :
    SpecialTilt p R ≃+* PreTilt R p where
  toFun x := ⟨fun n => tiltCoeff n x, fun n => tiltCoeff_pow n x⟩
  invFun x := tiltMk (fun n => PreTilt.coeff n x) fun n => PreTilt.coeff_pow_p x n
  left_inv _ := tilt_ext fun _ => rfl
  right_inv _ := PreTilt.ext fun _ => rfl
  map_mul' _ _ := PreTilt.ext fun _ => rfl
  map_add' _ _ := PreTilt.ext fun _ => rfl

theorem coeff_tiltEquiv (n : ℕ) (x : SpecialTilt p R) :
    PreTilt.coeff n (tiltEquiv p R x) = tiltCoeff n x := by rfl

theorem tiltEquiv_map (f : R →+* R') (x : SpecialTilt p R) :
    tiltEquiv p R' (tiltMap p f x) = PreTilt.map p f (tiltEquiv p R x) :=
  PreTilt.ext fun n => by rw [coeff_tiltEquiv, tiltCoeff_map, PreTilt.coeff_map, coeff_tiltEquiv]

theorem tiltEquiv_symm_map (f : R →+* R') (x : PreTilt R p) :
    (tiltEquiv p R').symm (PreTilt.map p f x) = tiltMap p f ((tiltEquiv p R).symm x) :=
  (tiltEquiv p R').symm_apply_eq.mpr
    ((tiltEquiv_map f _).trans (congrArg _ ((tiltEquiv p R).apply_symm_apply x))).symm

end Nonunit

end Masullo.Foundations.PrismaticSite.LocalizedTower
