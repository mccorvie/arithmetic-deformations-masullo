module

public import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting_Linear
public import Masullo.PartI.Chapter3.CompletedCrystals.StratificationLimit

/-! The tower of the principal quotients and joint detection of morphisms via
the equivalence with cartesian systems. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Lifting
open CategoryTheory ModuleCat Opposite Masullo.Complete.Crystals
open scoped Simplicial
local notation "Δ" => SimplexCategory
local notation "ℙ" => Polynomial ℤ

open Limits
local notation "J" => ℕ+ᵒᵖ
variable {C D : Δ ⥤ (CommAlgCat.{0} ℙ)}

namespace Step

@[expose] def ideal (A : (CommAlgCat.{0} ℙ)) (s : ℕ) : Ideal A := Ideal.span {(algebraMap ℙ A h) ^ s}

theorem ideal_le {A B : (CommAlgCat.{0} ℙ)} (f : A ⟶ B) (s : ℕ) :
    ideal A s ≤ (ideal B s).comap f.hom.toRingHom := by
  rw [ideal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
  change f.hom (_ ^ s) ∈ Ideal.span {_}
  rw [map_pow, AlgHom.commutes]
  exact Ideal.subset_span rfl

/-- The quotient by an arbitrary power of the parameter. -/
@[expose] def quotient (s : ℕ) : (CommAlgCat.{0} ℙ) ⥤ CommRingCat.{0} where
  obj A := CommRingCat.of (A ⧸ ideal A s)
  map f := CommRingCat.ofHom (Ideal.quotientMap _ f.hom.toRingHom (ideal_le f s))
  map_id A := by ext x; rfl
  map_comp f g := by ext x; rfl

end Step

/-- The scalar map on the complete rings, forgetting the base algebra structure. -/
@[expose] def u (f : C ⟶ D) := CategoryTheory.Functor.whiskerRight f (forget₂ _ CommRingCat)

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. Reduction of the coefficient
map modulo `h^s`. At order one use precisely the chosen reduction of `lift_descent`. -/
@[expose] def atOrder : ℕ → ((CommAlgCat.{0} ℙ) ⥤ CommRingCat.{0})
  | 0 => Step.quotient 0
  | 1 => reduction
  | s+2 => Step.quotient (s+2)

@[expose] def red (f : C ⟶ D) (s : ℕ) := CategoryTheory.Functor.whiskerRight f (atOrder s)

namespace Step
section Tower

@[expose] def powerTower (C : Δ ⥤ (CommAlgCat.{0} ℙ)) : J ⥤ (Δ ⥤ CommRingCat.{0}) where
  obj n := C ⋙ quotient n.unop.val
  map {n m} a := {
    app i := CommRingCat.ofHom (Ideal.Quotient.factor
      (show ideal (C.obj i) n.unop.val ≤ ideal (C.obj i) m.unop.val from
        Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _
          (show m.unop.val ≤ n.unop.val from leOfHom a.unop))))
    naturality i j f := by
      apply CommRingCat.hom_ext
      apply Ideal.Quotient.ringHom_ext
      rfl }
  map_id n := by
    apply NatTrans.ext
    funext i
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    rfl
  map_comp f g := by
    apply NatTrans.ext
    funext i
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    rfl

variable (C : Δ ⥤ (CommAlgCat.{0} ℙ))

theorem surj : SurjSteps (powerTower C) := by
  intro n i x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := ideal (C.obj i) n.val) x
  exact ⟨Ideal.Quotient.mk (ideal (C.obj i) (n+1).val) y, rfl⟩

private theorem sq {R : Type} [CommRing R] (r : R) (s : ℕ) (hs : 0 < s)
    (x : R ⧸ Ideal.span {r ^ (s+1)})
    (hx : Ideal.Quotient.factor (show Ideal.span {r ^ (s+1)} ≤ Ideal.span {r ^ s} from
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ s.le_succ)) x = 0) :
    x * x = 0 := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact dvd_trans (pow_dvd_pow r (show s+1 ≤ s+s by omega))
    ((pow_add r s s).symm ▸ mul_dvd_mul hx hx)

theorem nil : NilKernels (powerTower C) := by
  intro s i x hx
  exact ⟨2, by rw [pow_two]; exact sq (algebraMap ℙ (C.obj i) h) s.val s.prop x hx⟩

private def towerCone : Cone (powerTower C) where
  pt := C ⋙ forget₂ (CommAlgCat.{0} ℙ) CommRingCat
  π := {
    app n := {
      app i := CommRingCat.ofHom (Ideal.Quotient.mk (ideal (C.obj i) n.unop.val))
      naturality i j f := by rfl }
    naturality n m f := by rfl }

private def intoLimit : (C ⋙ forget₂ (CommAlgCat.{0} ℙ) CommRingCat) ⟶ limit (powerTower C) :=
  limit.lift _ (towerCone C)

private theorem intoLimit_eq (s : ℕ+) (i : Δ) (x : C.obj i) :
    (limit.π (powerTower C) (op s)).app i ((intoLimit C).app i x) =
      Ideal.Quotient.mk (ideal (C.obj i) s.val) x :=
  CategoryTheory.congr_fun (NatTrans.congr_app (limit.lift_π (towerCone C) (op s)) i) x

private theorem intoLimit_inj (hc : CompleteRegular C) (i : Δ) :
    Function.Injective ((intoLimit C).app i) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply (hc i).1.toIsHausdorff.haus
  intro n
  rw [SModEq.sub_mem, sub_zero, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
  cases n with
  | zero => rw [pow_zero, Ideal.span_singleton_one]; trivial
  | succ n =>
    let s : ℕ+ := ⟨n+1, Nat.succ_pos n⟩
    apply Ideal.Quotient.eq.mp
    exact (intoLimit_eq C s i x).symm.trans
      ((congrArg ((limit.π (powerTower C) (op s)).app i) hxy).trans (intoLimit_eq C s i y))

end Tower

section Joint
variable {B : J ⥤ (Δ ⥤ CommRingCat.{0})}

private theorem ext_sys {X Y : systems B} (a b : X ⟶ Y)
    (h : ∀ s, (systemAt B s).map a = (systemAt B s).map b) : a = b := by
  apply ObjectProperty.hom_ext
  apply PresheafOfModules.hom_ext
  intro t
  let i := t.unop.unop.1
  let n := t.unop.unop.2.unop
  let ev := (finiteCartesian (systemRings B)).ι ⋙
    PresheafOfModules.evaluation (systemRings B ⋙ forget₂ _ RingCat) (op (op (i, op n)))
  suffices ev.map a = ev.map b from this
  unfold ev
  rw [← systemAt_evaluation]
  exact congrArg (fun z => z.hom.app (op (op i))) (h n)

/-- Paper: Complete Lemma I.3.4.2.5, p. 96. A map at the limit is determined
by its images at all positive orders under the stratification limit equivalence. -/
theorem ext_limit (hs : SurjSteps B) (hn : NilKernels B) {X Y : Strat (limit B)}
    (a b : X ⟶ Y) (h : ∀ s, (bc (limit.π B (op s))).map a = (bc (limit.π B (op s))).map b) :
    a = b := by
  apply (stratLimit B hs hn).functor.map_injective
  apply ext_sys
  intro s
  let e := stratLimit_bc B hs hn s
  apply (cancel_epi (e.hom.app X)).mp
  exact (e.hom.naturality a).symm.trans ((congrArg (fun k =>
    (nerveEquiv (B.obj (op s))).functor.map k ≫ e.hom.app Y) (h s)).trans (e.hom.naturality b))

end Joint

/-- The distinguished parameter in the underlying ring. -/
@[expose] def scalar (C : Δ ⥤ CommAlgCat.{0} ℙ) (i : Δ) :
    (C ⋙ forget₂ _ CommRingCat).obj i := algebraMap ℙ (C.obj i) h

section Detection
variable {R T U : Type} [CommRing R] [CommRing T] [CommRing U]

private theorem double_map (p : R →+* T) (q : T →+* U) (x : R) (hx : q (p x) = 0)
    {P Q : ModuleCat.{0} R} (a b c : P ⟶ Q) (hc : x • c = a - b) :
    (extendScalars q).map ((extendScalars p).map a) =
      (extendScalars q).map ((extendScalars p).map b) := by
  have k (f : R →+* T) (a : P ⟶ Q) : (extendScalars f).map a = act f (Iso.refl _) (Iso.refl _) a :=
    gen_ext f fun z => (map_gen f a z).trans (act_gen (p := f) (Iso.refl _) (Iso.refl _) a z).symm
  let F := act p (Iso.refl ((extendScalars p).obj P)) (Iso.refl ((extendScalars p).obj Q))
  let G := act q (Iso.refl ((extendScalars q).obj ((extendScalars p).obj P)))
    (Iso.refl ((extendScalars q).obj ((extendScalars p).obj Q)))
  have ha (g : P ⟶ Q) : (extendScalars q).map ((extendScalars p).map g) = G (F g) := by
    rw [k]
    exact gen_ext q fun z => (map_gen q (F g) z).trans
      (act_gen (p := q) (Iso.refl _) (Iso.refl _) (F g) z).symm
  rw [ha, ha, ← sub_eq_zero, ← map_sub, ← map_sub, ← hc]
  unfold F G
  rw [act_smul, act_smul, hx, zero_smul]

/-- Paper: Complete Lemma I.3.4.2.5, p. 96. Transfer the uniqueness of
intertwiners at finite order through the actual tower of stratifications. -/
theorem power_ext (hc : CompleteRegular C)
    {X Y : Strat (C ⋙ forget₂ _ CommRingCat)} (a b : X ⟶ Y)
    (hdiv : ∀ n : ℕ, ∃ c : X.M ⟶ Y.M,
      scalar C ⦋0⦌ ^ n • c = a.hom - b.hom) : a = b := by
  let j := intoLimit C
  have he (n : ℕ+) :
      (bc (limit.π (powerTower C) (op n))).map ((bc j).map a) =
        (bc (limit.π (powerTower C) (op n))).map ((bc j).map b) := by
    obtain ⟨c,hc'⟩ := hdiv n.val
    apply Strat.Hom.ext
    refine double_map (j.app ⦋0⦌).hom ((limit.π (powerTower C) (op n)).app ⦋0⦌).hom
      (scalar C ⦋0⦌ ^ n.val) ?_ a.hom b.hom c hc'
    exact (intoLimit_eq C n ⦋0⦌ _).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
  have hmap := ext_limit (surj C) (nil C) ((bc j).map a) ((bc j).map b) he
  apply Strat.Hom.ext
  exact map_injective (p := (j.app ⦋0⦌).hom) (intoLimit_inj C hc ⦋0⦌)
    (P := X.M) (Q := Y.M) ⟨Y.fin, Y.proj⟩ (congrArg Strat.Hom.hom hmap)

end Detection

section Principal
variable {R : Type} [CommRing R] (x : R) (s : ℕ)
local notation:max "powI" n:max => Ideal.span (Set.singleton (x ^ n))
local notation "Upper" => R ⧸ powI (s+1)
local notation "mk" => Ideal.Quotient.mk (powI (s+1))

/-- The reduction map out of the upper ring of a principal step. -/
@[expose] def down (n : ℕ) (hn : n ≤ s+1) : Upper →+* (R ⧸ powI n) :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hn))

theorem down_quot (n : ℕ) (hn : n ≤ s+1) :
    Quot (down x s n hn) (mk (x ^ n)) := by
  refine ⟨Ideal.Quotient.factor_surjective
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hn)), ?_⟩
  intro z
  constructor
  · obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
    intro h
    have hy : Ideal.Quotient.mk (powI n) y = 0 := h
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy)
    exact ⟨mk w, by rw [hw, map_mul]⟩
  · rintro ⟨y,rfl⟩
    rw [map_mul]
    have h : down x s n hn (mk (x ^ n)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [h, zero_mul]

theorem annihilator (hx : Function.Injective (x * ·)) (z : Upper) :
    mk (x ^ s) * z = 0 ↔ mk x ∣ z := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
  constructor
  · rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    intro h
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp h
    rw [pow_succ, mul_assoc] at hw
    have hi : Function.Injective (x ^ s * ·) :=
      IsSMulRegular.pow s (show IsSMulRegular R x from hx)
    exact ⟨mk w, by rw [hi hw, map_mul]⟩
  · rintro ⟨w,hw⟩
    rw [hw, ← mul_assoc, ← map_mul, ← pow_succ,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), zero_mul]

theorem nil_square (hs : 1 ≤ s) : mk (x ^ s) * mk (x ^ s) = 0 := by
  rw [← map_mul, ← pow_add, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton.mpr (pow_dvd_pow _ (by omega))

local notation "π₁" => down x s 1 (Nat.succ_pos s)
local notation "πₛ" => down x s s (Nat.le_succ s)
local notation:max "redHom" t:max P:max Q:max =>
  act t (Iso.refl (CategoryTheory.Functor.obj (extendScalars t) P))
    (Iso.refl (CategoryTheory.Functor.obj (extendScalars t) Q))

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. For arbitrary finite projectives
over the upper quotient, the kernel at order s is the order-one Hom group,
by multiplication by the s-th power of the parameter. -/
theorem one_step (hs : 1 ≤ s) (hx : Function.Injective (x * ·))
    (P Q : ModuleCat.{0} Upper) (hP : FP P) (hQ : FP Q) :
    Function.Surjective (redHom πₛ P Q) ∧
    (∃ e : ((extendScalars π₁).obj P ⟶ (extendScalars π₁).obj Q) ≃+ (redHom πₛ P Q).ker,
      ∀ f : P ⟶ Q, (e (redHom π₁ P Q f)).val = mk (x ^ s) • f) ∧
    (∀ e : (extendScalars πₛ).obj P ≅ (extendScalars πₛ).obj Q,
      ∃ f : P ≅ Q, redHom πₛ P Q f.hom = e.hom) := by
  have hq := down_quot x s s s.le_succ
  have hp : Quot π₁ (mk x) := by
    simpa only [pow_one] using down_quot x s 1 (Nat.succ_pos s)
  exact ⟨act_onto _ _ hq.onto hP,
    kernel_equiv _ _ hp hq (annihilator x s hx) hP hQ,
    lift_edge _ _ hq (nil_square x s hs) hP hQ⟩

end Principal

end Step
end Masullo.ADII.Site.Lifting
