module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Selection
public import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Basic

/-!
# The completed integral presheaf on a tower

Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5 and Proposition 9.14. The completed integral
presheaf `completedColimit` takes a pro-étale object with a sequence of stages to the
`p`-completion of the colimit of the integral functions on the stages. This is before
sheafification. We identify the value with a given complete ring `W`. The input is a compatible
family of maps from the functions on the stages to `W` which are injective modulo every power of
`p` and jointly surjective modulo `p`.

* `completedSections`, `completedSections_leg`: the identification and its value on every stage.
* `completedSections_ext`: maps to a complete ring are determined on the stages.
* `completedSections_natural`: naturality for morphisms of pro-étale objects described on the
  stages.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory CategoryTheory.Limits Opposite ProEtale AOmega Ideal KummerTorus EtaleKummerTower

local notation "Done(" p "," T ")" => IsAdicComplete (span {((p : ℕ) : T)}) T

section Separated

variable {p : ℕ} {W : Type} [CommRing W]

private theorem eq_zero_of_dvd [Done(p, W)] {x : W} (h : ∀ k, (p : W) ^ k ∣ x) : x = 0 := by
  refine IsHausdorff.haus (I := span {(p : W)}) inferInstance x fun k => ?_
  rw [SModEq.zero, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton]
  exact h k

/-- A subring which is dense and saturated for divisibility by powers of `p` has completion `W`. -/
private theorem subtype_bijective [Done(p, W)] (Q : Subring W)
    (hs : ∀ w : W, ∃ a : Q, (p : W) ∣ w - a.val)
    (hd : ∀ (k : ℕ) (a : Q), (p : W) ^ k ∣ a.val → (p : Q) ^ k ∣ a) :
    Function.Bijective (extendTo p Q.subtype) := by
  have : Done(p, PComp(p, Q)) := complete p Q
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => eq_zero_of_dvd (p := p) fun k => ?_
    obtain ⟨a, ha⟩ := KummerTorus.approx p k x
    have h := map_dvd (extendTo p Q.subtype) ha
    rw [map_sub, hx, extendTo_apply, zero_sub, map_pow, map_natCast, dvd_neg] at h
    simpa only [sub_add_cancel] using dvd_add ha ((KummerTorus.dvd_iff p k a).mpr (hd k a h))
  · have hm : (span {(p : PComp(p, Q))}).map (extendTo p Q.subtype) = span {(p : W)} := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    have : IsHausdorff ((span {(p : PComp(p, Q))}).map (extendTo p Q.subtype)) W := by
      rw [hm]; infer_instance
    refine surjective_of_mk_map_comp_surjective (I := span {(p : PComp(p, Q))})
      (extendTo p Q.subtype) fun y => ?_
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := hs y
    refine ⟨algebraMap Q _ a, (Ideal.Quotient.eq.mpr ?_)⟩
    rw [hm, mem_span_singleton, extendTo_apply, ← neg_sub]
    exact (dvd_neg).mpr ha

end Separated

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Y Z : (objects S).FullSubcategory} (A : Stages Y.obj ℕᵒᵖ) (B : Stages Z.obj ℕᵒᵖ)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) (p : ℕ) {W W' : Type} [CommRing W] [CommRing W']

/-- A compatible family of maps from the functions on the stages to a complete ring `W` which
exhibits `W` as the `p`-completed colimit. -/
structure StageMaps (W : Type) [CommRing W] where
  /-- The map on the functions of the stage `n`. -/
  map (n : ℕ) : Γ.obj (op (A.F.obj (op n))) →+* W
  /-- Compatibility with the transition maps. -/
  step {m n : ℕ} (g : m ⟶ n) (x : Γ.obj (op (A.F.obj (op m)))) :
    map n (Γ.map (A.F.map g.op).op x) = map m x
  /-- Injectivity on every stage. -/
  injective (n : ℕ) : Function.Injective (map n)
  /-- Injectivity modulo the powers of `p`. -/
  dvd (n k : ℕ) (x : Γ.obj (op (A.F.obj (op n)))) :
    (p : W) ^ k ∣ map n x → ((p : ℕ) : Γ.obj (op (A.F.obj (op n)))) ^ k ∣ x
  /-- Every element is approximated modulo `p` on some stage. -/
  dense (w : W) : ∃ n x, (p : W) ∣ w - map n x

namespace StageMaps

variable {A B Γ p} (u : StageMaps A Γ p W) (u' : StageMaps B Γ p W')

private def union : Subring W where
  carrier := {w | ∃ n x, u.map n x = w}
  one_mem' := ⟨0, 1, map_one _⟩
  zero_mem' := ⟨0, 0, map_zero _⟩
  neg_mem' := fun ⟨n, x, h⟩ => ⟨n, -x, (map_neg _ x).trans (congrArg (- ·) h)⟩
  add_mem' := by
    rintro _ _ ⟨m, x, rfl⟩ ⟨n, y, rfl⟩
    exact ⟨max m n, _, (map_add _ _ _).trans (congrArg₂ (· + ·)
      (u.step (homOfLE (le_max_left m n)) x) (u.step (homOfLE (le_max_right m n)) y))⟩
  mul_mem' := by
    rintro _ _ ⟨m, x, rfl⟩ ⟨n, y, rfl⟩
    exact ⟨max m n, _, (map_mul _ _ _).trans (congrArg₂ (· * ·)
      (u.step (homOfLE (le_max_left m n)) x) (u.step (homOfLE (le_max_right m n)) y))⟩

private def toUnion (n : ℕ) : Γ.obj (op (A.F.obj (op n))) →+* u.union :=
  (u.map n).codRestrict u.union fun x => ⟨n, x, rfl⟩

private def colimitUnion : (integralPresheaf S Γ).obj (op Y) ≃+* u.union :=
  unionSections A Γ u.toUnion (fun g x => Subtype.ext (u.step g x))
    (fun n _ _ h => u.injective n (congrArg Subtype.val h))
    (fun ⟨_, n, x, h⟩ => ⟨n, x, Subtype.ext h⟩)

private theorem colimitUnion_leg (n : ℕ) (x : Γ.obj (op (A.F.obj (op n)))) :
    u.colimitUnion (sectionLeg A Γ n x) = u.toUnion n x :=
  unionSections_leg A Γ u.toUnion (fun g x => Subtype.ext (u.step g x)) _ _ n x

include u in
/-- Every section of the uncompleted integral presheaf comes from a stage. -/
theorem leg_surjective (x : (integralPresheaf S Γ).obj (op Y)) :
    ∃ n y, sectionLeg A Γ n y = x := by
  obtain ⟨n, y, h⟩ := (u.colimitUnion x).property
  exact ⟨n, y, u.colimitUnion.injective ((u.colimitUnion_leg n y).trans (Subtype.ext h))⟩

/-- The map from the uncompleted integral presheaf to `W`. -/
def onColimit : (integralPresheaf S Γ).obj (op Y) →+* W := u.union.subtype.comp u.colimitUnion.toRingHom

theorem onColimit_leg (n : ℕ) (x : Γ.obj (op (A.F.obj (op n)))) :
    u.onColimit (sectionLeg A Γ n x) = u.map n x := congrArg Subtype.val (u.colimitUnion_leg n x)

/-- The map from the uncompleted integral presheaf is natural for morphisms described on the
stages. -/
theorem onColimit_natural (r : Z ⟶ Y) (t : B.F ⟶ A.F) (h : B.Represents A r.hom t)
    (φ : W →+* W') (hφ : ∀ n x, u'.map n (Γ.map (t.app (op n)).op x) = φ (u.map n x))
    (x : (integralPresheaf S Γ).obj (op Y)) :
    u'.onColimit ((integralPresheaf S Γ).map r.op x) = φ (u.onColimit x) := by
  obtain ⟨n, y, rfl⟩ := u.leg_surjective x
  refine (congrArg u'.onColimit (ConcreteCategory.congr_hom (sectionLeg_nat A B Γ r t h n) y)).trans ?_
  exact (u'.onColimit_leg n _).trans ((hφ n y).trans (congrArg φ (u.onColimit_leg n y)).symm)

/-- Modulo `p` the uncompleted integral presheaf already has the value `W`. -/
def reductionSections : ModP ((integralPresheaf S Γ).obj (op Y)) p ≃+* ModP W p :=
  RingEquiv.ofBijective (ModP.map p u.onColimit) (by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨n, y, rfl⟩ := u.leg_surjective x
      rw [ModP.map_mk, u.onColimit_leg, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton] at hx
      have hy := u.dvd n 1 y (by rwa [pow_one])
      rw [pow_one] at hy
      have hz := map_dvd (sectionLeg A Γ n).hom hy
      rw [map_natCast] at hz
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton.mpr hz)
    · intro w
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
      obtain ⟨n, y, hy⟩ := u.dense w
      refine ⟨Ideal.Quotient.mk _ (sectionLeg A Γ n y), ?_⟩
      rw [ModP.map_mk, u.onColimit_leg]
      exact (Ideal.Quotient.eq.mpr (mem_span_singleton.mpr hy)).symm)

theorem reductionSections_mk (x : (integralPresheaf S Γ).obj (op Y)) :
    u.reductionSections (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (u.onColimit x) :=
  ModP.map_mk p u.onColimit x

/-- The comparison modulo `p`, in the direction from `W`, is natural. -/
theorem reductionSections_symm_natural (r : Z ⟶ Y) (t : B.F ⟶ A.F) (h : B.Represents A r.hom t)
    (φ : W →+* W') (hφ : ∀ n x, u'.map n (Γ.map (t.app (op n)).op x) = φ (u.map n x))
    (w : ModP W p) : u'.reductionSections.symm (ModP.map p φ w) =
      ModP.map p ((integralPresheaf S Γ).map r.op).hom (u.reductionSections.symm w) := by
  obtain ⟨w, rfl⟩ := u.reductionSections.surjective w
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [RingEquiv.symm_apply_apply, reductionSections_mk, ModP.map_mk, ModP.map_mk,
    RingEquiv.symm_apply_eq, reductionSections_mk]
  exact congrArg _ (u.onColimit_natural u' r t h φ hφ x).symm

private theorem union_dvd (k : ℕ) (a : u.union) (h : (p : W) ^ k ∣ a.val) : (p : u.union) ^ k ∣ a := by
  obtain ⟨_, n, x, rfl⟩ := a
  obtain ⟨y, hy⟩ := u.dvd n k x h
  refine ⟨u.toUnion n y, Subtype.ext ?_⟩
  change u.map n x = _
  rw [hy, map_mul, map_pow, map_natCast]
  rfl

/-- Paper: BMS §5 and Proposition 9.14. The value of the completed integral presheaf, before
sheafification, is the complete ring `W`. -/
def completedSections [Done(p, W)] : (completedColimit S Γ p).obj (op Y) ≃+* W :=
  ((completeRing p).mapIso u.colimitUnion.toCommRingCatIso).commRingCatIsoToRingEquiv.trans
    (RingEquiv.ofBijective (extendTo p u.union.subtype) (subtype_bijective u.union
      (fun w => (u.dense w).elim fun n h => h.elim fun x hx => ⟨u.toUnion n x, hx⟩) u.union_dvd))

theorem completedSections_of [Done(p, W)] (x : (integralPresheaf S Γ).obj (op Y)) :
    u.completedSections (algebraMap _ PComp(p, (integralPresheaf S Γ).obj (op Y)) x) =
      u.onColimit x := by
  refine (congrArg (extendTo p u.union.subtype) (KummerTorus.extend_of p
    (u.colimitUnion.toRingHom.toIntAlgHom) x)).trans ?_
  exact extendTo_apply p u.union.subtype _

/-- The value on a function coming from the stage `n`. -/
theorem completedSections_leg [Done(p, W)] (n : ℕ) (x : Γ.obj (op (A.F.obj (op n)))) :
    u.completedSections (algebraMap _ PComp(p, (integralPresheaf S Γ).obj (op Y))
      (sectionLeg A Γ n x)) = u.map n x := (u.completedSections_of _).trans (u.onColimit_leg n x)

include u in
/-- Maps from the completed sections to a complete ring are determined on the stages. -/
theorem completedSections_ext {T : Type} [CommRing T] [Done(p, T)]
    {a b : (completedColimit S Γ p).obj (op Y) →+* T}
    (h : ∀ n x, a (algebraMap _ PComp(p, (integralPresheaf S Γ).obj (op Y)) (sectionLeg A Γ n x)) =
      b (algebraMap _ PComp(p, (integralPresheaf S Γ).obj (op Y)) (sectionLeg A Γ n x))) : a = b := by
  refine completion_ext p fun x => ?_
  obtain ⟨n, y, rfl⟩ := u.leg_surjective x
  exact h n y

/-- Paper: BMS §5. The identification is natural for morphisms of pro-étale objects which are
described on the stages. -/
theorem completedSections_natural [Done(p, W)] [Done(p, W')] (r : Z ⟶ Y) (t : B.F ⟶ A.F) (h : B.Represents A r.hom t)
    (φ : W →+* W') (hφ : ∀ n x, u'.map n (Γ.map (t.app (op n)).op x) = φ (u.map n x))
    (x : (completedColimit S Γ p).obj (op Y)) :
    u'.completedSections ((completedColimit S Γ p).map r.op x) = φ (u.completedSections x) := by
  suffices e : u'.completedSections.toRingHom.comp ((completedColimit S Γ p).map r.op).hom =
      φ.comp u.completedSections.toRingHom from DFunLike.congr_fun e x
  refine u.completedSections_ext fun n y => ?_
  refine Eq.trans ?_ (congrArg φ (u.completedSections_leg n y)).symm
  refine (congrArg u'.completedSections (KummerTorus.extend_of p
    ((integralPresheaf S Γ).map r.op).hom.toIntAlgHom (sectionLeg A Γ n y))).trans ?_
  refine (u'.completedSections_of _).trans ?_
  refine (congrArg u'.onColimit (ConcreteCategory.congr_hom (sectionLeg_nat A B Γ r t h n) y)).trans ?_
  exact (u'.onColimit_leg n _).trans (hφ n y)

end StageMaps

end Masullo.Foundations.PrismaticSite.LocalizedTower
