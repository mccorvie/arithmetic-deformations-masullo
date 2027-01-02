module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_RationalGeometry_Stages
import TauCeti.RingTheory.AdicCompletion.AlgHom

/-!
# Comparison of integral sections at finite precision

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS §5 and Sch1, Lemma 4.5, pp. 32–33.
The cone maps land in the integral subring. Only cancellation takes place in the
ambient Tate ring. All source rings are evaluated before sheafification.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity TauCeti

section Algebra

variable {R T : Type*} [CommRing R] [CommRing T] (p : ℕ)

private theorem cancelPlus (B : Subring T) (hp : IsUnit (p : T)) (N : ℕ)
    {x y : B} (h : (p : B) ^ N * x = (p : B) ^ N * y) : x = y := by
  apply Subtype.ext
  apply (hp.pow N).mul_left_cancel
  simpa only [map_mul, map_pow, map_natCast, Subring.subtype_apply] using
    congrArg B.subtype h

private theorem divideApproximation (B : Subring T) (hp : IsUnit (p : T))
    (N n : ℕ) (x y : B)
    (h : (p : B) ^ (n + N) ∣ (p : B) ^ N * x - (p : B) ^ N * y) :
    (p : B) ^ n ∣ x - y := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w, cancelPlus p B hp N ?_⟩
  rw [mul_sub, hw, add_comm n N, pow_add, mul_assoc]

/-- Divisibility reflection and approximation characterize the comparison
on the ordinary quotient, in arbitrary universes. -/
theorem residueBijective (e : R →+* T) (n : ℕ)
    (detect : ∀ x, (p : T) ^ n ∣ e x → (p : R) ^ n ∣ x)
    (approx : ∀ y, ∃ x, (p : T) ^ n ∣ y - e x) :
    Function.Bijective (ModP.map (p ^ n) e) := by
  constructor
  · intro x y h
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [ModP.map_mk, ModP.map_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      Nat.cast_pow, ← map_sub] at h
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Nat.cast_pow]
    exact detect _ h
  · intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, hx⟩ := approx y
    refine ⟨Ideal.Quotient.mk _ x, ?_⟩
    symm
    rwa [ModP.map_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton, Nat.cast_pow]

/-- The completed comparison, with its value on the original ring. -/
theorem completionComparison (e : R →+* T) [IsAdicComplete (Ideal.span {(p : T)}) T]
    (detect : ∀ n x, (p : T) ^ n ∣ e x → (p : R) ^ n ∣ x)
    (approx : ∀ y, ∃ x, (p : T) ∣ y - e x) :
    ∃ E : AdicCompletion (Ideal.span {(p : R)}) R ≃+* T,
      ∀ x, E (AdicCompletion.of _ _ x) = e x := by
  let f : R →ₐ[ℤ] T := e.toIntAlgHom
  have h : IsAdicComplete (Ideal.span {f p}) T := by rw [map_natCast]; infer_instance
  let E := AdicCompletion.mapEquivOfSpanSingleton f (ξ := (p : R)) rfl
    (by rw [map_natCast]; exact approx) (by rw [map_natCast]; exact detect)
  refine ⟨E.toRingEquiv.trans (AdicCompletion.ofAlgEquiv (Ideal.span {f p})).symm.toRingEquiv, ?_⟩
  intro x
  change (AdicCompletion.ofAlgEquiv _).symm (E (AdicCompletion.of _ _ x)) = e x
  rw [AdicCompletion.mapEquivOfSpanSingleton_of, AdicCompletion.ofAlgEquiv_symm_of]
  rfl

end Algebra

section Stages

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {U V : (objects S).FullSubcategory}
  {I : Type} [SmallCategory I] [IsCofiltered I] (J : Stages U.obj I)

local notation "F" => integralPresheaf S Γ

/-- The integral counterpart of the residue cocone. -/
@[expose] def integralCocone : Cocone (J.F.op ⋙ Γ) where
  pt := (F).obj (op U)
  ι :=
    { app i := stageMap S Γ (leg S J i.unop)
      naturality i j f := by
        erw [Functor.const_obj_map, Category.comp_id]
        change Γ.map (J.F.map f.unop).op ≫ stageMap S Γ (leg S J j.unop) =
          stageMap S Γ (leg S J i.unop)
        rw [stageMap_target, leg_comp] }

/-- The universal property used to assemble a compatible family of
ordinary maps to a Tate plus ring into a comparison on sections. -/
def integralColimit : IsColimit (integralCocone S Γ J) := by
  refine isColimitOfReflects (forget CommRingCat.{0})
    (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)
  · intro x
    obtain ⟨i, y, h⟩ := stage_exists S Γ J x
    exact ⟨op i, y, h.symm⟩
  · intro i x y h
    obtain ⟨j, r, hr⟩ := stage_eventually S Γ J (i := i.unop) x y h
    exact ⟨op j, r.op, hr⟩

variable {T : Type*} [CommRing T] (p : ℕ) (B : Subring T)
  (e : (integralPresheaf S Γ).obj (op U) →+* B)

/-- A cofinal collection of stages detecting divisibility suffices. -/
@[expose] def DetectsPowers : Prop := by
  exact ∀ (i : I) (x : Γ.obj (op (J.F.obj i))) (n : ℕ),
    (p : B) ^ n ∣ e (stageMap S Γ (leg S J i) x) →
    ∃ (j : I) (r : j ⟶ i), (p : Γ.obj (op (J.F.obj j))) ^ n ∣ Γ.map (J.F.map r).op x

/-- Divisibility of the comparison image descends to the integral colimit. -/
theorem detectsColimit (det : DetectsPowers S Γ J p B e) (n : ℕ)
    (x : (F).obj (op U)) (h : (p : B) ^ n ∣ e x) : (p : (F).obj (op U)) ^ n ∣ x := by
  obtain ⟨i, x, rfl⟩ := stage_exists S Γ J x
  obtain ⟨j, r, hr⟩ := det i x n h
  have he := map_dvd (stageMap S Γ (leg S J j)).hom hr
  rw [map_pow, map_natCast] at he
  rw [← leg_comp S J r, ← stageMap_target_apply]
  exact he

/-- Paper: Sch1, Lemma 4.5, p. 33. Divide an ordinary approximation by the
clearing power at a later stage. The exponent may depend on the section. -/
theorem approximateStage (hp : IsUnit (p : T)) (det : DetectsPowers S Γ J p B e)
    (n : ℕ) (x : B) (N : ℕ) (i : I) (g : Γ.obj (op (J.F.obj i)))
    (hg : (p : B) ^ (n + N) ∣ (p : B) ^ N * x - e (stageMap S Γ (leg S J i) g)) :
    ∃ (j : I) (r : j ⟶ i) (y : Γ.obj (op (J.F.obj j))),
      Γ.map (J.F.map r).op g = (p : Γ.obj (op (J.F.obj j))) ^ N * y ∧
      (p : B) ^ n ∣ x - e (stageMap S Γ (leg S J j) y) := by
  have hd : (p : B) ^ N ∣ e (stageMap S Γ (leg S J i) g) := by
    have h := (pow_dvd_pow (p : B) (Nat.le_add_left N n)).trans hg
    exact (dvd_sub_right (dvd_mul_right _ x)).mp h
  obtain ⟨j, r, y, hy⟩ := det i g N hd
  refine ⟨j, r, y, hy, divideApproximation p B hp N n x _ ?_⟩
  have he := congrArg (fun a => e (stageMap S Γ (leg S J j) a)) hy
  rw [stageMap_target_apply, leg_comp, map_mul, map_pow, map_natCast,
    map_mul, map_pow, map_natCast] at he
  rwa [← he]

/-- Paper: Sch1, Lemma 4.5(i), p. 33. Comparison modulo every power,
common to rational and finite étale base changes. -/
theorem mixedResidue (hp : IsUnit (p : T)) (det : DetectsPowers S Γ J p B e)
    (approx : ∀ (n : ℕ) (x : B), ∃ (N : ℕ) (i : I) (g : Γ.obj (op (J.F.obj i))),
      (p : B) ^ (n + N) ∣ (p : B) ^ N * x - e (stageMap S Γ (leg S J i) g)) (n : ℕ) :
    Function.Bijective (ModP.map (p ^ n) e) := by
  refine residueBijective p e n (detectsColimit S Γ J p B e det n) ?_
  intro x
  obtain ⟨N, i, g, hg⟩ := approx n x
  obtain ⟨j, _, y, _, hy⟩ := approximateStage S Γ J p B e hp det n x N i g hg
  exact ⟨stageMap S Γ (leg S J j) y, hy⟩

/-- The comparison on the lifted residue presheaf used by the stage
colimit, with the same action on representatives at every precision. -/
theorem stageResidueEquiv (n : ℕ) (h : Function.Bijective (ModP.map (p ^ n) e)) :
    ∃ E : (modPresheaf S Γ (p ^ n)).obj (op U) ≃+* ModP B (p ^ n),
      ∀ (i : I) (x : Γ.obj (op (J.F.obj i))),
        E (modClass S Γ (p ^ n) (op U) (stageMap S Γ (leg S J i) x)) =
          Ideal.Quotient.mk _ (e (stageMap S Γ (leg S J i) x)) := by
  let E := RingEquiv.ofBijective _ h
  exact ⟨ULift.ringEquiv.trans E, fun _ x => ModP.map_mk _ e _⟩

/-- At precision p the target of the comparison itself realizes the
stage colimit, with the legs obtained by composing the original legs. -/
def comparisonColimit [Fact p.Prime] {D : Type} [CommRing D]
    (a : (F).obj (op U) →+* D) (h : Function.Bijective (ModP.map p a)) :
    IsColimit ((residueCocone S Γ p J).extend
      (liftRing.map (CommRingCat.ofHom (ModP.map p a)))) := by
  let l : (residueCocone S Γ p J).pt ⟶ liftRing.obj (CommRingCat.of (ModP D p)) :=
    liftRing.map (CommRingCat.ofHom (ModP.map p a))
  have : IsIso l := by
    apply (ConcreteCategory.isIso_iff_bijective l).mpr
    constructor
    · rintro ⟨x⟩ ⟨y⟩ he
      exact congrArg ULift.up (h.1 (congrArg ULift.down he))
    · rintro ⟨x⟩
      obtain ⟨y,rfl⟩ := h.2 x
      exact ⟨ULift.up y, rfl⟩
  exact (residueColimit S Γ p J).extendIso l

/-- Restriction of the comparison can be checked on the ordinary maps of
any stage diagram representing the arrow of pro-objects. -/
theorem compareRestriction {D : Type*} [CommRing D] (K : Stages V.obj I)
    (f : V ⟶ U) (d : K.F ⟶ J.F) (hd : K.Represents J f.hom d)
    (u : (F).obj (op V) →+* D) (r : B →+* D)
    (h : ∀ (i : I) (x : Γ.obj (op (J.F.obj i))), r (e (stageMap S Γ (leg S J i) x)) =
      u (stageMap S Γ (leg S K i) (Γ.map (d.app i).op x))) (n : ℕ) :
    (ModP.map (p ^ n) r).comp (ModP.map (p ^ n) e) =
      (ModP.map (p ^ n) u).comp (ModP.map (p ^ n) ((F).map f.op).hom) := by
  have he : r.comp e = u.comp ((F).map f.op).hom := by
    apply RingHom.ext
    intro x
    obtain ⟨i, x, rfl⟩ := stage_exists S Γ J x
    simp only [RingHom.comp_apply]
    change r (e (stageMap S Γ (leg S J i) x)) = u ((F).map f.op (stageMap S Γ (leg S J i) x))
    rw [h, stageMap_source_apply, stageMap_target_apply, map_leg S (f := f) hd]
  rw [← ModP.map_comp, ← ModP.map_comp, he]

/-- Paper: Sch1, Lemma 4.5(i), p. 33. Starting with the individual
pullbacks to a Tate pair, construct the comparison on the actual colimit
and prove its bijectivity at every finite precision. -/
theorem coneComparison {D : Type} [CommRing D] [TopologicalSpace D] [IsTopologicalRing D]
    [Huber.IsTateRing D] (Q : Huber.Pair D) (hp : IsUnit (p : D))
    (a : ∀ i, Γ.obj (op (J.F.obj i)) →+* Q.plus)
    (compat : ∀ {i j : I} (r : j ⟶ i) x, a j (Γ.map (J.F.map r).op x) = a i x)
    (det : ∀ (i : I) x (n : ℕ), (p : Q.plus) ^ n ∣ a i x →
      ∃ (j : I) (r : j ⟶ i), (p : Γ.obj (op (J.F.obj j))) ^ n ∣ Γ.map (J.F.map r).op x)
    (approx : ∀ (n : ℕ) (x : Q.plus), ∃ (N : ℕ) (i : I), ∃ g,
      (p : Q.plus) ^ (n + N) ∣ (p : Q.plus) ^ N * x - a i g) :
    ∃ u : (F).obj (op U) →+* Q.plus,
      (∀ i x, u (stageMap S Γ (leg S J i) x) = a i x) ∧
      ∀ n : ℕ, Function.Bijective (ModP.map (p ^ n) u) := by
  let c : Cocone (J.F.op ⋙ Γ) := {
    pt := CommRingCat.of Q.plus
    ι := {
      app i := CommRingCat.ofHom (a i.unop)
      naturality i j f := by
        erw [Functor.const_obj_map, Category.comp_id]
        exact CommRingCat.hom_ext (RingHom.ext (compat f.unop)) } }
  let u : (F).obj (op U) →+* Q.plus := ((integralColimit S Γ J).desc c).hom
  have hu (i : I) (x : Γ.obj (op (J.F.obj i))) :
      u (stageMap S Γ (leg S J i) x) = a i x :=
    ConcreteCategory.congr_hom ((integralColimit S Γ J).fac c (op i)) x
  refine ⟨u, hu, mixedResidue S Γ J p Q.plus u hp ?_ ?_⟩
  · intro i x n h
    rw [hu] at h
    exact det i x n h
  · intro n x
    obtain ⟨N, i, g, hg⟩ := approx n x
    exact ⟨N, i, g, by rwa [hu]⟩

end Stages

section Points

open AnalyticSite

/-- Paper: Sch1, Lemma 4.5, p. 33. A surjection on points detects powers
of p if the comparison agrees with pullback of integral functions. -/
theorem detectAtPoints {Y Z : AdicSpace.{0}} (f : Y ⟶ Z)
    (onto : Function.Surjective f.hom.base) (p : ℕ)
    (hp : IsUnit (show Z.obj.plusSubring ⊤ from (p : adicPlus.obj (op Z))).val)
    {B : Type*} [CommRing B] (e : adicPlus.obj (op Z) →+* B)
    (u : B →+* adicPlus.obj (op Y)) (hu : ∀ x, u (e x) = adicPlus.map f.op x)
    (n : ℕ) (x : adicPlus.obj (op Z)) (h : (p : B) ^ n ∣ e x) :
    (p : adicPlus.obj (op Z)) ^ n ∣ x := by
  apply dvd_of_points x _
  · exact hp.pow n
  intro z
  obtain ⟨y, rfl⟩ := onto z
  refine ⟨Y, f, y, rfl, ?_⟩
  rw [map_pow, map_natCast, ← hu x]
  simpa only [map_pow, map_natCast] using map_dvd u h

/-- A cofinal family of point-surjective maps of adic spaces, with the
specified action on plus sections, supplies the detection hypothesis. -/
theorem detectsOfPoints {X : AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic)
    {I : Type} [SmallCategory I] [IsCofiltered I] (p : ℕ)
    {T : Type*} [CommRing T] (B : Subring T) :
    letI := AnalyticEtale.finiteLimits hX
    let S := ProEtale.analyticData X hX
    let Γ := analyticPlus X
    ∀ {U : (objects S).FullSubcategory} (J : Stages U.obj I)
      (e : (integralPresheaf S Γ).obj (op U) →+* B),
      (∀ i : I, ∃ j : I, Nonempty (j ⟶ i) ∧
        let Z := (AnalyticEtale.toAdic X).obj (J.F.obj j)
        IsUnit (show Z.obj.plusSubring ⊤ from (p : adicPlus.obj (op Z))).val ∧
        ∃ (Y : AdicSpace.{0}) (f : Y ⟶ Z) (u : B →+* adicPlus.obj (op Y)),
          Function.Surjective f.hom.base ∧
          ∀ x, u (e (stageMap S Γ (leg S J j) x)) = adicPlus.map f.op x) →
      DetectsPowers S Γ J p B e := by
  let := AnalyticEtale.finiteLimits hX
  intro S Γ U J e h i x n hx
  obtain ⟨j, ⟨r⟩, hp, Y, f, u, ho, hu⟩ := h i
  refine ⟨j, r, detectAtPoints f ho p hp (e.comp (stageMap S Γ (leg S J j)).hom)
    u hu n _ ?_⟩
  change (p : B) ^ n ∣ e (stageMap S Γ (leg S J j) (Γ.map (J.F.map r).op x))
  erw [stageMap_target_apply S Γ (leg S J j) (J.F.map r), leg_comp]
  exact hx

end Points

section Iteration

variable {L R D : Type*} [CommRing L] [CommRing R] [CommRing D] (p : ℕ)

private theorem iterateMul (a : D) (n : ℕ) (x : D) :
    (AddMonoidHom.mulLeft a)^[n] x = a ^ n * x := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]
    rfl

private theorem sumPair [IsAdicComplete (Ideal.span {(p : L)}) L]
    [IsAdicComplete (Ideal.span {(p : R)}) R] (w : ℕ → L × R) :
    ∃ s, ∀ n, ∃ v : L × R, s =
      ∑ i ∈ Finset.range n, (AddMonoidHom.mulLeft (p : L × R))^[i] (w i) +
      (AddMonoidHom.mulLeft (p : L × R))^[n] v := by
  obtain ⟨a, ha⟩ := complete_sum (p : L) fun i => (w i).1
  obtain ⟨b, hb⟩ := complete_sum (p : R) fun i => (w i).2
  refine ⟨(a,b), fun n => ?_⟩
  obtain ⟨x, hx⟩ := ha n
  obtain ⟨y, hy⟩ := hb n
  refine ⟨(x,y), Prod.ext ?_ ?_⟩
  · have hf (t : L × R) : t.1 = RingHom.fst L R t := rfl
    rw [hf, hf]
    simp only [iterateMul, map_add, map_sum, map_mul, map_pow, map_natCast]
    exact hx
  · have hf (t : L × R) : t.2 = RingHom.snd L R t := rfl
    rw [hf, hf]
    simp only [iterateMul, map_add, map_sum, map_mul, map_pow, map_natCast]
    exact hy

/-- A stable class of remainders can be lifted by summing the two series
in the completed source rings. -/
theorem liftDifferences [IsAdicComplete (Ideal.span {(p : L)}) L]
    [IsAdicComplete (Ideal.span {(p : R)}) R] [IsAdicComplete (Ideal.span {(p : D)}) D]
    (l : L →+* D) (r : R →+* D) (Z : D → Prop)
    (step : ∀ z, Z z → ∃ a b w, Z w ∧ z = l a - r b + p * w)
    (z : D) (hz : Z z) : ∃ a b, z = l a - r b := by
  let d := (l.comp (RingHom.fst L R)).toAddMonoidHom -
    (r.comp (RingHom.snd L R)).toAddMonoidHom
  have hd (x : L × R) : d ((p : L × R) * x) = p * d x := by
    change l ((RingHom.fst L R) (_ * x)) - r ((RingHom.snd L R) (_ * x)) =
      p * (l x.1 - r x.2)
    simp only [map_mul, map_natCast, mul_sub]
    rfl
  obtain ⟨s, hs⟩ := sum_approximation d (AddMonoidHom.mulLeft (p : L × R))
    (AddMonoidHom.mulLeft (p : D)) (AddMonoidHom.id D) hd Z (by
      intro y hy
      obtain ⟨a,b,w,hw,h⟩ := step y hy
      exact ⟨(a,b), w, hw, h⟩) (sumPair p) (by
      simp only [iterateMul]
      exact complete_separated (p : D)) z hz
  exact ⟨s.1, s.2, hs.symm⟩

/-- Paper: Sch1, Lemma 4.5(ii), p. 33. For a complete source a single
precision beyond the denominator bound gives the actual cokernel bound. -/
theorem completeBound [IsAdicComplete (Ideal.span {(p : L)}) L]
    [IsAdicComplete (Ideal.span {(p : D)}) D] (e : L →+* D) (N : ℕ)
    (approx : ∀ x, ∃ y, (p : D) ^ (N + 1) ∣ (p : D) ^ N * x - e y)
    (x : D) : ∃ y, (p : D) ^ N * x = e y := by
  obtain ⟨a,b,h⟩ := liftDifferences p e e (fun z => (p : D) ^ N ∣ z) (by
    rintro _ ⟨z, rfl⟩
    obtain ⟨y,w,hw⟩ := approx z
    refine ⟨y, 0, (p : D) ^ N * w, dvd_mul_right _ _, ?_⟩
    rw [map_zero, sub_zero, ← mul_assoc, ← pow_succ', ← hw, add_sub_cancel]) _
    (dvd_mul_right _ x)
  exact ⟨a-b, by rw [map_sub, h]⟩

end Iteration

section Binary

variable {O A L R D : Type*} [CommRing O] [CommRing A] [CommRing L] [CommRing R]
  [CommRing D] (p : ℕ) [IsAdicComplete (Ideal.span {(p : L)}) L]
  [IsAdicComplete (Ideal.span {(p : R)}) R] [IsAdicComplete (Ideal.span {(p : D)}) D]
  (l : L →+* D) (r : R →+* D) (α : O →+* L) (β : O →+* R) (γ : O →+* D)

/-- Almost surjectivity modulo p on the completed rings gives integral
almost surjectivity. Keep a square root in reserve at each iteration. -/
theorem completedDifference
    (hl : ∀ x, l (α x) = γ x) (hr : ∀ x, r (β x) = γ x)
    (hs : ∀ x : O, ¬ IsUnit x → ∃ y : O, ¬ IsUnit y ∧ x = y * y)
    (one : ∀ x : O, ¬ IsUnit x → ∀ z : D, ∃ a b w, γ x * z = l a - r b + p * w)
    (x : O) (hx : ¬ IsUnit x) (z : D) : ∃ a b, γ x * z = l a - r b := by
  refine liftDifferences p l r (fun t => ∃ y, ¬ IsUnit y ∧ γ y ∣ t) ?_ _ ⟨x, hx, z, rfl⟩
  rintro _ ⟨u, hu, v, rfl⟩
  obtain ⟨y, hy, rfl⟩ := hs u hu
  obtain ⟨a,b,w,h⟩ := one y hy v
  refine ⟨α y * a, β y * b, γ y * w, ⟨y, hy, w, rfl⟩, ?_⟩
  rw [map_mul, mul_assoc, h, mul_add, mul_sub, map_mul, map_mul, hl, hr,
    mul_left_comm (γ y) (p : D)]

/-- Middle exactness modulo p on the completed four rings. Exact gluing
of integral sections is the remaining sheaf condition. -/
theorem completedMiddle (f : A →+* L) (g : A →+* R)
    (glue : ∀ a b, l a = r b → ∃ t, f t = a ∧ g t = b)
    (hl : ∀ x, l (α x) = γ x) (hr : ∀ x, r (β x) = γ x)
    (hs : ∀ x : O, ¬ IsUnit x → ∃ y : O, ¬ IsUnit y ∧ x = y * y)
    (one : ∀ x : O, ¬ IsUnit x → ∀ z : D, ∃ a b w, γ x * z = l a - r b + p * w)
    (x : O) (hx : ¬ IsUnit x) (a : L) (b : R) (h : (p : D) ∣ l a - r b) :
    ∃ t, (p : L) ∣ α x * a - f t ∧ (p : R) ∣ β x * b - g t := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨c, d, he⟩ := completedDifference p l r α β γ hl hr hs one x hx z
  have eq : l (α x * a - p * c) = r (β x * b - p * d) := by
    rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, map_natCast, map_natCast, hl, hr,
      ← sub_eq_zero, sub_sub_sub_comm, ← mul_sub, ← mul_sub, hz, mul_left_comm, he, sub_self]
  obtain ⟨t, ht, hu⟩ := glue _ _ eq
  exact ⟨t, ⟨c, by rw [ht, sub_sub_cancel]⟩, ⟨d, by rw [hu, sub_sub_cancel]⟩⟩

end Binary



end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry
