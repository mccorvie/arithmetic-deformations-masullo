module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Tower

/-! # Specialization and regularity of the principal open nerve -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent.OpenNerve
open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Affine ClassicalCech
open Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting Presented
local notation "Δ" => SimplexCategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => Δ × J × J
local notation "Sm" => smoothRings.FullSubcategory

namespace Choice
variable {P : Presented} {r : P.ring.obj} {a : Δ} (c : Choice P r a)
local notation "th" => levelThickening P.ring P.list
local notation "lbl" => listLabel P.ring P.list
local notation:max "ix" n:arg => op (op (a, op n, op n))
local notation "B" => listPresentation lbl a
local notation "T" => Ambient.Bf (Presentation.toAmbient (ToricPresentation.toPresentation B))
  (Presentation.J (ToricPresentation.toPresentation B))
local notation "D" => stageRing P.ring P.list a.len
local notation "ord" => ToricPresentation.fractional B
local notation:max "res" n:arg => chartRes lbl (a, op n, op n)
local notation "K" => localized (diagSys (OrderRing.GSystem ord) (parameter T)) c.den
local notation "ι" => (algebraMap T (Localization.Away c.den))

private def denom (P : Presented) (r : P.ring.obj) (a : Δ) (n : ℕ+) :
    ((chartLevels _).obj (listLabel P.ring P.list)).obj (a, op n, op n) :=
  (levelThickening P.ring P.list).rep (op (op (a,op n,op n))) r

private theorem inst (n : ℕ+) : IsLocalization.Away (res n c.den)
    (Localization.Away (denom P r a n)) := by
  refine away_nil _ (denom P r a n) ?_
  exact (th).nil (ix n) _ ((map_sub _ _ _).trans (sub_eq_zero.mpr ((c.value n).trans
    ((th).aug_rep (ix n) r).symm)))

def cut (n : ℕ+) : Localization.Away c.den →+* ((tower P r).obj (op n)).obj a :=
  IsLocalization.Away.lift (g := (locAt P r a n).comp (res n)) c.den
    (by
      have := c.inst n
      exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (denom P r a n)) (res n c.den))

theorem cut_mk (n : ℕ+) (x : T) :
    c.cut n (ι x) = locAt P r a n (res n x) :=
  IsLocalization.Away.lift_eq _ _ _

theorem cut_spec (n : ℕ+) :
    Function.Surjective (c.cut n) ∧ RingHom.ker (c.cut n) = (K).level n.val := by
  have := c.inst n
  obtain ⟨hs,hk⟩ := localQuot («T» := Localization.Away (denom P r a n))
    (res n) (chartRes_surjective lbl _) c.den (c.cut n) (c.cut_mk n)
  rw [chartRes_ker] at hk
  exact ⟨hs,hk⟩

theorem cut_step {m n : J} (g : m ⟶ n) (x) :
    ((tower P r).map g).app a (c.cut m.unop x) = c.cut n.unop x := by
  suffices h : (((tower P r).map g).app a).hom.comp (c.cut m.unop) = c.cut n.unop from
    RingHom.congr_fun h x
  apply IsLocalization.ringHom_ext (Submonoid.powers c.den)
  refine RingHom.ext fun y => ?_
  exact (congrArg (((tower P r).map g).app a) (c.cut_mk _ y)).trans
    ((loc_step P r a g _).trans ((congrArg (locAt P r a _)
      (chartRes_change lbl a (leOfHom g.unop) (leOfHom g.unop) y)).trans (c.cut_mk _ y).symm))

theorem system :
    ∃ e : (completedOpen P r).obj a ≃+* (K).limit, ∀ (x : (completedOpen P r).obj a)
      (n : ℕ+) (b : Localization.Away c.den), c.cut n b = proj P r a n x →
        (e x).val n.val = Ideal.Quotient.mk _ b := by
  let ev := (evaluation Δ CommRingCat.{0}).obj a
  exact systemLimit K _ (isLimitOfPreserves ev (limit.isLimit (tower P r)))
    c.cut (fun n => (c.cut_spec n).1) (fun n => (c.cut_spec n).2) (fun g => c.cut_step g)


theorem parameter_eq (e : (completedOpen P r).obj a ≃+* (K).limit)
    (he : ∀ (x : (completedOpen P r).obj a) (n : ℕ+) (b : Localization.Away c.den),
      c.cut n b = proj P r a n x → (e x).val n.val = Ideal.Quotient.mk _ b) :
    e (algebraMap (Polynomial ℤ) _ h) = (K).of (ι (parameter T)) := by
  let t := algebraMap (Polynomial ℤ) ((completedOpen P r).obj a) h
  refine Subtype.ext (funext fun n => ?_)
  let m : ℕ+ := ⟨n+1,Nat.succ_pos _⟩
  have hw := he t m (ι (parameter T)) ((c.cut_mk _ _).trans
    ((congrArg (locAt P r a m) (chartRes_h lbl _)).trans (proj_scalar P r a m h).symm))
  exact ((K).compat (e t) (Nat.le_succ n)).symm.trans
    ((congrArg (Ideal.Quotient.factor ((K).anti (Nat.le_succ n))) hw).trans
      (Ideal.Quotient.factor_mk _ _))

@[expose] def ordinary : DividedPowerRing.{0} := atDen D ((ord).rho c.den)

@[expose] def reduced : Localization.Away c.den →+* c.ordinary :=
  residue («D» := D) (ord).rho c.den

theorem comparison :
    ∃ e : Masullo.ADII.Site.Lifting.reduction.obj ((completedOpen P r).obj a) ≃+*
        pdCompletion c.ordinary, ∀ (x : (completedOpen P r).obj a) (n : ℕ+)
        (b : Localization.Away c.den), c.cut n b = proj P r a n x →
      (e (modOne _ x)).val n.val =
        Ideal.Quotient.mk _ (c.reduced b) := by
  obtain ⟨e, he⟩ := c.system
  let g := Ideal.quotientEquiv (Ideal.span {algebraMap (Polynomial ℤ) ((completedOpen P r).obj a) h})
    (Ideal.span {(K).of (ι (parameter T))}) e (by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun y => Ideal.span {y}) (c.parameter_eq e he).symm)
  obtain ⟨u,hu⟩ := specialized («D» := D) (ord).rho c.den (diagSys (ord).GSystem (parameter T))
    (parameter T) (rho_surjective ord) (rho_ker ord) (levels ord) (colon ord c.den)
  refine ⟨modOneEquiv _ (g.trans u), fun x n b hb => ?_⟩
  rw [modOneEquiv_mk]
  exact hu (e x) _ b (he _ _ _ hb)

end Choice

theorem regular (P : Presented) (r : P.ring.obj) : CompleteRegular (completedOpen P r) := by
  intro a
  obtain ⟨c⟩ := choice P r a
  obtain ⟨e,he⟩ := c.system
  let t := algebraMap (Polynomial ℤ) ((completedOpen P r).obj a) h
  have hr : IsLeftRegular t := by
    intro x y eq
    apply e.injective
    have ht := c.parameter_eq e he
    have hh := congrArg e eq
    change e (t*x) = e (t*y) at hh
    rw [map_mul, map_mul, show e t = _ from ht] at hh
    exact Masullo.System.regular_of_colonShrinks _ _ (colon _ c.den) hh
  let ev := (evaluation Δ CommRingCat.{0}).obj a
  refine ⟨completeOfRegular _ (isLimitOfPreserves ev (limit.isLimit (tower P r))) t ?_ hr, hr⟩
  rintro ⟨n⟩
  change (proj P r a n).hom (t ^ n.val) = 0
  erw [map_pow]
  exact (congrArg (· ^ n.val) (proj_scalar P r a n h)).trans
    ((map_pow (locAt P r a n) _ _).symm.trans ((congrArg (locAt P r a n)
      (chartScalar_pow (listLabel P.ring P.list) (a,op n,op n))).trans (map_zero _)))

end Masullo.Complete.Crystals.EtaleDescent.OpenNerve
