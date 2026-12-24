module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Special
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Prism

/-! # Recognizing a map on the localized completed simplex by its numerators -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent.OpenNerve
open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Affine ClassicalCech
open Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting Presented
local notation "Δ" => SimplexCategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => Δ × J × J
local notation "Sm" => smoothRings.FullSubcategory


private theorem recognize {T C V E : Type} [CommRing T] [CommRing C] [CommRing V] [CommRing E]
    (b : T) (m : Localization.Away b →+* V) (hm : Function.Surjective m)
    (p : C →+* V) (hs : Function.Surjective p) (u v : C →+* E)
    (h : ∀ x z, m (algebraMap T _ z) = p x → u x = v x)
    (k : ∀ x, m (algebraMap T _ b) = p x → IsUnit (v x)) : u = v := by
  refine RingHom.ext fun x => ?_
  obtain ⟨d,hd⟩ := hs (m (algebraMap T _ b))
  obtain ⟨y,hy⟩ := hm (p x)
  obtain ⟨n,z,hz⟩ := IsLocalization.Away.surj b y
  have he := h (x*d^n) z (by rw [← hz,map_mul,map_pow,hy,map_mul,map_pow,hd])
  rw [map_mul,map_pow,map_mul,map_pow,h d b hd.symm] at he
  exact ((k d hd.symm).pow n).mul_right_cancel he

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

theorem onto : Function.Surjective c.aug := by
  intro y
  have h : y ∈ Algebra.adjoin ℤ (P.list.val : Set P.ring.obj) := by
    rw [P.list.property]; exact Algebra.mem_top
  refine Algebra.adjoin_induction (p := fun z _ => ∃ x, c.aug x = z) ?_ ?_ ?_ ?_ h
  · intro z hz
    let w : P.list.val := ⟨z,hz⟩
    exact ⟨_,(c.var 0 (P.list.val.equivFin w)).trans
      (congrArg Subtype.val (P.list.val.equivFin.symm_apply_apply w))⟩
  · intro n
    exact ⟨n,map_intCast c.aug n⟩
  · rintro x y _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨_,map_add _ _ _⟩
  · rintro x y _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨_,map_mul _ _ _⟩

@[expose] def put : D ⟶ c.ordinary := numerator D ((ord).rho c.den)

@[expose] def e := c.comparison.choose

theorem e_res (x : (completedOpen P r).obj a) (n : ℕ+) (b : T)
    (hb : locAt P r a n (res n b) = proj P r a n x) :
    (c.e (modOne ((completedOpen P r).obj a) x)).val n.val = Ideal.Quotient.mk _ (c.put ((ord).rho b)) := by
  exact (c.comparison.choose_spec x n _ ((c.cut_mk n b).trans hb)).trans
    (congrArg (Ideal.Quotient.mk _) (residue_mk («D» := D) (ord).rho c.den b))

private theorem project_onto (n : ℕ+) :
    Function.Surjective (proj P r a n) := by
  obtain ⟨d⟩ := choice P r a
  obtain ⟨l,hl⟩ := d.system
  intro y
  obtain ⟨z,rfl⟩ := (d.cut_spec n).1 y
  let F := localized (diagSys (ord).GSystem (parameter T)) d.den
  let x := l.symm (F.of z)
  obtain ⟨b,hb⟩ := (d.cut_spec n).1 (proj P r a n x)
  have hz : Ideal.Quotient.mk (F.level n.val) z = Ideal.Quotient.mk _ b :=
    (congrArg (fun t : F.limit => t.val n.val) (l.apply_symm_apply _)).symm.trans (hl _ _ _ hb)
  have hh := (d.cut_spec n).2.ge (Ideal.Quotient.eq.mp hz)
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hh
  exact ⟨x,hb.symm.trans hh.symm⟩

section
variable {E : DividedPowerRing.{0}}

theorem identify (u : ((completedOpen P r).obj a) →+* pdCompletion E) (g : c.ordinary ⟶ pdCompletion E)
    (h : ∀ (n : ℕ+) (x : ((completedOpen P r).obj a)) (z : T), locAt P r a n (res n z) = proj P r a n x →
      (u x).val n.val = (g (c.put ((ord).rho z))).val n.val) (x : ((completedOpen P r).obj a)) :
    u x = liftPD g (c.e (modOne ((completedOpen P r).obj a) x)) := by
  let v := (liftPD g).toRingHom.comp (c.e.toRingHom.comp (modOne ((completedOpen P r).obj a)))
  apply pdExt
  intro n
  let p : pdCompletion E →+* _ := (Pi.evalRingHom _ n.val).comp (pdSystem E.dividedPowers).limit.subtype
  let q : ((completedOpen P r).obj a) →+* ((tower P r).obj (op n)).obj a := (proj P r a n).hom
  have w (y : (completedOpen P r).obj a) (z : T) (hz : c.cut n (ι z) = q y) :
      p (v y) = p (g (c.put ((ord).rho z))) :=
    liftPD_val g _ _ _ (c.e_res y n z ((c.cut_mk _ _).symm.trans hz)).symm
  have e' : p.comp u = p.comp v := by
    apply recognize c.den (c.cut n) (c.cut_spec n).1 q (project_onto n)
    · intro y z hz
      exact (h n y z ((c.cut_mk _ _).symm.trans hz)).trans (w _ _ hz).symm
    · intro y hy
      rw [RingHom.comp_apply,w _ _ hy]
      have hi := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away c.den) c.den
      have hu : IsUnit (c.put ((ord).rho c.den)) := by
        have eq : c.reduced (ι c.den) = c.put ((ord).rho c.den) :=
          residue_mk («D» := D) (ord).rho c.den _
        rw [← eq]
        exact hi.map c.reduced
      exact (hu.map g.toRingHom).map p
  exact RingHom.congr_fun e' x
end

variable (R : Sm) [Algebra P.ring.obj R.obj] [IsLocalization.Away r R.obj]

@[expose] def model :
    Model R (fun i => algebraMap P.ring.obj R.obj (label P a.len i))
      ((redObj (completedOpen P r) 1).obj a) :=
  let d := original P a.len ⟨c.aug,c.onto,c.ker⟩ c.var
  let z : d.D := (ord).rho c.den
  letI : IsLocalization.Away (d.aug.p z) R.obj := by
    rw [show d.aug.p z = r from c.special]
    infer_instance
  ⟨d.onOpen («B» := R) z, c.e⟩

section
variable {I : Type} {w : I → R.obj} {Y : CommAlgCat.{0} (Polynomial ℤ)}
  (q : Model R w (Masullo.ADII.Site.Lifting.reduction.obj Y))

theorem compareMap (f : (completedOpen P r).obj a ⟶ Y)
    (j : Fin (a.len+1) × Fin P.list.val.card → I)
    (hj : ∀ i, w (j i) = algebraMap P.ring.obj R.obj (label P a.len i))
    (φ : D ⟶ q.slots.D)
    (hφ : ∀ i, φ (stageVariable P.ring P.list i.1 i.2) = q.slots.x (j i))
    (h : ∀ (n : ℕ+) (x : (completedOpen P r).obj a) (z : T),
      locAt P r a n (res n z) = proj P r a n x →
      (q.e (modOne Y (f x))).val n.val = Ideal.Quotient.mk _ (φ ((ord).rho z))) :
    (c.model R).Good q (Masullo.ADII.Site.Lifting.reduction.map f) ∧
    ∀ i, Masullo.ADII.Site.Lifting.reduction.map f ((c.model R).val i) = q.val (j i) := by
  let p := c.model R
  obtain ⟨g,hg⟩ := p.slots.lift («B» := R) q.slots.aug (RingHom.id _)
    (fun i => q.slots.point (j i)) (fun i => (q.slots.point_val _).trans (hj i))
  have hcomp : c.put ≫ g = φ ≫ toPDCompletion q.slots.D := by
    refine stageRing_ext P.ring P.list _ _ (fun l i => ?_)
    exact (hg (l,i)).trans (congrArg (toPDCompletion _) (hφ (l,i)).symm)
  let m := Masullo.ADII.Site.Lifting.reduction.map f
  have e' (x) : q.e (m x) = liftPD g (p.e x) := by
    obtain ⟨y,rfl⟩ := modOne_surjective _ x
    rw [show m (modOne _ y) = _ from modOne_map f y]
    refine c.identify (q.e.toRingHom.comp ((modOne Y).comp f.hom.toRingHom)) g ?_ y
    intro n x z hz
    have eq : g (c.put ((ord).rho z)) = toPDCompletion _ (φ ((ord).rho z)) :=
      ConcreteCategory.congr_hom hcomp (show D from (ord).rho z)
    exact (h n x z hz).trans (congrArg (fun t : pdCompletion q.slots.D => t.val n.val) eq.symm)
  have ev (i) : liftPD g (p.slots.point i) = q.slots.point (j i) :=
    (liftPD_apply_of g _).trans (hg i)
  refine ⟨p.good q _ _ (liftPD_continuous g) e' (fun i =>
    (congrArg q.slots.aug.π (ev i)).trans ((q.slots.point_val _).trans (hj i))),fun i => ?_⟩
  apply q.e.injective
  exact (e' _).trans ((congrArg (liftPD g) (p.e.apply_symm_apply _)).trans
    ((ev i).trans (q.e.apply_symm_apply _).symm))

end
end Choice
end Masullo.Complete.Crystals.EtaleDescent.OpenNerve
