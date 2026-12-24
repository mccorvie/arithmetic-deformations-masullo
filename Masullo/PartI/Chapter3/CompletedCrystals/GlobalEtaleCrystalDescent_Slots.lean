module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Tower
import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Slots_Imports

/-! # Universal property of localized PD simplices -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent.OpenNerve
open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Affine ClassicalCech
open Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting Presented
local notation "Δ" => SimplexCategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => Δ × J × J
local notation "Sm" => smoothRings.FullSubcategory

open Crystalline DividedPowers

section
variable {D E : DividedPowerRing.{0}} {R : Type} [CommRing R]

private theorem kills (f : D →+* E) (h : ∀ x ∈ D.ideal, f x = 0) :
    D.dividedPowers.IsDPMorphism E.dividedPowers f := by
  constructor
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, h _ hx]
    exact Ideal.zero_mem _
  · intro n x hx
    rw [h _ hx]
    by_cases hn : n = 0
    · rw [hn, D.dividedPowers.dpow_zero hx, map_one, E.dividedPowers.dpow_zero (Ideal.zero_mem _)]
    rw [E.dividedPowers.dpow_eval_zero hn, h _ (D.dividedPowers.dpow_mem hn hx)]

/-- The given residue presentation of a PD thickening. -/
structure Aug (D : DividedPowerRing.{0}) (R : Type) [CommRing R] where
  p : D →+* R
  onto : Function.Surjective p
  ker : RingHom.ker p = D.ideal

namespace Aug
variable (v : Aug D R)

def π : pdCompletion D →+* R :=
  (Ideal.Quotient.lift D.ideal v.p (fun _ hx => RingHom.mem_ker.mp (v.ker.ge hx))).comp (pdResidue D)

theorem of_apply (x : D) : v.π (toPDCompletion D x) = v.p x := by
  rw [π, RingHom.comp_apply, pdResidue_toPDCompletion, Ideal.Quotient.lift_mk]

theorem kernel (x : pdCompletion D) : v.π x = 0 ↔ x ∈ (pdCompletion D).ideal := by
  rw [← ker_pdResidue, RingHom.mem_ker, π, RingHom.comp_apply]
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (pdResidue D x)
  rw [← hy, Ideal.Quotient.lift_mk, Ideal.Quotient.eq_zero_iff_mem,
    ← RingHom.mem_ker, v.ker]

theorem surj : Function.Surjective v.π := by
  intro y
  obtain ⟨x,rfl⟩ := v.onto y
  exact ⟨_, v.of_apply x⟩

private theorem unit_of_one (x : pdCompletion D) (h : v.π x = 1) : IsUnit x := by
  have hx := (v.kernel (x-1)).mp (by rw [map_sub,h,map_one,sub_self])
  have hu (n : ℕ) : IsUnit (pdProjection D n x) := by
    have hn : IsNilpotent (pdProjection D n (x-1)) := by
      obtain ⟨y,hy,he⟩ := (mem_completedPDIdeal_iff D.dividedPowers (x-1 : pdCompletion D)).mp hx n
      refine ⟨n, ?_⟩
      rw [pdProjection_apply, ← he, ← map_pow, Ideal.Quotient.eq_zero_iff_mem,
        ← D.dividedPowers.factorial_mul_dpow_eq_pow hy]
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨_, D.dividedPowers.dpow_mem_pdFiltration hy, rfl⟩
    simpa only [map_sub, map_one, sub_add_cancel] using hn.isUnit_add_one
  let l := pdProjection_isLimit D
  have hinv (m : ℕ) : (pdSystem D.dividedPowers).step m ↑(hu (m+1)).unit⁻¹ =
      ↑(hu m).unit⁻¹ := by
    refine (Units.inv_eq_of_mul_eq_one_left ?_).symm
    rw [IsUnit.unit_spec, ← l.τ_π m x, ← map_mul, IsUnit.val_inv_mul, map_one]
  let s := l.lift (fun n => ↑(hu n).unit⁻¹) hinv
  refine isUnit_iff_exists_inv.mpr ⟨s,l.ext fun n => ?_⟩
  rw [map_mul, show pdProjection D n s = _ from l.π_lift _ hinv n,
    IsUnit.mul_val_inv, map_one]

theorem unit (x : pdCompletion D) (h : IsUnit (v.π x)) : IsUnit x := by
  obtain ⟨y,hy⟩ := v.surj (↑h.unit⁻¹)
  exact isUnit_of_mul_isUnit_left (v.unit_of_one (x*y)
    (by rw [map_mul,hy,h.mul_val_inv]))

private theorem section_exists [Algebra.Smooth ℤ R] :
    ∃ s : R →+* pdCompletion D, ∀ y, v.π (s y) = y := by
  refine ⟨factorialSection D v.p v.onto v.ker, fun y => ?_⟩
  obtain ⟨x,rfl⟩ := v.onto y
  have he := factorialSection_val_one D v.p v.onto v.ker x
  refine Eq.trans ?_ (v.of_apply x)
  rw [← sub_eq_zero, ← map_sub, kernel, mem_pdCompletion_ideal_iff, ← pdProjection_apply, map_sub,
    pdProjection_apply, pdProjection_apply, toPDCompletion_val]
  exact sub_eq_zero.mpr he

end Aug
end

section
variable {A : Sm} {I : Type} {v : I → A.obj}

/-- The universal property of the ordinary polynomial simplex, expressed
against factorial completions. It also holds after localization. -/
structure Slots (A : Sm) {I : Type} (v : I → A.obj) where
  D : DividedPowerRing.{0}
  aug : Aug D A.obj
  x : I → D
  val (i) : aug.p (x i) = v i
  uniq {T : DividedPowerRing.{0}} (f g : D ⟶ T) :
    (∀ i, f (x i) = g (x i)) → f = g
  lift {B : Sm} {T : DividedPowerRing.{0}} (u : Aug T B.obj) (k : A.obj →+* B.obj)
    (y : I → pdCompletion T) : (∀ i, u.π (y i) = k (v i)) →
      ∃ f : D ⟶ pdCompletion T, ∀ i, f (x i) = y i

namespace Slots
variable (d : Slots A v)

@[expose] def point (i : I) := toPDCompletion d.D (d.x i)

theorem point_val (i : I) : d.aug.π (d.point i) = v i :=
  (d.aug.of_apply _).trans (d.val i)

theorem ext {T : DividedPowerRing.{0}} {f g : pdCompletion d.D ⟶ pdCompletion T}
    (hf : FactorialContinuous f) (hg : FactorialContinuous g)
    (h : ∀ i, f (d.point i) = g (d.point i)) : f = g :=
  pdCompletion_hom_ext hf hg (d.uniq _ _ h)

theorem substitute {T : DividedPowerRing.{0}} (u : Aug T A.obj)
    (y : I → pdCompletion T) (h : ∀ i, u.π (y i) = v i) :
    ∃ f : pdCompletion d.D ⟶ pdCompletion T, FactorialContinuous f ∧
      ∀ i, f (d.point i) = y i := by
  obtain ⟨f,hf⟩ := d.lift (B := A) u (RingHom.id _) y h
  exact ⟨liftPD f, liftPD_continuous f, fun i => (liftPD_apply_of _ _).trans (hf i)⟩

theorem over {B : Sm} {T : DividedPowerRing.{0}} (u : Aug T B.obj) (k : A.obj →+* B.obj)
    (f : d.D ⟶ pdCompletion T) (h : ∀ i, u.π (f (d.x i)) = k (v i)) (z : d.D) :
    u.π (f z) = k (d.aug.p z) := by
  let g : d.D ⟶ botDPRing B.obj := DPMorphism.mk'
    (kills (E := botDPRing B.obj) (u.π.comp f.toRingHom)
      (fun _ hx => (u.kernel _).mpr (f.ideal_comp (Ideal.mem_map_of_mem _ hx))))
  let l : d.D ⟶ botDPRing B.obj := DPMorphism.mk'
    (kills (E := botDPRing B.obj) (k.comp d.aug.p)
      (fun _ hx => (congrArg k (RingHom.mem_ker.mp (d.aug.ker.ge hx))).trans (map_zero _)))
  exact ConcreteCategory.congr_hom
    (d.uniq g l (fun i => (h i).trans (congrArg k (d.val i).symm))) z

end Slots

variable (P : Presented) (n : ℕ)

@[expose] def label (i : Fin (n+1) × Fin P.list.val.card) : P.ring.obj :=
  (P.list.val.equivFin.symm i.2).val

local notation "D" => stageRing P.ring P.list n

/-- The ordinary polynomial presentation satisfies the substitution property. -/
@[expose] def original (p : Aug D P.ring.obj)
    (hp : ∀ j i, p.p (stageVariable P.ring P.list j i) = (P.list.val.equivFin.symm i).val) :
    Slots P.ring (label P n) where
  «D» := D
  aug := p
  x i := stageVariable P.ring P.list i.1 i.2
  val i := hp _ _
  uniq f g h := stageRing_ext P.ring P.list f g (fun j i => h (j,i))
  lift := by
    intro B T u k y h
    have : Algebra.Smooth ℤ B.obj := B.property
    obtain ⟨s,hs⟩ := u.section_exists
    let g : D ⟶ pdCompletion T := DPMorphism.mk'
      (kills (s.comp (k.comp p.p)) (fun x hx => by
        rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.mem_ker.mp (p.ker.ge hx),
          map_zero, map_zero]))
    obtain ⟨f,hf⟩ := PDPrism.substitute_variables ((stage P.ring P.list).blocks n) g
      (fun i => y (finProdFinEquiv.symm i)) (by
        intro i
        obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective i
        rw [Equiv.symm_apply_apply]
        apply (u.kernel _).mp
        rw [map_sub,h,sub_eq_zero]
        exact ((hs _).trans (congrArg k (hp j l))).symm)
    refine ⟨f, fun i => (hf (finProdFinEquiv i)).trans ?_⟩
    rw [Equiv.symm_apply_apply]

end

namespace Slots
section
variable {A B : Sm} [Algebra A.obj B.obj] {I : Type} {v : I → A.obj}
  (d : Slots A v) (z : d.D) [IsLocalization.Away (d.aug.p z) B.obj]

def localizedAug : Aug (atDen d.D z) B.obj := by
  let f := IsLocalization.Away.map (Localization.Away z) B.obj d.aug.p z
  obtain ⟨hs,hk⟩ := localQuot d.aug.p d.aug.onto z f
    (fun x => IsLocalization.map_eq _ x)
  exact ⟨f,hs,hk.trans (congrArg (Ideal.map _) d.aug.ker)⟩

theorem localizedAug_apply (x : d.D) :
    (d.localizedAug (B := B) z).p (numerator d.D z x) = algebraMap A.obj B.obj (d.aug.p x) :=
  IsLocalization.map_eq (M := .powers z) (T := .powers (d.aug.p z)) (S := Localization.Away z) (by rintro _ ⟨n,rfl⟩; exact ⟨n,(map_pow _ _ _).symm⟩) x

theorem localLift {C : Sm} {T : DividedPowerRing.{0}} (u : Aug T C.obj)
    (k : B.obj →+* C.obj) (y : I → pdCompletion T)
    (h : ∀ i, u.π (y i) = k (algebraMap A.obj B.obj (v i))) :
    ∃ f : atDen d.D z ⟶ pdCompletion T, ∀ i, f (numerator d.D z (d.x i)) = y i := by
  let l := k.comp (algebraMap A.obj B.obj)
  obtain ⟨f,hf⟩ := d.lift (B := C) u l y h
  have hz : IsUnit (f.toRingHom z) := by
    apply u.unit
    rw [show u.π (f.toRingHom z) = _ from d.over (B := C) u l f
      (fun i => (congrArg u.π (hf i)).trans (h i)) z]
    exact (IsLocalization.Away.algebraMap_isUnit (S := B.obj) (d.aug.p z)).map k
  let g := IsLocalization.Away.lift (S := Localization.Away z) z hz
  have hg : (atDen d.D z).dividedPowers.IsDPMorphism (pdCompletion T).dividedPowers g := by
    apply (d.D.dividedPowers.isDPMorphism_mapOfIsLocalization_iff
      (.powers z) (Localization.Away z) _ g).mpr
    rw [show g.comp (algebraMap _ _) = _ from IsLocalization.Away.lift_comp z hz]
    exact f.isDPMorphism
  exact ⟨DPMorphism.mk' hg, fun i => (IsLocalization.Away.lift_eq (S := Localization.Away z) z hz _).trans (hf i)⟩

/-- Localizing the residue and the PD algebra preserves the lifting and
uniqueness properties, with the original (possibly repeated) labels. -/
@[expose] def onOpen : Slots B (fun i => algebraMap A.obj B.obj (v i)) where
  D := atDen d.D z
  aug := d.localizedAug z
  x i := numerator d.D z (d.x i)
  val i := (d.localizedAug_apply z _).trans (congrArg (algebraMap A.obj B.obj) (d.val i))
  uniq f g h := by
    have he := d.uniq (numerator d.D z ≫ f) (numerator d.D z ≫ g) h
    have hh : f.toRingHom = g.toRingHom := by
      apply IsLocalization.ringHom_ext (S := Localization.Away z) (.powers z)
      exact RingHom.ext (fun x => ConcreteCategory.congr_hom he x)
    exact ConcreteCategory.hom_ext _ _ (RingHom.congr_fun hh)
  lift := fun {C T} u => d.localLift (C := C) z u

end
end Slots
end Masullo.Complete.Crystals.EtaleDescent.OpenNerve
