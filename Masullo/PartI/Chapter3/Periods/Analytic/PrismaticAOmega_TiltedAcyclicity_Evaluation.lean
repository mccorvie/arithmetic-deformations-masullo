module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Sections
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Separated
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Transfer

/-!
# Sections of the sheaf of integral functions modulo p

Paper: Complete, Theorem I.3.5.3.1, p. 102, via BMS, Lemma 5.6. Integral
functions modulo p embed in the sheaf modulo p, the cokernel is killed by
nonunits if the coverings are almost exact modulo p, and then p-th powers of
sections come from integral functions.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti Stacks.CechSite
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Action

variable {D : Type 1} [Category.{0} D]

/-- The underlying additive presheaf of a presheaf of rings. -/
@[expose] def additivePresheaf (G : Dᵒᵖ ⥤ CommRingCat.{1}) : Dᵒᵖ ⥤ AddCommGrpCat.{1} :=
  G ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

/-- A map of presheaves of rings, on underlying additive presheaves. -/
@[expose] def additiveMap {G H : Dᵒᵖ ⥤ CommRingCat.{1}} (f : G ⟶ H) :
    additivePresheaf G ⟶ additivePresheaf H :=
  Functor.whiskerRight f (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)

variable {R : Type} [CommRing R]

/-- Multiplication by a constant scalar on a presheaf of rings. -/
@[expose] def presheafAction {G : Dᵒᵖ ⥤ CommRingCat.{1}}
    (a : (Functor.const Dᵒᵖ).obj (CommRingCat.of (ULift.{1} R)) ⟶ G) (x : R) :
    additivePresheaf G ⟶ additivePresheaf G where
  app U := AddCommGrpCat.ofHom (AddMonoidHom.mulLeft ((a.app U).hom (ULift.up x)))
  naturality := by
    intro U V f
    apply ConcreteCategory.hom_ext
    intro y
    change G.obj U at y
    have h := a.naturality f
    erw [Functor.const_obj_map, Category.id_comp] at h
    change (a.app V).hom (ULift.up x) * (G.map f).hom y =
      (G.map f).hom ((a.app U).hom (ULift.up x) * y)
    rw [map_mul]
    exact congrArg (· * (G.map f).hom y) (ConcreteCategory.congr_hom h (ULift.up x))

theorem presheafAction_map {G H : Dᵒᵖ ⥤ CommRingCat.{1}} (f : G ⟶ H)
    (a : (Functor.const Dᵒᵖ).obj (CommRingCat.of (ULift.{1} R)) ⟶ G) (x : R) :
    presheafAction a x ≫ additiveMap f = additiveMap f ≫ presheafAction (a ≫ f) x := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro y
  exact map_mul (f.app U).hom ((a.app U).hom (ULift.up x)) y

theorem presheafAction_mul {G : Dᵒᵖ ⥤ CommRingCat.{1}}
    (a : (Functor.const Dᵒᵖ).obj (CommRingCat.of (ULift.{1} R)) ⟶ G) (x y : R) :
    presheafAction a (x * y) = presheafAction a y ≫ presheafAction a x := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro z
  change G.obj U at z
  change (a.app U).hom (ULift.up x * ULift.up y) * z =
    (a.app U).hom (ULift.up x) * ((a.app U).hom (ULift.up y) * z)
  rw [map_mul, mul_assoc]

end Action

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0})

local notation "D" => ObjectProperty.FullSubcategory (objects S)

/-- Divisibility by a constant can be tested on coverings. -/
@[expose] def Testable (a : Γ.obj (op (⊤_ C))) : Prop :=
  ∀ ⦃U : ObjectProperty.FullSubcategory (objects S)⦄ ⦃R : Sieve U⦄, R ∈ ProEtaleSite S U →
    ∀ f : (integralPresheaf S Γ).obj (op U),
      (∀ ⦃V⦄ (g : V ⟶ U), R g → constantAt S Γ V a ∣ (integralPresheaf S Γ).map g.op f) →
        constantAt S Γ U a ∣ f

/-- Integral functions modulo p embed in the sheaf modulo p. -/
theorem toMod_injective (p : ℕ) [Fact p.Prime] (h : Testable S Γ (p : Γ.obj (op (⊤_ C))))
    (X : (ObjectProperty.FullSubcategory (objects S))ᵒᵖ) :
    Function.Injective ((toMod S Γ p).app X) := by
  intro x y he
  obtain ⟨x, rfl⟩ := modClass_surjective S Γ p X x
  obtain ⟨y, rfl⟩ := modClass_surjective S Γ p X y
  obtain ⟨R, hR, hl⟩ := toMod_kernel S Γ p (U := X.unop) _ _ he
  rw [modClass_eq]
  have ht := h hR (x - y) (by
    intro V g hg
    have := hl g hg
    rw [map_natCast, map_sub]
    exact (modClass_eq S Γ p).mp
      ((modClass_map S Γ p g.op x).symm.trans (this.trans (modClass_map S Γ p g.op y))))
  rwa [map_natCast] at ht

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

local notation "O" => 𝒪[Cyclo.C c]

/-- The scalar map is given by constant functions. -/
theorem integralBase_constant (X : (ObjectProperty.FullSubcategory (objects S))ᵒᵖ)
    (x : 𝒪[c.C]) :
    ((integralBase S Γ c b).app X).hom x = constantAt S Γ X.unop (b x) := by
  rw [integralBase_app]
  rfl

/-- Scalars on the presheaf of integral functions modulo p. -/
@[expose] def residueScalars :
    (Functor.const (ObjectProperty.FullSubcategory (objects S))ᵒᵖ).obj
      (CommRingCat.of (ULift.{1} 𝒪[c.C])) ⟶ modPresheaf S Γ p.val where
  app X := CommRingCat.ofHom ((modClass S Γ p.val X).comp
    (((integralBase S Γ c b).app X).hom.comp ULift.ringEquiv.toRingHom))
  naturality := by
    intro X Y f
    erw [Functor.const_obj_map, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change modClass S Γ p.val Y (((integralBase S Γ c b).app Y).hom x.down) =
      (modPresheaf S Γ p.val).map f
          (modClass S Γ p.val X (((integralBase S Γ c b).app X).hom x.down))
    rw [modClass_map, integralBase_constant, integralBase_constant]
    exact congrArg (modClass S Γ p.val Y) (constantAt_map_apply S Γ f.unop (b x.down)).symm

/-- A covering family is exact modulo p up to a scalar. -/
@[expose] def ModExact {U : ObjectProperty.FullSubcategory (objects S)}
    (E : PreZeroHypercover.{1} U)
    [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun j ↦ Over.mk (E.f (i j)))]
    (x : 𝒪[c.C]) : Prop :=
  CechKills E (presheafAction (residueScalars S Γ c b) x) ∧
  ∀ s : (cechComplex E (additivePresheaf (modPresheaf S Γ p.val))).X 0,
    (cechComplex E (additivePresheaf (modPresheaf S Γ p.val))).d 0 1 s = 0 →
      ∃ r : (additivePresheaf (modPresheaf S Γ p.val)).obj (op U),
        restrictCochain E (additivePresheaf (modPresheaf S Γ p.val)) r =
          cochainMap E (presheafAction (residueScalars S Γ c b) x) 0 s

/-- Almost surjectivity onto the sections of the sheaf modulo p. -/
@[expose] def AlmostLifts (U : ObjectProperty.FullSubcategory (objects S)) : Prop :=
  ∀ x : 𝒪[c.C], ¬ IsUnit x → ∀ y : (modSheaf S Γ p.val).obj.obj (op U),
    ∃ r : (modPresheaf S Γ p.val).obj (op U), (toMod S Γ p.val).app (op U) r =
      (toMod S Γ p.val).app (op U) ((residueScalars S Γ c b).app (op U) (ULift.up x)) * y

/-- With almost surjectivity, p-th powers of sections come from integral functions. -/
theorem power_lifts (h : Testable S Γ (p.val : Γ.obj (op (⊤_ C)))) {m : 𝒪[c.C]}
    (hm : m ^ 2 = (p.val : 𝒪[c.C])) (hu : ¬ IsUnit m) (ht : Testable S Γ (b m))
    (hr : ∀ i, (p.val : Γ.obj i) ∈ (Γ.obj i)⁰)
    {U : ObjectProperty.FullSubcategory (objects S)} (ha : AlmostLifts S Γ c b U)
    (y : (modSheaf S Γ p.val).obj.obj (op U)) :
    ∃ x, (toMod S Γ p.val).app (op U) x = y ^ p.val := by
  obtain ⟨r, hy⟩ := ha m hu y
  obtain ⟨r, rfl⟩ := modClass_surjective S Γ p.val (op U) r
  obtain ⟨R, hR, hl⟩ := toMod_local S Γ p.val y
  have hc (V : ObjectProperty.FullSubcategory (objects S)) :
      constantAt S Γ V (b m) ^ 2 = (p.val : (integralPresheaf S Γ).obj (op V)) := by
    rw [← map_pow, ← map_pow, hm, map_natCast, map_natCast]
  have hd {V : ObjectProperty.FullSubcategory (objects S)} (g : V ⟶ U)
      (t : (integralPresheaf S Γ).obj (op V))
      (e : (toMod S Γ p.val).app (op V) (modClass S Γ p.val (op V) t) =
        (modSheaf S Γ p.val).obj.map g.op y) :
      (p.val : (integralPresheaf S Γ).obj (op V)) ∣
        constantAt S Γ V (b m) * t - (integralPresheaf S Γ).map g.op r := by
    rw [← modClass_eq]
    apply toMod_injective S Γ p.val h (op V)
    rw [map_mul, map_mul, e, ← modClass_map, ← toMod_natural, hy, map_mul, toMod_natural]
    refine congrArg (fun z => (toMod S Γ p.val).app (op V) z * _) ?_
    change _ = (modPresheaf S Γ p.val).map g.op
      (modClass S Γ p.val (op U) (((integralBase S Γ c b).app (op U)).hom m))
    rw [modClass_map, integralBase_constant]
    exact congrArg (modClass S Γ p.val (op V)) (constantAt_map_apply S Γ g (b m)).symm
  obtain ⟨s, rfl⟩ := ht hR r (by
    intro V g hg
    obtain ⟨t, e⟩ := hl g hg
    have h1 : constantAt S Γ V (b m) ∣ (p.val : (integralPresheaf S Γ).obj (op V)) :=
      ⟨constantAt S Γ V (b m), by rw [← hc V, sq]⟩
    exact (dvd_sub_right ⟨t, rfl⟩).mp (h1.trans (hd g t e)))
  refine ⟨modClass S Γ p.val (op U) (s ^ p.val), ring_separated (modSheaf S Γ p.val) hR ?_⟩
  intro V g hg
  obtain ⟨t, e⟩ := hl g hg
  have hk := hd g t e
  rw [map_mul, constantAt_map_apply] at hk
  have hreg : constantAt S Γ V (b m) ∈ ((integralPresheaf S Γ).obj (op V))⁰ := by
    have hq := integral_regular S Γ p.val hr (op V)
    rw [← hc V, sq] at hq
    exact (mul_mem_nonZeroDivisors.mp hq).1
  have hf := pow_congruent hp.out (hc V) hreg hk
  rw [toMod_natural, modClass_map, map_pow ((modSheaf S Γ p.val).obj.map g.op).hom, ← e,
    ← map_pow, ← map_pow, map_pow ((integralPresheaf S Γ).map g.op).hom]
  exact congrArg _ ((modClass_eq S Γ p.val).mpr hf).symm

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
