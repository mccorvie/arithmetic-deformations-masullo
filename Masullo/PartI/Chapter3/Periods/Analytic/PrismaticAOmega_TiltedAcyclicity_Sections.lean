module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityAdmissible
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Frobenius

/-!
# Coefficients of sections of the tilted structure sheaf

Paper: Complete, Theorem I.3.5.3.1, p. 102, via BMS, Definition 5.4(v) and
Lemma 5.6. The sections of the inverse Frobenius limit are determined by
their coefficients, and the coefficients of the tilt of a section ring give
such sections.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section General

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) (p : ℕ) [hp : Fact p.Prime]

local notation "D" => ObjectProperty.FullSubcategory (objects S)

/-- The presheaf of integral functions modulo p, before sheafification. -/
@[expose] def modPresheaf : Dᵒᵖ ⥤ CommRingCat.{1} :=
  (integralPresheaf S Γ ⋙ reduction p) ⋙ liftRing

/-- The sheaf of integral functions modulo p. -/
@[expose] def modSheaf : Sheaf (ProEtaleSite S) CommRingCat.{1} :=
  (onSections S Γ).obj (reduction p)

/-- The canonical map to the sheaf of integral functions modulo p. -/
@[expose] def toMod : modPresheaf S Γ p ⟶ (modSheaf S Γ p).obj :=
  toSheafify (ProEtaleSite S) (modPresheaf S Γ p)

/-- The class modulo p of an integral function. -/
@[expose] def modClass (X : Dᵒᵖ) :
    (integralPresheaf S Γ).obj X →+* (modPresheaf S Γ p).obj X :=
  ULift.ringEquiv.symm.toRingHom.comp
      (Ideal.Quotient.mk (Ideal.span {(p : (integralPresheaf S Γ).obj X)}))

theorem modClass_surjective (X : Dᵒᵖ) : Function.Surjective (modClass S Γ p X) := by
  rintro ⟨x⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨y, rfl⟩

theorem modClass_eq {X : Dᵒᵖ} {x y : (integralPresheaf S Γ).obj X} :
    modClass S Γ p X x = modClass S Γ p X y ↔ (p : (integralPresheaf S Γ).obj X) ∣ x - y := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  exact ⟨fun h => congrArg ULift.down h, fun h => congrArg ULift.up h⟩

theorem modClass_map {X Y : Dᵒᵖ} (f : X ⟶ Y) (x : (integralPresheaf S Γ).obj X) :
    (modPresheaf S Γ p).map f (modClass S Γ p X x) =
      modClass S Γ p Y ((integralPresheaf S Γ).map f x) :=
  congrArg ULift.up (ModP.map_mk p ((integralPresheaf S Γ).map f).hom x)

theorem toMod_natural {X Y : Dᵒᵖ} (f : X ⟶ Y) (x : (modPresheaf S Γ p).obj X) :
    (modSheaf S Γ p).obj.map f ((toMod S Γ p).app X x) =
      (toMod S Γ p).app Y ((modPresheaf S Γ p).map f x) :=
  (ConcreteCategory.congr_hom ((toMod S Γ p).naturality f) x).symm

/-- Sections of a sheaf of rings which agree on a covering are equal. -/
theorem ring_separated {B : Type 1} [Category.{0} B] {J : GrothendieckTopology B}
    (F : Sheaf J CommRingCat.{1}) {U : B} {R : Sieve U} (hR : R ∈ J U)
    {x y : F.obj.obj (op U)} (h : ∀ ⦃V⦄ (f : V ⟶ U), R f → F.obj.map f.op x = F.obj.map f.op y) :
    x = y := by
  have hs := (isSheaf_iff_isSheaf_of_type _ _).mp
    ((Presheaf.isSheaf_iff_isSheaf_forget J _ (forget CommRingCat)).mp F.property)
  exact (hs.isSeparated _ hR).ext h

/-- Sections of the sheaf modulo p come locally from integral functions. -/
theorem toMod_local {U : D} (y : (modSheaf S Γ p).obj.obj (op U)) :
    ∃ R ∈ ProEtaleSite S U, ∀ ⦃V⦄ (f : V ⟶ U), R f → ∃ x : (integralPresheaf S Γ).obj (op V),
      (toMod S Γ p).app (op V) (modClass S Γ p (op V) x) = (modSheaf S Γ p).obj.map f.op y := by
  have : Presheaf.IsLocallySurjective (ProEtaleSite S) (toMod S Γ p) :=
    Presheaf.isLocallySurjective_toSheafify' _ _
  refine ⟨_, Presheaf.imageSieve_mem _ (toMod S Γ p) y, ?_⟩
  rintro V f ⟨x, hx⟩
  obtain ⟨z, rfl⟩ := modClass_surjective S Γ p (op V) x
  exact ⟨z, hx⟩

/-- The kernel of the map to the sheaf modulo p consists of locally trivial classes. -/
theorem toMod_kernel {U : D} (x y : (modPresheaf S Γ p).obj (op U))
    (h : (toMod S Γ p).app (op U) x = (toMod S Γ p).app (op U) y) :
    ∃ R ∈ ProEtaleSite S U, ∀ ⦃V⦄ (f : V ⟶ U), R f →
      (modPresheaf S Γ p).map f.op x = (modPresheaf S Γ p).map f.op y := by
  have : Presheaf.IsLocallyInjective (ProEtaleSite S) (toMod S Γ p) :=
    Presheaf.isLocallyInjective_toSheafify' _ _
  exact ⟨_, Presheaf.equalizerSieve_mem _ (toMod S Γ p) x y h, fun V f hf => hf⟩

/-- The nth coefficient of a section of the tilted sheaf. -/
@[expose] def coefficient (n : ℕ) (X : Dᵒᵖ) :
    (tiltedSheaf S Γ p).obj.obj X →+* (modSheaf S Γ p).obj.obj X :=
  ((limit.π (tiltTower S Γ p) (op n)).hom.app X).hom

/-- Sections of the tilted sheaf are determined by their coefficients. -/
theorem coefficient_ext {X : Dᵒᵖ} {x y : (tiltedSheaf S Γ p).obj.obj X}
    (h : ∀ n, coefficient S Γ p n X x = coefficient S Γ p n X y) : x = y := by
  apply Concrete.isLimit_ext _ (isLimitOfPreserves
    (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj X)
    (limit.isLimit (tiltTower S Γ p)))
  rintro ⟨n⟩
  exact h n

theorem coefficient_map {X Y : Dᵒᵖ} (f : X ⟶ Y) (n : ℕ) (x : (tiltedSheaf S Γ p).obj.obj X) :
    (modSheaf S Γ p).obj.map f (coefficient S Γ p n X x) =
      coefficient S Γ p n Y ((tiltedSheaf S Γ p).obj.map f x) :=
  (ConcreteCategory.congr_hom ((limit.π (tiltTower S Γ p) (op n)).hom.naturality f) x).symm

end General

section Tower

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {p : Nat.Primes} [hp : Fact p.val.Prime]
  (c : Cyclo p) (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

local notation "D" => ObjectProperty.FullSubcategory (objects S)

private def frob : modSheaf S Γ p.val ⟶ modSheaf S Γ p.val :=
  (onSections S Γ).map (specialFrob p.val)

include c b in
private theorem frob_apply (X : Dᵒᵖ) (y : (modSheaf S Γ p.val).obj.obj X) :
    (frob S Γ).hom.app X y = y ^ p.val :=
  transition_pow S Γ c b X y

include c b in
theorem coefficient_succ (n : ℕ) (X : Dᵒᵖ) (x : (tiltedSheaf S Γ p.val).obj.obj X) :
    coefficient S Γ p.val (n + 1) X x ^ p.val = coefficient S Γ p.val n X x := by
  rw [← frob_apply S Γ c b]
  have e := limit.w (tiltTower S Γ p.val) (homOfLE n.le_succ).op
  rw [tiltTower, Functor.ofOpSequence_map_homOfLE_succ] at e
  exact ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app X) e) x

section Evaluation

variable (X : (ObjectProperty.FullSubcategory (objects S))ᵒᵖ)
  {B : Type} [CommRing B] [Fact (¬IsUnit (p.val : B))]
  (e : ModP B p.val ≃+* ModP ((integralPresheaf S Γ).obj X) p.val)

/-- The class of a residue in the sheaf modulo p. -/
@[expose] def residueMap : ModP B p.val →+* (modSheaf S Γ p.val).obj.obj X :=
  ((toMod S Γ p.val).app X).hom.comp (ULift.ringEquiv.symm.toRingHom.comp e.toRingHom)

private def residueCone : Cone (tiltTower S Γ p.val ⋙
    (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj X)) where
  pt := CommRingCat.of (ULift.{1} (PreTilt B p.val))
  π := NatTrans.ofOpSequence (G := tiltTower S Γ p.val ⋙
      (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj X))
    (fun n => CommRingCat.ofHom
      ((residueMap S Γ X e).comp ((PreTilt.coeff n).comp ULift.ringEquiv.toRingHom)))
    (by
      intro n
      simp only [Functor.const_obj_map, Functor.comp_map, tiltTower,
        Functor.ofOpSequence_map_homOfLE_succ]
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      have h := frob_apply S Γ c b X (residueMap S Γ X e (PreTilt.coeff (n+1) x.down))
      rw [← map_pow, PreTilt.coeff_pow_p] at h
      exact h.symm)

/-- The section of the tilted sheaf with prescribed coefficients. -/
def sectionOfTilt : PreTilt B p.val →+* (tiltedSheaf S Γ p.val).obj.obj X :=
  ((isLimitOfPreserves
      (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj X)
      (limit.isLimit (tiltTower S Γ p.val))).lift
    (residueCone S Γ c b X e)).hom.comp ULift.ringEquiv.symm.toRingHom

theorem coefficient_sectionOfTilt (x : PreTilt B p.val) (n : ℕ) :
    coefficient S Γ p.val n X (sectionOfTilt S Γ c b X e x) =
      residueMap S Γ X e (PreTilt.coeff n x) :=
  ConcreteCategory.congr_hom ((isLimitOfPreserves
      (sheafToPresheaf (ProEtaleSite S) CommRingCat.{1} ⋙ (evaluation _ _).obj X)
      (limit.isLimit (tiltTower S Γ p.val))).fac (residueCone S Γ c b X e) (op n)) (ULift.up x)

/-- The tilt of a section ring is the ring of sections of the tilted sheaf
if classes modulo p inject into the sheaf and p-th powers of sections modulo p
come from integral functions. -/
theorem sectionOfTilt_bijective
    (hi : Function.Injective ((toMod S Γ p.val).app X))
    (hf : ∀ y : (modSheaf S Γ p.val).obj.obj X, ∃ x, (toMod S Γ p.val).app X x = y ^ p.val) :
    Function.Bijective (sectionOfTilt S Γ c b X e) := by
  have hr : Function.Injective (residueMap S Γ X e) := by
    intro x y h
    exact e.injective (congrArg ULift.down (hi h))
  constructor
  · intro x y h
    apply PreTilt.ext
    intro n
    apply hr
    rw [← coefficient_sectionOfTilt, ← coefficient_sectionOfTilt, h]
  · intro y
    have hl (n : ℕ) : ∃ x, residueMap S Γ X e x = coefficient S Γ p.val n X y := by
      obtain ⟨x, hx⟩ := hf (coefficient S Γ p.val (n+1) X y)
      rw [coefficient_succ S Γ c b] at hx
      exact ⟨e.symm x.down, (congrArg (fun t => (toMod S Γ p.val).app X (ULift.up t))
        (e.apply_symm_apply x.down)).trans hx⟩
    choose a ha using hl
    have hpw (n : ℕ) : a (n+1) ^ p.val = a n := by
      apply hr
      rw [map_pow, ha, coefficient_succ S Γ c b, ha]
    let z : PreTilt B p.val := ⟨a, hpw⟩
    exact ⟨z, coefficient_ext S Γ p.val fun n =>
        (coefficient_sectionOfTilt S Γ c b X e z n).trans (ha n)⟩

end Evaluation

end Tower

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
