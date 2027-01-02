module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Evaluation
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Lifts_Imports

/-!
# The tilted sheaf on perfectoid objects of the pro-étale site

Paper: Complete, Theorem I.3.5.3.1, p. 102, via BMS, Lemma 5.6. Sections modulo
p lift after multiplication by a nonunit, by descent along coverings which are
almost exact modulo p. The Čech cohomology of the tilted sheaf along such
coverings is killed by nonunits.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti Stacks.CechSite
open TauCeti.Perfectoid
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

local notation "D" => ObjectProperty.FullSubcategory (objects S)
local notation "O" => 𝒪[Cyclo.C c]
local notation "T" => PreTilt O p.val

section Descent

include c in
/-- A nonunit of the integers of the field is a product of two nonunits. -/
theorem integer_nonunit_factors {x : 𝒪[c.C]} (hx : ¬ IsUnit x) :
    ∃ y : 𝒪[c.C], ¬ IsUnit y ∧ x = y * y := by
  have : IsAbsolutelyIntegrallyClosed O := .of_isIntegrallyClosed_of_isAlgClosed c.C
  obtain ⟨y, hy⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq x (n := 2) two_pos
  exact ⟨y, fun h => hx (hy ▸ h.pow 2), by rw [← hy, sq]⟩

private theorem abstract_step {B : Type 1} [Category.{0} B] {J : GrothendieckTopology B} {U : B}
    (E : PreZeroHypercover.{1} U)
    [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun j ↦ Over.mk (E.f (i j)))]
    (hE : E.sieve₀ ∈ J U) {P : Bᵒᵖ ⥤ AddCommGrpCat.{1}} {G : Sheaf J AddCommGrpCat.{1}}
    (τ : P ⟶ G.obj) (hi : ∀ V, Function.Injective (τ.app V)) (x : P ⟶ P) (y : G.obj ⟶ G.obj)
    (hx : x ≫ τ = τ ≫ y)
    (h : ∀ s : (cechComplex E P).X 0, (cechComplex E P).d 0 1 s = 0 →
      ∃ r : P.obj (op U), restrictCochain E P r = cochainMap E x 0 s)
    (u : G.obj.obj (op U))
    (hz : ∀ i, ∃ r : P.obj (op (E.X i)), τ.app _ r = G.obj.map (E.f i).op u) :
    ∃ r : P.obj (op U), τ.app _ r = y.app _ u := by
  choose r hr using hz
  have hs : cochainMap E τ 0 (familyToCochain E P r) = restrictCochain E G.obj u :=
    (familyToCochain_natural E τ r).trans (congrArg _ (funext hr))
  obtain ⟨t, ht⟩ := h (familyToCochain E P r) (by
    apply cochainMap_injective E τ hi 1
    rw [← cochainMap_d, hs, restrictCochain_d, map_zero])
  refine ⟨t, restrictCochain_injective E hE G ?_⟩
  rw [← restrictCochain_natural, ht, ← restrictCochain_natural, ← hs, ← cochainMap_comp,
    ← cochainMap_comp, hx]

private theorem lifts_step (hi : ∀ X, Function.Injective ((toMod S Γ p.val).app X))
    {U : ObjectProperty.FullSubcategory (objects S)} (E : PreZeroHypercover.{1} U)
    [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun j ↦ Over.mk (E.f (i j)))]
    (hE : E.sieve₀ ∈ ProEtaleSite S U) {x y : 𝒪[c.C]} (h : ModExact S Γ c b E x)
    (z : (additiveSheaf (modSheaf S Γ p.val)).obj.obj (op U))
    (hz : ∀ i, ∃ r : (additivePresheaf (modPresheaf S Γ p.val)).obj (op (E.X i)),
      (additiveMap (toMod S Γ p.val)).app _ r = (additiveSheaf (modSheaf S Γ p.val)).obj.map
        (E.f i).op ((presheafAction (residueScalars S Γ c b ≫ toMod S Γ p.val) y).app _ z)) :
    ∃ r : (additivePresheaf (modPresheaf S Γ p.val)).obj (op U),
      (additiveMap (toMod S Γ p.val)).app _ r =
        (presheafAction (residueScalars S Γ c b ≫ toMod S Γ p.val) x).app _
          ((presheafAction (residueScalars S Γ c b ≫ toMod S Γ p.val) y).app _ z) := by
  exact abstract_step E hE (additiveMap (toMod S Γ p.val))
    (G := additiveSheaf (modSheaf S Γ p.val)) (fun V => hi V) _
    (presheafAction (residueScalars S Γ c b ≫ toMod S Γ p.val) x)
    (presheafAction_map _ _ x) h.2 _ hz

/-- Almost surjectivity onto sections modulo p, by induction along successive coverings
which are exact modulo p up to nonunits. -/
theorem almostLifts_of_reached {B : Set (ObjectProperty.FullSubcategory (objects S))}
    {P : ∀ U, Set (CartanCover (ProEtaleSite S) B U)}
    (hi : ∀ X, Function.Injective ((toMod S Γ p.val).app X))
    (hP : ∀ U ∈ B, ∀ E ∈ P U, ∀ x : 𝒪[c.C], ¬ IsUnit x → ModExact S Γ c b E.family x)
    {U : ObjectProperty.FullSubcategory (objects S)} {R : Sieve U} (hR : Reached P U R)
    (hU : U ∈ B) (z : (modSheaf S Γ p.val).obj.obj (op U))
    (hz : ∀ ⦃V⦄ (g : V ⟶ U), R g → ∃ r : (integralPresheaf S Γ).obj (op V),
      (toMod S Γ p.val).app (op V) (modClass S Γ p.val (op V) r) =
        (modSheaf S Γ p.val).obj.map g.op z)
    (x : 𝒪[c.C]) (hx : ¬ IsUnit x) :
    ∃ r : (modPresheaf S Γ p.val).obj (op U), (toMod S Γ p.val).app (op U) r =
      (toMod S Γ p.val).app (op U) ((residueScalars S Γ c b).app (op U) (ULift.up x)) * z := by
  induction hR generalizing x with
  | top U =>
    obtain ⟨r, hr⟩ := hz (𝟙 U) trivial
    refine ⟨(residueScalars S Γ c b).app (op U) (ULift.up x) * modClass S Γ p.val (op U) r, ?_⟩
    rw [map_mul, hr]
    exact congrArg _ (ConcreteCategory.congr_hom ((modSheaf S Γ p.val).obj.map_id (op U)) z)
  | @step U R E hE hr ih =>
    obtain ⟨y, hy, rfl⟩ := integer_nonunit_factors c hx
    obtain ⟨r, hr⟩ := lifts_step S Γ c b hi E.family E.covers (hP U hU E hE y hy) (y := y) z
      (fun i => by
        obtain ⟨r, hr⟩ := ih i (E.member i) ((modSheaf S Γ p.val).obj.map (E.family.f i).op z) (by
          intro V g hg
          obtain ⟨r, hr⟩ := hz (g ≫ E.family.f i) hg
          exact ⟨r, hr.trans (ConcreteCategory.congr_hom
            ((modSheaf S Γ p.val).obj.map_comp _ _) z)⟩) y hy
        exact ⟨r, hr.trans (ConcreteCategory.congr_hom ((presheafAction
          (residueScalars S Γ c b ≫ toMod S Γ p.val) y).naturality (E.family.f i).op) z)⟩)
    refine ⟨r, hr.trans ?_⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (presheafAction_mul
      (residueScalars S Γ c b ≫ toMod S Γ p.val) y y) (op U)) z).symm

/-- Almost surjectivity onto sections modulo p on all objects of the collection. -/
theorem almostLifts {B : Set (ObjectProperty.FullSubcategory (objects S))}
    {P : ∀ U, Set (CartanCover (ProEtaleSite S) B U)}
    (hi : ∀ X, Function.Injective ((toMod S Γ p.val).app X))
    (hP : ∀ U ∈ B, ∀ E ∈ P U, ∀ x : 𝒪[c.C], ¬ IsUnit x → ModExact S Γ c b E.family x)
    (hR : ∀ U ∈ B, ∀ R ∈ ProEtaleSite S U, Reached P U R)
    {U : ObjectProperty.FullSubcategory (objects S)} (hU : U ∈ B) : AlmostLifts S Γ c b U := by
  intro x hx y
  obtain ⟨R, h, hl⟩ := toMod_local S Γ p.val y
  exact almostLifts_of_reached S Γ c b hi hP (hR U hU R h) hU y hl x hx

end Descent

section Conditions

variable (X : (ObjectProperty.FullSubcategory (objects S))ᵒᵖ)

/-- The scalars in the completed ring of integral functions. -/
@[expose] def completedScalars : 𝒪[c.C] →+* (completedColimit S Γ p.val).obj X :=
  (algebraMap ((integralPresheaf S Γ).obj X)
    (AdicCompletion (Ideal.span {(p.val : (integralPresheaf S Γ).obj X)})
      ((integralPresheaf S Γ).obj X))).comp ((integralBase S Γ c b).app X).hom

section Model

variable {A : Type} [CommRing A] [hN : Fact (¬ IsUnit (p.val : A))]
  (E : ModP A p.val ≃+* ModP ((integralPresheaf S Γ).obj X) p.val) (f : 𝒪[c.C] →+* A)

/-- The map from the tilt of a model of the section ring sends scalars to scalars. -/
theorem sectionOfTilt_scalars
    (hE : ∀ u, E (Ideal.Quotient.mk _ (f u)) =
      Ideal.Quotient.mk _ (((integralBase S Γ c b).app X).hom u)) (z : PreTilt 𝒪[c.C] p.val) :
    sectionOfTilt S Γ c b X E (PreTilt.map p.val f z) =
      ((tiltBase S Γ c b).app X).hom (ULift.up z) := by
  apply coefficient_ext
  intro n
  rw [coefficient_sectionOfTilt, PreTilt.coeff_map]
  refine Eq.trans ?_ (tiltBase_proj S Γ c b X z n).symm
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n z)
  rw [← hu]
  exact congrArg (fun t => (toMod S Γ p.val).app X (ULift.up t))
    ((congrArg E (ModP.map_mk p.val f u)).trans ((hE u).trans (ModP.map_mk p.val _ u).symm))

private theorem mul_iterate {A : Type*} [CommRing A] (a x : A) (n : ℕ) :
    (fun y => a * y)^[n] x = a ^ n * x := by
  rw [mul_left_iterate]

private theorem model_conditions [hA : IsIntegralPerfectoid p.val A]
    (hE : ∀ u, E (Ideal.Quotient.mk _ (f u)) =
      Ideal.Quotient.mk _ (((integralBase S Γ c b).app X).hom u))
    (hq : ∀ i, (p.val : Γ.obj i) ∈ (Γ.obj i)⁰)
    (hi : Function.Injective ((toMod S Γ p.val).app X))
    (hf : ∀ y : (modSheaf S Γ p.val).obj.obj X, ∃ x, (toMod S Γ p.val).app X x = y ^ p.val)
    {β ε : PreTilt 𝒪[c.C] p.val} (ht : Associated (β * ε).untilt (p.val : 𝒪[c.C]))
    (he : β * ε ∣ ε ^ 2) :
    LiftConditions (additiveMap (limit.π (tiltTower S Γ p.val) (op 0)).hom)
      (additiveMap (toMod S Γ p.val)) (presheafAction (tiltBase S Γ c b) β)
      (presheafAction (tiltBase S Γ c b) ε) X := by
  let φ := sectionOfTilt S Γ c b X E
  have hφ : Function.Bijective φ := sectionOfTilt_bijective S Γ c b X E hi hf
  let σ := PreTilt.map p.val f
  let t (z : PreTilt 𝒪[c.C] p.val) : (tiltedSheaf S Γ p.val).obj.obj X :=
    ((tiltBase S Γ c b).app X).hom (ULift.up z)
  have tmul (x y) : t (x * y) = t x * t y :=
    map_mul ((tiltBase S Γ c b).app X).hom (ULift.up x) (ULift.up y)
  have hσ (z) : φ (σ z) = t z := sectionOfTilt_scalars S Γ c b X E f hE z
  have ha : Associated (σ (β * ε)).untilt (p.val : A) := by
    have := ht.map f
    rw [map_natCast] at this
    rwa [PreTilt.untilt_natural]
  have hc : IsAdicComplete (Ideal.span {σ ε}) (PreTilt A p.val) := by
    refine PreTilt.isAdicComplete_span_singleton_of_dvd_untilt_pow (n := 2) ?_
    rw [← map_pow, ← map_pow]
    exact ha.symm.dvd.trans (map_dvd PreTilt.untilt (map_dvd σ he))
  have hr : Function.Injective (residueMap S Γ X E) :=
    fun x y h => E.injective (congrArg ULift.down (hi h))
  have hit (w : (tiltedSheaf S Γ p.val).obj.obj X) (n : ℕ) :
      ((presheafAction (tiltBase S Γ c b) ε).app X)^[n] w = φ (σ ε) ^ n * w := by
    rw [hσ]
    exact mul_iterate _ w n
  refine ⟨hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨z, rfl⟩ := hφ.2 y
    exact ⟨ULift.up (E (PreTilt.coeff 0 z)), (coefficient_sectionOfTilt S Γ c b X E z 0).symm⟩
  · intro q
    obtain ⟨z, hz⟩ := IsIntegralPerfectoid.coeff_surjective (p := p.val) (A := A) 0
      (E.symm (ULift.down q))
    refine ⟨φ z, (coefficient_sectionOfTilt S Γ c b X E z 0).trans ?_⟩
    rw [hz]
    exact congrArg (fun t => (toMod S Γ p.val).app X (ULift.up t)) (E.apply_symm_apply _)
  · intro y hy
    obtain ⟨z, rfl⟩ := hφ.2 y
    have h0 : PreTilt.coeff 0 z = 0 := by
      apply hr
      rw [map_zero, ← coefficient_sectionOfTilt S Γ c b]
      exact hy
    obtain ⟨w, rfl⟩ := dvd_of_coeff_zero ha h0
    refine ⟨φ w, ?_⟩
    change φ (σ (β * ε) * w) = t β * (t ε * φ w)
    rw [map_mul, hσ, tmul, mul_assoc]
  · intro (y : (tiltedSheaf S Γ p.val).obj.obj X) hy
    have hne : β * ε ≠ 0 := by
      intro h
      rw [h, PreTilt.untilt_zero] at ht
      exact prime_integer_ne_zero c (ht.eq_zero_iff.mp rfl)
    refine (mem_nonZeroDivisors_iff_left.mp (tilted_regular S c Γ b hq (β * ε) hne X)) y ?_
    refine Eq.trans ?_ hy
    exact (congrArg (fun s : (tiltedSheaf S Γ p.val).obj.obj X => s * y) (tmul β ε)).trans
      (mul_assoc _ _ _)
  · intro w
    choose v hv using fun j => hφ.2 (w j)
    obtain ⟨s, hs⟩ := complete_sum (σ ε) v
    refine ⟨φ s, fun n => ?_⟩
    obtain ⟨t, ht⟩ := hs n
    refine ⟨φ t, ?_⟩
    refine (congrArg φ ht).trans ?_
    rw [map_add, map_sum, map_mul, map_pow]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) (hit _ n).symm
    rw [map_mul, map_pow, hv]
    exact (hit _ j).symm
  · intro y hy
    obtain ⟨z, rfl⟩ := hφ.2 y
    refine (congrArg φ (complete_separated (σ ε) z fun n => ?_)).trans (map_zero φ)
    obtain ⟨v, hv⟩ := hy n
    obtain ⟨v, rfl⟩ := hφ.2 v
    refine ⟨v, hφ.1 ?_⟩
    rw [map_mul, map_pow]
    exact hv.trans (hit _ n)

end Model

private theorem zero_conditions {B : Type 1} [Category.{0} B] {F Q G : Bᵒᵖ ⥤ AddCommGrpCat.{1}}
    (c : F ⟶ G) (i : Q ⟶ G) (b e : F ⟶ F) (V : Bᵒᵖ) (hi : Function.Injective (i.app V))
    (hF : Subsingleton (F.obj V)) (hQ : Subsingleton (Q.obj V)) : LiftConditions c i b e V := by
  refine ⟨hi, fun y => ⟨0, ?_⟩, fun q => ⟨0, ?_⟩, fun y _ => ⟨0, hF.elim _ _⟩,
    fun y _ => hF.elim _ _, fun w => ⟨0, fun n => ⟨0, hF.elim _ _⟩⟩, fun y _ => hF.elim _ _⟩
  · rw [hF.elim y 0, map_zero, map_zero]
  · rw [hQ.elim q 0, map_zero, map_zero]

private theorem zero_mod {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime]
    (h : Subsingleton (AdicCompletion (Ideal.span {(p : R)}) R)) :
    Subsingleton (ULift.{1} (ModP R p)) := by
  have : Subsingleton (ModP (AdicCompletion (Ideal.span {(p : R)}) R) p) :=
    Function.Surjective.subsingleton (Ideal.Quotient.mk_surjective
      (I := Ideal.span {(p : AdicCompletion (Ideal.span {(p : R)}) R)}))
  have := (completionMod p R).symm.injective.subsingleton
  infer_instance

/-- The conditions for successive approximation hold on perfectoid objects. -/
theorem tilted_conditions (hq : ∀ i, (p.val : Γ.obj i) ∈ (Γ.obj i)⁰)
    (hi : Function.Injective ((toMod S Γ p.val).app X))
    (hf : ∀ y : (modSheaf S Γ p.val).obj.obj X, ∃ x, (toMod S Γ p.val).app X x = y ^ p.val)
    (hA : IsIntegralPerfectoid p.val ((completedColimit S Γ p.val).obj X))
    {β ε : PreTilt 𝒪[c.C] p.val} (ht : Associated (β * ε).untilt (p.val : 𝒪[c.C]))
    (he : β * ε ∣ ε ^ 2) :
    LiftConditions (additiveMap (limit.π (tiltTower S Γ p.val) (op 0)).hom)
      (additiveMap (toMod S Γ p.val)) (presheafAction (tiltBase S Γ c b) β)
      (presheafAction (tiltBase S Γ c b) ε) X := by
  by_cases hu : IsUnit (p.val : (completedColimit S Γ p.val).obj X)
  · have hz : Subsingleton ((completedColimit S Γ p.val).obj X) := by
      by_contra hn
      rw [not_subsingleton_iff_nontrivial] at hn
      exact IsIntegralPerfectoid.not_isUnit_natCast hu
    have h3 : Subsingleton ((modPresheaf S Γ p.val).obj X) := zero_mod p.val hz
    exact zero_conditions _ _ _ _ X hi (tiltedSheaf_subsingleton S Γ p.val X hz) h3
  exact model_conditions S Γ c b X (hN := ⟨hu⟩) (hA := hA)
    (completionMod p.val ((integralPresheaf S Γ).obj X)) (completedScalars S Γ c b X)
    (fun u => completionMod_of p.val _ _) hq hi hf ht he

end Conditions

section Cech

/-- Nonunits of the tilted integers kill the positive Čech cohomology of the tilted
sheaf along families which are almost exact modulo p. -/
theorem tilted_cechKills (hq : ∀ i, (p.val : Γ.obj i) ∈ (Γ.obj i)⁰)
    {U : ObjectProperty.FullSubcategory (objects S)} (E : PreZeroHypercover.{1} U)
    [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun j ↦ Over.mk (E.f (i j)))]
    (hi : ∀ X, Function.Injective ((toMod S Γ p.val).app X))
    (hf : ∀ (n : ℕ) (k : Fin (n + 1) → E.I₀)
      (y : (modSheaf S Γ p.val).obj.obj (op (∏ᶜ (fun j ↦ Over.mk (E.f (k j))) : Over U).left)),
        ∃ x, (toMod S Γ p.val).app _ x = y ^ p.val)
    (hA : ∀ (n : ℕ) (k : Fin (n + 1) → E.I₀), IsIntegralPerfectoid p.val
      ((completedColimit S Γ p.val).obj (op (∏ᶜ (fun j ↦ Over.mk (E.f (k j))) : Over U).left)))
    (hE : ∀ x : 𝒪[c.C], ¬ IsUnit x →
      CechKills E (presheafAction (residueScalars S Γ c b) x))
    (a : PreTilt 𝒪[c.C] p.val) (ha : ¬ IsUnit a) :
    CechKills E (presheafAction (tiltBase S Γ c b) a) := by
  obtain ⟨β, ε, ⟨d, rfl⟩, ht, he, x, hx, hc⟩ := tilt_nonunit_root c ha
  refine (congrArg (CechKills E) ((congrArg (presheafAction (tiltBase S Γ c b))
    (mul_comm β d)).trans (presheafAction_mul (tiltBase S Γ c b) d β))).mpr ?_
  refine CechKills.comp E ?_ _
  refine cechKills_transfer E _ _ _
    (presheafAction (residueScalars S Γ c b ≫ toMod S Γ p.val) x) _
    (presheafAction (tiltBase S Γ c b) ε) ?_ (presheafAction_map _ _ x) ?_
    (fun n k => tilted_conditions S Γ c b _ hq (hi _) (hf n k) (hA n k) ht he) (hE x hx)
  · refine (presheafAction_map (limit.π (tiltTower S Γ p.val) (op 0)).hom
      (tiltBase S Γ c b) β).trans (congrArg (fun t => _ ≫ t) ?_)
    apply NatTrans.ext
    funext V
    apply ConcreteCategory.hom_ext
    intro (y : (modSheaf S Γ p.val).obj.obj V)
    refine congrArg (fun t : (modSheaf S Γ p.val).obj.obj V => t * y) ?_
    refine (tiltBase_proj S Γ c b V β 0).trans ?_
    rw [← hc]
    exact congrArg (fun t => (toMod S Γ p.val).app V (ULift.up t))
      (ModP.map_mk p.val ((integralBase S Γ c b).app V).hom x)
  · exact (presheafAction_mul (tiltBase S Γ c b) β ε).symm.trans
      ((congrArg (presheafAction (tiltBase S Γ c b)) (mul_comm β ε)).trans
        (presheafAction_mul (tiltBase S Γ c b) ε β))

end Cech

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
