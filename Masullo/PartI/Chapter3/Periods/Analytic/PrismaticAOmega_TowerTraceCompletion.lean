module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTrace
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticASRoot_Retract

/-!
# Completed trace weights for a single finite étale pullback

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1, Lemma 4.10, pp. 36–37
and SchPS, Theorem 7.9(iii), p. 42. On the actual integral colimits,
a single approximation to the weight modulo p suffices for every power.
The generic fibre comparison and the existence of integral trace preimages
are separate inputs.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity TowerGeometry
open Stacks.CechSite
open scoped NormedField Valued KummerTorus nonZeroDivisors
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Site

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {A : Set C} {X Y : C} {d : X ⟶ Y}
  {U V : (objects S).FullSubcategory} {a : V ⟶ (ν S).obj X} {q : V ⟶ U}
  {b : U ⟶ (ν S).obj Y}

local notation "L" => integralPresheaf S Γ

section Completion

variable (p : ℕ)

/-- Extend the tower trace by its compatibility with multiplication by powers of p. -/
def completedTrace (G : Geometry S) (t : Transfers S Γ A) (s : Square S A d a q b) :
    (completedColimit S Γ p).obj (op V) →+ (completedColimit S Γ p).obj (op U) :=
  KummerTorus.extendAdd p (trace G t s)

/-- On the dense image this is the original integral trace. -/
theorem completedTrace_of (G : Geometry S) (t : Transfers S Γ A) (s : Square S A d a q b)
    (w : (L).obj (op V)) :
    completedTrace p G t s (algebraMap _ PComp(p, (L).obj (op V)) w) =
      algebraMap _ PComp(p, (L).obj (op U)) (trace G t s w) :=
  KummerTorus.extendAdd_of p (trace G t s) w

/-- Projection formula for the actual restriction on the completed colimits. -/
theorem completedTrace_projection (G : Geometry S) (t : Transfers S Γ A) (s : Square S A d a q b)
    (w : (completedColimit S Γ p).obj (op V)) (z : (completedColimit S Γ p).obj (op U)) :
    completedTrace p G t s (w * (completedColimit S Γ p).map q.op z) =
      completedTrace p G t s w * z := by
  rw [mul_comm w, mul_comm _ z]
  refine KummerTorus.extendAdd_mul p (trace G t s) ((L).map q.op).hom
    ((completedColimit S Γ p).map q.op).hom ?_ ?_ z w
  · exact KummerTorus.extend_of p ((L).map q.op).hom.toIntAlgHom
  · intro y x
    rw [mul_comm _ x, mul_comm y]
    exact projection G t s x y

/-- Approximation on the source and reflection on the target both take place
on the uncompleted integral rings used by the residue complex. -/
theorem exists_trace_mod [Fact p.Prime] (G : Geometry S) (t : Transfers S Γ A)
    (s : Square S A d a q b)
    (w : (completedColimit S Γ p).obj (op V)) (z : (L).obj (op U))
    (h : completedTrace p G t s w = algebraMap _ PComp(p, (L).obj (op U)) z) :
    ∃ v : (L).obj (op V), modClass S Γ p (op U) (trace G t s v) = modClass S Γ p (op U) z := by
  obtain ⟨v, hv⟩ := KummerTorus.approx p 1 (S := (L).obj (op V)) w
  have e := KummerTorus.extendAdd_dvd p (trace G t s) w 1 v hv
  change KummerTorus.extendAdd p (trace G t s) w = algebraMap _ PComp(p, (L).obj (op U)) z at h
  rw [h, ← map_sub, KummerTorus.dvd_iff, pow_one] at e
  refine ⟨v, (modClass_eq S Γ p).mpr ?_⟩
  rw [dvd_sub_comm]
  exact e

end Completion

variable {r : Nat.Primes} [hr : Fact r.val.Prime] (c : Cyclo r)
    (k : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

/-- The completed scalar map is the image of the same terminal constant
that defines the action on residue cochains. -/
theorem completedScalars_constant (x : 𝒪[c.C]) :
    completedScalars S Γ c k (op U) x =
      algebraMap _ PComp(r.val, (L).obj (op U)) (constantAt S Γ U (k x)) :=
  congrArg (algebraMap _ PComp(r.val, (L).obj (op U))) (integralBase_constant S Γ c k (op U) x)

/-- Multiplication by a ground scalar commutes with the completed trace. -/
theorem completedTrace_scalar (G : Geometry S) (t : Transfers S Γ A)
    (s : Square S A d a q b) (w : (completedColimit S Γ r.val).obj (op V)) (x : 𝒪[c.C]) :
    completedTrace r.val G t s (w * completedScalars S Γ c k (op V) x) =
      completedTrace r.val G t s w * completedScalars S Γ c k (op U) x := by
  rw [← completedTrace_projection, completedScalars_constant, completedScalars_constant]
  have h := KummerTorus.extend_of r.val ((L).map q.op).hom.toIntAlgHom (constantAt S Γ U (k x))
  change (completedColimit S Γ r.val).map q.op
    (algebraMap _ PComp(r.val, (L).obj (op U)) (constantAt S Γ U (k x))) =
      algebraMap _ PComp(r.val, (L).obj (op V)) ((L).map q.op (constantAt S Γ U (k x))) at h
  rw [constantAt_map_apply] at h
  rw [h]

/-- The trace of a constant is the same constant times the trace of one,
without a constant-rank hypothesis. -/
theorem completedTrace_constant (G : Geometry S) (t : Transfers S Γ A)
    (s : Square S A d a q b) (x : 𝒪[c.C]) :
    completedTrace r.val G t s (completedScalars S Γ c k (op V) x) =
      completedTrace r.val G t s 1 * completedScalars S Γ c k (op U) x := by
  simpa only [one_mul] using completedTrace_scalar c k G t s 1 x

end Site

section Residue

attribute [local instance] singleProducts

-- The four component computations below follow task 2643,
-- PrismaticAOmega_TowerTrace_Homotopy. The contraction itself is used directly.
variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {A : Set C} {X Y : C} {d : X ⟶ Y}
  {U : (objects S).FullSubcategory} {b : U ⟶ (ν S).obj Y}
local notation "L" => integralPresheaf S Γ

variable (E : Over U)
local notation "copies" Z:max n:max => fun _ : Fin (n+1) => Z
local notation "P" Z:max n:max => ∏ᶜ (copies Z n)
variable [∀ n : ℕ, HasProduct (copies E n)]
  {l : E.left ⟶ (ν S).obj X}

variable (p : ℕ) [Fact p.Prime]
local notation "M" => modPresheaf S Γ p
local notation "B" => additivePresheaf (M)

private theorem residueDifferential (n : ℕ)
    (z : (cechComplex (PreZeroHypercover.singleton.{1} E.hom) (B)).X n) :
    value (B) E (n+1) ((cechComplex (PreZeroHypercover.singleton.{1} E.hom) (B)).d n (n+1) z) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) •
        (M).map (face E n i).op (value (B) E n z) :=
  Amitsur.differential_apply (PreZeroHypercover.singleton.{1} E.hom) (B) n (fun _ => PUnit.unit) z

private theorem residueRestriction (x : (B).obj (op U)) :
    value (B) E 0 (restrictCochain (PreZeroHypercover.singleton.{1} E.hom) (B) x) =
      (B).map (P E 0).hom.op x := by
  unfold value restrictCochain
  erw [familyToCochain_π]
  have h := (B).map_comp E.hom.op
    (Amitsur.projection (PreZeroHypercover.singleton.{1} E.hom) (fun _ : Fin 1 => PUnit.unit) 0).op
  erw [← op_comp, Amitsur.projection_w] at h
  exact ConcreteCategory.congr_hom h.symm x

variable {r : Nat.Primes} [hr : Fact r.val.Prime] (c : Cyclo r)
    (k : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))
local notation "F" => additivePresheaf (modPresheaf S Γ r.val)
local notation "φ" => presheafAction (residueScalars S Γ c k)

private theorem residueAction (x : 𝒪[c.C]) (n : ℕ)
    (z : (cechComplex (PreZeroHypercover.singleton.{1} E.hom) (F)).X n) :
    value (F) E n (cochainMap (PreZeroHypercover.singleton.{1} E.hom) ((φ) x) n z) =
      ((φ) x).app _ (value (F) E n z) :=
  cochainMap_apply (PreZeroHypercover.singleton.{1} E.hom) ((φ) x) n (fun _ => PUnit.unit) z

private theorem residueScalar (x : 𝒪[c.C]) {z : (L).obj (op U)}
    (hz : modClass S Γ r.val (op U) z = modClass S Γ r.val (op U) (constantAt S Γ U (k x)))
    (n : ℕ)
    (y : (modPresheaf S Γ r.val).obj (op (P E n).left)) :
    ((φ) x).app (op (P E n).left) y =
      modClass S Γ r.val (op (P E n).left) ((L).map (P E n).hom.op z) * y := by
  change modClass S Γ r.val _ (((integralBase S Γ c k).app _).hom x) * y = _
  rw [integralBase_constant, ← modClass_map, hz, modClass_map, constantAt_map_apply]

/-- The two homotopy identities need the prescribed trace only modulo p.
In degree zero the primitive still lives over the original base. -/
theorem exact_of_trace_mod (G : Geometry S) (K : Charts S A) (t : Transfers S Γ A)
    (s : Square S A d l E.hom b) (w : (L).obj (op E.left)) (x : 𝒪[c.C])
    (hw : modClass S Γ r.val (op U) (trace G t s w) =
      modClass S Γ r.val (op U) (constantAt S Γ U (k x))) :
    Exact S Γ c k E x := by
  constructor
  · intro n z hz
    obtain ⟨y, hy⟩ := (value_bijective (F) E n).surjective
      (lower E r.val G K t s w n (value (F) E (n+1) z))
    refine ⟨y, (value_bijective (F) E (n+1)).injective ?_⟩
    have h := homotopy E r.val G K t s w n z
    unfold scale at h
    erw [hz, map_zero, map_zero, zero_add] at h
    rw [residueDifferential, hy, residueAction]
    exact h.trans (residueScalar E c k x hw _ _).symm
  · intro z hz
    refine ⟨augment E r.val G t s w (value (F) E 0 z),
      (value_bijective (F) E 0).injective ?_⟩
    have h := homotopy_zero E r.val G K t s w z
    unfold scale at h
    erw [hz, map_zero, map_zero, @zero_add ((modPresheaf S Γ r.val).obj (op (P E 0).left)) _] at h
    erw [residueRestriction E r.val, residueAction E c k]
    exact h.trans (residueScalar E c k x hw _ _).symm

end Residue

section Analytic

open TauCeti AnalyticSite Analytification

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) {X : AdicSpace.{0}}

/-- Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1, Lemma 4.10.
For the given pullback square every nonunit constant is the completed
trace of a weight on its source. -/
@[expose] def CompletedWeights (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) : Prop :=
  letI := AnalyticEtale.finiteLimits hX
  let S := ProEtale.analyticData X hX
  let k := analyticScalars c (geometricScalars c u) hX
  ∀ U ∈ perfectoidCharts hX p.val, ∀ {V : AnalyticProEtale X hX} {Y Z : AnalyticEtale X}
    {d : Y ⟶ Z} {a : V ⟶ (ν S).obj Y} {q : V ⟶ U} {b : U ⟶ (ν S).obj Z}
    (s : Square S (affinoids X) d a q b) (x : 𝒪[c.C]), ¬ IsUnit x →
    ∃ w : analyticPlusRing hX p.val V,
      completedTrace p.val (analyticGeometry X hX) (ordinary hX) s w =
        completedScalars S (analyticPlus X) c k (op U) x

/-- Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1, Lemma 4.10.
One completed weight gives the required exactness in all degrees. -/
theorem stepExact_of_completedTrace (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) (tr : CompletedWeights c hX u) :
    StepExact c hX u := by
  let := AnalyticEtale.finiteLimits hX
  intro U hu E he hprod x hx
  obtain ⟨Y, Z, d, a, b, hd, sq⟩ := (relative_iff _ _).mp he
  let S := ProEtale.analyticData X hX
  let l : E.left ⟶ (ν S).obj Y := ObjectProperty.homMk a
  let r : U ⟶ (ν S).obj Z := ObjectProperty.homMk b
  have s : Square S (affinoids X) d l E.hom r := ⟨hd, hu.1, sq⟩
  let k := analyticScalars c (geometricScalars c u) hX
  obtain ⟨w, hw⟩ := tr U hu s x hx
  obtain ⟨v, hv⟩ := exists_trace_mod p.val (analyticGeometry X hX) (ordinary hX) s w
    (constantAt S (analyticPlus X) U (k x))
    (hw.trans (completedScalars_constant (S := S) (Γ := analyticPlus X) (U := U) c k x))
  exact @exact_of_trace_mod _ _ _ S (analyticPlus X) (affinoids X) Y Z d U r E hprod l p hp c k
    (analyticGeometry X hX) (analytic_charts X hX) (ordinary hX) s v x hv

section Generic

variable {A B : Type} [CommRing A] [CommRing B]

/-- Compare on the images of integral elements inside the generic fibres.
The algebra structure is induced by the specified restriction. The lift of
each generic trace preimage must lie in the given plus ring. -/
@[expose] def GenericTraceWeights (f : A →+* B) (τ : B →+ A) (k : 𝒪[c.C] →+* A) : Prop :=
  let R := GenericRing p.val A
  let T := GenericRing p.val B
  letI := (KummerTorus.localMap p.val R T f).toAlgebra
  let ι := algebraMap A R
  let j := algebraMap B T
  ∃ (_ : Module.Finite R T) (_ : Algebra.Etale R T),
    (∀ w : B, ι (τ w) = finiteTrace R T (j w)) ∧
    ∀ x : 𝒪[c.C], ¬ IsUnit x → ∃ y : T, (∃ w : B, j w = y) ∧
      finiteTrace R T y = (ι.comp k) x

/-- Regularity of p on the target suffices to reflect the trace equality. -/
theorem weight_of_genericTrace {f : A →+* B} {τ : B →+ A} {k : 𝒪[c.C] →+* A}
    (ha : (p.val : A) ∈ A⁰) (h : GenericTraceWeights c f τ k)
    (x : 𝒪[c.C]) (hx : ¬ IsUnit x) : ∃ w : B, τ w = k x := by
  obtain ⟨_, _, agree, lift⟩ := h
  obtain ⟨y, ⟨w, rfl⟩, hy⟩ := lift x hx
  exact ⟨w, KummerTorus.away_injective (GenericRing p.val A) ha ((agree w).trans hy)⟩

end Generic

section Regularity

private theorem plusRegular (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) (U : AnalyticProEtale X hX) :
    (p.val : analyticPlusRing hX p.val U) ∈ (analyticPlusRing hX p.val U)⁰ := by
  let := AnalyticEtale.finiteLimits hX
  have h := integral_regular (ProEtale.analyticData X hX) (analyticPlus X) p.val
    (analytic_regular c u) (op U)
  have hr := (isRegular_iff_mem_nonZeroDivisors.mpr h).adicCompletion
  rw [map_natCast, isRegular_iff_mem_nonZeroDivisors] at hr
  exact hr

end Regularity

/-- Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1, Lemma 4.10 and
SchPS, Theorem 7.9(iii). It suffices to compare with the finite étale trace
on the completed generic fibres and supply its integral preimages of
nonunit constants. The coefficient map is induced by the actual ground map. -/
theorem stepExact_of_finiteTrace (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space)
    (tr : letI := AnalyticEtale.finiteLimits hX
          let S := ProEtale.analyticData X hX
          let k := analyticScalars c (geometricScalars c u) hX
          ∀ U ∈ perfectoidCharts hX p.val, ∀ {V : AnalyticProEtale X hX} {Y Z : AnalyticEtale X}
            {d : Y ⟶ Z} {a : V ⟶ (ν S).obj Y} {q : V ⟶ U} {b : U ⟶ (ν S).obj Z}
            (s : Square S (affinoids X) d a q b),
            GenericTraceWeights c ((completedColimit S (analyticPlus X) p.val).map q.op).hom
              (completedTrace p.val (analyticGeometry X hX) (ordinary hX) s)
              (completedScalars S (analyticPlus X) c k (op U))) :
    StepExact c hX u := by
  apply stepExact_of_completedTrace c hX u
  intro U hu V Y Z d a q b s x hx
  exact weight_of_genericTrace c (plusRegular c hX u U) (tr U hu s) x hx

end Analytic

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace
