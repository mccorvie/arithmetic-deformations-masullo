module

public import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_Pullback
public import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_Presentation
public import Mathlib.RingTheory.Etale.StandardEtale
import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_Standard_Imports

/-!
# Passing a standard étale presentation to the generic fibre

A homomorphism from the original finite type algebra to a plus ring
has bounded image. This allows us to use the completed model to test
a standard étale presentation on complete Huber pairs.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.affineGeneric

open TauCeti Huber CategoryTheory Polynomial Equation

section Algebra

private theorem bounded_functions {R E : Type} [CommRing R] [Algebra.FiniteType ℤ R]
    [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [IsHuberRing E]
    (V : Huber.Pair E) (b : R →+* V.plus) :
    Huber.IsBounded ((V.plus.subtype.comp b).range : Set E) := by
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType ℤ R).out
  rw [Algebra.adjoin_int] at hs
  let g := V.plus.subtype.comp b
  have hb := isBounded_subringClosure (s.finite_toSet.image g)
    (by rintro _ ⟨x, -, rfl⟩; exact V.isRingOfIntegralElements.isPowerBounded_of_mem (b x).property)
  rw [← g.map_closure] at hb
  apply hb.subset
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ subalgebraOfSubring (Subring.closure (s : Set R)) := by
    rw [hs]
    exact Algebra.mem_top
  exact ⟨x, hx, rfl⟩

private theorem algebra_solution {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (P : _root_.StandardEtalePresentation R B) :
    Solution P.f (P.g * derivative P.f) (algebraMap R B) P.x := by
  refine ⟨P.hasMap.1, ?_⟩
  rw [eval₂_mul]
  exact P.hasMap.2.mul P.hasMap.isUnit_derivative_f

private theorem algebra_lift {R B E : Type} [CommRing R] [CommRing B] [Algebra R B]
    [CommRing E] (P : _root_.StandardEtalePresentation R B) (a : R →+* E) (z : E)
    (hz : Solution P.f (P.g * derivative P.f) a z) :
    ∃! l : B →+* E, l.comp (algebraMap R B) = a ∧ l P.x = z := by
  let := a.toAlgebra
  have h := hz.2
  rw [eval₂_mul] at h
  have ht : P.P.HasMap z := ⟨hz.1, isUnit_of_mul_isUnit_left h⟩
  let l := (P.lift z ht).comp P.equivRing.toAlgHom
  have hl : l P.x = z := by
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, P.equivRing_x, StandardEtalePair.lift_X]
  refine ⟨l.toRingHom, ⟨RingHom.ext (l.commutes), hl⟩, ?_⟩
  intro m hm
  let t : B →ₐ[R] E := { __ := m, commutes' := RingHom.congr_fun hm.1 }
  have ht' : t = l := P.hom_ext (hm.2.trans hl.symm)
  exact congrArg AlgHom.toRingHom ht'

end Algebra

local notation "SmoothZ" => smoothZ.FullSubcategory

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c] {A B : SmoothZ}
local notation "Model" A:max => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) A)

/-- The original functions take values in the plus ring. -/
@[expose] def functionsPlus (A : SmoothZ) : A.obj →+* (affinePair c A).plus :=
  (functionMap c A).codRestrict _ (fun x => GenericRing.map_mem p.val _ (modelFunction c A x))

theorem functionsPlus_naturality (u : A ⟶ B) :
    (plus (affineMap c u)).comp (functionsPlus c A) = (functionsPlus c B).comp u.hom.hom :=
  RingHom.ext fun x => Subtype.ext (affineMap_function c u x)

section Lift

variable {E : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
  [IsTopologicalRing E] [IsHuberRing E] [CompleteSpace E] [T2Space E] {V : Huber.Pair E}

private theorem lift_plus (u : A ⟶ B) (a : (affinePair c A).Hom V) (b : B.obj →+* V.plus)
    (w : b.comp u.hom.hom = (plus a).comp (functionsPlus c A)) :
    ∃ l : (affinePair c B).Hom V, l.comp (affineMap c u) = a ∧
      (plus l).comp (functionsPlus c B) = b := by
  let R := (chart c A).presentation.ringOfDefinition.map a.toRingHom
  let W := (V.plus.subtype.comp b).range
  have : Algebra.Smooth ℤ B.obj := B.property
  have hr : Huber.IsBounded (R : Set E) :=
    (chart c A).presentation.isBounded_ringOfDefinition.image_of_isTateRing
      a.continuous_toRingHom.continuousAt
  have hw := bounded_functions V b
  have h : R ⊔ W ≤ V.plus := by
    apply sup_le
    · rintro _ ⟨x, hx, rfl⟩
      exact a.map_mem_plus _ ((chart c A).le_plus hx)
    · rintro _ ⟨x, rfl⟩
      exact (b x).property
  obtain ⟨P, hP, hP'⟩ := exists_pairOfDefinition_le_le (isBounded_sup R W hr hw)
    V.isRingOfIntegralElements.isOpen h
  have hr' : R ≤ P.ringOfDefinition := le_sup_left.trans hP
  have hw' : W ≤ P.ringOfDefinition := le_sup_right.trans hP
  let i := (a.toRingHom.comp (coefficient c A)).codRestrict P.ringOfDefinition
    (fun x => hr' ⟨_, coefficient_mem c A x, rfl⟩)
  let j := (V.plus.subtype.comp b).codRestrict P.ringOfDefinition (fun x => hw' ⟨x, rfl⟩)
  have := target_complete c P a
  obtain ⟨m, hm, hm'⟩ := model_desc c u i j
    (fun x => Subtype.ext (congrArg (fun z : V.plus => z.val) (RingHom.congr_fun w.symm x)))
  obtain ⟨l, hl⟩ : ∃ l : (affinePair c B).Hom V, ∀ x,
      l.toRingHom (coefficient c B x) = (m x).val :=
    extend_generic p.val (target_pseudo c a) P hP' m
  refine ⟨l, affineMap_ext c ?_, RingHom.ext fun x => Subtype.ext
    ((hl _).trans (congrArg Subtype.val (hm' x)))⟩
  intro x
  rw [Huber.Pair.Hom.toRingHom_comp, RingHom.comp_apply, affineMap_apply, hl, hm]
  rfl

private theorem lift_unique (u : A ⟶ B) {l m : (affinePair c B).Hom V}
    (hw : l.comp (affineMap c u) = m.comp (affineMap c u))
    (h : (plus l).comp (functionsPlus c B) = (plus m).comp (functionsPlus c B)) : l = m := by
  refine affineHom_ext c ?_ (fun x => congrArg Subtype.val (RingHom.congr_fun h x))
  intro x
  have he := congrArg (fun f => Huber.Pair.Hom.toRingHom f (constantMap c A x)) hw
  simp only [Huber.Pair.Hom.toRingHom_comp, RingHom.comp_apply, affineMap_constant] at he
  exact he

end Lift

/-- A standard étale chart represents a simple root in the plus ring,
with the indicated denominator invertible there. -/
theorem standard_presents (u : A ⟶ B)
    (P : letI := u.hom.hom.toAlgebra; _root_.StandardEtalePresentation A.obj B.obj) :
    letI := u.hom.hom.toAlgebra
    Presents P.f (P.g * derivative P.f) (functionsPlus c A) (affineMap c u)
      (functionsPlus c B P.x) := by
  let := u.hom.hom.toAlgebra
  constructor
  · rw [functionsPlus_naturality]
    exact (algebra_solution P).map (functionsPlus c B)
  intro E _ _ _ _ _ _ _ V a z hz
  obtain ⟨b, ⟨hb, hbx⟩, uniq⟩ := algebra_lift P _ z hz
  obtain ⟨l, hl, hl'⟩ := lift_plus c u a b hb
  refine ⟨l, ⟨hl, (RingHom.congr_fun hl' P.x).trans hbx⟩, fun m hm =>
    lift_unique c u (hm.1.trans hl.symm) ?_⟩
  rw [hl']
  apply uniq
  refine ⟨?_, hm.2⟩
  change ((plus m).comp (functionsPlus c B)).comp u.hom.hom = _
  rw [RingHom.comp_assoc, ← functionsPlus_naturality c u, ← RingHom.comp_assoc, ← plus_comp, hm.1]

end Masullo.Foundations.PrismaticSite.affineGeneric
