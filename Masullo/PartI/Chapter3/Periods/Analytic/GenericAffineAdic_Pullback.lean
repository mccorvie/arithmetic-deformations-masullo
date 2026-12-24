module

public import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_Models
public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.Affinoid
import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_Pullback_Imports

/-!
# Intersections of affine charts on the generic fibre

For the affine intersections used on p. 103 of Complete we prove the
pullback property for every ring pushout whose four corners are smooth
over ℤ. Given two maps to a complete Huber pair, put the images of both
models inside one bounded open subring of the target plus ring. This
allows completion without imposing any uniformity hypothesis on the target.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory TauCeti Huber Filter Topology
open scoped NormedField Valued

namespace affineGeneric

section Lifting

variable {E : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
  [IsTopologicalRing E] [IsHuberRing E] {V : Huber.Pair E}

private theorem joint_ring {R S : Type} [CommRing R] [CommRing S]
    [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R]
    [TopologicalSpace S] [IsTopologicalRing S] [IsTateRing S]
    (X : Chart R) (Y : Chart S) (a : X.pair.Hom V) (b : Y.pair.Hom V) :
    ∃ P : PairOfDefinition E, P.ringOfDefinition ≤ V.plus ∧
      (∀ x ∈ X.presentation.ringOfDefinition, a.toRingHom x ∈ P.ringOfDefinition) ∧
      (∀ y ∈ Y.presentation.ringOfDefinition, b.toRingHom y ∈ P.ringOfDefinition) := by
  obtain ⟨Q, hQ⟩ := exists_pairOfDefinition_ringOfDefinition_le V.isRingOfIntegralElements.isOpen
  let U := X.presentation.ringOfDefinition.map a.toRingHom
  let W := Y.presentation.ringOfDefinition.map b.toRingHom
  have hU : Huber.IsBounded (U : Set E) :=
    X.presentation.isBounded_ringOfDefinition.image_of_isTateRing
      a.continuous_toRingHom.continuousAt
  have hW : Huber.IsBounded (W : Set E) :=
    Y.presentation.isBounded_ringOfDefinition.image_of_isTateRing
      b.continuous_toRingHom.continuousAt
  let P := Q.enlarge (Q.ringOfDefinition ⊔ (U ⊔ W)) le_sup_left
    (isBounded_sup _ _ Q.isBounded_ringOfDefinition (isBounded_sup U W hU hW))
  refine ⟨P, ?_⟩
  rw [show P.ringOfDefinition = Q.ringOfDefinition ⊔ (U ⊔ W) from Q.enlarge_ringOfDefinition ..]
  have hi : U ≤ Q.ringOfDefinition ⊔ (U ⊔ W) := le_sup_left.trans le_sup_right
  have hj : W ≤ Q.ringOfDefinition ⊔ (U ⊔ W) := le_sup_right.trans le_sup_right
  refine ⟨sup_le hQ (sup_le ?_ ?_), fun x hx => hi ⟨x, hx, rfl⟩, fun y hy => hj ⟨y, hy, rfl⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact a.map_mem_plus _ (X.le_plus hx)
  · rintro _ ⟨y, hy, rfl⟩
    exact b.map_mem_plus _ (Y.le_plus hy)

/-- Extend a map of integral models to a morphism of generic Huber pairs. -/
theorem extend_generic {R : Type} [CommRing R] (n : ℕ)
    (hn : IsPseudoUniformizer (n : E)) (P : PairOfDefinition E)
    (hP : P.ringOfDefinition ≤ V.plus) (u : R →+* P.ringOfDefinition) :
    ∃ l : (GenericRing.pair n R).Hom V, ∀ x, l.toRingHom (algebraMap R (GenericRing n R) x) =
      (u x).val := by
  let i := P.ringOfDefinition.subtype.comp u
  have h : IsUnit (i (n : R)) := by rw [map_natCast]; exact hn.isUnit
  let g := IsLocalization.Away.lift (S := GenericRing n R) (n : R) h
  have hg (x : R) : g (algebraMap R (GenericRing n R) x) = (u x).val :=
    IsLocalization.Away.lift_eq (S := GenericRing n R) _ h x
  refine ⟨⟨g, ?_, ?_⟩, hg⟩
  · apply continuous_of_continuousAt_zero g
    rw [ContinuousAt, map_zero]
    apply tendsto_def.mpr
    intro U hU
    obtain ⟨k, hk⟩ := P.isBounded_ringOfDefinition.exists_pow_mul_subset
      hn.isTopologicallyNilpotent hU
    refine (GenericRing.basis n R).mem_iff.mpr ⟨k, trivial, fun z hz => ?_⟩
    obtain ⟨x, rfl⟩ := mem_awayNhd.mp hz
    rw [Set.mem_preimage, map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast, hg]
    exact hk ⟨_, rfl, _, (u x).property, rfl⟩
  · intro z hz
    let S := (GenericRing.presentation n R).ringOfDefinition
    have hS : ∀ x ∈ S, g x ∈ V.plus := by
      rw [show S = _ from GenericRing.presentation_ring n R]
      rintro _ ⟨x, rfl⟩
      rw [hg]
      exact hP (u x).property
    have hi : IsIntegral S z := hz
    exact Subring.isIntegrallyClosedIn_iff.mp V.isRingOfIntegralElements.isIntegrallyClosedIn
      (hi.map_of_comp_eq (g.restrict S V.plus hS) g (RingHom.ext fun _ => rfl))

end Lifting

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "SmoothZ" => smoothZ.FullSubcategory
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {A B C D : SmoothZ}

local notation "Model" A:max => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) A)
local notation "Fibre" A:max => GenericRing p.val (Model A)

/-- The original algebra as analytic functions on its generic fibre. -/
@[expose] def functionMap (A : SmoothZ) : A.obj →+* Fibre A :=
  (coefficient c A).comp (modelFunction c A)

/-- The integral scalar map into the generic fibre. -/
@[expose] def constantMap (A : SmoothZ) : 𝒪[c.C] →+* Fibre A :=
  (coefficient c A).comp (modelConstant c A)

theorem affineMap_function (u : A ⟶ B) (x : A.obj) :
    (affineMap c u).toRingHom (functionMap c A x) = functionMap c B (u.hom.hom x) := by
  rw [functionMap, RingHom.comp_apply, affineMap_apply, modelMap_function]
  rfl

theorem affineMap_constant (u : A ⟶ B) (x : 𝒪[c.C]) :
    (affineMap c u).toRingHom (constantMap c A x) = constantMap c B x := by
  rw [constantMap, RingHom.comp_apply, affineMap_apply, modelMap_constant]
  rfl

section TestPair

variable {E : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
  [IsTopologicalRing E] [IsHuberRing E] [CompleteSpace E] [T2Space E] {V : Huber.Pair E}

/-- The image of p remains a pseudouniformizer. -/
theorem target_pseudo (a : (affinePair c A).Hom V) :
    IsPseudoUniformizer (p.val : E) := by
  have h := (affinePair_pseudoUniformizer c A).map a.continuous_toRingHom
  rwa [map_natCast] at h

/-- Every target lattice is p-complete. -/
theorem target_complete (P : PairOfDefinition E) (a : (affinePair c A).Hom V) :
    IsAdicComplete (Ideal.span {(p.val : P.ringOfDefinition)}) P.ringOfDefinition := by
  apply P.isAdicComplete_span_singleton
  simpa only [Subring.coe_natCast] using target_pseudo c a

/-- Morphisms of pairs out of the affine chart are determined by their
values on constants and on the original algebra. -/
theorem affineHom_ext {a b : (affinePair c A).Hom V}
    (h₁ : ∀ x, a.toRingHom (constantMap c A x) = b.toRingHom (constantMap c A x))
    (h₂ : ∀ x, a.toRingHom (functionMap c A x) = b.toRingHom (functionMap c A x)) :
    a = b := by
  obtain ⟨P, -, ha, hb⟩ := joint_ring (chart c A) (chart c A) a b
  have := target_complete c P a
  let i := (a.toRingHom.comp (coefficient c A)).codRestrict P.ringOfDefinition
    (fun x => ha _ (coefficient_mem c A x))
  let j := (b.toRingHom.comp (coefficient c A)).codRestrict P.ringOfDefinition
    (fun x => hb _ (coefficient_mem c A x))
  have hij : i = j := model_hom_ext c (A := A)
    (fun x => Subtype.ext (h₁ x)) (fun x => Subtype.ext (h₂ x))
  exact affineMap_ext c fun x => congrArg Subtype.val (RingHom.congr_fun hij x)

/-- The coefficient restriction on the functions of a chart. -/
private def functions (a : (affinePair c A).Hom V) : A.obj ⟶ CommRingCat.of E :=
  CommRingCat.ofHom (a.toRingHom.comp (functionMap c A))

private theorem functions_comp (u : A ⟶ B) (a : (affinePair c B).Hom V) :
    functions c (a.comp (affineMap c u)) = u.hom ≫ functions c a := by
  apply CommRingCat.hom_ext
  refine RingHom.ext fun x => ?_
  change (a.comp (affineMap c u)).toRingHom (functionMap c A x) = _
  rw [Huber.Pair.Hom.toRingHom_comp, RingHom.comp_apply, affineMap_function]
  rfl

private theorem compatible_constants (u : A ⟶ B) (v : A ⟶ C)
    {a : (affinePair c B).Hom V} {b : (affinePair c C).Hom V}
    (hab : a.comp (affineMap c u) = b.comp (affineMap c v)) (x : 𝒪[c.C]) :
    a.toRingHom (constantMap c B x) = b.toRingHom (constantMap c C x) := by
  rw [← affineMap_constant c u, ← affineMap_constant c v]
  have hw := congrArg (fun m => Huber.Pair.Hom.toRingHom m (constantMap c A x)) hab
  simp only [Huber.Pair.Hom.toRingHom_comp, RingHom.comp_apply] at hw
  exact hw

private theorem affine_desc {u : A ⟶ B} {v : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (h : IsPushout u.hom v.hom i.hom j.hom) (a : (affinePair c B).Hom V)
    (b : (affinePair c C).Hom V) (hab : a.comp (affineMap c u) = b.comp (affineMap c v)) :
    ∃ l : (affinePair c D).Hom V, l.comp (affineMap c i) = a ∧ l.comp (affineMap c j) = b := by
  obtain ⟨P, hP, ha, hb⟩ := joint_ring (chart c B) (chart c C) a b
  have := target_complete c P a
  let R := P.ringOfDefinition
  let s := (a.toRingHom.comp (constantMap c B)).codRestrict R
    (fun x => ha _ (coefficient_mem c B (modelConstant c B x)))
  let f : B.obj ⟶ CommRingCat.of R := CommRingCat.ofHom
    ((functions c a).hom.codRestrict R (fun x => ha _ (coefficient_mem c B (modelFunction c B x))))
  let g : C.obj ⟶ CommRingCat.of R := CommRingCat.ofHom
    ((functions c b).hom.codRestrict R (fun x => hb _ (coefficient_mem c C (modelFunction c C x))))
  have w : u.hom ≫ f = v.hom ≫ g := by
    have hw := congrArg (functions c) hab
    rw [functions_comp, functions_comp] at hw
    exact CommRingCat.hom_ext (RingHom.ext fun x =>
      Subtype.ext (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hw) x))
  obtain ⟨m, hm, hm'⟩ := model_exists c D s (h.desc f g w).hom
  obtain ⟨l, hl⟩ : ∃ l : (affinePair c D).Hom V, ∀ x,
      l.toRingHom (coefficient c D x) = (m x).val :=
    extend_generic p.val (target_pseudo c a) P hP m
  have hs (x) : l.toRingHom (constantMap c D x) = a.toRingHom (constantMap c B x) :=
    (hl _).trans (congrArg Subtype.val (hm x))
  have hd (x) : l.toRingHom (functionMap c D x) = ((h.desc f g w).hom x).val :=
    (hl _).trans (congrArg Subtype.val (hm' x))
  refine ⟨l, affineHom_ext c ?_ ?_, affineHom_ext c ?_ ?_⟩
  · intro x
    rw [Huber.Pair.Hom.toRingHom_comp, RingHom.comp_apply, affineMap_constant, hs]
  · intro x
    rw [Huber.Pair.Hom.toRingHom_comp, RingHom.comp_apply, affineMap_function, hd]
    exact congrArg Subtype.val (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (h.inl_desc f g w)) x)
  · intro x
    rw [Huber.Pair.Hom.toRingHom_comp, RingHom.comp_apply, affineMap_constant, hs]
    exact compatible_constants c u v hab x
  · intro x
    rw [Huber.Pair.Hom.toRingHom_comp, RingHom.comp_apply, affineMap_function, hd]
    exact congrArg Subtype.val (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (h.inr_desc f g w)) x)

end TestPair

/-- An affine ring pushout becomes a completed pushout of Huber pairs. -/
theorem affineMap_isCompletedPushout {u : A ⟶ B} {v : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (h : IsPushout u.hom v.hom i.hom j.hom) :
    IsCompletedPushout (affineMap c u) (affineMap c v) (affineMap c i) (affineMap c j) := by
  apply IsCompletedPushout.of_existsUnique_desc
  · rw [← affineMap_comp, ← affineMap_comp, show u ≫ i = v ≫ j from smoothZ.hom_ext h.w]
  intro E _ _ _ _ _ _ _ V a b hab
  obtain ⟨l, hi, hj⟩ := affine_desc c h a b hab
  refine ⟨l, ⟨hi, hj⟩, fun k hk => affineHom_ext c ?_ ?_⟩
  · intro x
    exact compatible_constants c i i (hk.1.trans hi.symm) x
  · have he : functions c k = functions c l := by
      apply h.hom_ext
      · rw [← functions_comp, ← functions_comp, hk.1, hi]
      · rw [← functions_comp, ← functions_comp, hk.2, hj]
    exact fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) x

end affineGeneric

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Affine intersections and
base changes computed by ring pushouts give genuine adic fibre products. -/
theorem affinoid_isPullback {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
    {A B C D : smoothZ.FullSubcategory} {u : A ⟶ B} {v : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (h : IsPushout u.hom v.hom i.hom j.hom) :
    IsPullback (affineGenericMap c i) (affineGenericMap c j)
      (affineGenericMap c u) (affineGenericMap c v) :=
  AdicSpace.isPullback_ofPair_of_isCompletedPushout (affinePair_sheafy c A) (affinePair_sheafy c B)
    (affinePair_sheafy c C) (affinePair_sheafy c D) (affineGeneric.affineMap_isCompletedPushout c h)

end Masullo.Foundations.PrismaticSite
