module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Blocks
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUncollapsed_Total
import Masullo.PartI.Chapter3.EtaleFrames.Transport

/-!
# Strict Taylor models on the intersections of a principal atlas

Paper: Complete I.3.5.3.1, p. 102. Use the integral generators, remembering
which labels coincide only after completion. A positive number of extra
slots labelled by one lets us compare regular presentations even for an
empty generating list.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Scholze
open Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open ToricNerve RelativeTotal CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped Simplicial TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "S" => Polynomial ℤ
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

open DirectComparison.Starred.Frame
open scoped Classical
variable {A A₂ : smoothZ.FullSubcategory} (F : VerySmallFrame A.obj) (G : VerySmallFrame A₂.obj)
local notation "φ(" A ")" => JacksonLog.fibre A
local notation "m(" F ")" => Finset.card (VerySmallFrame.units F)
local notation "r(" F ")" => VerySmallFrame.d F + m(F)
/-- The stage of the common nerve consisting of the actual integral generators. -/
@[expose] def generators : generatingSets A.obj :=
  ⟨F.units.image Units.val, by
    change Algebra.adjoin ℤ (↑(F.units.image Units.val) : Set A.obj) = ⊤
    rw [Finset.coe_image, F.generate]⟩

theorem hasPadding : ∃ D : Stabilized F, 0 < D.e := by
  obtain ⟨U, ⟨q⟩, _, _⟩ := period_graph_enlargement (stabilize F).q (fun _ : Fin 1 => 1)
  have : Algebra.Smooth ℤ A.obj := A.property
  obtain ⟨V, ⟨s⟩, h₁, h₂⟩ := Stabilization.pad (presentation F) q
  exact ⟨⟨_, V, s, h₁, h₂⟩, Nat.add_pos_left Nat.one_pos _⟩

/-- The auxiliary regular presentation used in the construction. -/
@[expose] def padded : Stabilized F := (hasPadding F).choose

local notation "D(" F ")" => padded F
local notation "q(" F ")" => Stabilized.q (padded F)
local notation "T(" F ")" => Stabilized.T (padded F)
local notation "V(" F ")" => generators F
local notation "i(" F ")" => Fin (Finset.card (Subtype.val (generators F)))
local notation "n(" F ")" => Fin (r(F) + Stabilized.e (padded F))
local notation "a(" F ")" => Fin (m(F))

/-- Where an original integral unit occurs in the regular presentation. -/
@[expose] def insertSlot (j : a(F)) : n(F) :=
  Fin.castAdd (D(F)).e (Fin.natAdd F.d j)

/-- Read a padded slot as either an integral generator or the constant one. -/
@[expose] def decode : n(F) → Option a(F) :=
  Fin.addCases (fun i => some (F.units.equivFin ⟨labels F i, labels_mem F i⟩)) (fun _ => none)

theorem decode_insert (j : a(F)) : decode F (insertSlot F j) = some j := by
  rw [decode, insertSlot, Fin.addCases_left]
  apply congrArg some
  apply F.units.equivFin.symm.injective
  apply Subtype.ext
  rw [Equiv.symm_apply_apply]
  exact labels_right F j

/-- A designated constant slot, present even if the ring needs no generators. -/
@[expose] def extra : n(F) := Fin.natAdd (r(F)) ⟨0, (hasPadding F).choose_spec⟩

theorem decode_extra : decode F (extra F) = none := by
  rw [decode, extra, Fin.addCases_right]

local notation "label(" F "," A ")" => periodLabel q(F) A φ(A)

theorem label_decode (j : n(F)) : label(F,A) j =
    ((decode F j).map fun k => (F.units.equivFin.symm k).val.val).getD 1 := by
  induction j using Fin.addCases with
  | left i =>
    rw [Stabilized.label_left, decode, Fin.addCases_left]
    simp only [Option.map_some, Option.getD_some, Equiv.symm_apply_apply]
  | right i =>
    rw [Stabilized.label_right, decode, Fin.addCases_right]
    rfl

theorem stage_slots (i : i(F)) :
    ∃ j : a(F), (F.units.equivFin.symm j).val.val = ((V(F)).val.equivFin.symm i).val := by
  obtain ⟨u, hu, e⟩ := Finset.mem_image.mp ((V(F)).val.equivFin.symm i).property
  exact ⟨F.units.equivFin ⟨u, hu⟩, by rw [Equiv.symm_apply_apply]; exact e⟩

@[expose] def original (i : i(F)) : a(F) := (stage_slots F i).choose

theorem original_value (i : i(F)) :
    (F.units.equivFin.symm (original F i)).val.val = ((V(F)).val.equivFin.symm i).val :=
  (stage_slots F i).choose_spec

@[expose] def embedSlot (j : i(F)) : n(F) := insertSlot F (original F j)

theorem embed_label (j : i(F)) :
    label(F,A) (embedSlot F j) = ((V(F)).val.equivFin.symm j).val := by
  rw [label_decode, embedSlot, decode_insert]
  exact original_value F j

local notation "E(" F "," A ")" => stage A (generators F)
local notation "b(" A ")" => RingHom.comp (RingEquiv.toRingHom (RingEquiv.symm (JacksonLog.fibre A))) (RingEquiv.toRingHom (fiberEquiv A))
theorem embed_eval (i : i(F)) :
    (b(A)) (Ideal.Quotient.mk _ ((E(F,A)).ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ ((T(F)).ε (MvPolynomial.X (embedSlot F i))) := by
  apply (JacksonLog.fibre A).symm_apply_eq.mpr
  exact (stage_label A (generators F) i).trans (embed_label F i).symm

/-- A map from an actual stage of the common complex into the regular presentation. -/
@[expose] def enlarge : Affine.finiteCech E(F,A) ⟶ Affine.finiteCech T(F) :=
  Affine.substitution _ _ (b(A)) (embedSlot F) (embed_eval F)

variable (f : A ⟶ A₂)

theorem image_mem (a : IntegralImages f F G) :
    ∀ x ∈ (V(F)).val, f.hom.hom x ∈ (V(G)).val := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨_, a u hu, rfl⟩

/-- Copy each image to the designated target slot and each extra one to a one. -/
@[expose] def moveSlot (a : IntegralImages f F G) (j : n(F)) : n(G) :=
  ((decode F j).map (insertSlot G ∘ slot f F G a)).getD (extra G)

theorem move_decode (a : IntegralImages f F G) (j : n(F)) :
    decode G (moveSlot F G f a j) = (decode F j).map (slot f F G a) := by
  rw [moveSlot]
  cases decode F j with
  | none => exact decode_extra G
  | some k => exact decode_insert G _

theorem move_label (a : IntegralImages f F G) (j : n(F)) :
    f.hom.hom (label(F,A) j) = label(G,A₂) (moveSlot F G f a j) := by
  rw [label_decode, label_decode, move_decode]
  cases decode F j with
  | none => exact map_one _
  | some k =>
    simp only [Option.map_some, Option.getD_some, slot_unit]
    rfl

/-- The map on special fibres before relabelling. -/
@[expose] def fibreMap : red(S ⊗[ℤ] A.obj) →+* red(S ⊗[ℤ] A₂.obj) :=
  (JacksonLog.fibre A₂).symm.toRingHom.comp (f.hom.hom.comp (JacksonLog.fibre A).toRingHom)

theorem move_eval (a : IntegralImages f F G) (j : n(F)) :
    (fibreMap f) (Ideal.Quotient.mk _ ((T(F)).ε (MvPolynomial.X j))) =
      Ideal.Quotient.mk _ ((T(G)).ε (MvPolynomial.X (moveSlot F G f a j))) :=
  (JacksonLog.fibre A₂).symm_apply_eq.mpr (move_label F G f a j)

theorem move_embed (a : IntegralImages f F G) (i : i(F)) :
    moveSlot F G f a (embedSlot F i) =
      embedSlot G (labelMap f V(F) V(G) (image_mem F G f a) i) := by
  rw [embedSlot, moveSlot, decode_insert]
  apply congrArg (insertSlot G)
  apply G.units.equivFin.symm.injective
  apply Subtype.ext
  apply Units.ext
  rw [slot_unit, original_value]
  change f.hom.hom (F.units.equivFin.symm (original F i)).val.val = _
  rw [original_value]
  simp only [Affine.labelMap, Equiv.symm_apply_apply]

theorem enlarge_natural (a : IntegralImages f F G) :
    stageMap f V(F) V(G) (image_mem F G f a) ≫ enlarge G =
      enlarge F ≫ Affine.substitution T(F) T(G) (fibreMap f) (moveSlot F G f a) (move_eval F G f a) := by
  let u := embedSlot G ∘ labelMap f V(F) V(G) (image_mem F G f a)
  let r := (JacksonLog.fibre A₂).symm.toRingHom.comp (f.hom.hom.comp (fiberEquiv A).toRingHom)
  have hr (i) : r (Ideal.Quotient.mk _ ((E(F,A)).ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ ((T(G)).ε (MvPolynomial.X (u i))) := by
    apply (JacksonLog.fibre A₂).symm_apply_eq.mpr
    refine Eq.trans ?_ (embed_label G (labelMap f V(F) V(G) (image_mem F G f a) i)).symm
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      Affine.labelMap, Equiv.symm_apply_apply]
    exact congrArg f.hom.hom (stage_label A (generators F) i)
  exact (substitution_comp_of_labels _ _ _ _ _ r _ _ u (labelMap_eval f _ _ (image_mem F G f a))
    (embed_eval G) hr (fun _ => rfl)).trans
      (substitution_comp_of_labels _ _ _ _ _ r _ _ u (embed_eval F) (move_eval F G f a)
        hr (move_embed F G f a)).symm

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
