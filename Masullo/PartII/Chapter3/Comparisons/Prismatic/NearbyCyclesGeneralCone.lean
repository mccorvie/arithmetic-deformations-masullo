module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralTotal

/-!
# Totalization and mapping cones, with the canonical maps on both summands
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Total

open CategoryTheory Category Limits HomologicalComplex HomologicalComplex₂
open CochainComplex Preadditive

variable {B : Type*} [Category* B] [Abelian B] [HasCoproducts.{0} B]

local notation "Z" => ComplexShape.up ℤ
variable {K L : HomologicalComplex₂ B (.up ℤ) (.up ℤ)} (f : K ⟶ L)

local notation "M" => total (mappingCone f) Z
local notation "C" => mappingCone (total.map f Z)

private def first (n m : ℤ) (h : n + 1 = m) : (M).X n ⟶ (K.total Z).X m :=
  totalDesc (mappingCone f) fun p q hpq =>
    ((mappingCone.fst f).val.v p (p + 1) rfl).f q ≫
      K.ιTotal Z (p + 1) q m (by change p + q = n at hpq; dsimp; omega)

private def second (n : ℤ) : (M).X n ⟶ (L.total Z).X n :=
  totalDesc (mappingCone f) fun p q hpq =>
    ((mappingCone.snd f).v p p (add_zero p)).f q ≫ L.ιTotal Z p q n hpq

private theorem project {A : Type*} [Category* A] [Abelian A] {P Q : CochainComplex A ℤ}
    (g : P ⟶ Q) (n : ℤ) :
    ((mappingCone.fst g).val.v n (n + 1) rfl ≫ (mappingCone.inl g).v (n + 1) n (by omega)) +
    (mappingCone.snd g).v n n (add_zero n) ≫ (mappingCone.inr g).f n = 𝟙 _ :=
  mappingCone.id_X g _ _ rfl

private theorem split (n : ℤ) :
    first f n (n+1) rfl ≫ left f (n+1) n (by omega) + second f n ≫ (right f).f n = 𝟙 _ := by
  apply total.hom_ext
  intro p q h
  change p + q = n at h
  rw [comp_add, comp_id]
  unfold first second
  rw [ι_totalDesc_assoc, ι_totalDesc_assoc, assoc, assoc, inc_left f (p+1) q (n+1) n _ _ p (by omega), inc_right,
    ← assoc, ← assoc, ← add_comp, ← comp_f, ← comp_f, ← add_f_apply, project, id_f, id_comp]

private theorem left_first (n : ℤ) :
    left f (n+1) n (by omega) ≫ first f n (n+1) rfl = 𝟙 _ := by
  apply total.hom_ext
  intro p q h
  change p + q = n + 1 at h
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, p = i + 1 := ⟨p-1, by omega⟩
  unfold first
  rw [inc_left_assoc f (i+1) q _ _ h _ i (by omega), ι_totalDesc, ← assoc, ← comp_f,
    mappingCone.inl_v_fst_v, id_f, id_comp, comp_id]

private theorem left_second (n : ℤ) :
    left f (n+1) n (by omega) ≫ second f n = 0 := by
  apply total.hom_ext
  intro p q h
  change p + q = n + 1 at h
  unfold second
  rw [inc_left_assoc f p q _ _ h _ (p-1) (by omega), ι_totalDesc, ← assoc, ← comp_f,
    mappingCone.inl_v_snd_v, zero_f_apply, zero_comp, comp_zero]

private theorem right_first (n : ℤ) :
    (right f).f n ≫ first f n (n+1) rfl = 0 := by
  apply total.hom_ext
  intro p q h
  unfold first
  rw [inc_right_assoc, ι_totalDesc, ← assoc, ← comp_f,
    mappingCone.inr_f_fst_v, zero_f_apply, zero_comp, comp_zero]

private theorem right_second (n : ℤ) :
    (right f).f n ≫ second f n = 𝟙 _ := by
  apply total.hom_ext
  intro p q h
  unfold second
  rw [inc_right_assoc, ι_totalDesc, ← assoc, ← comp_f,
    mappingCone.inr_f_snd_v, id_f, id_comp, comp_id]

/-- The map from the cone of total complexes, degree by degree. -/
@[expose] def assemble (n : ℤ) : (C).X n ⟶ (M).X n :=
  (mappingCone.fst (total.map f Z)).val.v n (n+1) rfl ≫ left f (n+1) n (by omega) +
    (mappingCone.snd (total.map f Z)).v n n (add_zero n) ≫ (right f).f n

@[reassoc]
theorem inl_assemble (n : ℤ) :
    (mappingCone.inl (total.map f Z)).v (n+1) n (by omega) ≫ assemble f n =
      left f (n+1) n (by omega) := by
  unfold assemble
  rw [comp_add, mappingCone.inl_v_fst_v_assoc, mappingCone.inl_v_snd_v_assoc, zero_comp, add_zero]

@[reassoc]
theorem inr_assemble (n : ℤ) :
    (mappingCone.inr (total.map f Z)).f n ≫ assemble f n = (right f).f n := by
  unfold assemble
  rw [comp_add, mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc, zero_comp, zero_add]

theorem assemble_isIso (n : ℤ) : IsIso (assemble f n) := by
  let i := first f n (n+1) rfl ≫ (mappingCone.inl (total.map f Z)).v (n+1) n (by omega) +
    second f n ≫ (mappingCone.inr (total.map f Z)).f n
  refine ⟨i, ?_, ?_⟩
  · apply mappingCone.ext_from _ (n+1) n rfl
    · rw [inl_assemble_assoc, comp_id]
      dsimp only [i]
      rw [comp_add, ← assoc, ← assoc, left_first, left_second, zero_comp, add_zero, id_comp]
    · rw [inr_assemble_assoc, comp_id]
      dsimp only [i]
      rw [comp_add, ← assoc, ← assoc, right_first, right_second, zero_comp, zero_add, id_comp]
  · dsimp only [i]
    rw [add_comp, assoc, assoc, inl_assemble, inr_assemble, split]

private theorem assemble_comm (n : ℤ) :
    (C).d n (n+1) ≫ assemble f (n+1) =
      assemble f n ≫ (M).d n (n+1) := by
  apply mappingCone.ext_from _ (n+1) n rfl
  · rw [mappingCone.inl_v_d_assoc _ (n+1) n (n+1+1) (by omega) (by omega),
      sub_comp, assoc, assoc, inl_assemble, inr_assemble, inl_assemble_assoc, left_d]
  · rw [mappingCone.inr_f_d_assoc, inr_assemble, inr_assemble_assoc]
    exact ((right f).comm _ _).symm

/-- Totalization of the outer cone, in the direction of the inclusions. -/
@[expose] def coneIso : C ≅ M :=
  let a : C ⟶ M := {
    f := assemble f
    comm' := by
      intro i j h
      change i + 1 = j at h
      subst j
      exact (assemble_comm f i).symm }
  letI ha : ∀ i, IsIso (a.f i) := assemble_isIso f
  have : IsIso a := HomologicalComplex.Hom.isIso_of_components a
  asIso a

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Total
