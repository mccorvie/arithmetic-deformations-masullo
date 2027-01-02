module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Boundary
public import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Cocycles in an injective presheaf

Paper: Complete Theorem I.3.5.3.2, p. 103. A cocycle on pairs of morphisms to an object with values
in an injective presheaf of abelian groups is a coboundary. The proof extends a map from the
differences in the free abelian presheaf on the object.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits Opposite
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Gen" W:max z:max => FreeAddCommGroup (ULift (z ⟶ W) : Type 1)

variable {C : Type 1} [Category.{0} C]

section Free
variable (W : C)

private def pull {z z' : C} (f : z' ⟶ z) : Gen W z →+ Gen W z' :=
  FreeAddCommGroup.map fun w ↦ ⟨f ≫ w.down⟩

private theorem pull_of {z z' : C} (f : z' ⟶ z) (w : z ⟶ W) :
    pull W f (FreeAddCommGroup.of ⟨w⟩) = FreeAddCommGroup.of ⟨f ≫ w⟩ :=
  FreeAddCommGroup.map_of_apply _

private def total (z : C) : Gen W z →+ ℤ := FreeAddCommGroup.lift fun _ ↦ 1

private theorem total_pull {z z' : C} (f : z' ⟶ z) :
    (total W z').comp (pull W f) = total W z := by
  refine FreeAddCommGroup.lift_ext _ _ fun w ↦ ?_
  rw [AddMonoidHom.comp_apply, pull_of, total, total, FreeAddCommGroup.lift_apply_of,
    FreeAddCommGroup.lift_apply_of]

private theorem pull_id (z : C) : pull W (𝟙 z) = AddMonoidHom.id _ :=
  FreeAddCommGroup.lift_ext _ _ fun w ↦ by
    rw [pull_of, Category.id_comp]
    rfl

private theorem pull_comp {z z' z'' : C} (f : z' ⟶ z) (g : z'' ⟶ z') :
    pull W (g ≫ f) = (pull W g).comp (pull W f) :=
  FreeAddCommGroup.lift_ext _ _ fun w ↦ by
    rw [AddMonoidHom.comp_apply, pull_of, pull_of, pull_of, Category.assoc]

private def freeSheaf : Cᵒᵖ ⥤ AddCommGrpCat.{1} where
  obj z := AddCommGrpCat.of (Gen W z.unop)
  map f := AddCommGrpCat.ofHom (pull W f.unop)
  map_id z := congrArg AddCommGrpCat.ofHom (pull_id W z.unop)
  map_comp f g := congrArg AddCommGrpCat.ofHom (pull_comp W f.unop g.unop)

private def diffMap {z z' : C} (f : z' ⟶ z) : (total W z).ker →+ (total W z').ker :=
  ((pull W f).comp (total W z).ker.subtype).codRestrict _ fun x ↦
    (DFunLike.congr_fun (total_pull W f) x.val).trans x.property

private def diffSheaf : Cᵒᵖ ⥤ AddCommGrpCat.{1} where
  obj z := AddCommGrpCat.of (total W z.unop).ker
  map f := AddCommGrpCat.ofHom (diffMap W f.unop)
  map_id z := by
    apply AddCommGrpCat.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (pull_id W z.unop) x.val)
  map_comp f g := by
    apply AddCommGrpCat.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (pull_comp W f.unop g.unop) x.val)

private def diffIncl : diffSheaf W ⟶ freeSheaf W where
  app z := AddCommGrpCat.ofHom (total W z.unop).ker.subtype
  naturality _ _ _ := rfl

private instance diffIncl_mono : Mono (diffIncl W) := by
  have (z : Cᵒᵖ) : Mono ((diffIncl W).app z) :=
    (AddCommGrpCat.mono_iff_injective _).mpr Subtype.val_injective
  exact NatTrans.mono_of_mono_app _

end Free

section Extend
variable {W : C} {I : Cᵒᵖ ⥤ Ab₁}

private def against
    (c : ∀ {z : C}, (z ⟶ W) → (z ⟶ W) → I.obj (op z))
    {z : C} (w₀ : z ⟶ W) : Gen W z →+ I.obj (op z) :=
  FreeAddCommGroup.lift fun w ↦ c w.down w₀

private theorem against_of
    (c : ∀ {z : C}, (z ⟶ W) → (z ⟶ W) → I.obj (op z))
    {z : C} (w₀ w : z ⟶ W) :
    against c w₀ (FreeAddCommGroup.of ⟨w⟩) = c w w₀ :=
  FreeAddCommGroup.lift_apply_of _ _

private theorem against_change
    (c : ∀ {z : C}, (z ⟶ W) → (z ⟶ W) → I.obj (op z))
    (hc : ∀ {z : C} (w₁ w₂ w₃ : z ⟶ W), c w₁ w₂ + c w₂ w₃ = c w₁ w₃)
    {z : C} (w₀ w₀' : z ⟶ W) (x : (total W z).ker) :
    against c w₀ x.val = against c w₀' x.val := by
  have h : against c w₀ - against c w₀' = (zmultiplesHom _ (c w₀' w₀)).comp (total W z) := by
    refine FreeAddCommGroup.lift_ext _ _ fun w ↦ ?_
    rw [AddMonoidHom.sub_apply, against_of, against_of, AddMonoidHom.comp_apply, total,
      FreeAddCommGroup.lift_apply_of, zmultiplesHom_apply, one_zsmul, ← hc w.down w₀' w₀,
      add_sub_cancel_left]
  have := DFunLike.congr_fun h x.val
  rw [AddMonoidHom.comp_apply, (AddMonoidHom.mem_ker).mp x.property, map_zero] at this
  exact sub_eq_zero.mp this

open Classical in
private def onDiff
    (c : ∀ {z : C}, (z ⟶ W) → (z ⟶ W) → I.obj (op z))
    (z : C) : (total W z).ker →+ I.obj (op z) :=
  if h : Nonempty (z ⟶ W) then (against c h.some).comp (total W z).ker.subtype else 0

private theorem onDiff_eq
    (c : ∀ {z : C}, (z ⟶ W) → (z ⟶ W) → I.obj (op z))
    (hc : ∀ {z : C} (w₁ w₂ w₃ : z ⟶ W), c w₁ w₂ + c w₂ w₃ = c w₁ w₃)
    {z : C} (w₀ : z ⟶ W) (x : (total W z).ker) :
    onDiff c z x = against c w₀ x.val := by
  have h : Nonempty (z ⟶ W) := ⟨w₀⟩
  rw [onDiff, dite_eq_left h]
  exact against_change c hc _ _ x

private theorem against_pull
    (c : ∀ {z : C}, (z ⟶ W) → (z ⟶ W) → I.obj (op z))
    (hn : ∀ {z z' : C} (f : z' ⟶ z) (w₁ w₂ : z ⟶ W),
      I.map f.op (c w₁ w₂) = c (f ≫ w₁) (f ≫ w₂))
    {z z' : C} (f : z' ⟶ z) (w₀ : z ⟶ W) (x : Gen W z) :
    against c (f ≫ w₀) (pull W f x) = I.map f.op (against c w₀ x) := by
  have h : (against c (f ≫ w₀)).comp (pull W f) = (I.map f.op).hom.comp (against c w₀) := by
    refine FreeAddCommGroup.lift_ext _ _ fun w ↦ ?_
    rw [AddMonoidHom.comp_apply, pull_of, against_of, AddMonoidHom.comp_apply, against_of]
    exact (hn f w.down w₀).symm
  exact DFunLike.congr_fun h x

private def onDiffSheaf
    (c : ∀ {z : C}, (z ⟶ W) → (z ⟶ W) → I.obj (op z))
    (hc : ∀ {z : C} (w₁ w₂ w₃ : z ⟶ W), c w₁ w₂ + c w₂ w₃ = c w₁ w₃)
    (hn : ∀ {z z' : C} (f : z' ⟶ z) (w₁ w₂ : z ⟶ W),
      I.map f.op (c w₁ w₂) = c (f ≫ w₁) (f ≫ w₂)) : diffSheaf W ⟶ I where
  app z := AddCommGrpCat.ofHom (onDiff c z.unop)
  naturality z z' f := by
    apply AddCommGrpCat.ext
    intro x
    change onDiff c z'.unop (diffMap W f.unop x) = I.map f (onDiff c z.unop x)
    by_cases h : Nonempty (z.unop ⟶ W)
    · obtain ⟨w₀⟩ := h
      refine (onDiff_eq c hc (f.unop ≫ w₀) _).trans ?_
      refine Eq.trans ?_ (congrArg (I.map f) (onDiff_eq c hc w₀ x).symm)
      exact against_pull c hn f.unop w₀ x.val
    · have : IsEmpty (ULift.{1} (z.unop ⟶ W)) := ⟨fun w ↦ h ⟨w.down⟩⟩
      have hx : x = 0 := Subtype.ext (Subsingleton.elim (α := Gen W z.unop) _ _)
      rw [hx]
      erw [map_zero, map_zero, map_zero]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A cocycle with values in an injective presheaf is the
difference of the two restrictions of a section. -/
theorem cocycle_coboundary
    (c : ∀ {z : C}, (z ⟶ W) → (z ⟶ W) → I.obj (op z))
    (hc : ∀ {z : C} (w₁ w₂ w₃ : z ⟶ W), c w₁ w₂ + c w₂ w₃ = c w₁ w₃)
    (hn : ∀ {z z' : C} (f : z' ⟶ z) (w₁ w₂ : z ⟶ W),
      I.map f.op (c w₁ w₂) = c (f ≫ w₁) (f ≫ w₂))
    (hI : Injective I) :
    ∃ s : I.obj (op W), ∀ {z : C} (w₁ w₂ : z ⟶ W),
      I.map w₁.op s - I.map w₂.op s = c w₁ w₂ := by
  let F := Injective.factorThru (onDiffSheaf c hc hn) (diffIncl W)
  have hF : diffIncl W ≫ F = onDiffSheaf c hc hn := Injective.comp_factorThru _ _
  refine ⟨F.app (op W) (FreeAddCommGroup.of ⟨𝟙 W⟩ : Gen W W), fun {z} w₁ w₂ ↦ ?_⟩
  have h (w : z ⟶ W) : I.map w.op (F.app (op W) (FreeAddCommGroup.of ⟨𝟙 W⟩ : Gen W W)) =
      F.app (op z) (FreeAddCommGroup.of ⟨w⟩ : Gen W z) := by
    refine (ConcreteCategory.congr_hom (F.naturality w.op) _).symm.trans ?_
    refine congrArg (F.app (op z)) ((pull_of W w (𝟙 W)).trans ?_)
    rw [Category.comp_id]
  have h₀ : total W z (FreeAddCommGroup.of ⟨w₁⟩ - FreeAddCommGroup.of ⟨w₂⟩) = 0 := by
    rw [map_sub, total, FreeAddCommGroup.lift_apply_of, FreeAddCommGroup.lift_apply_of, sub_self]
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hF (op z))
    (⟨_, h₀⟩ : (total W z).ker)
  have h₂ : c w₂ w₂ = 0 := left_eq_add.mp (hc w₂ w₂ w₂).symm
  rw [h, h]
  refine (map_sub (F.app (op z)).hom _ _).symm.trans (h₁.trans ?_)
  refine (onDiff_eq c hc w₂ _).trans ?_
  rw [map_sub, against_of, against_of, h₂, sub_zero]

end Extend

/-- The presheaf underlying an injective sheaf is injective. -/
theorem presheaf_injective {J : GrothendieckTopology C} (F : Sheaf J Ab₁) (hF : Injective F) :
    Injective F.obj :=
  (sheafificationAdjunction J Ab₁).map_injective F hF

end Masullo.Complete.BettiLattices.FormalGluing
