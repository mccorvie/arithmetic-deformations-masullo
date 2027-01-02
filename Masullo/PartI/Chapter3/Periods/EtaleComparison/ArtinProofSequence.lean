module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofUnion
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Acyclic pieces and their overlap

For a union of two acyclic opens, all degree-one classes come from
sections on the overlap. Acyclicity of the overlap gives vanishing
in all higher degrees.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite EtaleToClassicalSite TopologicalSpace
open Stacks.Cohomology.FreeYonedaUnivLE

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Loc(" X ")" => localHomeo.Over ⊤ X
attribute [local instance] HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance high] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

variable {T : TopCat.{0}} (U : Loc(T))
local notation "K" => localTopology T
local notation "J" => Opens.grothendieckTopology U.left
local notation "P" => MorphismProperty.Over.map ⊤ U.prop

section
variable {C : Type*} [Category* C] [Abelian C] [HasExt.{2} C]
  {X Y E : C} (n : ℕ)

private theorem biprod_zero (hX : Subsingleton (Ext.{2} X E n))
    (hY : Subsingleton (Ext.{2} Y E n)) (x : Ext.{2} (X ⊞ Y) E n) : x = 0 := by
  have he : (Ext.mk₀ biprod.inl).comp x (zero_add n) = 0 := hX.elim _ _
  have hf : (Ext.mk₀ biprod.inr).comp x (zero_add n) = 0 := hY.elim _ _
  rw [← Ext.mk₀_id_comp x, ← biprod.total, Ext.mk₀_add, Ext.add_comp,
    ← Ext.mk₀_comp_mk₀_assoc, ← Ext.mk₀_comp_mk₀_assoc, he, hf, Ext.comp_zero, Ext.comp_zero,
    add_zero]

end

local notation "F" => openFree U
variable (V W : Opens U.left) (E : Sheaf (localTopology T) Ab₁)

/-- Vanishing on the two pieces and one degree lower on their
intersection implies vanishing on their union. -/
theorem vanish_union (n : ℕ)
    (hV : Subsingleton (Ext.{2} ((F).obj V) E (n+1)))
    (hW : Subsingleton (Ext.{2} ((F).obj W) E (n+1)))
    (hI : Subsingleton (Ext.{2} ((F).obj (V ⊓ W)) E n)) :
    Subsingleton (Ext.{2} ((F).obj (V ⊔ W)) E (n+1)) := by
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ (union_exact U V W) E x
    (biprod_zero _ hV hW _) (add_comm 1 n)
  rw [← hy, hI.elim y 0]
  exact Ext.comp_zero _ _ _ _ _

/-- Explicit origin of each class in degree one, with the sign
fixed by the short complex of the two opens. -/
theorem origin_one
    (hV : Subsingleton (Ext.{2} ((F).obj V) E 1))
    (hW : Subsingleton (Ext.{2} ((F).obj W) E 1))
    (x : Ext.{2} ((F).obj (V ⊔ W)) E 1) :
    ∃ f : (F).obj (V ⊓ W) ⟶ E, (union_exact U V W).extClass.comp (Ext.mk₀.{2} f)
      (add_zero 1) = x := by
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ (union_exact U V W) E x
    (biprod_zero _ hV hW _) (add_zero 1)
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).surjective y
  exact ⟨f, hy⟩

/-- The whole open part is the original chart. -/
theorem whole_iso (h : V = ⊤) : IsIso (inc U V) := by
  subst V
  let i : (pieces U).obj ⊤ ≅ U :=
    MorphismProperty.Over.isoMk (Opens.inclusionTopIso U.left) rfl
  exact inferInstanceAs (IsIso i.hom)

/-- Transfer vanishing from an open cover back to the actual chart. -/
theorem vanish_whole (h : V = ⊤) (n : ℕ) (v : Subsingleton (Ext.{2} ((F).obj V) E n)) :
    Subsingleton (Ext.{2} ((freeYoneda.{1} (K)).obj U) E n) := by
  have := whole_iso U V h
  have : Subsingleton (Ext.{2} ((freeYoneda.{1} (K)).obj (part U V)) E n) := v
  exact Function.Injective.subsingleton
    (precomp_bijective.{2} ((freeYoneda.{1} (K)).map (inc U V)) E n).1

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
