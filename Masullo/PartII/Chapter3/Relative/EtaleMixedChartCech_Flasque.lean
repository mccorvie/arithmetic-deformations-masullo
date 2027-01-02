module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_LocalCone
import Mathlib.Order.Preorder.Finite

/-!
# Flasque diagrams on the face poset

A section over all strict successors of a face is a compatible family
on the corresponding union of smaller opens. For a flasque sheaf it
extends to the face. We isolate this property of the diagram and check
it first for injective diagrams.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open CategoryTheory Limits

universe u

variable {J : Type u} [PartialOrder J] {R : Type u} [CommRing R]

/-- Compatibility of a family over an upward closed part of the poset.
Values outside the specified set are unused. -/
@[expose] def Compatible (E : J ⥤ ModuleCat.{u} R) (U : Set J)
    (x : ∀ j, E.obj j) : Prop :=
  ∀ i ∈ U, ∀ j (t : i ⟶ j), E.map t (x i) = x j

/-- Every family over the strict successors of a vertex extends to that vertex. -/
@[expose] def Flasque (E : J ⥤ ModuleCat.{u} R) : Prop :=
  ∀ (i : J) (x : ∀ j, E.obj j), Compatible E (Set.Ioi i) x →
    ∃ a : E.obj i, ∀ j (h : i < j), E.map (homOfLE h.le) a = x j

section

private def support (R : Type u) [CommRing R] (i j : J) : Submodule R R where
  carrier := {x | x ≠ 0 → i < j}
  zero_mem' := fun h ↦ (h rfl).elim
  add_mem' := by
    intro x y hx hy h
    by_cases h₀ : x = 0
    · exact hy fun e ↦ h (by rw [h₀, e, add_zero])
    · exact hx h₀
  smul_mem' := fun r x hx h ↦ hx fun e ↦ h (by rw [e, smul_zero])

private def boundary (R : Type u) [CommRing R] (i : J) : J ⥤ ModuleCat.{u} R where
  obj j := ModuleCat.of R (support R i j)
  map {j k} t := ModuleCat.ofHom (Submodule.inclusion
    (show support R i j ≤ support R i k from fun _ h hn ↦ (h hn).trans_le (leOfHom t)))
  map_id _ := rfl
  map_comp _ _ := rfl

private def includeBoundary (R : Type u) [CommRing R] (i : J) :
    boundary R i ⟶ (Functor.const J).obj (ModuleCat.of R R) where
  app j := ModuleCat.ofHom (support R i j).subtype
  naturality _ _ _ := rfl

private theorem includeBoundary_mono (R : Type u) [CommRing R] (i : J) :
    Mono (includeBoundary R i) := by
  have (j : J) : Mono ((includeBoundary R i).app j) :=
    (ModuleCat.mono_iff_injective _).mpr (Submodule.subtype_injective _)
  exact NatTrans.mono_of_mono_app _

private def boundaryMap (E : J ⥤ ModuleCat.{u} R) (i : J) (x : ∀ j, E.obj j)
    (h : Compatible E (Set.Ioi i) x) : boundary R i ⟶ E where
  app j := ModuleCat.ofHom ((LinearMap.toSpanSingleton R (E.obj j) (x j)).comp
    (support R i j).subtype)
  naturality j k t := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun a ↦ ?_
    change a.val • x k = (E.map t).hom (a.val • x j)
    rw [map_smul]
    by_cases ha : a.val = 0
    · rw [ha, zero_smul, zero_smul]
    · exact congrArg (a.val • ·) (h j (a.property ha) k t).symm

/-- An injective diagram extends all matching families. -/
theorem flasque_injective (E : J ⥤ ModuleCat.{u} R) [Injective E] : Flasque E := by
  intro i x h
  have := includeBoundary_mono R i
  let t := Injective.factorThru (boundaryMap E i x h) (includeBoundary R i)
  have e : includeBoundary R i ≫ t = boundaryMap E i x h := Injective.comp_factorThru _ _
  refine ⟨t.app i (1 : R), fun j hj ↦ ?_⟩
  have l : E.map (homOfLE hj.le) (t.app i (1 : R)) = t.app j (1 : R) :=
    ConcreteCategory.congr_hom (t.naturality (homOfLE hj.le)).symm (1 : R)
  let b : support R i j := ⟨1, fun _ ↦ hj⟩
  have r : t.app j (1 : R) = (1 : R) • x j := ConcreteCategory.congr_hom
    (NatTrans.congr_app e j) b
  exact l.trans (r.trans (one_smul _ _))

end

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
