module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Nullary

/-! # The singleton inclusion does not preserve the nullary cochain operation -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Limits MonoidalCategory HomologicalComplex HomologicalComplex₂ Opposite
open AlgebraicTopology AlgebraicTopology.DoldKan SimplicialShuffle
open Masullo.ADII.Higher BarrattEccles InjectionBar InjectionBar.Element External Equiv
open scoped Mixed DoldKan Simplicial TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

namespace RealizationBE
variable {R : CommRingCat.{0}}
local notation "C" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "c" => ComplexShape.up ℤ
local notation "πₙ" => PInftyToNormalizedMooreComplex

variable (A : ChainAlgebra R)
local notation "pt" => FintypeCat.of (Fin 1)
local notation "ord" n => FintypeCat.of (Fin n)
local notation "F" => constantFlag 1 ⦋0⦌
local notation "G₀" => constantFlag 0 ⦋0⦌
local notation "X" => replacement A

private theorem column_injective (K : HomologicalComplex₂ (ModuleCat.{0} R) c c) :
    Function.Injective (ιTotal K c 0 0 0 (zero_add 0)) := by
  let f (i j : ℤ) (h : i + j = 0) : (K.X i).X j ⟶ (K.X 0).X 0 :=
    if e : i = 0 then eqToHom (by subst i; rw [zero_add] at h; subst j; rfl) else 0
  let g := K.totalDesc (c₁₂ := c) (i₁₂ := 0) f
  have he : ιTotal K c 0 0 0 (zero_add 0) ≫ g = 𝟙 _ := by
    rw [ι_totalDesc]
    simp only [f, dite_eq_left rfl, eqToHom_refl]
  exact Function.LeftInverse.injective (show Function.LeftInverse g _ from
    fun x ↦ ConcreteCategory.congr_hom he x)

private theorem zero_injective (B : SimplicialObject C) :
    Function.Injective ((includeZero B).f 0) := by
  have hp : IsIso ((πₙ B).f 0) := by
    refine ⟨(inclusionOfMooreComplexMap B).f 0, ?_, ?_⟩
    · erw [← comp_f, PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap]
      rfl
    · erw [← comp_f, inclusion_projection, id_f]
      rfl
  have hi : Function.Injective (((πₙ B).f 0).f 0) := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hj : Function.Injective ((rowIso B 0).inv.f 0) := (ModuleCat.mono_iff_injective _).mp inferInstance
  rw [includeZero_f]
  exact (column_injective ((mooreRows R).obj B)).comp (hj.comp hi)

/-- Projecting to the empty-set summand detects the strict unit. -/
theorem unit_not_singleton (hu : A.unit ≠ 0) (x : (A.level pt).X 0) :
    (singleton A).f 0 x ≠ (realizationBEAlgebra A).one := by
  classical
  intro h
  erw [unit_empty, singleton, comp_f, comp_f, ModuleCat.comp_apply, ModuleCat.comp_apply] at h
  have he := zero_injective X h
  let π : row A ⦋0⦌ ⟶ A.level (ord 0) := Sigma.desc (fun H : Flag ⦋0⦌ ↦
    if e : H = G₀ then eqToHom (by subst H; rfl) else 0)
  have hf : F ≠ G₀ := fun h ↦ Nat.one_ne_zero (congrArg (fun H : Flag ⦋0⦌ ↦ H.size 0) h)
  have h₁ : ι A F ≫ π = 0 := by
    erw [ι, Sigma.ι_comp_desc, dite_eq_right hf]
  have h₀ : ι A G₀ ≫ π = 𝟙 _ := by
    erw [ι, Sigma.ι_comp_desc, dite_eq_left rfl, eqToHom_refl]
  have ht : ((ι A F ≫ π).f 0) x = ((ι A G₀ ≫ π).f 0) A.unit := congrArg (π.f 0) he
  erw [h₁, h₀, zero_f, id_f] at ht
  exact hu ht.symm

/-- No normalized cochain map factoring through this singleton inclusion can
satisfy the restriction test when the coefficient unit is nonzero. -/
theorem not_preservesVertices (hu : A.unit ≠ 0) (B : CosimplicialObject (CommAlgCat.{0} R))
    (f : (totalization R).obj B ⟶ A.level pt) :
    ¬ PreservesVertices B (realizationBEAlgebra A) (f ≫ singleton A) := by
  intro h
  let g := f ≫ singleton A
  have t := h (fun _ : Fin 0 ↦ 0) (by simp : ∑ _ : Fin 0, 0 = (0 : ℕ))
    (vertex R 1 1) (fun i ↦ Fin.elim0 i)
  have he : (fun i : Fin 0 ↦ (⟨(0 : ℕ), g.f _ (cochain B 0 (Fin.elim0 i))⟩ :
      Σ j : ℤ, ↥((realizationBEAlgebra A).X.X j))) = Fin.elim0 := funext (fun i ↦ Fin.elim0 i)
  erw [he] at t
  have hu' := eq_of_heq (Sigma.mk.inj (t.symm.trans (realizationBEAlgebra A).laws.nullary)).2
  exact unit_not_singleton A hu _ hu'

/-- In particular the obstruction occurs for the discrete algebra of every
nontrivial commutative algebra, including the base ring itself. -/
theorem discrete_obstruction (D : DiscreteAlgebras R) (U : CommAlgCat.{0} R) [Nontrivial U]
    (f : (totalization R).obj ((Functor.const _).obj U) ⟶ (D.embed.obj U).level pt) :
    ¬ PreservesVertices ((Functor.const _).obj U) (realizationBEAlgebra (D.embed.obj U))
      (f ≫ singleton (D.embed.obj U)) := by
  apply not_preservesVertices
  intro h
  have he := D.unit_value U
  rw [h, map_zero] at he
  exact zero_ne_one he

end RealizationBE
end Masullo.Complete.EInfinity
