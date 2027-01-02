module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Flasque
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Lifting a family through a quotient with flasque kernel

Induct down the finite poset. At a new vertex the error of an arbitrary
lift is a matching family in the kernel on the strict successors.
Subtract an extension of that error.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open CategoryTheory Limits

universe u

variable {J : Type u} [PartialOrder J] {R : Type u} [CommRing R]
  (L : ShortComplex (J ⥤ ModuleCat.{u} R))

section

private theorem pointwise (h : L.ShortExact) (j : J) :
    Function.Injective (L.f.app j) ∧ Function.Surjective (L.g.app j) ∧
      Function.Exact (L.f.app j) (L.g.app j) := by
  let E := (evaluation J (ModuleCat.{u} R)).obj j
  have a := h.map_of_exact E
  exact ⟨(ModuleCat.mono_iff_injective (L.map E).f).mp a.mono_f,
    (ModuleCat.epi_iff_surjective (L.map E).g).mp a.epi_g,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp a.exact⟩

private theorem lift_one (h : L.ShortExact) (hf : Flasque L.X₁) (i : J)
    (b : L.X₃.obj i) (y : ∀ j, L.X₂.obj j) (hy : Compatible L.X₂ (Set.Ioi i) y)
    (e : ∀ j (hj : i < j), L.g.app j (y j) = L.X₃.map (homOfLE hj.le) b) :
    ∃ a : L.X₂.obj i, L.g.app i a = b ∧
      ∀ j (hj : i < j), L.X₂.map (homOfLE hj.le) a = y j := by
  classical
  obtain ⟨c, hc⟩ := (pointwise L h i).2.1 b
  have hx (j : J) : ∃ x : L.X₁.obj j, ∀ hj : i < j,
      L.f.app j x = L.X₂.map (homOfLE hj.le) c - y j := by
    by_cases hj : i < j
    · have hg : L.g.app j (L.X₂.map (homOfLE hj.le) c - y j) = 0 := by
        have en : L.g.app j (L.X₂.map (homOfLE hj.le) c) =
            L.X₃.map (homOfLE hj.le) (L.g.app i c) :=
          ConcreteCategory.congr_hom (L.g.naturality _) c
        rw [map_sub, en, hc, e j hj, sub_self]
      obtain ⟨x, hx⟩ := ((pointwise L h j).2.2 _).mp hg
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨0, fun h₀ ↦ (hj h₀).elim⟩
  choose x hx using hx
  have hxw : Compatible L.X₁ (Set.Ioi i) x := by
    intro j hj k t
    have hjk := lt_of_lt_of_le (show i < j from hj) (leOfHom t)
    apply (pointwise L h k).1
    refine (ConcreteCategory.congr_hom (L.f.naturality t) (x j)).trans ?_
    change L.X₂.map t (L.f.app j (x j)) = L.f.app k (x k)
    rw [hx j hj, hx k hjk, map_sub, hy j hj k t, ← ModuleCat.comp_apply, ← L.X₂.map_comp]
    rfl
  obtain ⟨z, hz⟩ := hf i x hxw
  refine ⟨c - L.f.app i z, ?_, fun j hj ↦ ?_⟩
  · have hz₀ : L.g.app i (L.f.app i z) = 0 :=
      ((pointwise L h i).2.2 _).mpr ⟨z, rfl⟩
    rw [map_sub, hc, hz₀, sub_zero]
  · have en : L.X₂.map (homOfLE hj.le) (L.f.app i z) =
        L.f.app j (L.X₁.map (homOfLE hj.le) z) :=
      ConcreteCategory.congr_hom (L.f.naturality _).symm z
    rw [map_sub, en, hz j hj, hx j hj, sub_sub_cancel]

end

variable [Finite J]

/-- A matching family on any upward closed set lifts when the kernel is flasque. -/
theorem lift_family (h : L.ShortExact) (hf : Flasque L.X₁) (U : Set J)
    (hu : IsUpperSet U) (x : ∀ j, L.X₃.obj j) (hx : Compatible L.X₃ U x) :
    ∃ y : ∀ j, L.X₂.obj j, Compatible L.X₂ U y ∧ ∀ j ∈ U, L.g.app j (y j) = x j := by
  classical
  let P := {V : Set J | V ⊆ U ∧ IsUpperSet V ∧ ∃ y : ∀ j, L.X₂.obj j,
    Compatible L.X₂ V y ∧ ∀ j ∈ V, L.g.app j (y j) = x j}
  have h₀ : ∅ ∈ P := ⟨Set.empty_subset _, isUpperSet_empty, fun _ ↦ 0,
    fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  obtain ⟨V, ⟨hv, hvu, y, hy, he⟩, hmax⟩ :=
    (Set.toFinite P).exists_maximal ⟨∅, h₀⟩
  by_cases e : U ⊆ V
  · exact ⟨y, fun j hj ↦ hy j (e hj), fun j hj ↦ he j (e hj)⟩
  obtain ⟨i, ⟨hi, hn⟩, hm⟩ := (Set.toFinite (U \ V)).exists_maximal
    (Set.not_subset.mp e)
  have hit {j : J} (hj : i < j) : j ∈ V :=
    by_contra fun h₀ ↦ hj.not_ge (hm ⟨hu hj.le hi, h₀⟩ hj.le)
  obtain ⟨a, ha, hw⟩ := lift_one L h hf i (x i) y (fun j hj ↦ hy j (hit hj))
    (fun j hj ↦ (he j (hit hj)).trans (hx i hi _ _).symm)
  let z := Function.update y i a
  have hz (j : J) (hj : j ∈ V) : z j = y j :=
    Function.update_of_ne (show j ≠ i from fun e ↦ hn (e ▸ hj)) _ _
  have hzi : z i = a := Function.update_self _ _ _
  have hV : insert i V ∈ P := by
    refine ⟨Set.insert_subset hi hv, ?_, z, ?_, ?_⟩
    · intro j k hjk hj
      rcases Set.mem_insert_iff.mp hj with rfl | hj
      · exact hjk.eq_or_lt.elim (fun e ↦ e ▸ Set.mem_insert _ _) (fun t ↦ .inr (hit t))
      · exact .inr (hvu hjk hj)
    · intro j hj k t
      rcases Set.mem_insert_iff.mp hj with rfl | hj
      · rcases (leOfHom t).eq_or_lt with rfl | hlt
        · rw [Subsingleton.elim t (𝟙 _), L.X₂.map_id]; rfl
        · rw [hzi, hz k (hit hlt)]
          exact hw k hlt
      · rw [hz _ hj, hz k (hvu (leOfHom t) hj)]
        exact hy j hj _ t
    · intro j hj
      rcases Set.mem_insert_iff.mp hj with rfl | hj
      · rw [hzi, ha]
      · rw [hz _ hj, he j hj]
  exact (hn (hmax hV (Set.subset_insert _ _) (Set.mem_insert _ _))).elim

/-- Quotients of flasque diagrams by flasque subdiagrams are flasque. -/
theorem flasque_quotient (h : L.ShortExact) (hf : Flasque L.X₁) (hg : Flasque L.X₂) :
    Flasque L.X₃ := by
  intro i x hx
  obtain ⟨y, hy, he⟩ := lift_family L h hf (Set.Ioi i) (IsUpperSet.Ioi i) x hx
  obtain ⟨a, ha⟩ := hg i y hy
  refine ⟨L.g.app i a, fun j hj ↦ ?_⟩
  exact (ConcreteCategory.congr_hom (L.g.naturality (homOfLE hj.le)).symm a).trans
    ((congrArg (L.g.app j) (ha j hj)).trans (he j hj))

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
