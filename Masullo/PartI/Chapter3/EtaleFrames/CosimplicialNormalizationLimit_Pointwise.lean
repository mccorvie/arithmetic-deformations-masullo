module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Equivalence
import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Sections
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling

/-!
# Limits of coherent functors on a nerve are pointwise

Let `Y` be a quasicategory and let `C` be a category. A cone of functors from the nerve of `C` to
`Y` is a limit cone when its value at every object of `C` is one. If the values of a diagram of
functors have limits, then the diagram has a limit, which is computed pointwise.

Paper: Complete, I.1.6.4.3, p. 46. This is the form in which the totalization of a cosimplicial
algebra depends on parameters.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

variable {K Y : SSet.{u}}

/-- An isomorphism preserves and detects limit cones. -/
theorem isLimitCone_comp_isIso_iff {P : SSet.{u}} (e : P ⟶ Y) [IsIso e]
    (c : join Δ[0] K ⟶ P) : IsLimitCone (c ≫ e) ↔ IsLimitCone c :=
  isLimitCone_comp_iff_of_rlp (fun _ _ _ _ ↦ inferInstance) c

/-- The projection of a product with a quasicategory is a coCartesian fibration. -/
theorem coCartesianFibration_fst [Quasicategory Y] (B : SSet.{u}) :
    CoCartesianFibration (fst B Y) := by
  have hT := Limits.terminalIsTerminal (C := SSet.{u})
  have hi : InnerFibration (hT.from Y) := by
    rw [hT.hom_ext (hT.from Y) (Limits.terminal.from Y)]
    infer_instance
  have : CoCartesianFibration (hT.from Y) :=
    { hi with
      exists_isCoCartesian_lift := fun {x t} e ↦ by
        obtain rfl : (hT.from Y).app _ x = t :=
          SSet.yonedaEquiv.symm.injective (hT.hom_ext _ _)
        exact ⟨x, .id x, (Edge.isEquivalence_iff_isCoCartesian _ _ hT).1 (Edge.isEquivalence_id x),
          SSet.yonedaEquiv.symm.injective (hT.hom_ext _ _)⟩ }
  exact .of_isPullback (IsPullback.of_is_product' (tensorProductIsBinaryProduct B Y) hT).flip

/-- Evaluation at a vertex is natural in the target. -/
@[reassoc]
theorem map_evalAt {S Y' : SSet.{u}} (f : Y ⟶ Y') (s : S _⦋0⦌) :
    (ihom S).map f ≫ evalAt s Y' = evalAt s Y ≫ f := by
  have h : S ◁ (ihom S).map f ≫ (ihom.ev S).app Y' = (ihom.ev S).app Y ≫ f :=
    (ihom.ev S).naturality f
  rw [evalAt_eq, evalAt_eq, Category.assoc, ← h, comp_lift_assoc, SSet.comp_const,
    Category.comp_id, lift_whiskerLeft_assoc, Category.id_comp]

section Value

variable (Y) {S : SSet.{u}} (s : S _⦋0⦌)

/-- The fibre of a projection is the other factor. -/
private noncomputable def value : (fiber (fst S Y) s : SSet) ⟶ Y := (fiber _ s).ι ≫ snd _ _

private theorem isIso_value : IsIso (value Y s) :=
  ⟨fiber.lift (lift (SSet.const s) (𝟙 Y)) _ s (lift_fst _ _), by
    rw [value, ← cancel_mono (fiber _ s).ι, Category.assoc, fiber.lift_ι, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, comp_const]
      exact (fiber.ι_comp _ _).symm
    · rw [Category.assoc, lift_snd, Category.comp_id], by
    rw [value, fiber.lift_ι_assoc, lift_snd]⟩

private theorem evalSection_value :
    (ihomOver.fstIso (𝟙 S) Y).inv ≫ evalSection (fst S Y) s ≫ value Y s = evalAt s Y := by
  have h₁ : lift (SSet.const s) (𝟙 _) ≫ (ihomOver.homEquiv
      (ihomOver.fstIso (𝟙 S) Y).inv).val ≫ snd _ _ = evalAt s Y := by
    refine (congrArg (fun k ↦ lift (SSet.const s) (𝟙 _) ≫ k ≫ snd _ _)
      (ihomOver.homEquiv_fstIso_inv_coe (f := 𝟙 S) Y)).trans ?_
    rw [lift_snd, evalAt_eq]
  rw [value, reassoc_of% (comp_evalSection_ι (p := fst S Y) (ihomOver.fstIso (𝟙 S) Y).inv s), h₁]

end Value

variable {C : Type u} [Category.{u} C]

/-- **A pointwise limit of coherent functors is a limit.** A cone of coherent functors on the nerve
of `C` is a limit cone when its value at every object of `C` is one. -/
theorem isLimitCone_of_evalAt_vertex [Quasicategory Y] {c : join Δ[0] K ⟶ (ihom (nerve C)).obj Y}
    (h : ∀ s, IsLimitCone (c ≫ evalAt s Y)) : IsLimitCone c := by
  have := coCartesianFibration_fst (Y := Y) (nerve C)
  rw [← isLimitCone_comp_isIso_iff (ihomOver.fstIso (𝟙 (nerve C)) Y).inv c]
  refine isLimit_of_pointwise (p := fst (nerve C) Y) _ fun s ↦ ?_
  have := isIso_value Y s
  have h' := h s
  rw [← evalSection_value, ← Category.assoc, ← Category.assoc, isLimitCone_comp_isIso_iff,
    isLimitCone_iff_exists (q := (join.inr _ _ ≫ c ≫ (ihomOver.fstIso (𝟙 (nerve C)) Y).inv) ≫
      evalSection _ s) (by simp only [Category.assoc])] at h'
  obtain ⟨d, hd, hd'⟩ := h'
  exact ⟨d, hd, by rw [hd', Equiv.apply_symm_apply]⟩

/-- **Limits of coherent functors exist pointwise.** If the values of a diagram of coherent functors
on the nerve of `C` have limit cones, then the diagram has a limit cone, and its value at every
object of `C` is a limit cone. The limit is a coherent functor on the nerve of `C`. -/
theorem exists_isLimitCone_of_evalAt_vertex [Quasicategory Y] (G : K ⟶ (ihom (nerve C)).obj Y)
    (h : ∀ s, ∃ e : join Δ[0] K ⟶ Y, join.inr _ _ ≫ e = G ≫ evalAt s Y ∧ IsLimitCone e) :
    ∃ c : join Δ[0] K ⟶ (ihom (nerve C)).obj Y, join.inr _ _ ≫ c = G ∧ IsLimitCone c ∧
      ∀ s, IsLimitCone (c ≫ evalAt s Y) := by
  have := coCartesianFibration_fst (Y := Y) (nerve C)
  obtain ⟨d, -, hd⟩ := exists_isLimit_of_pointwise (p := fst (nerve C) Y)
    (G ≫ (ihomOver.fstIso (𝟙 (nerve C)) Y).inv) fun s ↦ by
      have := isIso_value Y s
      obtain ⟨e, he, hl⟩ := h s
      have h' : IsLimitCone (e ≫ inv (value Y s)) := (isLimitCone_comp_isIso_iff _ _).2 hl
      obtain ⟨d, hd, -⟩ := (isLimitCone_iff_exists (q := (G ≫
        (ihomOver.fstIso (𝟙 (nerve C)) Y).inv) ≫ evalSection _ s) (by
          rw [reassoc_of% he, ← evalSection_value]
          simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id])).1 h'
      exact ⟨d, hd⟩
  have hv (s) : IsLimitCone (((slice.objEquiv d).val ≫
      (ihomOver.fstIso (𝟙 (nerve C)) Y).hom) ≫ evalAt s Y) := by
    have := isIso_value Y s
    obtain ⟨e, he, he'⟩ := hd s
    rw [← evalSection_value, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
      isLimitCone_comp_isIso_iff, ← he']
    exact (isLimitCone_objEquiv e).2 he
  exact ⟨_, by rw [← Category.assoc, (slice.objEquiv d).property, Category.assoc, Iso.inv_hom_id,
    Category.comp_id], isLimitCone_of_evalAt_vertex hv, hv⟩

end Masullo.Complete.EInfinity.SectionLimit
