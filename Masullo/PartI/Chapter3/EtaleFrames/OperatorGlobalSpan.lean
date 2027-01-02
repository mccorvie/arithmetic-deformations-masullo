module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalTriangle
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTotalRoof_Span

/-!
# Simultaneous descent of the totalized algebra span

Paper: Complete I.3.5.3.1, pp. 102–103. Descend the entire triangle of
coherent functors with its specified cochain models.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit.Rows

open CategoryTheory Limits SSet SSet.HomotopyCategory
open OperatorDescent OperatorDescent.Strings Masullo.ADII.Higher
open scoped Simplicial

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "l" => WalkingSpan.Hom.fst
local notation "r" => WalkingSpan.Hom.snd

variable {R : CommRingCat.{0}} {J : Type} [Category.{0} J]
variable {S K : Type 1} [SmallCategory S] [SmallCategory K]
variable {A B C : S × J ⥤ ChainAlgebra R}
variable {P : S ⥤ K} {a : C ⟶ A} {b : C ⟶ B}

local notation "D₀" => TotalLoc.derivedAlgebras R

/-- Both legs and the fraction come from the same triangle of diagrams on the
base, witnessed by a single equivalence over the category of covers. -/
@[expose] def Joint (t : Realization P a b) {U : nerve K ⟶ (D₀).obj}
    (i : Edge pt(U) pt(t.descent.source)) (j : Edge pt(U) pt(t.descent.target)) : Prop :=
  ∃ (v : Edge.CompStruct (move t.total l) t.descent.comparison (move t.total r))
    (w : Edge.CompStruct i t.descent.arrow j),
    Equivalent _ (triangles v.simplex) (nerveMap P ≫ triangles w.simplex)

theorem joint_faces (t : Realization P a b) {U : nerve K ⟶ (D₀).obj}
    {i : Edge pt(U) pt(t.descent.source)} {j : Edge pt(U) pt(t.descent.target)}
    (h : Joint t i j) :
    homMk i ≫ homMk t.descent.arrow = homMk j ∧
    Equivalent _ (arrows (move t.total l)) (nerveMap P ≫ arrows i) ∧
    Equivalent _ (arrows (move t.total r)) (nerveMap P ≫ arrows j) := by
  obtain ⟨v, w, hw⟩ := h
  exact ⟨homMk_comp_homMk w, face_along P hw 2 _ _ v.d₂ w.d₂,
    face_along P hw 1 _ _ v.d₁ w.d₁⟩

/-- Refine a realization to one that remembers the simultaneous descent of
the two legs. This keeps the original totalization, labels and fraction. -/
theorem joint_realization (t : Realization P a b)
    (hc : ∀ n : ℕ, Nonempty (Contraction P n)) (hp : ∀ Y, ∃ X, P.obj X = Y)
    (hs : Stable A P) (ha : Good a) (hb : Good b) :
    ∃ (z : Realization P a b) (U : nerve K ⟶ (D₀).obj) (i : Edge pt(U) pt(z.descent.source))
      (j : Edge pt(U) pt(z.descent.target)), Joint z i j ∧ i.IsEquivalence ∧ j.IsEquivalence := by
  have := (TotalLoc.derivedAlgebras R).property
  have hi := move_equiv t.total l ha
  have hj := move_equiv t.total r hb
  have hk : t.descent.comparison.IsEquivalence := by
    have := hi.isIso_homotopyCategoryHomMk
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk,
      ← isIso_comp_left_iff (homMk (move t.total l)), t.descent.triangle]
    exact hj.isIso_homotopyCategoryHomMk
  have hinv : hi.invStruct.inv.IsEquivalence :=
    Edge.InvStruct.isEquivalence ⟨move t.total l, hi.invStruct.invHomId, hi.invStruct.homInvId⟩
  have hA : Inverts P (row t.total .left) :=
    fun _ _ g hg => row_invert t.total .left g ((stable_iff _ P).mp hs g hg)
  have hC : Inverts P (row t.total .zero) :=
    fun _ _ g hg => invert_transfer hinv (nerve.edgeMk g) (hA g hg)
  have hB : Inverts P (row t.total .right) :=
    fun _ _ g hg => invert_transfer hj (nerve.edgeMk g) (hC g hg)
  obtain ⟨U, V, W, i, k, j, v, w, hw⟩ := descend_triangle P hc (move t.total l)
    t.descent.comparison (move t.total r) t.descent.triangle hC hA hB
  have h₀ := face_along P hw 0 t.descent.comparison k v.d₀ w.d₀
  let z : Realization P a b := ⟨t.total, t.marks, t.descent.comparison, t.descent.triangle,
    V, W, k, h₀, reflect_arrow P hp hk h₀⟩
  exact ⟨z, U, i, j, ⟨v, w, hw⟩,
    reflect_arrow P hp hi (face_along P hw 2 _ i v.d₂ w.d₂),
    reflect_arrow P hp hj (face_along P hw 1 _ j v.d₁ w.d₁)⟩

end Masullo.Complete.EInfinity.CechLimit.Rows
