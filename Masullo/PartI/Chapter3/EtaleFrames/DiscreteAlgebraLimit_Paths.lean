module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Cells
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic

/-!
# Extending homotopies over a base one cell at a time

The cellwise extension theorem, applied to paths. A homotopy over the base which is given on a
subcomplex and at one end of the interval extends as soon as this is so for each missing cell. A
condition on the edges traced out by chosen vertices is carried along.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

section Paths

variable {A B X S Z Z' : SSet.{u}}

/-- The inclusion of `Z` in the cylinder on `Z` at the end `i`. -/
@[expose] def atEnd (i : Fin 2) (Z : SSet.{u}) : Z ⟶ Δ[1] ⊗ Z :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Z)

/-- The edge traced out by the vertex `z` in a homotopy. -/
@[expose] def track (H : Δ[1] ⊗ Z ⟶ X) (z : Z _⦋0⦌) : X _⦋1⦌ :=
  yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const z) ≫ H)

theorem atEnd_natural (i : Fin 2) (f : Z ⟶ Z') : atEnd i Z ≫ Δ[1] ◁ f = f ≫ atEnd i Z' := by
  ext : 1 <;> simp [atEnd]

@[reassoc (attr := simp)]
theorem atEnd_fst (i : Fin 2) :
    atEnd i Z ≫ fst Δ[1] Z = SSet.const (stdSimplex.obj₀Equiv.symm i) := by simp [atEnd]

@[reassoc (attr := simp)]
theorem atEnd_snd (i : Fin 2) : atEnd i Z ≫ snd Δ[1] Z = 𝟙 Z := by simp [atEnd]

theorem track_whisker (f : Z ⟶ Z') (H : Δ[1] ⊗ Z' ⟶ X) (z : Z _⦋0⦌) :
    track (Δ[1] ◁ f ≫ H) z = track H (f.app _ z) := by
  simp [track]

theorem track_comp (H : Δ[1] ⊗ Z ⟶ X) (g : X ⟶ S) (z : Z _⦋0⦌) :
    track (H ≫ g) z = g.app _ (track H z) := by
  simp only [track, ← yonedaEquiv_comp, Category.assoc]

private def endpoint (i : Fin 2) (X : SSet.{u}) : (ihom Δ[1]).obj X ⟶ X :=
  atEnd i _ ≫ (ihom.ev Δ[1]).app X

private theorem comp_endpoint (i : Fin 2) (f : Z ⟶ (ihom Δ[1]).obj X) :
    f ≫ endpoint i X = atEnd i Z ≫ uncurry f := by
  rw [endpoint, ← Category.assoc, ← atEnd_natural, Category.assoc, uncurry_eq]

private theorem track_uncurry (f : Z ⟶ (ihom Δ[1]).obj X) (z : Z _⦋0⦌) :
    track (uncurry f) z = yonedaEquiv (ihomObj₀Equiv Δ[1] X (f.app _ z)) := by
  rw [ihomObj₀Equiv_app]
  rfl

/-- **Cellwise extension of a homotopy.** Let `x : B ⟶ X` be the end `i` of the desired homotopy,
`b` its image in the base, and `a` the homotopy on the subcomplex `A`. If every cell of `B`
outside `A` admits an extension, with the condition `G` on the edges traced out by the vertices in
`P`, then so does `B`. -/
theorem exists_homotopy_of_cells {A : B.Subcomplex} (i : Fin 2) (p : X ⟶ S)
    (b : Δ[1] ⊗ B ⟶ S) (x : B ⟶ X) (a : Δ[1] ⊗ (A : SSet) ⟶ X)
    (hab : a ≫ p = Δ[1] ◁ A.ι ≫ b) (hax : atEnd i _ ≫ a = A.ι ≫ x)
    (P : B _⦋0⦌ → Prop) (G : X _⦋1⦌ → Prop)
    (hG : ∀ v : (A : SSet) _⦋0⦌, P v.val → G (track a v))
    (cell : ∀ (n : ℕ) (c : Δ[n] ⟶ B), yonedaEquiv c ∉ A.obj _ →
      ∀ t : Δ[1] ⊗ (∂Δ[n] : SSet) ⟶ X, t ≫ p = Δ[1] ◁ ∂Δ[n].ι ≫ Δ[1] ◁ c ≫ b →
        atEnd i _ ≫ t = ∂Δ[n].ι ≫ c ≫ x →
        (∀ v : (∂Δ[n] : SSet) _⦋0⦌, P (c.app _ v.val) → G (track t v)) →
          ∃ s : Δ[1] ⊗ Δ[n] ⟶ X, Δ[1] ◁ ∂Δ[n].ι ≫ s = t ∧ s ≫ p = Δ[1] ◁ c ≫ b ∧
            atEnd i _ ≫ s = c ≫ x ∧ ∀ v, P (c.app _ v) → G (track s v)) :
    ∃ H : Δ[1] ⊗ B ⟶ X, Δ[1] ◁ A.ι ≫ H = a ∧ H ≫ p = b ∧ atEnd i _ ≫ H = x ∧
      ∀ v, P v → G (track H v) := by
  let q : (ihom Δ[1]).obj X ⟶ (ihom Δ[1]).obj S ⊗ X :=
    lift ((ihom Δ[1]).map p) (endpoint i X)
  have hq {Z : SSet.{u}} (f : Z ⟶ (ihom Δ[1]).obj X) (g : Δ[1] ⊗ Z ⟶ S) (y : Z ⟶ X) :
      f ≫ q = lift (curry g) y ↔ uncurry f ≫ p = g ∧ atEnd i _ ≫ uncurry f = y := by
    rw [← comp_endpoint, ← uncurry_natural_right, ← eq_curry_iff]
    constructor
    · intro h
      have h₁ := congrArg (· ≫ fst _ _) h
      have h₂ := congrArg (· ≫ snd _ _) h
      simp only [q, Category.assoc, lift_fst, lift_snd] at h₁ h₂
      exact ⟨h₁, h₂⟩
    · rintro ⟨h₁, h₂⟩
      ext : 1 <;> simp [q, h₁, h₂]
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_lift_of_cells (A := A) q (lift (curry b) x) (curry a) (by
      have h : A.ι ≫ lift (curry b) x = lift (curry (Δ[1] ◁ A.ι ≫ b)) (A.ι ≫ x) := by
        rw [comp_lift, curry_natural_left]
      rw [h, hq, uncurry_curry]
      exact ⟨hab, hax⟩) P (fun e ↦ G (yonedaEquiv (ihomObj₀Equiv Δ[1] X e))) (fun v hv hPv ↦ by
      rw [← track_uncurry, uncurry_curry]
      exact hG ⟨v, hv⟩ hPv) (fun n c hc t ht hP ↦ by
      have h : ∂Δ[n].ι ≫ c ≫ lift (curry b) x =
          lift (curry (Δ[1] ◁ ∂Δ[n].ι ≫ Δ[1] ◁ c ≫ b)) (∂Δ[n].ι ≫ c ≫ x) := by
        rw [comp_lift, comp_lift, curry_natural_left, curry_natural_left]
      rw [h, hq] at ht
      obtain ⟨s, hs₁, hs₂, hs₃, hs₄⟩ := cell n c hc (uncurry t) ht.1 ht.2 (fun v hv ↦ by
        rw [track_uncurry]
        exact hP v hv)
      refine ⟨curry s, ?_, ?_, fun v hv ↦ ?_⟩
      · rw [← curry_natural_left, hs₁, curry_uncurry]
      · have h' : c ≫ lift (curry b) x = lift (curry (Δ[1] ◁ c ≫ b)) (c ≫ x) := by
          rw [comp_lift, curry_natural_left]
        rw [h', hq, uncurry_curry]
        exact ⟨hs₂, hs₃⟩
      · rw [← track_uncurry, uncurry_curry]
        exact hs₄ v hv)
  have hl := (hq l b x).1 hl₂
  refine ⟨uncurry l, ?_, hl.1, hl.2, fun v hv ↦ ?_⟩
  · rw [← uncurry_natural_left, hl₁, uncurry_curry]
  · rw [track_uncurry]
    exact hl₃ v hv

end Paths

end Masullo.Complete.EInfinity.SectionLimit
