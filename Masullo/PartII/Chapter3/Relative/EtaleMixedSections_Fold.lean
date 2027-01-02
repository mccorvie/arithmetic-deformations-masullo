module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSections_Labels

/-!
# The extra codegeneracy on the mixed presentation frames
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.Sections

open AlgebraicGeometry CategoryTheory Limits
open Masullo.PartII.Chapter2 (Chart chartScalars)
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}
  {M L T : MixedChart g f}

variable (M) (b : SimplexCategory)

local notation "W" => enlarged M
local notation "absF" => Functor.obj (baseFrame (fibreStructure f M.base)) (MixedChart.fibre (enlarged M), b)
local notation "mix(" n ")" => MixedChart.frame (enlarged M) n (SimplexCategory.len b)

/-- The base simplex diagram of frames with a fixed fibre simplex. -/
@[expose] def row : SimplexCategory ⥤ Frame G :=
  Prod.sectR (enlarged M) SimplexCategory ⋙
    Prod.sectL (MixedChart g f × SimplexCategory) b ⋙ mixedFrame g f

/-- The augmentation retaining all fibre variables. -/
@[expose] def insert (n : ℕ) : absF ⟶ mix(n) :=
  ⟨(W).inFibre n b.len, fun x hx ↦ show (W).evaluation n b.len
    (MvPolynomial.rename ((W).inFibre n b.len) x) = 0 from ((W).evaluation_inFibre n b.len x).trans hx⟩

/-- Collapse the only base slot into the zeroth fibre slot. -/
@[expose] def last : (W).Variables 0 b.len → (W).fibre.Variables b.len :=
  Sum.elim (fun i ↦ (0, pulled M i.2)) id

/-- Collapse the first base slot and lower all the other base indices. -/
@[expose] def lower (n : ℕ) : (W).Variables (n+1) b.len → (W).Variables n b.len :=
  Sum.elim (fun i ↦ Fin.cases (Sum.inr (0, pulled M i.2))
    (fun j ↦ Sum.inl (j, i.2)) i.1) Sum.inr

theorem preserves {R : Type u} [CommRing R] {I J : Type u}
    (c : A →+* R) (x : I → R) (y : J → R) (q : I → J) (h : ∀ i, y (q i) = x i) :
    RingHom.ker (MvPolynomial.eval₂Hom c x) ≤
      (RingHom.ker (MvPolynomial.eval₂Hom c y)).comap (MvPolynomial.rename (R := A) q) := by
  intro p hp
  change MvPolynomial.eval₂Hom c y (MvPolynomial.rename q p) = 0
  rw [MvPolynomial.eval₂Hom_rename, show y ∘ q = x from funext h]
  exact hp

/-- Paper: Complete II.3.5.2.3, p. 191. Collapse at the augmentation
preserves the ideal and hence gives a substitution of frames. -/
@[expose] def retract : mix(0) ⟶ absF :=
  ⟨last M b, by
    have h := preserves
      ((chartScalars (fibreStructure f M.base) M.fibre.U).comp (Ideal.Quotient.mk G.I))
      ((W).generator 0 b.len) (fun i : (W).fibre.Variables b.len ↦ i.2.val) (last M b) (by rintro (i|j) <;> rfl)
    exact h⟩

/-- Paper: Complete II.3.5.2.3, p. 191. The extra codegeneracy in
positive base degrees is a substitution preserving the ideal. -/
@[expose] def collapse (n : ℕ) : mix(n+1) ⟶ mix(n) :=
  ⟨lower M b n, preserves
    ((chartScalars (fibreStructure f M.base) M.fibre.U).comp (Ideal.Quotient.mk G.I))
    ((W).generator (n+1) b.len) ((W).generator n b.len) (lower M b n) (by
      rintro (⟨i,v⟩|j)
      · cases i using Fin.cases <;> rfl
      · rfl)⟩

end Masullo.PartII.Chapter3.EtaleMixed.Sections
