module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmoothRetract
public import Masullo.PartII.Chapter3.Relative.EtaleMixedVerticalForms

/-!
# The joint smooth presentation

Complete II.3.5.2.2, p. 189, and GB §3.2, p. 10. Use the same category of
complexes for both sides of the comparison. The auxiliary reverse arrows
used to prove the quasi-isomorphisms do not enter the comparison maps.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.JointForms

open CategoryTheory CategoryTheory.Limits CrystalPresentation
open scoped TensorProduct

universe u
variable {A : DividedPowerRing.{u}} {S : CrisBase A}
variable (P B : CrystalPresentation S)

open Algebra.TensorProduct in
/-- The joint presentation sends a pure tensor to the product of its two images. -/
@[expose] def joint : CrystalPresentation S where
  P := P.P ⊗[A] B.P
  smooth := Algebra.Smooth.comp A P.P _
  π := lift P.π B.π (fun _ _ ↦ Commute.all _ _)
  surjective := by
    intro x
    obtain ⟨p, rfl⟩ := P.surjective x
    exact ⟨p ⊗ₜ[A] (1 : B.P), by rw [lift_tmul, map_one, mul_one]⟩

/-- The first inclusion of presentation algebras. -/
@[expose] def left : P.P →ₐ[A] (joint P B).P := Algebra.TensorProduct.includeLeft

/-- The second inclusion of presentation algebras. -/
@[expose] def right : B.P →ₐ[A] (joint P B).P := Algebra.TensorProduct.includeRight

/-- The first inclusion preserves the closed quotient. -/
theorem left_over : (joint P B).π.comp (left P B) = P.π :=
  Algebra.TensorProduct.lift_comp_includeLeft P.π B.π (fun _ _ ↦ Commute.all _ _)

/-- The second inclusion preserves the closed quotient. -/
theorem right_over : (joint P B).π.comp (right P B) = B.π :=
  Algebra.TensorProduct.lift_comp_includeRight' P.π B.π (fun _ _ ↦ Commute.all _ _)

variable [Algebra.FiniteType A S.R]

/-- Paper: GB §3.2, p. 10. The tower of structure-coefficient de Rham complexes. -/
@[expose] def tower : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} A) ℕ :=
  P.factorialTower ⋙ VerticalForms.D S

/-- Paper: GB (6.2.1), p. 32. The ordinary inverse limit for the affine presentation. -/
@[expose] def L : CochainComplex (ModuleCat.{u} A) ℕ := limit (tower P)

variable {P B}

/-- Substitution over a fixed base and fixed closed quotient. -/
@[expose] def map (f : P.P →ₐ[A] B.P) (hf : B.π.comp f = P.π) : L P ⟶ L B :=
  lim.map (Functor.whiskerRight (factorialTowerMap f hf) (VerticalForms.D S))

/-- Projection of a substitution to a finite order. -/
theorem map_π (f : P.P →ₐ[A] B.P) (hf : B.π.comp f = P.π) (n : ℕᵒᵖ) :
    map f hf ≫ limit.π (tower B) n =
      limit.π (tower P) n ≫ (VerticalForms.D S).map ((factorialTowerMap f hf).app n) :=
  limMap_π (Functor.whiskerRight (factorialTowerMap f hf) (VerticalForms.D S)) n

/-- The identity substitution induces the identity on the limit. -/
theorem map_id (P : CrystalPresentation S) :
    map (P := P) (B := P) (AlgHom.id A P.P) rfl = 𝟙 (L P) := by
  let F := (Functor.whiskeringRight ℕᵒᵖ _ _).obj (VerticalForms.D S) ⋙ lim
  exact (congrArg F.map (factorialTowerMap_id P)).trans (F.map_id _)

/-- Successive substitutions act by composition, in particular for the
cosimplicial maps between tensor powers. -/
theorem map_comp {T : CrystalPresentation S}
    (f : P.P →ₐ[A] B.P) (hf : B.π.comp f = P.π)
    (g : B.P →ₐ[A] T.P) (hg : T.π.comp g = B.π) :
    map f hf ≫ map g hg =
      map (P := P) (B := T) (g.comp f) (by rw [← AlgHom.comp_assoc, hg, hf]) := by
  let F := (Functor.whiskeringRight ℕᵒᵖ _ _).obj (VerticalForms.D S) ⋙ lim
  exact (F.map_comp (factorialTowerMap f hf) (factorialTowerMap g hg)).symm.trans
    (congrArg F.map (factorialTowerMap_comp f hf g hg))

/-- Every substitution between smooth presentations of the same algebra
induces a quasi-isomorphism on completed forms. -/
theorem quasiIso_map (f : P.P →ₐ[A] B.P) (hf : B.π.comp f = P.π) :
    QuasiIso (map f hf) := by
  obtain ⟨_, _, ⟨a⟩, ⟨b⟩⟩ := P.framed_retract
  obtain ⟨_, _, ⟨c⟩, ⟨d⟩⟩ := B.framed_retract
  obtain ⟨g⟩ := B.nonempty_factorialTower_hom P
  exact VerticalForms.quasiIso a b c d (factorialTowerMap f hf) g

variable (P B)

/-- The left leg of the joint comparison. -/
@[expose] def inLeft : L P ⟶ L (joint P B) := map (left P B) (left_over P B)

/-- The right leg of the joint comparison. -/
@[expose] def inRight : L B ⟶ L (joint P B) := map (right P B) (right_over P B)

/-- Paper: Complete II.3.5.2.2, p. 189. Adjoining the second presentation
preserves the cohomology of the first. -/
theorem quasiIso_inLeft : QuasiIso (inLeft P B) := quasiIso_map _ (left_over P B)

/-- Paper: Complete II.3.5.2.2, p. 189. Adjoining the first presentation
preserves the cohomology of the second. -/
theorem quasiIso_inRight : QuasiIso (inRight P B) := quasiIso_map _ (right_over P B)

end Masullo.PartII.Chapter3.EtaleMixed.JointForms
