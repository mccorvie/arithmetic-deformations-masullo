module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedJointForms_Envelope
public import Masullo.PartII.Chapter3.Relative.EtaleMixedJointForms_Words
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Naturality of the joint comparison on completed forms

Complete II.3.5.2.2, p. 189. Both legs are quasi-isomorphisms over each
fixed base. A PD change of base gives vertical arrows into the complexes
with restricted scalars. The general square also applies to substitutions
between tensor powers of smooth presentations.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.JointForms

open CategoryTheory CategoryTheory.Limits CrystalPresentation

universe u
variable {A C : DividedPowerRing.{u}} {S : CrisBase A} {U : CrisBase C}
variable [Algebra.FiniteType A S.R] [Algebra.FiniteType C U.R]
variable {c : BaseMap S U} {P B : CrystalPresentation S} {Q D : CrystalPresentation U}

namespace Change

variable (p : Change c P Q) (b : Change c B D)

/-- Paper: GB §3.2, p. 10. The change of base on the tower of de Rham complexes. -/
@[expose] def levels : tower P ⟶ tower Q ⋙ restrict c.σ where
  app n := forms c.σ (p.level n.unop) (p.level_pd n.unop) (p.level_base n.unop)
  naturality _ _ a := forms_square c.σ (P.reduce (leOfHom a.unop)) (Q.reduce (leOfHom a.unop))
    (p.level_pd _) (p.level_base _) (p.level_pd _) (p.level_base _) (p.level_reduce _)

/-- Formula at each order and in each form degree, including degree zero. -/
theorem levels_word (n : ℕᵒᵖ) {k : ℕ} (m : (P.fiber n.unop).B)
    (w : Fin k → (P.fiber n.unop).B) :
    (p.levels.app n).f k (VerticalForms.word (P.fiber n.unop) m w) =
      VerticalForms.word (Q.fiber n.unop) (p.level n.unop m) (p.level n.unop ∘ w) :=
  forms_apply (X := P.fiber _) (Y := Q.fiber _) _ _ (p.level_pd _) (p.level_base _) m w

section

private theorem preserves (σ : A →+* C) :
    PreservesLimitsOfShape ℕᵒᵖ (restrict σ) := by
  have : PreservesLimitsOfSize.{u, u} (ModuleCat.restrictScalars.{u} σ) :=
    (ModuleCat.extendRestrictScalarsAdj.{u} σ).rightAdjoint_preservesLimits
  have := preservesSmallestLimits_of_preservesLimits (ModuleCat.restrictScalars.{u} σ)
  unfold restrict
  infer_instance

end

/-- Paper: GB (6.2.1), p. 32. The semilinear map on the inverse limit.
No invertibility of a scalar extension is required. -/
def change : L P ⟶ (restrict c.σ).obj (L Q) := by
  have := preserves c.σ
  exact limMap p.levels ≫ (preservesLimitIso (restrict c.σ) (tower Q)).inv

/-- Projecting the map of limits to any finite order recovers the map on that order. -/
theorem change_apply (n : ℕᵒᵖ) :
    p.change ≫ (restrict c.σ).map (limit.π (tower Q) n) =
      limit.π (tower P) n ≫ p.levels.app n := by
  have := preserves c.σ
  dsimp only [change]
  erw [Category.assoc, preservesLimitIso_inv_π, limMap_π]

/-- Substitution in a commutative presentation square is compatible
with the factorial maps on the rings themselves. -/
theorem level_square (i : P.P →ₐ[A] B.P) (hi : B.π.comp i = P.π)
    (j : Q.P →ₐ[C] D.P) (hj : D.π.comp j = Q.π)
    (h : ∀ x, b.hom (i x) = j (p.hom x)) (n : ℕᵒᵖ) :
    (b.level n.unop).comp ((factorialTowerMap i hi).app n).hom.toRingHom =
      ((factorialTowerMap j hj).app n).hom.toRingHom.comp (p.level n.unop) := by
  let l : Change c P D := {
    hom := j.toRingHom.comp p.hom
    base := fun a ↦ (congrArg j (p.base a)).trans (j.commutes _)
    over := fun x ↦ (AlgHom.congr_fun hj _).trans (p.over x) }
  apply (l.unique (le_refl n.unop)).unique
  · refine ⟨fun x ↦ ?_, (b.level_pd _).comp _ ((factorialTowerMap i hi).app n).pd⟩
    exact (congrArg (b.level _) (factorialTowerMap_apply i hi n x)).trans
      ((b.level_parameter _ _).trans (congrArg (D.parameterMap _) (h x)))
  · refine ⟨fun x ↦ ?_, ((factorialTowerMap j hj).app n).pd.comp _ (p.level_pd _)⟩
    exact (congrArg ((factorialTowerMap j hj).app n).hom (p.level_parameter _ x)).trans
      (factorialTowerMap_apply j hj n _)

/-- The corresponding square on forms before taking the inverse limit. -/
theorem levels_square (i : P.P →ₐ[A] B.P) (hi : B.π.comp i = P.π)
    (j : Q.P →ₐ[C] D.P) (hj : D.π.comp j = Q.π)
    (h : ∀ x, b.hom (i x) = j (p.hom x)) (n : ℕᵒᵖ) :
    (VerticalForms.D S).map ((factorialTowerMap i hi).app n) ≫ b.levels.app n =
      p.levels.app n ≫ (restrict c.σ).map
        ((VerticalForms.D U).map ((factorialTowerMap j hj).app n)) :=
  forms_square c.σ _ _ (p.level_pd _) (p.level_base _) (b.level_pd _) (b.level_base _)
    (p.level_square b i hi j hj h n)

section

private theorem project_square {E F : Type*} [Category* E] [Category* F] (G : F ⥤ E)
    {x y x₀ y₀ : E} {z w z₀ w₀ : F}
    {a : x ⟶ y} {a₀ : x₀ ⟶ y₀} {d : z ⟶ w} {d₀ : z₀ ⟶ w₀}
    {f : x ⟶ G.obj z} {g : y ⟶ G.obj w} {f₀ : x₀ ⟶ G.obj z₀} {g₀ : y₀ ⟶ G.obj w₀}
    {i : x ⟶ x₀} {j : y ⟶ y₀} {k : z ⟶ z₀} {l : w ⟶ w₀}
    (ha : a ≫ j = i ≫ a₀) (hd : d ≫ l = k ≫ d₀)
    (hf : f ≫ G.map k = i ≫ f₀) (hg : g ≫ G.map l = j ≫ g₀)
    (h : a₀ ≫ g₀ = f₀ ≫ G.map d₀) :
    (a ≫ g) ≫ G.map l = (f ≫ G.map d) ≫ G.map l := by
  rw [Category.assoc, hg, ← Category.assoc, ha, Category.assoc, h, Category.assoc f,
    ← G.map_comp, hd, G.map_comp, ← Category.assoc f, hf, Category.assoc]

end

/-- Any commutative square of substitutions induces a strictly commutative
square on completed de Rham complexes. -/
theorem square (i : P.P →ₐ[A] B.P) (hi : B.π.comp i = P.π)
    (j : Q.P →ₐ[C] D.P) (hj : D.π.comp j = Q.π)
    (h : ∀ x, b.hom (i x) = j (p.hom x)) :
    map i hi ≫ b.change = p.change ≫ (restrict c.σ).map (map j hj) := by
  have := preserves c.σ
  apply (isLimitOfPreserves (restrict c.σ) (limit.isLimit (tower D))).hom_ext
  intro n
  exact project_square (restrict c.σ) (map_π i hi n) (map_π j hj n)
    (p.change_apply n) (b.change_apply n) (p.levels_square b i hi j hj h n)

/-- Paper: Complete II.3.5.2.2, p. 189. Naturality of the first inclusion
with respect to both substitutions and the change of PD base. -/
theorem inLeft_natural :
    inLeft P B ≫ (p.tensor b).change = p.change ≫ (restrict c.σ).map (inLeft Q D) :=
  p.square (p.tensor b) _ (left_over P B) _ (left_over Q D) (p.tensor_left b)

/-- Paper: Complete II.3.5.2.2, p. 189. Naturality of the second inclusion
with respect to both substitutions and the change of PD base. -/
theorem inRight_natural :
    inRight P B ≫ (p.tensor b).change = b.change ≫ (restrict c.σ).map (inRight Q D) :=
  b.square (p.tensor b) _ (right_over P B) _ (right_over Q D) (p.tensor_right b)

end Change
end Masullo.PartII.Chapter3.EtaleMixed.JointForms
