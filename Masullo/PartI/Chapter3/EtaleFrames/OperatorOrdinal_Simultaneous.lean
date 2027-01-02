module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Arrows

/-!
# Reading the augmentation against standard simplex chains

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. Singleton evaluation followed by precomposition is the ordinary augmentation on simplex chains.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorOrdinal

open CategoryTheory Limits HomologicalComplex AlgebraicTopology
open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted Masullo.ADII.Scholze
open scoped Simplicial

attribute [local instance] FintypeCat.fintype

variable {R : Type} [CommRing R]

local notation "Δ" => SimplexCategory
local notation "RS" => CommRingCat.of R
local notation "Alg" => (CommAlgCat R : Type 1)
local notation "Dm" => DiscreteAlgebras.embed (RelativeAlgebra.discrete R)
local notation "W" => RelativeAlgebra.functor R
local notation "zi" => FintypeCat.of (Fin 0)
local notation "oi" => FintypeCat.of (Fin 1)
local notation "C₀" => (Functor.const SimplexCategory : Alg ⥤ SimplexCategory ⥤ Alg)
local notation "X₀" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _)
  (Dm ⋙ SimplexWeights.coefficients zi)

local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "U" => RelativeAlgebra.underlying R
local notation "S₀" => single (ModuleCat R) (ComplexShape.up ℤ) 0
local notation "pt" => FintypeCat.of (Fin 1)
local notation "P" => (Functor.const SimplexCategory : Ch ⥤ SimplexCategory ⥤ Ch)

theorem point_order (o o' : Cell.Orders) : o pt = o' pt := by
  apply LinearOrder.ext
  intro a b
  have e : a = b := Subsingleton.elim (α := Fin 1) a b
  subst b
  exact iff_of_true (@le_refl _ (o pt).toPreorder a) (@le_refl _ (o' pt).toPreorder a)

theorem augmentation_point (o : Cell.Orders) (A : Alg) :
    ∃ h : ((C₀ ⋙ W).obj A).level pt =
        (P ⋙ total ((Cell.diagram RS o).K pt)).obj (((Dm).obj A).level pt),
      ((augmentation R).app A).app pt ≫ eqToHom h =
        (constComparison ((Cell.diagram RS o).ε pt)).app _ := by
  obtain ⟨s,hs⟩ := augmentation_formula R
  have H := hs A pt
  unfold Cell.diagram at H ⊢
  dsimp only at H ⊢
  rw [point_order s o] at H
  exact H

theorem augmentation_simplex (D : WeightDiagram (RS)) {X Y L : Ch}
    (s : X ⟶ L)
    (hs : ∃ h : L = (P ⋙ total (D.K pt)).obj X, s ≫ eqToHom h = (constComparison (D.ε pt)).app X)
    (v : X = Y) (Z : Δ ⥤ Ch) (hZ : (P).obj Y = Z)
    (q : L = (D.toSimplexWeights.total pt).obj Z) :
    s ≫ eqToHom q ≫ (D.toSimplexTotal pt ⟨0⟩).app Z =
      eqToHom v ≫ (constComparison (simplexChainsAugmentation R)).app Y ≫
        eqToHom (congrArg (total (simplexChains R)).obj hZ) := by
  subst Y
  subst Z
  obtain ⟨h,hcomp⟩ := hs
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id, ← Category.assoc, hcomp]
  exact ((constComparison_precomp (D.ε pt) X (D.simplexEquiv pt ⟨0⟩).inv).symm.trans
    (congrArg (fun u => (constComparison u).app X) (D.simplexEquiv_inv_ε pt ⟨0⟩)))

end Masullo.Complete.EInfinity.OperatorOrdinal
