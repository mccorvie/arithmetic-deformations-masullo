module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Unit
public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Substitution
public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Leibniz
public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Terminal
public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction

/-!
# Barratt–Eccles operations on the simplicial replacement

Complete, Theorems I.2.1.2.1 and I.2.3.5.1, pp. 55 and 68, and
Proposition I.3.4.3.1, p. 98. These operations concern the
simplicial replacement model of the global ℐ-algebra.

The construction follows Richter–Sagave, Theorem 2.13. In the stored
indexing the coefficient travels on face zero. See `terminalRowAction_last` and
`terminalRowAction_restrict` for the equivalent last-face convention.

* `InjectionBar.rowAction_pack` computes the ordered external product.
* `realizationShuffle_summand` computes the sign in the mixed total.
* `InjectionBar.dgAction` is the action on the unbounded realization.
  Its laws are `dgAction_natural`, `dgAction_unit`, `dgAction_act`,
  `dgAction_substitute` and `dgAction_leibniz_all`. The substitution law
  uses homogeneous evaluations identified with the action by `evaluate_eq`.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry HomologicalComplex Equiv
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Scholze Masullo.ADII.Higher
open Masullo.Complete.CrystallineSite CrystallineSite.Comparison
open IAlgebra IAlgebra.Precision Descent.SmallCharts InjectionBar BarrattEccles
open scoped Mixed
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {Y Z : Scheme.{0}ᵒᵖ} (r : ℕ)

/-- The r-ary operation with coefficients in the global ℐ-algebra. -/
@[expose] def globalAction (Y : Scheme.{0}ᵒᵖ) :
    beCochains (CommRingCat.of Habiro) r ⊗ many (fun _ : Fin r ↦ globalRealization.obj Y) ⟶
      globalRealization.obj Y :=
  dgAction (globalAlgebra.obj Y) r

/-- Pullback preserves the operations in every degree. -/
theorem globalAction_natural (f : Y ⟶ Z) :
    globalAction r Y ≫ globalRealization.map f =
      (𝟙 _ ⊗ₘ manyMap (fun _ : Fin r ↦ globalRealization.map f)) ≫ globalAction r Z :=
  dgAction_natural r (globalAlgebra.map f)

theorem globalAction_unit (Y : Scheme.{0}ᵒᵖ) :
    beUnit (CommRingCat.of Habiro) ▷ many (fun _ : Fin 1 ↦ globalRealization.obj Y) ≫
      globalAction 1 Y =
      (λ_ (globalRealization.obj Y ⊗ 𝟙_ _)).hom ≫ (ρ_ (globalRealization.obj Y)).hom :=
  dgAction_unit (globalAlgebra.obj Y)

theorem globalAction_act (Y : Scheme.{0}ᵒᵖ) (ρ : Perm (Fin r)) :
    (extendMap ((EInfinity.BE (CommRingCat.of Habiro)).action ρ) ComplexShape.embeddingDownNat ⊗ₘ
      permuteTotal (replacement (globalAlgebra.obj Y)) ρ) ≫ globalAction r Y = globalAction r Y :=
  dgAction_act (globalAlgebra.obj Y) ρ

section

variable (Y : Scheme.{0}ᵒᵖ)
local notation "R₀" => CommRingCat.of Habiro
local notation "V" => globalRealization.obj Y
local notation "H" n:max => Homogeneous (BarrattEccles.N R₀ (Perm (Fin n)))
local notation "A" => globalAlgebra.obj Y
local notation "P" => beCochains R₀ r
local notation "K" => (fun _ : Fin r ↦ V)

/-- Operadic substitution for the global realization, on arbitrary
homogeneous operation chains and global cochains. -/
theorem globalAction_substitute {m : ℕ} {k : Fin r → ℕ} (b : (Σ i, Fin (k i)) ≃ Fin m)
    (a : H r) (y : ∀ i, H (k i)) (z : Fin m → Element (R := R₀) V) :
    let x := fun i j ↦ z (b ⟨i,j⟩)
    ((evaluate A (composeWord R₀ b a y) z).sign
      (Labelled.inversionDegree (fun i ↦ (z i).deg) (leafOrder b)).negOnePow).sign
      (crossings A k y x).negOnePow = evaluate A a (fun i ↦ evaluate A (y i) (x i)) :=
  dgAction_substitute A b a y z

/-- The global differential is a derivation in the operation and all r arguments. -/
theorem globalAction_leibniz (p q n : ℤ) (e : p+q = n) :
    ιTensorObj P (many K) p q n e ≫ (globalAction r Y).f n ≫ (V).d n (n+1) =
      ((P).d p (p+1) ▷ (many K).X q) ≫ ιTensorObj P (many K) (p+1) q (n+1) (by omega) ≫
        (globalAction r Y).f (n+1) +
      ∑ i, p.negOnePow • (((P).X p ◁ inputD K i q) ≫
        ιTensorObj P (many K) p (q+1) (n+1) (by omega) ≫ (globalAction r Y).f (n+1)) :=
  dgAction_leibniz_all A r p q n e

end

end Masullo.Complete.EInfinity
