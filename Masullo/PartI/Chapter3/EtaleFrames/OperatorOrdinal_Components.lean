module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Empty

/-!
# The augmentation on constant diagrams

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. The constant algebra maps to its weighted total. The empty component is fixed by augmentation and the singleton map is a quasi-isomorphism.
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

/-- The underlying diagram of a constant discrete algebra is constant. -/
theorem const_comp {C D : Type*} [Category* C] [Category* D] (X : C) (F : C ⥤ D) :
    (Functor.const Δ).obj X ⋙ F = (Functor.const Δ).obj (F.obj X) :=
  CategoryTheory.Functor.ext (fun _ => rfl) (by intros; simp)

theorem at_empty (o : Cell.Orders) :
    (C₀ ⋙ W) ⋙ SimplexWeights.coefficients zi =
      (Dm ⋙ SimplexWeights.coefficients zi) ⋙ Functor.const Δ ⋙ total ((Cell.diagram RS o).K zi) := by
  rw [Functor.assoc, empty_explicit R o, ← Functor.assoc]
  have he : C₀ ⋙ X₀ = (Dm ⋙ SimplexWeights.coefficients zi) ⋙ Functor.const Δ := by
    refine CategoryTheory.Functor.ext (fun A => const_comp A (Dm ⋙ SimplexWeights.coefficients zi)) ?_
    intro A B f
    apply NatTrans.ext
    funext i
    simp only [Functor.comp_map, Functor.whiskeringRight_obj_map, Functor.whiskerRight_app,
      Functor.const_map_app, NatTrans.comp_app, eqToHom_app]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [he, Functor.assoc]
  exact rfl

/-- The two pieces of information used to assemble a natural map. -/
@[expose] def HasAugmentation (o : Cell.Orders) (A : Alg) (T : ChainAlgebra (RS)) : Prop :=
  ∃ f : (Dm).obj A ⟶ T, QuasiIso (f.app oi) ∧
    ∀ I : FintypeCat.{0}, ∃ h : T.level I =
        (Functor.const Δ ⋙ total ((Cell.diagram RS o).K I)).obj (((Dm).obj A).level I),
      f.app I ≫ eqToHom h = (constComparison ((Cell.diagram RS o).ε I)).app _

theorem hasAugmentation (o : Cell.Orders) (A : Alg)
    (O : (Cell.diagram RS o).toSimplexWeights.Operations)
    (hc : (Cell.diagram RS o).PreservesConstants O) :
    HasAugmentation o A (((Cell.diagram RS o).toSimplexWeights.functor O).obj
      ((Functor.const Δ).obj A ⋙ Dm)) := by
  rw [const_comp]
  let D := Cell.diagram RS o
  let X := (Dm).obj A
  let f : X ⟶ (D.toSimplexWeights.functor O).obj ((Functor.const Δ).obj X) := {
    app := D.constantLevel X
    natural := D.constantLevel_rename X
    unit := hc.unit X
    mul := hc.mul X }
  refine ⟨f, D.quasiIso_constantLevel X oi ⟨0⟩, fun I => ⟨?_, ?_⟩⟩
  · exact rfl
  · exact Category.comp_id (f.app I)

end Masullo.Complete.EInfinity.OperatorOrdinal
