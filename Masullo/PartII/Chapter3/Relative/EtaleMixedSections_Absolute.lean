module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSections_Fibre
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSections_Completion
public import Masullo.PartII.Chapter2.Globalisation

/-!
# Label enlargement on the absolute diagonal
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

open Masullo.PartII.Chapter2
open ADIV HomologicalComplex
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

variable (N : AllOrders.Normalized G) (k : AllOrders.Choice) (M : MixedChart g f)
local notation "γ" => fibreStructure f (MixedChart.base M)
local notation "D" => completedLevels γ N k
local notation "emb" => ComplexShape.embeddingUpNat

/-- The inclusion on the normalized cochains for W alone. -/
@[expose] def diagonalMap : cechNatAt D M.fibre ⟶ cechNatAt D (enlarged M).fibre :=
  (normalizedCochains D).asFunctor.map (addLabels M)

/-- Compatibility with the cocone indexed by generating subsets. -/
theorem diagonal_cocone :
    diagonalMap N k M ≫ chartToAffineNat D (enlarged M).fibre =
      chartToAffineNat D M.fibre := by
  let U := M.fibre.U
  let V : GeneratingSet γ U := ⟨M.fibre.V, M.fibre.generates⟩
  let W : GeneratingSet γ U := ⟨labels M, labels_generate M⟩
  let l : V ⟶ W := homOfLE (show V ≤ W from fun _ h ↦ (mem_labels _).mpr (.inl h))
  apply hom_ext
  intro i
  exact (generatingSetCocone D i U).w l

variable [Smooth g] [Smooth f]

/-- Paper: Complete II.3.5.2.3, p. 191. Both lists of variables give
the same reduction, via the two maps of II.2.3.2.1. -/
theorem diagonal_reduced (hG : G.IsICrystalline) :
    IsIso ((derivedBaseChange (Ideal.Quotient.mk G.I)).map
      (DerivedCategory.Q.map (extendMap (diagonalMap N k M) emb))) := by
  letI := fibreStructure_smooth (g := g) f M.base
  let T := DerivedCategory.Q ⋙ derivedBaseChange (Ideal.Quotient.mk G.I)
  have h (W : Chart γ) : IsIso (T.map (extendMap (chartToAffineNat D W) emb)) :=
    fac_classical_chart_iso γ N k hG W
  change IsIso (T.map (extendMap (diagonalMap N k M) emb))
  have := h (enlarged M).fibre
  erw [← isIso_comp_right_iff _ (T.map (extendMap (chartToAffineNat D (enlarged M).fibre) emb)),
    ← Functor.map_comp, ← extendMap_comp, diagonal_cocone]
  exact h _

/-- Paper: Complete II.3.5.2.3, p. 191. Invariance of the completed
diagonal totalization under adjoining the base variables. -/
theorem diagonal_complete (hG : G.IsICrystalline) :
    IsIso ((completionFunctor G.I G.locallyPrincipal.fg).map
      (DerivedCategory.Q.map (extendMap (diagonalMap N k M) emb))) :=
  complete_iso N _ (diagonal_reduced N k M hG)

end Masullo.PartII.Chapter3.EtaleMixed.Sections
