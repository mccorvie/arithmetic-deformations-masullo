module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsReplacement
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsCompose

/-!
# Components of the comparison cone

Paper: Complete I.2.1.2.1, pp. 55–56. Only the first component survives when the cone
on complexes comes from a strict diagram.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Holim.RowLimit

open CategoryTheory Finset HomologicalComplex AlgebraicTopology
open Masullo.Foundations.ChartSite Masullo.Roos
open scoped Simplicial

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J]


open TauCeti TauCeti.DGNerve Opposite SSet Simplicial Splice
open CochainComplex CochainComplex.HomComplex
open Limits SectionLimit
attribute [local instance] CategoryTheory.uliftCategory

local notation "Y" => dgNerve R (KInj R)

variable (F : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
local notation "P" => System.ofFunctor F
local notation "G" q:max => F ⋙ HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) q
local notation "P₀" q:max => zeroSystem (G q)

open Limits
variable (C : Cone F)
local notation "E" m:max => HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) m

open TauCeti

local notation "Rpl" => injectiveReplacement (ModuleCat R : Type 1)
local notation "η" => ιInjectiveReplacement (ModuleCat R : Type 1)
local notation "D" => Diagram.ofFunctor F
local notation "P'" => System.ofFunctor (F ⋙ Rpl)


local notation "Z" => replacement C.pt

/-- The cone into the nerve of replacements, obtained through the homotopy limit. -/
@[expose] def throughLimit : join Δ[0] (nerve (ULift.{1} J)) ⟶ Y :=
  edgeCone D (X := Z) (comparison F C)

variable {k : ℕ} (κ : (nerve (ULift.{1} J)) _⦋k⦌) (j : Fin (k+1))

theorem throughLimit_empty :
    tot (part (throughLimit F C) κ) (lv 0) (rv j) (jn ∅ ∅) 0 ≍
      (Cochain.ofHom ((Rpl).map (C.π.app ((Diagram.down κ).obj j))) : DGHom R 0 Z ((D).X ((Diagram.down κ).obj j))) := by
  refine (edgeCone_mixed D (X := Z) (comparison F C) κ j ∅ (empty_subset _)).trans (heq_of_eq ?_)
  apply ev_ext
  intro p q h x
  obtain rfl : q = p := by simpa using h.symm
  refine (ofHom_proj D (X := Z) (comparison F C) (Diagram.down κ) j ∅ h x).trans ?_
  rw [comparison_f, coneLinear_empty]
  exact (ev_ofHom (X := Z) («Y» := ((D).X ((Diagram.down κ).obj j)))
    ((Rpl).map (C.π.app ((Diagram.down κ).obj j))) _ x).symm

theorem throughLimit_pos (S : Finset (Fin (k+1))) (hS : S ⊆ Iio j) (hs : S.Nonempty) :
    tot (part (throughLimit F C) κ) (lv 0) (rv j) (jn ∅ S) (-#S) ≍
      (0 : DGHom R (-#S) Z ((D).X ((Diagram.down κ).obj j))) := by
  refine (edgeCone_mixed D (X := Z) (comparison F C) κ j S hS).trans (heq_of_eq ?_)
  apply ev_ext
  intro p q h x
  refine (ofHom_proj D (X := Z) (comparison F C) (Diagram.down κ) j S h x).trans ?_
  rw [comparison_f, coneLinear_pos _ _ _ _ _ _ _ _ (by have := card_pos.mpr hs; omega), map_zero]
  rfl

end Masullo.Complete.EInfinity.Holim.RowLimit
