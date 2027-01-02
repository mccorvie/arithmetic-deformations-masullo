module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower_Injectives
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedCrystallineSections_Triangle
import StacksFrontier.Algebra.Homology.DerivedCategory.InverseLimitHelpers
import StacksFrontier.Algebra.Homology.DerivedCategory.Products
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# The Milnor triangle of a complex of injective towers

Let `W` be a complex of towers `ℕᵒᵖ ⥤ A` all of whose terms are injective. In every degree the
transitions are split, so `0 → lim W → ∏ Wₙ → ∏ Wₙ → 0` is an exact sequence of complexes. We get
a distinguished triangle whose first map has the projections of the limit as its components.

Scope: general homological algebra for the towers of Complete, Theorem II.3.8.2.1, pp. 208–209.
The first object of the triangle is the ordinary limit of `W`, so it is functorial in `W`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open Opposite

variable {A : Type*} [Category* A] [Abelian A] [HasProductsOfShape ℕ A] [HasLimitsOfShape ℕᵒᵖ A]

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "ew" j:arg => Functor.obj (evaluation ℕᵒᵖ A) j
local notation "limT" => (lim : (ℕᵒᵖ ⥤ A) ⥤ A)

/-- The transition of a tower from the level `n+1` to the level `n`. -/
@[expose] def stepDown (n : ℕ) : op (n+1) ⟶ op n := (homOfLE (Nat.le_succ n)).op

/-- The projection from the limit of towers to the level `n`. -/
@[expose] def limitProjection (n : ℕᵒᵖ) : limT ⟶ ew n where
  app T := limit.π T n
  naturality _ _ g := limMap_π g n

/-- The limit of towers is an additive functor. -/
instance limit_additive {J : Type*} [Category* J] [HasLimitsOfShape J A] :
    (lim : (J ⥤ A) ⥤ A).Additive :=
  Functor.additive_of_preserves_binary_products _

section Objects

variable (T : ℕᵒᵖ ⥤ A)

/-- The projections of the limit are killed by the difference map of the tower. -/
theorem tower_zero : Pi.lift (fun n : ℕ => limit.π T (op n)) ≫
    milnorMap (fun n => T.obj (op n)) (fun n => T.map (stepDown n)) = 0 := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, milnorMap_π, Preadditive.comp_sub, Pi.lift_comp_π, Pi.lift_comp_π_assoc,
    limit.w, sub_self, zero_comp]

/-- For an injective tower the limit is the kernel of a surjective difference map. -/
theorem injective_tower_shortExact [Injective T] :
    (ShortComplex.mk _ _ (tower_zero T)).ShortExact := by
  choose s hs using fun n => injective_transition_split T (stepDown n)
  -- Solve `xₙ - xₙ₊₁ = yₙ` by recursion, using sections of the transitions.
  let x : ∀ n : ℕ, (∏ᶜ fun n : ℕ => T.obj (op n)) ⟶ T.obj (op n) := Nat.rec 0
    (fun n x => (x - Pi.π (fun n : ℕ => T.obj (op n)) n) ≫ s n)
  have hx (n : ℕ) : x n - x (n+1) ≫ T.map (stepDown n) = Pi.π (fun n : ℕ => T.obj (op n)) n := by
    change x n - ((x n - Pi.π (fun n : ℕ => T.obj (op n)) n) ≫ s n) ≫ T.map (stepDown n) = _
    rw [Category.assoc, hs, Category.comp_id, sub_sub_cancel]
  have h : Pi.lift x ≫ milnorMap (fun n => T.obj (op n)) (fun n => T.map (stepDown n)) = 𝟙 _ := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, milnorMap_π, Preadditive.comp_sub, Pi.lift_comp_π, Pi.lift_comp_π_assoc,
      hx, Category.id_comp]
  have e := inverseLimitSequence_exact_and_mono T
  exact { exact := e.1, mono_f := e.2, epi_g := epi_of_epi_fac h }

end Objects

section Complexes

variable (W : CochainComplex (ℕᵒᵖ ⥤ A) ℤ)

/-- The level `n` of a complex of towers. -/
@[expose] def levelComplex (n : ℕ) : CochainComplex A ℤ := (mc (ew (op n))).obj W

/-- The transition between the levels of a complex of towers. -/
@[expose] def levelStep (n : ℕ) : levelComplex W (n+1) ⟶ levelComplex W n :=
  (NatTrans.mapHomologicalComplex ((evaluation ℕᵒᵖ A).map (stepDown n)) (.up ℤ)).app W

/-- The projection from the strict limit of a complex of towers to a level. -/
@[expose] def limitLevel (n : ℕ) : (mc (limT)).obj W ⟶ levelComplex W n :=
  (NatTrans.mapHomologicalComplex (limitProjection (A := A) (op n)) (.up ℤ)).app W

/-- The projections commute with the transitions. -/
theorem limitLevel_step (n : ℕ) : limitLevel W (n+1) ≫ levelStep W n = limitLevel W n := by
  ext q
  exact limit.w (W.X q) (stepDown n)

private theorem complex_zero : Pi.lift (limitLevel W) ≫
    milnorMap (levelComplex W) (levelStep W) = 0 := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, milnorMap_π, Preadditive.comp_sub, Pi.lift_comp_π, Pi.lift_comp_π_assoc,
    limitLevel_step, sub_self, zero_comp]

private theorem complex_shortExact [∀ q, Injective (W.X q)] :
    (ShortComplex.mk _ _ (complex_zero W)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun q => ?_
  let H := HomologicalComplex.eval A (ComplexShape.up ℤ) q
  have : PreservesLimitsOfShape (Discrete ℕ) H := inferInstanceAs
    (PreservesLimitsOfShape (Discrete ℕ) (HomologicalComplex.eval A (ComplexShape.up ℤ) q))
  let e₀ : H.obj (∏ᶜ levelComplex W) ≅ ∏ᶜ fun n : ℕ => H.obj (levelComplex W n) :=
    asIso (piComparison H (levelComplex W))
  let e : H.obj (∏ᶜ levelComplex W) ≅ ∏ᶜ fun n : ℕ => (W.X q).obj (op n) := e₀
  refine ShortComplex.shortExact_of_iso ?_ (injective_tower_shortExact (W.X q))
  refine ShortComplex.isoMk (Iso.refl _) e.symm e.symm ?_ ?_
  · have h : H.map (Pi.lift (limitLevel W)) ≫ e.hom =
        Pi.lift (fun n : ℕ => limit.π (W.X q) (op n)) := by
      apply Pi.hom_ext
      intro n
      rw [Category.assoc, Pi.lift_comp_π]
      change _ ≫ piComparison H (levelComplex W) ≫ Pi.π (fun n => H.obj (levelComplex W n)) n = _
      rw [piComparison_comp_π, ← H.map_comp, Pi.lift_comp_π]
      rfl
    change 𝟙 _ ≫ H.map (Pi.lift (limitLevel W)) =
      Pi.lift (fun n : ℕ => limit.π (W.X q) (op n)) ≫ e.inv
    rw [← h, Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp]
  · have h : H.map (milnorMap (levelComplex W) (levelStep W)) ≫ e.hom = e.hom ≫
        milnorMap (fun n => (W.X q).obj (op n)) (fun n => (W.X q).map (stepDown n)) :=
      Marked.map_milnor H (levelComplex W) (levelStep W)
    change e.inv ≫ H.map (milnorMap (levelComplex W) (levelStep W)) =
      milnorMap (fun n => (W.X q).obj (op n)) (fun n => (W.X q).map (stepDown n)) ≫ e.inv
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- The Milnor triangle of a complex of injective towers. Its first object is the ordinary limit
of the complex and its maps are the projections and the transitions of the strict complex. -/
theorem injective_milnor [HasDerivedCategory A] [HasExactLimitsOfShape (Discrete ℕ) A]
    [HasProductsOfShape ℕ (DerivedCategory A)] [∀ q, Injective (W.X q)] :
    ∃ δ, Triangle.mk (Pi.lift fun n => Q.map (limitLevel W n))
      (milnorMap (fun n => Q.obj (levelComplex W n)) (fun n => Q.map (levelStep W n))) δ ∈
        distTriang (DerivedCategory A) := by
  have hS := complex_shortExact W
  have hδ := triangleOfSES_distinguished hS
  have : PreservesLimitsOfShape (Discrete ℕ) (Q (C := A)) :=
    Stacks.DerivedProducts.preservesLimitsOfShape_Q
  let e := asIso (piComparison (Q (C := A)) (levelComplex W))
  refine ⟨e.inv ≫ triangleOfSESδ hS, isomorphic_distinguished _ hδ _
    (Triangle.isoMk _ _ (Iso.refl _) e.symm e.symm ?_ ?_ ?_)⟩
  · have h : Q.map (Pi.lift (limitLevel W)) ≫ e.hom =
        Pi.lift (fun n => Q.map (limitLevel W n)) := by
      apply Pi.hom_ext
      intro n
      rw [Category.assoc, Pi.lift_comp_π]
      change _ ≫ piComparison Q (levelComplex W) ≫ Pi.π _ n = _
      rw [piComparison_comp_π, ← Q.map_comp, Pi.lift_comp_π]
    change Pi.lift (fun n => Q.map (limitLevel W n)) ≫ e.inv = 𝟙 _ ≫ Q.map (Pi.lift (limitLevel W))
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · change milnorMap (fun n => Q.obj (levelComplex W n)) (fun n => Q.map (levelStep W n)) ≫ e.inv =
      e.inv ≫ Q.map (milnorMap (levelComplex W) (levelStep W))
    rw [Iso.comp_inv_eq, Category.assoc]
    exact ((congrArg (e.inv ≫ ·) (Marked.map_milnor Q (levelComplex W) (levelStep W))).trans
      (e.inv_hom_id_assoc _)).symm
  · change (e.inv ≫ triangleOfSESδ hS) ≫ (shiftFunctor _ (1 : ℤ)).map (𝟙 _) =
      e.inv ≫ triangleOfSESδ hS
    rw [CategoryTheory.Functor.map_id, Category.comp_id]

end Complexes

end Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
