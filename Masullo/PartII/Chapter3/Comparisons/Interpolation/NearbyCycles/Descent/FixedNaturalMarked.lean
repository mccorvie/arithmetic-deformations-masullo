module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalUnit

/-! Complete II.3.8.4.1, p. 211. Compatible families representing the integer section. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


open FixedRecovery Generic AlgebraicTopology LiftConstants
attribute [local instance] AffineCris.cochainSigns ResidueFibre.enough

open scoped Simplicial

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}

local notation "J" => testTopology p R
local notation "M" => FixedRecovery.coefficients p R e

local notation "G" => ResidueFibre.sections p R
local notation "φ" => operator p R e
local notation "Δ" => ResidueFibre.sheafSequence p R e

variable (W : Model p R e)
local notation "A" => CategoryTheory.Functor.map (CategoryTheory.Functor.mapHomologicalComplex
  G (ComplexShape.up ℕ)) W.v.hom
local notation "L" => CategoryTheory.Functor.obj (CategoryTheory.Functor.mapHomologicalComplex
  G (ComplexShape.up ℕ)) W.I.cocomplex
local notation "X" => laurentDiagram p R e ⋙ completion p.val

variable (p R e) in
private def units : (Functor.const _).obj integers.{u} ⟶ M where
  app i := one ((X).obj i)
  naturality _ _ f := (id_comp _).trans (one_natural ((X).map f)).symm

private def startOne : integers.{u} ⟶ limit (W.I.cocomplex.X 0).obj :=
  limit.lift _ ⟨_, units p R e ≫ (FixedRecovery.unit J M W.I).f 0⟩

private theorem startOne_proj (i : (Reflection.tests p R).FullSubcategoryᵒᵖᵒᵖ) :
    startOne W ≫ limit.π (W.I.cocomplex.X 0).obj i =
      one ((X).obj i) ≫ ((FixedRecovery.unit J M W.I).f 0).app i :=
  limit.lift_π ⟨_, units p R e ≫ (FixedRecovery.unit J M W.I).f 0⟩ i

private theorem closed : startOne W ≫ (L).d 0 1 = 0 := by
  apply limit.hom_ext
  intro i
  have h := (FixedRecovery.unit J M W.I).comm 0 1
  erw [single_obj_d, zero_comp] at h
  erw [assoc, limMap_π (W.I.cocomplex.d 0 1).hom, ← assoc, startOne_proj,
    assoc, zero_comp]
  exact (congrArg (one ((X).obj i) ≫ ·) (NatTrans.congr_app h i)).trans (by exact Limits.comp_zero)

private def resolvedOne : (single₀ _).obj integers.{u} ⟶ (L) :=
  (fromSingle₀Equiv _ _).symm ⟨_, closed W⟩

private theorem resolvedOne_zero : (resolvedOne W).f 0 = startOne W :=
  fromSingle₀Equiv_symm_apply_f_zero _ _

private theorem invariant : resolvedOne W ≫ (A) = resolvedOne W := by
  apply from_single_hom_ext
  rw [comp_f, resolvedOne_zero]
  apply limit.hom_ext
  intro i
  have h := congrArg (fun f ↦ f.f 0) (unit_natural J M W.I φ W.v)
  erw [comp_f, comp_f, single₀_map_f_zero] at h
  erw [assoc, limMap_π (W.v.hom.f 0).hom, ← assoc, startOne_proj, assoc]
  refine (congrArg (one ((X).obj i) ≫ ·) (NatTrans.congr_app h.symm i)).trans ?_
  exact (assoc _ _ _).symm.trans (congrArg (· ≫ ((FixedRecovery.unit J M W.I).f 0).app i)
    (one_natural ((completion p.val).map ((testAction p R e).app i))))

/-- The unit in derived marked sections via the resolution augmentation. -/
def markedOne : scalar.{u} ⟶ ResidueFibre.fixed p R e :=
  sectionOf (invariant W) ≫ (realization W).hom

variable (S : SimplexCategory ⥤ (Reflection.tests p R).FullSubcategoryᵒᵖᵒᵖ)

variable (e) in
/-- The unit on the cosimplicial Laurent coefficients of any perfect diagram. -/
@[expose] def diagramOne : scalar.{u} ⟶ FixedRecovery.fixed
    ((alternatingCofaceMapComplex _).map (Functor.whiskerLeft S φ)) :=
  sectionOf (cocycle_map (Functor.whiskerRight
    (Functor.whiskerLeft S (testAction p R e)) (completion p.val)))

private theorem same :
    cocycle (S ⋙ X) ≫ edge J M W.I S =
      resolvedOne W ≫ totalAugmentation (families S W.I.cocomplex) := by
  apply from_single_hom_ext
  erw [comp_f, comp_f, cocycle_zero, edge_f, resolvedOne_zero, totalAugmentation_f]
  exact (assoc _ _ _).symm.trans ((congrArg (· ≫ _) (startOne_proj W (S.obj ⦋0⦌)).symm).trans
    (assoc _ _ _))

theorem unit_square :
    diagramOne e S ≫ left W S = markedOne W ≫ right W S := by
  unfold diagramOne left markedOne right
  erw [assoc, Iso.hom_inv_id_assoc]
  have h := family_comm W S
  have k : (resolvedOne W ≫ totalAugmentation (families S W.I.cocomplex)) ≫
      (totalCochains AddCommGrpCat.{u+1}).map (restrictMap S (lifted J M W.I W.v.hom)) =
      resolvedOne W ≫ totalAugmentation (families S W.I.cocomplex) := by
    erw [assoc, ← h, ← assoc, invariant]
    rfl
  exact (sectionOf_map _ k (edge_comm W S) (same W S)).trans
    (sectionOf_map (invariant W) k h rfl).symm

/-- The marked class is represented by the compatible family obtained by
applying the resolution unit to the integer section on every test. -/
theorem markedOne_rep :
    ∃ (x : (single₀ _).obj integers.{u} ⟶ (L)) (h : x ≫ (A) = x),
      markedOne W = sectionOf h ≫ (realization W).hom ∧
      ∀ i, x.f 0 ≫ limit.π (W.I.cocomplex.X 0).obj i =
        one ((X).obj i) ≫ ((FixedRecovery.unit J M W.I).f 0).app i := by
  refine ⟨resolvedOne W, invariant W, rfl, fun i ↦ ?_⟩
  erw [resolvedOne_zero, startOne_proj]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
