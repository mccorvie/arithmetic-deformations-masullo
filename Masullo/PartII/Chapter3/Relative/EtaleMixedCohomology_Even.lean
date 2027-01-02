module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCohomology_Contraction
public import Masullo.PartII.Chapter3.Relative.EtaleMixedCohomology_Zero

/-!
# Surjectivity of reduction from the even-degree criterion
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.Cohomology

open CategoryTheory Limits DerivedCategory PerfectTower
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 2000] HasDerivedCategory.standard

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

local notation "U(" σ ")" => ModuleCat.restrictScalars σ
local notation "E(" σ ")" => ModuleCat.extendScalars σ
local notation "adj(" σ ")" => ModuleCat.extendRestrictScalarsAdj σ
local notation "res(" σ ")" => Functor.mapDerivedCategory (ModuleCat.restrictScalars σ)
local notation "rc(" σ ")" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars σ) (ComplexShape.up ℤ)
local notation "ec(" σ ")" => Functor.mapHomologicalComplex (ModuleCat.extendScalars σ) (ComplexShape.up ℤ)
local notation "H(" R "," i ")" => DerivedCategory.homologyFunctor (ModuleCat R) i
local notation "fac(" σ ")" => Functor.mapDerivedCategoryFactors (ModuleCat.restrictScalars σ)

open FiniteRoof (mate unit_mate)
variable (I : Ideal R)
local notation "q" => Ideal.Quotient.mk I

open StacksDraft.Perfect (IsPerfect)
attribute [local instance 2000] FiniteRoof.extend_additive

private theorem projection {C : CochainComplex (ModuleCat.{u} S) ℤ} (i : ℤ)
    (r : C.X i ⟶ C.cycles i) (t : C.X (i+1) ⟶ C.X i)
    (h : r ≫ C.iCycles i = 𝟙 _ - C.d i (i+1) ≫ t) :
    C.iCycles i ≫ r = 𝟙 _ := by
  apply (cancel_mono (C.iCycles i)).mp
  rw [Category.assoc, h, Category.id_comp, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, C.iCycles_d, zero_comp, sub_zero]

private theorem cycles_epi (P : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ)
    (v : P.X (i+1) ⟶ P.X i) (hv : P.d i (i+1) ≫ v ≫ P.d i (i+1) = P.d i (i+1)) :
    Epi (cycles q i (unit q P)) := by
  let B := ec(q).obj P
  let w := 𝟙 (P.X i) - P.d i (i+1) ≫ v
  have hw : w ≫ P.d i (i+1) = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hv, sub_self]
  let l := P.liftCycles' w (i+1) rfl hw
  have hwB : E(q).map w ≫ B.d i (i+1) = 0 := by
    change E(q).map w ≫ E(q).map (P.d i (i+1)) = 0
    rw [← Functor.map_comp, hw, Functor.map_zero]
  let r := B.liftCycles' (E(q).map w) (i+1) rfl hwB
  have hr : r ≫ B.iCycles i = E(q).map w := by simp only [r, HomologicalComplex.liftCycles', B.liftCycles_i]
  have h : B.iCycles i ≫ r = 𝟙 _ := by
    refine projection (C := B) i r (E(q).map v) (hr.trans ?_)
    rw [E(q).map_sub, E(q).map_id, E(q).map_comp]
    rfl
  have : Epi r := epi_of_epi_fac h
  have : Epi (adj(q).unit.app (P.X i)) := unit_epi I _
  have he : l ≫ cycles q i (unit q P) = adj(q).unit.app (P.X i) ≫ U(q).map r := by
    apply (cancel_mono (U(q).map (B.iCycles i))).mp
    rw [Category.assoc, cycles_i, Category.assoc, ← Functor.map_comp, hr, ← Category.assoc,
      show l ≫ P.iCycles i = w from by simp only [l, HomologicalComplex.liftCycles', P.liftCycles_i]]
    exact adj(q).unit.naturality w
  exact epi_of_epi_fac he

private theorem unit_surj (P : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ)
    (v : P.X (i+1) ⟶ P.X i) (hv : P.d i (i+1) ≫ v ≫ P.d i (i+1) = P.d i (i+1)) :
    Epi (change q i (scalarQ q (unit q P))) := by
  have := cycles_epi I P i v hv
  exact epi_of_epi_fac (project_change q i (unit q P))

/-- Paper: Complete Corollary II.3.5.2.4, p. 191. Over a complete ring,
projective cohomology concentrated in even degrees after reduction implies
that every reduced cohomology class lifts. -/
theorem surjective_of_even [IsAdicComplete I R]
    {K : DerivedCategory (ModuleCat.{u} R)} (hK : IsPerfect K)
    {V : DerivedCategory (ModuleCat.{u} (R ⧸ I))} (a : K ⟶ res(q).obj V)
    (ha : PerfectTower.IsBaseChange q a)
    (hp : ∀ i, Module.Projective (R ⧸ I) (H(R ⧸ I,i).obj V))
    (hz : ∀ i, Odd i → IsZero (H(R ⧸ I,i).obj V)) (i : ℤ) :
    Function.Surjective (change q i a) := by
  obtain ⟨P, _, m, _, hm, hf, hj, ⟨e⟩⟩ := hK
  let B := ec(q).obj P
  let b := scalarQ q (unit q P)
  have hb := unit_base q P m
  obtain ⟨t, ht⟩ := (hb V).surjective (e.inv ≫ a)
  have ht : b ≫ res(q).map t = e.inv ≫ a := ht
  have : IsIso t := by
    have h := (isBaseChange_iff _).mp (ha.precomp e.inv (Functor.map_isIso _ _))
    rw [← ht, scalarTranspose_postcomp] at h
    exact (@isIso_comp_left_iff _ _ _ _ _ _ _ ((isBaseChange_iff _).mp hb)).mp h
  let w := fun j ↦ (homologyFunctorFactors _ j).symm.app B ≪≫ (H(R ⧸ I,j)).mapIso (asIso t)
  have hB (j : ℤ) : Projective (B.homology j) :=
    Projective.of_iso (w j).symm (ModuleCat.projective_of_categoryTheory_projective _)
  obtain ⟨v, hv⟩ := split_of_even I P m (IsAdicComplete.le_jacobson I) hB
    (fun j hj ↦ (hz j hj).of_iso (w j)) i
  have : Epi (change q i b) := unit_surj I P i v hv
  exact (ModuleCat.epi_iff_surjective _).mp (epi_of_epi_fac (change_square q i b a e.inv t ht.symm))

end Masullo.PartII.Chapter3.EtaleMixed.Cohomology
