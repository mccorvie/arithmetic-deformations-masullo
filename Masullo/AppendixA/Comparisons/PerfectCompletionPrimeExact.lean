module

public import Masullo.AppendixA.Comparisons.CompletedBases
public import StacksFrontier.Homology.Perfect.Defs
public import StacksFrontier.Homology.Tor.DerivedChangeOfRingsAdjunction
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
import Masullo.AppendixA.Comparisons.GlobalTheorems
import StacksFrontier.Algebra.Category.ModuleCat.ExtendScalarsBaseRing
import StacksFrontier.Homology.Tor.DerivedExtensionLocalizationComp

/-! Complete, Appendix A, Lemma A.6.1.9, pp. 567–568, TeX lines 48992–49000. -/

public section

noncomputable section

namespace Masullo.ADI.Comparison

open CategoryTheory
open CategoryTheory.Limits (IsZero)
open Masullo.ADII (h)
open Masullo.ADI.AffineDiagram Masullo.ADI.Primewise
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars
  derivedExtensionScalarsAdjunction)

attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S

/-- Paper: Complete Lemma A.6.1.9, p. 567. The cohomology base-change map in degree `j` is the
adjoint transpose of the map on cohomology induced by the derived extension–restriction unit. -/
def primeCohomologyBaseChange (p : Nat.Primes) (C : DerivedCategory (ModuleCat.{0} Sh)) (j : ℤ) :
    (ModuleCat.extendScalars (shToDp p)).obj ((DerivedCategory.homologyFunctor _ j).obj C) ⟶
      (DerivedCategory.homologyFunctor _ j).obj
        ((totalDerivedExtensionScalars.{0, 0, 0} (shToDp p)).functor.obj C) :=
  let D := totalDerivedExtensionScalars.{0, 0, 0} (shToDp p)
  let adj := @derivedExtensionScalarsAdjunction.{0, 0, 0} Sh Dp[p] _ _ (shToDp p) _ _
    D.functor D.comparison D.isLeftDerived
  ((ModuleCat.extendRestrictScalarsAdj (shToDp p)).homEquiv _ _).symm
    ((DerivedCategory.homologyFunctor _ j).map (adj.unit.app C) ≫
      ((ModuleCat.restrictScalars (shToDp p)).mapDerivedCategoryHomologyIso j).hom.app _)

/-- The base-change map is the adjoint transpose of cohomology applied to the derived unit. -/
theorem primeCohomologyBaseChange_def
    (p : Nat.Primes) (C : DerivedCategory (ModuleCat.{0} Sh)) (j : ℤ) :
    let D := totalDerivedExtensionScalars.{0, 0, 0} (shToDp p)
    let adj := @derivedExtensionScalarsAdjunction.{0, 0, 0} Sh Dp[p] _ _ (shToDp p) _ _
      D.functor D.comparison D.isLeftDerived
    primeCohomologyBaseChange p C j =
      ((ModuleCat.extendRestrictScalarsAdj (shToDp p)).homEquiv _ _).symm
        ((DerivedCategory.homologyFunctor _ j).map (adj.unit.app C) ≫
          ((ModuleCat.restrictScalars (shToDp p)).mapDerivedCategoryHomologyIso j).hom.app _) := by
  rfl

section FlatBaseChange

private theorem pcp341_primeCohomologyBaseChange_isIso (p : Nat.Primes)
    (hf : (shToDp p).Flat) (C : DerivedCategory (ModuleCat.{0} Sh)) (j : ℤ) :
    IsIso (primeCohomologyBaseChange p C j) := by
  let f := shToDp p
  let R := ModuleCat.restrictScalars f
  let adj := ModuleCat.extendRestrictScalarsAdj f
  let D := totalDerivedExtensionScalars.{0, 0, 0} f
  let dAdj := @derivedExtensionScalarsAdjunction.{0, 0, 0} Sh Dp[p] _ _ f _ _
    D.functor D.comparison D.isLeftDerived
  let e := (RingTheory.TorIndependence.flatDerivedHomologyIso f hf j).app C
  let g := (DerivedCategory.homologyFunctor _ j).map (dAdj.unit.app C) ≫
    (R.mapDerivedCategoryHomologyIso j).hom.app (D.functor.obj C)
  have hg : g ≫ R.map e.hom = adj.unit.app _ :=
    (Category.assoc _ _ _).trans
      (RingTheory.TorIndependence.homology_derivedUnit_comp_flatDerivedHomologyIso_hom f hf j C)
  have ht : adj.homEquiv _ _ e.inv = g := by
    apply (cancel_mono (R.map e.hom)).mp
    rw [← adj.homEquiv_naturality_right, Iso.inv_hom_id, Adjunction.homEquiv_unit, R.map_id]
    exact (Category.comp_id _).trans hg.symm
  have he : primeCohomologyBaseChange p C j = e.inv :=
    (primeCohomologyBaseChange_def p C j).trans
      ((congrArg (adj.homEquiv _ _).symm ht.symm).trans (Equiv.symm_apply_apply _ _))
  rw [he]
  infer_instance

end FlatBaseChange

/-- Paper: Complete Lemma A.6.1.9, p. 567. The cohomology identification continuing on p. 568
is induced by the canonical base-change map followed by degree-`j` cohomology of (A.6.1.14). -/
theorem perfect_pCompletion_cohomology (p : Nat.Primes) (L : DPCompletion p)
    (C : DerivedCategory (ModuleCat.{0} Sh)) (_hC : StacksDraft.Perfect.IsPerfect C) (j : ℤ) :
    IsIso (primeCohomologyBaseChange p C j ≫
      (DerivedCategory.homologyFunctor (ModuleCat.{0} Dp[p]) j).map (L.u.app C)) := by
  obtain ⟨P, a, b, ha, hb, hfinite, hprojective, ⟨e⟩⟩ := _hC
  have hP := (perfect_pCompletion p L P P a b ha hb
    (fun n ↦ ⟨hfinite n, hprojective n⟩) (Iso.refl _)).1
  have : IsIso (L.u.app C) := by
    have : IsIso (L.u.app C ≫ L.F.map e.hom) := by
      rw [← L.u.naturality]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (L.F.map e.hom)
  have := pcp341_primeCohomologyBaseChange_isIso p (shToDp_flat_of_dpCompletion p L) C j
  infer_instance

/-- The coefficient module in degree zero is perfect and both endpoints of its degree-zero
cohomology comparison are nonzero for every prime. -/
theorem perfect_pCompletion_cohomology_witness (p : Nat.Primes) :
    let C := (DerivedCategory.singleFunctor (ModuleCat.{0} Sh) 0).obj (ModuleCat.of Sh Sh)
    StacksDraft.Perfect.IsPerfect C ∧
      ∃ L : DPCompletion p,
        ¬ IsZero ((ModuleCat.extendScalars (shToDp p)).obj
          ((DerivedCategory.homologyFunctor (ModuleCat.{0} Sh) 0).obj C)) ∧
        ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} Dp[p]) 0).obj (L.F.obj C)) := by
  intro C
  let M := ModuleCat.of Sh Sh
  let P := (CochainComplex.singleFunctor (ModuleCat.{0} Sh) 0).obj M
  have hterms (n : ℤ) : Module.Finite Sh (P.X n) ∧ Module.Projective Sh (P.X n) := by
    by_cases hn : n = 0
    · subst n
      let e := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).toLinearEquiv
      exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv' e.symm⟩
    · have : Subsingleton (P.X n) := ModuleCat.isZero_iff_subsingleton.mp
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M n hn)
      exact ⟨inferInstance, Module.Projective.of_free⟩
  have hC : StacksDraft.Perfect.IsPerfect C :=
    ⟨P, 0, 0, inferInstance, inferInstance, fun n ↦ (hterms n).1, fun n ↦ (hterms n).2,
      ⟨(DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} Sh) 0).app M⟩⟩
  obtain ⟨L⟩ := exists_dpCompletion p
  let F := ModuleCat.extendScalars (shToDp p)
  let e := F.mapIso ((DerivedCategory.singleFunctorCompHomologyFunctorIso
    (ModuleCat.{0} Sh) 0).app M) ≪≫ ModuleCat.ExtendScalars.objSelfIso (shToDp p)
  have hsource : ¬ IsZero (F.obj ((DerivedCategory.homologyFunctor (ModuleCat.{0} Sh) 0).obj C)) := by
    intro hz
    obtain ⟨eRing, _⟩ := exists_apEquiv_adic p
    have : Nontrivial Dp[p] := eRing.toEquiv.nontrivial
    have hs := ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso e.symm)
    exact zero_ne_one (hs.elim 0 1)
  have := perfect_pCompletion_cohomology p L C hC 0
  exact ⟨hC, L, hsource, fun hz ↦ hsource (hz.of_iso (asIso
    (primeCohomologyBaseChange p C 0 ≫
      (DerivedCategory.homologyFunctor (ModuleCat.{0} Dp[p]) 0).map (L.u.app C))))⟩

end Masullo.ADI.Comparison
