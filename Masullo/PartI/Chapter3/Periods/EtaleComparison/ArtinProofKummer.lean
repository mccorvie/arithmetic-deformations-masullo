module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofBoundary
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.RootsOfUnityCurvesFinal
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.ConstantSiteTransport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveSmoothConnected

/-!
# Counting the étale classes of an individual curve

Use the proved Kummer calculation for the open curve, then transport
from the bounded site and the roots of unity to the constant cyclic
sheaf on the actual small étale site.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite AlgebraicGeometry TopologicalSpace
open Masullo.ADI.Scholze EtaleToClassicalSite Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "C(" s ")" => complexPointSpace s
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance high] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

open Stacks.Cohomology.FreeYonedaUnivLE
local notation "Loc(" T ")" => localHomeo.Over ⊤ T

section
variable {U D : Scheme.{0}} (p : U ⟶ pt) (q : D ⟶ pt) (j : U ⟶ D)
local notation "Z(" m ")" =>
  Functor.obj (constantSheaf (Scheme.smallEtaleTopology U) Ab₁) (AddCommGrpCat.of (ULift (ZMod m) : Type 1))

private theorem affine_count [IsCurve ℂ p] [Smooth p] [IsAffine U]
    [IsCurve ℂ q] [Smooth q] [IsProjectiveVariety ℂ q] [IsOpenImmersion j]
    (hj : j ≫ q = p) (m : ℕ) [NeZero m] :
    Nat.card (Sheaf.H.{2} (Z(m)) 1) = m ^ (2 * genus q + Nat.card ↥(Set.range j.base)ᶜ - 1) := by
  let B := BigEtaleSite.containing U
  have hU : B.Contains U := BigEtaleSite.contains_containing U
  let : HasExt.{1} (Sheaf (SmallEtale.topology B U hU) AddCommGrpCat.{0}) := HasExt.standard _
  have hu : IsUnit (m : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne _))
  obtain ⟨e⟩ := (etaleCohomology_rootsOfUnity_affineSmoothCurve_of_compactification
    ℂ U p B hU m hu q j hj _ rfl).2.1
  let d := (ConstantTransport.sheafHRootsOfUnityEquiv B U hU p m (NeZero.pos _) hu 1).symm
  let u : Sheaf.H.{2} (Z(m)) 1 ≃ (Fin (2 * genus q + Nat.card ↥(Set.range j.base)ᶜ - 1) →
      ZMod m) := Ext.chgUniv.trans (d.trans e.toEquiv)
  rw [Nat.card_congr u, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

private theorem affine_higher [IsCurve ℂ p] [Smooth p] [IsAffine U]
    [IsCurve ℂ q] [Smooth q] [IsProjectiveVariety ℂ q] [IsOpenImmersion j]
    (hj : j ≫ q = p) (m : ℕ) [NeZero m] (k : ℕ) (hk : 2 ≤ k) :
    Subsingleton (Sheaf.H.{2} (Z(m)) k) := by
  let B := BigEtaleSite.containing U
  have hU : B.Contains U := BigEtaleSite.contains_containing U
  let : HasExt.{1} (Sheaf (SmallEtale.topology B U hU) AddCommGrpCat.{0}) := HasExt.standard _
  have hu : IsUnit (m : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne _))
  have hs := (etaleCohomology_rootsOfUnity_affineSmoothCurve_of_compactification
    ℂ U p B hU m hu q j hj _ rfl).2.2 k hk
  let d := (ConstantTransport.sheafHRootsOfUnityEquiv B U hU p m (NeZero.pos _) hu k).symm
  refine ⟨fun a b => (Ext.chgUniv.trans d).injective ?_⟩
  exact hs.elim _ _

/-- For the coefficient universe and Ext universe of the Artin map,
the first étale cohomology has the expected order. -/
theorem CurveRank.etale_count {n : ℕ} (h : CurveRank p n) (m : ℕ) [NeZero m] :
    Nat.card (Sheaf.H.{2} (Z(m)) 1) = m ^ n := by
  obtain ⟨hc, ha, hs⟩ := h.affine
  obtain ⟨D, Z, j, q, i, hj, e, hq, hp, hg, hi, hr, he, hf, ht, hb, hn⟩ := h
  have : IsProper q := isProper_of_isProjectiveMorphism q hp
  have : IrreducibleSpace D := GeometricallyIrreducible.irreducibleSpace_of_subsingleton q
  have : ConnectedSpace D := IrreducibleSpace.connectedSpace D
  have := isCurve_of_smoothOfRelativeDimension_one_of_connectedSpace q
  have := SmoothOfRelativeDimension.smooth 1 q
  have : IsProjectiveVariety ℂ q := (isProjectiveVariety_iff ℂ q).mpr ⟨inferInstance, hp⟩
  rw [affine_count p q j e m, ← boundary_card q i j he, ← hn, Nat.add_sub_cancel]

/-- Vanishing on the small étale site in every degree above one. -/
theorem CurveRank.etale_higher {n : ℕ} (h : CurveRank p n) (m : ℕ) [NeZero m]
    (k : ℕ) (hk : 2 ≤ k) : Subsingleton (Sheaf.H.{2} (Z(m)) k) := by
  obtain ⟨hc, ha, hs⟩ := h.affine
  obtain ⟨D, Z, j, q, i, hj, e, hq, hp, hg, hi, hr, he, hf, ht, hb, hn⟩ := h
  have : IsProper q := isProper_of_isProjectiveMorphism q hp
  have : IrreducibleSpace D := GeometricallyIrreducible.irreducibleSpace_of_subsingleton q
  have : ConnectedSpace D := IrreducibleSpace.connectedSpace D
  have := isCurve_of_smoothOfRelativeDimension_one_of_connectedSpace q
  have := SmoothOfRelativeDimension.smooth 1 q
  have : IsProjectiveVariety ℂ q := (isProjectiveVariety_iff ℂ q).mpr ⟨inferInstance, hp⟩
  exact affine_higher p q j e m k hk

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
