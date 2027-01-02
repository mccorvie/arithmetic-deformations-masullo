module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Affinoid
public import Masullo.Foundations.PrismaticSite.QCrystallineBase
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Base
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_Left_PointSite
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.NeighborhoodsStalksPoints.CoverLift
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.AlgebraicGeometry.Sites.EtalePoint

/-!
# The comparison for a point, in every degree

Paper: Sch1 Theorem 9.3, used in Complete Theorem I.3.5.3.2, p. 103. If every covering sieve of
the terminal object of a site is everything, sheaf cohomology vanishes in positive degrees. This
applies to the étale site of the spectrum of an algebraically closed complete field and to the
site `AnalyticEtale` of its adic spectrum, so the comparison map is bijective in every degree.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TauCeti
  TauCeti.AdicSpace TauCeti.Huber
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open AlgebraicGeometry (Scheme Spec Etale)
open Stacks.EtaleCohomology
universe w
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))

section Site
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) {t : C}

private theorem multiples_map {G H : Ab₁} (g : G ⟶ H) (z : G) :
    (AddCommGrpCat.uliftZMultiplesAddEquiv G).symm z ≫ g =
      (AddCommGrpCat.uliftZMultiplesAddEquiv H).symm (g z) := by
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv H).injective
  rw [AddEquiv.apply_symm_apply]
  have h := (AddCommGrpCat.uliftZMultiplesAddEquiv G).apply_symm_apply z
  rw [AddCommGrpCat.uliftZMultiplesAddEquiv_apply] at h ⊢
  exact congrArg g h

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Cohomology vanishes in positive degrees on a site
whose terminal object has only the trivial covering. -/
theorem split_vanishing [HasExt.{w} (Sheaf J AddCommGrpCat.{1})] (ht : IsTerminal t)
    (h : ∀ R ∈ J t, R = ⊤) (F : Sheaf J AddCommGrpCat.{1}) (n : ℕ) :
    Subsingleton (Sheaf.H.{w} F (n + 1)) := by
  have : Projective ((constantSheaf J AddCommGrpCat.{1}).obj ℤ₁) := by
    constructor
    intro E X f e he
    let q (Y : Sheaf J AddCommGrpCat.{1}) :=
      (constantSheafAdj J AddCommGrpCat.{1} ht).homEquiv ℤ₁ Y
    have hs : Sheaf.IsLocallySurjective e := (Sheaf.isLocallySurjective_iff_epi' _ e).mpr he
    have hs' : Function.Surjective (e.hom.app (op t)) := fun x ↦ by
      have hx := hs.imageSieve_mem (U := t) x
      have := h _ hx
      have h1 : (Presheaf.imageSieve e.hom x) (𝟙 t) := this ▸ trivial
      obtain ⟨y, hy⟩ := h1
      exact ⟨y, hy.trans (by simp)⟩
    let z := AddCommGrpCat.uliftZMultiplesAddEquiv _ (q X f)
    obtain ⟨y, hy⟩ := hs' z
    refine ⟨(q E).symm ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm y), (q X).injective ?_⟩
    refine ((constantSheafAdj J AddCommGrpCat.{1} ht).homEquiv_naturality_right _ _).trans ?_
    refine (congrArg (· ≫ e.hom.app (op t)) ((q E).apply_symm_apply _)).trans ?_
    refine (multiples_map _ _).trans ((congrArg _ hy).trans ?_)
    exact AddEquiv.symm_apply_apply _ _
  exact ⟨fun a b ↦ (Ext.eq_zero_of_projective a).trans (Ext.eq_zero_of_projective b).symm⟩

end Site

section Point
variable (k : Type) [Field k] [IsAlgClosed k]

private theorem scheme_split (R : Sieve (Scheme.Etale.mk (𝟙 (Spec (CommRingCat.of k)))))
    (hR : R ∈ (Spec (CommRingCat.of k)).smallEtaleTopology _) : R = ⊤ := by
  rw [mem_smallEtaleTopology_iff] at hR
  obtain ⟨V, f, hf, u, hu⟩ := hR
    (default : (Spec (CommRingCat.of k) : Scheme))
  have : Etale V.hom := V.prop
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed V.hom
    (𝟙 (Spec (CommRingCat.of k))) u (@Subsingleton.elim (PrimeSpectrum k) _ _ _)
  let s : Scheme.Etale.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ V :=
    MorphismProperty.Over.homMk l hl trivial
  have h : 𝟙 _ = s ≫ f := (etaleSiteTerminalIsTerminal (Spec (CommRingCat.of k))).hom_ext _ _
  exact Sieve.id_mem_iff_eq_top.mp (h ▸ R.downward_closed hf s)

end Point

section Ground
open AOmega.GaussianSplit
attribute [local instance] HasExt.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "Y" => Test.space (ground c.C)

instance groundTest_tate : IsTateRing (ground c.C).R :=
  IsTateRing.of_nontriviallyNormedField c.C

instance groundTest_noetherian : IsStronglyNoetherian (ground c.C).R :=
  IsStronglyNoetherian.of_normedField (K := c.C)

private theorem self_surjective : Function.Surjective
    (AdicSpace.ofPairHomEquiv (ground c.C).sheaf (ground c.C).sheaf ((Iso.refl Y).inv ≫
      (AnalyticEtale.base (test_noetherian (ground c.C))).π)).toRingHom := by
  have h : AdicSpace.ofPairHomEquiv (ground c.C).sheaf (ground c.C).sheaf ((Iso.refl Y).inv ≫
      (AnalyticEtale.base (test_noetherian (ground c.C))).π) = Pair.Hom.id (ground c.C).pair := by
    erw [show (Iso.refl Y).inv ≫ (AnalyticEtale.base (test_noetherian (ground c.C))).π = 𝟙 Y from
      Category.id_comp (𝟙 Y)]
    have h1 := (AdicSpace.ofPairHomEquiv (ground c.C).sheaf (ground c.C).sheaf).apply_symm_apply
      (Pair.Hom.id (ground c.C).pair)
    have h2 : AdicSpace.comapOfPair (ground c.C).sheaf (ground c.C).sheaf
        (Pair.Hom.id (ground c.C).pair) = 𝟙 Y :=
      AdicSpace.comapOfPair_id (ground c.C).pair (ground c.C).sheaf
    rwa [AdicSpace.ofPairHomEquiv_symm_apply, h2] at h1
  rw [h, Pair.Hom.toRingHom_id]
  exact Function.surjective_id

private theorem analytic_split (R : Sieve (AnalyticEtale.base (test_noetherian (ground c.C))))
    (hR : R ∈ AnalyticEtale.topology Y _) : R = ⊤ := by
  let b := AnalyticEtale.base (test_noetherian (ground c.C))
  let t := AnalyticEtale.baseIsTerminal (test_noetherian (ground c.C))
  obtain ⟨V, f, hf, v, hv⟩ := (AnalyticEtale.mem_topology (test_noetherian _)).mp hR
    (groundPt c.C)
  obtain ⟨s, -⟩ := (stage_existsUnique_lift c (ground c.C).sheaf b (Iso.refl Y)
    (self_surjective c) V v (@Subsingleton.elim _ (groundUnique c.C).instSubsingleton _ _)).exists
  have h : 𝟙 _ = s ≫ f := t.hom_ext _ _
  exact Sieve.id_mem_iff_eq_top.mp (h ▸ R.downward_closed hf s)

/-- Paper: Sch1 Theorem 9.3; Complete Theorem I.3.5.3.2, p. 103. For the adic spectrum of the
ground field the comparison map is bijective in every degree. -/
theorem ground_comparison_bijective (hp : IsPseudoUniformizer (p.val : (ground c.C).R)) (n : ℕ)
    (A : Ab₁) : Function.Bijective (affinoidMap (ground c.C) hp n A) := by
  cases n with
  | zero =>
    have : IsDomain (ground c.C).R := inferInstanceAs (IsDomain c.C)
    exact affinoidMap_zero_bijective (ground c.C)
      (fun _ he ↦ IsIdempotentElem.iff_eq_zero_or_one.mp he) hp A
  | succ n =>
    have h₁ := split_vanishing.{2} _ (etaleSiteTerminalIsTerminal _) (scheme_split c.C)
      ((constantSheaf _ AddCommGrpCat.{1}).obj A) n
    have h₂ := split_vanishing.{2} _ (AnalyticEtale.baseIsTerminal (test_noetherian (ground c.C)))
      (analytic_split c) ((constantSheaf _ AddCommGrpCat.{1}).obj A) n
    exact ⟨fun a b _ ↦ h₁.elim a b, fun y ↦ ⟨0, h₂.elim _ _⟩⟩

end Ground
end Masullo.Complete.BettiLattices.FormalGluing
