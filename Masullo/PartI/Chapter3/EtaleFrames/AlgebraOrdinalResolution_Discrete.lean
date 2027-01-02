module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalResolution_Constants

/-!
# Totalizing a constant algebra

Paper: Complete I.3.5.5.1, pp. 107–108. Evaluation in degree zero is an equivalence on
constant inputs, naturally in the discrete algebra.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits AlgebraicTopology HomologicalComplex
open Masullo.Foundations.ChartSite Masullo.ADII.Scholze
open Masullo.Roos
open scoped Simplicial

variable {R : Type} [CommRing R]
local notation "Δ" => SimplexCategory
local notation "M" => (ModuleCat R : Type 1)
local notation "Alt" => alternatingCofaceMapComplex M

open Masullo.ADIV.PrimeComparison Masullo.ADII.Higher RelativeTower Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.ADII.Scholze.RelativeTotal

local notation "Alg" => (CommAlgCat R : Type 1)
local notation "Nerve" => SimplexCategory ⥤ (CommAlgCat R : Type 1)
local notation "U₀" => RelativeTotal.algebraModules R
local notation "ι" => ComplexShape.embeddingUpNat.extendFunctor M
local notation "AC" => (affineCochains R ⋙ ι)
variable (Z : SimplexCategory ⥤ CommAlgCat.{0} R)

open SSet SSet.HomotopyCategory Opposite CAlgEndpoint SectionLimit AlgebraTotalization
attribute [local instance] CategoryTheory.uliftCategory HasDerivedCategory.standard

local notation "T" => blocks Z
local notation "c₀" => source Z
local notation "u" => RelativeTower.universal R
local notation "strictCone" => RowLimit.strict T c₀


theorem leg_join {Y K : SSet.{1}} (c : join Δ[0] K ⟶ Y) (k : K _⦋0⦌) :
    (SectionLimit.leg c k).edge = ((joinLeg k).map c).edge := by
  refine (SectionLimit.leg_edge c k).trans ?_
  exact (congrArg SSet.yonedaEquiv (Category.assoc (join.stdSimplexIso 0 0).inv
    (join.map (𝟙 Δ[0]) (SSet.yonedaEquiv.symm k)) c).symm).trans
    (SSet.yonedaEquiv_comp _ c)

theorem equivalence_of_constant {Y : SSet.{1}} [Y.Quasicategory]
    {c : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ Y}
    (hc : IsLimitCone c) (y : Y _⦋0⦌)
    (h : join.inr Δ[0] _ ≫ c = SSet.const y)
    (k : (nerve (ULift.{1} SimplexCategory)) _⦋0⦌) :
    ((joinLeg k).map c).IsEquivalence := by
  have ht : Limits.IsTerminal (ULift.up.{1} (⦋0⦌ : SimplexCategory)) :=
    Limits.IsTerminal.ofUniqueHom (fun X ↦ SimplexCategory.isTerminalZero.from X.down)
      fun X m ↦ SimplexCategory.isTerminalZero.hom_ext _ _
  obtain ⟨φ, hφ, e⟩ := exists_leg_comparison hc
    (isLimitCone_const_of_isTerminal.{1,0} ht y) (h.trans (comp_const _ _).symm)
  have he : ((joinLeg k).map (SSet.const y)).IsEquivalence := by
    refine (Edge.isEquivalence_iff_of_edge_eq (e' := Edge.id y) ?_).mpr (Edge.isEquivalence_id y)
    rw [Edge.id_edge, σ_zero_eq_yonedaEquiv_const, Edge.map_edge,
      ← Equiv.apply_symm_apply SSet.yonedaEquiv (joinLeg k).edge, ← SSet.yonedaEquiv_comp, comp_const]
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk] at he ⊢
  rw [e k]
  infer_instance

variable (R) in
/-- The totalization of the universal constant algebra. -/
@[expose] def constantFamily :=
  (u).restrict (Functor.const SimplexCategory : Alg ⥤ (Nerve))

variable (R) in
theorem constant_equivalence :
    (legMap (constantFamily R).cone (constantFamily R).over (ULift.up.{1} (⦋0⦌ : Δ))).IsEquivalence := by
  have := (TotalLoc.derivedAlgebras (CommRingCat.of R)).property
  let T' := constantFamily R
  refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).mpr fun x => ?_
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  let y := (DiscreteResolution.toCAlg (CommRingCat.of R)).app (op ⦋0⦌) (nerveEquiv.symm X)
  have h := over_at T'.over X
  have h' : join.inr Δ[0] _ ≫ T'.cone ≫ evalAt (nerveEquiv.symm X) _ = SSet.const y := by
    refine h.trans ?_
    have e : nerveMap ((AlgebraTotalization.levels (R := CommRingCat.of R) (Functor.const Δ ⋙ inputs R)).obj X) =
        SSet.const (nerveEquiv.symm X) := by
      ext n x
      exact CategoryTheory.Functor.ext (fun _ => rfl) (by intros; rfl)
    exact (congrArg (· ≫ DiscreteResolution.toCAlg (CommRingCat.of R)) e).trans (const_comp _ _)
  have hE := equivalence_of_constant (T'.isLimit_at X) y h'
    (nerveEquiv.symm (ULift.up.{1} (⦋0⦌ : SimplexCategory)))
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr hE
  rw [Edge.map_edge]
  have ha := legMap_edge T'.cone T'.over (ULift.up.{1} (⦋0⦌ : SimplexCategory))
  refine (congrArg (fun z => (evalAt (nerveEquiv.symm X) _).app (op ⦋1⦌) z) ha).trans ?_
  let k := nerveEquiv.symm (ULift.up.{1} (⦋0⦌ : Δ))
  exact congrArg (fun z => (evalAt (nerveEquiv.symm X) _).app (op ⦋1⦌) z)
    (leg_join T'.cone k)

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
