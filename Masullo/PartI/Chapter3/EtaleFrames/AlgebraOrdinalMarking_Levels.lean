module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalMarking_Family

/-!
# Restriction of the levels to constants

Paper: Complete I.3.5.5.1, pp. 107–108. A level of a constant diagram is the original algebra.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite SectionLimit
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "preH" t:max => mapHomotopyCategory (NatTrans.app (pre t) Y)
local notation "atH" t:max => mapHomotopyCategory (evalAt t Y)

local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U
local notation "jbase" K:max => join.inr Δ[0] K

open CAlgEndpoint AlgebraTotalization RelativeTower
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R]
local notation "RS" => CommRingCat.of R
local notation "Alg" => (CommAlgCat R : Type 1)
local notation "Δ" => SimplexCategory
local notation "S" => SimplexCategory ⥤ (CommAlgCat R : Type 1)
local notation "J" => (ULift SimplexCategory : Type 1)
local notation "C₀" => (Functor.const SimplexCategory : Alg ⥤ S)
local notation "G₀" => AlgebraTotalization.levels (R := CommRingCat.of R) (inputs R)
local notation "p₀" => nerveMap (C₀)
local notation "k₀" => nerveEquiv.symm (ULift.up (⦋0⦌ : Δ) : J)

theorem levels_section :
    substitution (pairing (G₀)) Y ≫ evalAt (k₀) _ ≫ (pre (p₀)).app Y = 𝟙 _ := by
  apply substitution_section
  ext n x
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j f ↦ ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change x.map f ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

theorem restricted_leg [Y.Quasicategory] {p : nerve (Alg) ⟶ Y}
    {c : join Δ[0] (nerve (J)) ⟶ (ihom (nerve (S))).obj Y}
    (hc : join.inr _ _ ≫ c = families (G₀) p)
    (hl : ∀ s, IsLimitCone (c ≫ evalAt (nerveEquiv.symm s) Y)) :
    (((joinLeg (k₀)).map c).map ((pre (p₀)).app Y)).IsEquivalence := by
  refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).mpr fun x => ?_
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  let Z := (C₀).obj X
  let y := p.app (op ⦋0⦌) (nerveEquiv.symm X)
  have h' : join.inr Δ[0] _ ≫ c ≫ evalAt (nerveEquiv.symm Z) Y = SSet.const y := by
    refine (over_at hc Z).trans ?_
    have e : nerveMap ((G₀).obj Z) = SSet.const (nerveEquiv.symm X) := by
      ext n x
      exact CategoryTheory.Functor.ext (fun _ => rfl) (by intros; rfl)
    exact (congrArg (· ≫ p) e).trans (const_comp _ _)
  have he := equivalence_of_constant (hl Z) y h' (k₀)
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr he
  have h : (pre (p₀)).app Y ≫ evalAt (nerveEquiv.symm X) Y = evalAt (nerveEquiv.symm Z) Y :=
    (pre_eval (p₀) _).trans (congrArg (fun x => evalAt x Y)
      (nerveMap_app_nerveEquiv_symm (C₀) X))
  exact congrArg (fun f => f.app (op ⦋1⦌) (((joinLeg (k₀)).map c).edge)) h

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
