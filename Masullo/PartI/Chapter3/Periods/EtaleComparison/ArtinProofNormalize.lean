module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofSiteClass
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.CohomologyPullbackRestrictionMap
import StacksFrontier.CategoryTheory.Adjunction.UnitCharacterizedTransport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.CurveStatementsExtUniverse
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.ChangeOfUniverse

/-!
# Normalization of the two descriptions of inverse image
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


open Stacks.ConstantSheaf

section
variable {X Y : Scheme.{0}} (l : Y ⟶ X)
local notation "J" => Scheme.smallEtaleTopology X
local notation "K" => Scheme.smallEtaleTopology Y

private theorem constant_normalization (A : Ab₁) :
    (smallEtalePullbackAbConstantIso l).hom.app A =
      (smallEtalePullbackAbIsoEtaleAbelianInverseImage l).hom.app
        ((constantSheaf J Ab₁).obj A) ≫ (etaleAbelianInverseImageConstantIso.{0,0} l).hom.app A := by
  let a := smallEtaleConstantAdj X
  let d := smallEtaleAdjunctionAb l
  let e := etaleAbelianInverseImageDirectImageAdj.{0,0} l
  let u := (constantSheaf J Ab₁).obj A
  let v := (constantSheaf K Ab₁).obj A
  apply ((a.comp d).homEquiv A v).injective
  have h₁ : (a.comp d).homEquiv A v ((smallEtalePullbackAbConstantIso l).hom.app A) =
      (smallEtaleConstantAdj Y).unit.app A ≫ (smallEtalePushforwardAbΓIso l).inv.app v := by
    rw [Adjunction.comp_homEquiv, Equiv.trans_apply, Adjunction.homEquiv_unit,
      Adjunction.homEquiv_unit]
    exact Adjunction.unit_comp_map_leftAdjointCompIso_hom a d (smallEtaleConstantAdj Y)
      (smallEtalePushforwardAbΓIso l) A
  have h₂ : d.homEquiv u v ((d.leftAdjointUniq e).hom.app u ≫
      (etaleAbelianInverseImageConstantIso.{0,0} l).hom.app A) =
      e.homEquiv u v ((etaleAbelianInverseImageConstantIso.{0,0} l).hom.app A) := by
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app d e u,
      Adjunction.homEquiv_unit]
    rfl
  rw [h₁, Adjunction.comp_homEquiv, Equiv.trans_apply]
  change _ = a.homEquiv A _ (d.homEquiv u v ((d.leftAdjointUniq e).hom.app u ≫
    (etaleAbelianInverseImageConstantIso.{0,0} l).hom.app A))
  rw [h₂]
  refine Eq.trans ?_ (homEquiv_etaleAbelianInverseImageConstantIso.{0,0} l A).symm
  apply (cancel_mono ((smallEtalePushforwardAbΓIso l).hom.app v)).mp
  rw [Category.assoc, Iso.inv_hom_id_app, smallEtalePushforwardAbΓIso_hom_app]
  refine Eq.trans (Category.comp_id ((smallEtaleConstantAdj Y).unit.app A)) ?_
  exact (constantSheafSection_restrict (K) Ab₁ A
    ((smallEtaleBaseChangeFinalIsTerminal l).from (Scheme.Etale.mk (𝟙 Y)))).symm

variable {A : Ab₁}

/-- The two normalizations of restriction coincide, including the
change in universe used for the Ext groups. -/
theorem restrict_first_small (x : Sheaf.H.{1} ((constantSheaf J Ab₁).obj A) 1) :
    restrict_first l (Ext.chgUniv.{2} x) =
      Ext.chgUniv.{2} (etaleCohomologyPullback l
        ((smallEtalePullbackAbConstantIso l).hom.app A) 1 x) := by
  rw [restrict_first, etaleCohomologyRestrictionMap_chgUniv.{1,2,0,0},
    etaleCohomologyRestrictionMap_eq_mk₀_comp_etaleCohomologyPullback]
  let Z := AddCommGrpCat.of (ULift.{1} ℤ)
  have h : (etaleAbelianInverseImageConstantIso.{0,0} l).inv.app Z ≫
      (smallEtalePullbackAbIsoEtaleAbelianInverseImage l).inv.app _ ≫
        (smallEtalePullbackAbConstantIso l).hom.app Z = 𝟙 _ := by
    rw [constant_normalization, ← Category.assoc
      ((smallEtalePullbackAbIsoEtaleAbelianInverseImage l).inv.app _),
      Iso.inv_hom_id_app, Category.id_comp, Iso.inv_hom_id_app]
  erw [h]
  rw [Ext.mk₀_id_comp, Sheaf.H.map_apply, constant_normalization l A]
  conv_rhs => rw [← etaleCohomologyPullback_comp_mk₀, Ext.chgUniv_comp, Ext.chgUniv_mk₀]

end

section
variable {X Y Z : Scheme.{0}} (a : X ⟶ Z) (A : Ab₁)
local notation "C₀" => Functor.obj (constantSheaf (Scheme.smallEtaleTopology Z) Ab₁) A

/-- Read cohomology with inverse-image coefficients as cohomology
of the constant sheaf, in the universe used by the comparison. -/
@[expose] def read_first (x : Sheaf.H.{1} ((smallEtalePullbackAb a).obj C₀) 1) :
    Sheaf.H.{2} ((constantSheaf X.smallEtaleTopology Ab₁).obj A) 1 :=
  Ext.chgUniv.{2} (Sheaf.H.map.{1} ((smallEtalePullbackAbConstantIso a).hom.app A) 1 x)

theorem read_first_surjective : Function.Surjective (read_first a A) := by
  intro x
  obtain ⟨y, rfl⟩ := (Ext.chgUniv.{2,1}).surjective x
  refine ⟨Sheaf.H.map.{1} ((smallEtalePullbackAbConstantIso a).inv.app A) 1 y, ?_⟩
  rw [read_first, ← Sheaf.H.map_comp_apply, Iso.inv_hom_id_app]
  simp only [Sheaf.H.map_apply, Ext.comp_mk₀_id]

/-- Compatibility with the transition maps in the étale cohomology
colimit on the strict henselization. -/
theorem read_first_transition (k : Y ⟶ X) (c : Y ⟶ Z) (hc : c = k ≫ a)
    (x : Sheaf.H.{1} ((smallEtalePullbackAb a).obj C₀) 1) :
    restrict_first k (read_first a A x) = read_first c A
      (etaleCohomologyPullback k ((smallEtalePullbackAbComp' k a c hc).hom.app C₀) 1 x) := by
  have h := NatTrans.congr_app (congrArg Iso.hom
    (smallEtalePullbackAbConstantIso_comp k a c hc)) A
  dsimp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Iso.symm_hom, Functor.associator_inv_app] at h
  rw [Category.id_comp] at h
  rw [read_first, read_first, restrict_first_small, Sheaf.H.map_apply, Sheaf.H.map_apply,
    etaleCohomologyPullback_mk₀_comp, etaleCohomologyPullback_comp_mk₀]
  exact congrArg (fun φ => Ext.chgUniv.{2} (etaleCohomologyPullback k φ 1 x)) h.symm

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
