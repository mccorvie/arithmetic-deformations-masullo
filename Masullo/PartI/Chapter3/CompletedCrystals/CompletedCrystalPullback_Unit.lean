module

public import Masullo.PartI.Chapter2.Crystals.RawSitePullback
public import Masullo.PartI.Chapter3.CompletedCrystals.CompletedCrystalCoefficients

/-! # The joint unit and its two restrictions

The unit is defined on the entire joint site. Restriction at each finite
order sends a representative on an affine étale object to its ordinary
quotient class on that same object. This determines the two maps on the
tower and hence the span on derived sections.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Hab Masullo.Foundations
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open MonoidalCategory RawSitePullback
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
attribute [local instance] HasDerivedCategory.standard

section Unit
variable {X Y : SmSch} (f : X ⟶ Y)

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The unit on the two
families together. All cross arrows are among the arrows of this system. -/
@[expose] def jointUnit : Sys (jointRings f) := 𝟙_ _

/-- The joint unit acts by the original substitutions, with simultaneous
reduction in the exponent. -/
theorem jointUnit_map {i j : Index (jointRings f)} {s t : ℕ+}
    (g : j ⟶ i) (v : t ⟶ s) (x : i.ring) :
    (jointUnit f).obj.map (CategoryTheory.Prod.mkHom g v).op (modRes i s x) =
      modRes j t ((Index.ringMap g).hom x) :=
  modRings_map_mk g v x

end Unit

namespace UnitSpan
section
open ChartSite
variable {I K : Type} [SmallCategory I] [SmallCategory K]
  (v : K ⥤ I) (E : I ⥤ CommAlgCat.{0} Habiro)

local notation "Res" => PairedSite.restrictSheaf Habiro v E

/-- A map from the joint quotient sheaf is specified by its action on
representatives of the unit. Restriction is exact. -/
theorem uniqueLeg (s : ℕ) :
    ∃! a : (Res).obj (PairedSite.quotientSheaf E s) ⟶ PairedSite.quotientSheaf (v ⋙ E) s,
      (Res).map (PairedSite.quotientProjection E s) ≫ a =
        PairedSite.quotientProjection (v ⋙ E) s := by
  have : Epi (PairedSite.quotientProjection E s) := inferInstanceAs (Epi (cokernel.π _))
  exact ⟨quotientRestrict E v s, quotientProjection_restrict E v s,
    fun _ h => (cancel_epi ((Res).map (PairedSite.quotientProjection E s))).mp (h.trans (quotientProjection_restrict E v s).symm)⟩

/-- Paper: Complete (I.3.2.1.1), p. 83. Restriction of the unit at order s. -/
def leg (s : ℕ) := (uniqueLeg v E s).exists.choose

theorem project (s : ℕ) :
    (Res).map (PairedSite.quotientProjection E s) ≫ leg v E s =
      PairedSite.quotientProjection (v ⋙ E) s :=
  (uniqueLeg v E s).exists.choose_spec

theorem leg_eq (s : ℕ) : leg v E s = quotientRestrict E v s :=
  (uniqueLeg v E s).unique (uniqueLeg v E s).exists.choose_spec (quotientProjection_restrict E v s)

/-- Reidentify the diagram of the branch before taking sections. -/
def legProjection (F : K ⥤ CommAlgCat.{0} Habiro) (e : v ⋙ E = F) (s : ℕ) :
    EtaleChart.structureSheaf F ⟶ PairedSite.quotientSheaf F s :=
  Eq.ndrec (motive := fun B => EtaleChart.structureSheaf B ⟶ PairedSite.quotientSheaf B s)
    ((Res).map (PairedSite.quotientProjection E s) ≫ leg v E s) e

theorem legProjection_eq (F : K ⥤ CommAlgCat.{0} Habiro) (e : v ⋙ E = F) (s : ℕ) :
    legProjection v E F e s = PairedSite.quotientProjection F s := by
  subst F
  exact project v E s

/-- Restriction of the unit is characterized by all its finite projections. -/
theorem uniqueHat :
    ∃! a : (Res).obj (hatSheaf E) ⟶ hatSheaf (v ⋙ E),
      ∀ s, a ≫ hatProjection (v ⋙ E) s =
        (Res).map (hatProjection E s) ≫ leg v E s := by
  refine ⟨hatRestrict E v, fun s => by rw [leg_eq, hatRestrict_hatProjection], ?_⟩
  intro a ha
  refine limit.hom_ext fun s => ?_
  exact (ha s.unop).trans (by rw [leg_eq]; exact (hatRestrict_hatProjection E v s.unop).symm)

/-- Map on derived sections from the inverse limit of the finite unit maps. -/
def derivedLeg : hatCohomology E ⟶ hatCohomology (v ⋙ E) :=
  PairedSite.restrictCohomology v E (uniqueHat v E).exists.choose

theorem derivedLeg_eq : derivedLeg v E = hatRestriction v E := by
  have h : (uniqueHat v E).exists.choose = hatRestrict E v :=
    (uniqueHat v E).unique (uniqueHat v E).exists.choose_spec (fun s => by rw [leg_eq, hatRestrict_hatProjection])
  unfold derivedLeg
  rw [h]
  rfl

end

section
variable {C C' : Type} [SmallCategory C] [SmallCategory C']
  (v : C' ⥤ C) (R : C ⥤ Sm) {R' : C' ⥤ Sm}

/-- The two changes of indices along a branch of the joint diagram. -/
def branch (hR : v ⋙ R = R') : hatCohomology (chartAlgebras R) ⟶ hatCohomology (chartAlgebras R') :=
  derivedLeg (towerReindex v R) (chartAlgebras R) ≫
    eqToHom (congrArg (fun E => hatCohomology E) (towerReindex_chartAlgebras v R)) ≫
    eqToHom (congrArg (fun R' => hatCohomology (chartAlgebras R')) hR)

theorem branch_eq (hR : v ⋙ R = R') : branch v R hR = hatLabelRestriction v R hR := by
  unfold branch
  rw [derivedLeg_eq]
  rfl

end
end UnitSpan

section
variable {X Y Z : SmSch} (f : X ⟶ Y)
open UnitSpan

local notation "E" => chartAlgebras (jointRings f)
@[expose] def sourceTower :
    (Label (etaleRings X) × SimplexCategory) × ℕ+ᵒᵈ ⥤
      (Label (jointRings f) × SimplexCategory) × ℕ+ᵒᵈ :=
  towerReindex (sourceCharts f) (jointRings f)

@[expose] def targetTower :
    (Label (etaleRings Y) × SimplexCategory) × ℕ+ᵒᵈ ⥤
      (Label (jointRings f) × SimplexCategory) × ℕ+ᵒᵈ :=
  towerReindex (targetCharts f) (jointRings f)

/-- On the source, the finite leg of the span is reduction to the ordinary
unit followed by the coefficient comparison, on every étale object. -/
theorem source_unit_leg (W : CrisQ X) (s : ℕ) :
    (legProjection (sourceTower f) E (diagram X)
      (towerReindex_chartAlgebras (sourceCharts f) (jointRings f)) s).hom.app (op (show
      ChartSite.EtaleChart (diagram X) from W)) = reduceSections X W s ≫ (siteUnitLevel X W s).hom := by
  erw [legProjection_eq]
  exact (reduceSections_level X W s).symm

/-- The same description for the invertible leg on derived sections. -/
theorem target_unit_leg (W : CrisQ Y) (s : ℕ) :
    (legProjection (targetTower f) E (diagram Y)
      (towerReindex_chartAlgebras (targetCharts f) (jointRings f)) s).hom.app (op (show
      ChartSite.EtaleChart (diagram Y) from W)) = reduceSections Y W s ≫ (siteUnitLevel Y W s).hom := by
  erw [legProjection_eq]
  exact (reduceSections_level Y W s).symm

private theorem iso_left {C : Type*} [Category* C] {A B : C} {u v : A ⟶ B}
    (e : u = v) (h : IsIso v) : IsIso u := e.symm ▸ h

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The map induced by the
two restrictions of the completed joint unit on derived sections. -/
def unitSectionsPull : completedSiteCohomology Y ⟶ completedSiteCohomology X :=
  let a := branch (targetCharts f) (jointRings f) (jointRings_charts f).1
  let b := branch (sourceCharts f) (jointRings f) (jointRings_charts f).2
  have ha : IsIso a := iso_left
    (branch_eq (targetCharts f) (jointRings f) (jointRings_charts f).1) (targetRestriction_isIso f)
  let u := @inv _ _ _ _ a ha
  u ≫ b

theorem unit_joint : targetRestriction f ≫ unitSectionsPull f = sourceRestriction f := by
  have e : branch (targetCharts f) (jointRings f) (jointRings_charts f).1 =
      targetRestriction f := branch_eq _ _ _
  have d : branch (sourceCharts f) (jointRings f) (jointRings_charts f).2 =
      sourceRestriction f := branch_eq _ _ _
  let a := branch (targetCharts f) (jointRings f) (jointRings_charts f).1
  let b := branch (sourceCharts f) (jointRings f) (jointRings_charts f).2
  have ha : IsIso a := iso_left e (targetRestriction_isIso f)
  exact (congrArg (· ≫ inv a ≫ b) e.symm).trans ((IsIso.hom_inv_id_assoc a b).trans d)

theorem unit_pull : unitSectionsPull f = completedPullback f := by
  have := targetRestriction_isIso f
  exact (cancel_epi (targetRestriction f)).mp
    ((unit_joint f).trans (targetRestriction_completedPullback f).symm)

theorem unit_raw :
    completionMap Y ≫ unitSectionsPull f = rawPB f ≫ completionMap X := by
  rw [unit_pull, rawPB_completed]

open Masullo.ADII.Hab.TaylorNatural

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The completed square
in the derived category of Habiro modules for the actual affine bar. -/
theorem unit_raw_square :
    DerivedCategory.Plus.ι.map (unitSectionsPull f) ≫ (completedRawIso X).hom =
      (completedRawIso Y).hom ≫ taylorCompletionFunctor.map
        (DerivedCategory.Q.map (Comparison.allAffine.map f.hom.op)) := by
  rw [unit_pull, completed_raw_square]

theorem unit_affine {A B : Sm} (φ : A ⟶ B) :
    DerivedCategory.Plus.ι.map (unitSectionsPull (smoothSpec.map φ.op)) = crisPullback φ := by
  rw [unit_pull, completedPullback_affine]

theorem unit_id (X : SmSch) : unitSectionsPull (𝟙 X) = 𝟙 _ := by
  rw [unit_pull, completedPullback_id]

theorem unit_comp (g : Y ⟶ Z) :
    unitSectionsPull (f ≫ g) = unitSectionsPull g ≫ unitSectionsPull f := by
  rw [unit_pull, unit_pull, unit_pull, completedPullback_comp]

end
end Masullo.Complete.Crystals
