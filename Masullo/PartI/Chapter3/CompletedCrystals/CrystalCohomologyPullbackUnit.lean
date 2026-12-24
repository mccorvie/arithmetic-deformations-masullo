module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Pullback
public import Masullo.PartI.Chapter3.CompletedCrystals.CrystalCohomologyFunctor

/-!
# Pullback on cohomology of the completed unit

Complete, Proposition I.3.4.3.1, pp. 97–98. We use the site of the joint
diagram of charts. At each positive power the two restrictions of the joint
cokernel sheaf identify with the corresponding cokernels on the scheme
sites. The projection from the completed sheaf determines each of these maps.

The right adjoint to source restriction gives a map on the joint site.
Its target restriction gives `towerPullback`, a morphism to the direct
image. For derived sections we use the two legs of this same correspondence.
Inverting target restriction after taking sections avoids any assumption
that underived direct image computes derived direct image.

`fromJoint` allows a choice of identification of the pulled-back unit.
`crystalCohomologyPullbackUnit_joint_raw` uses `GlobalPull.pullHatUnit`.
The coherence statements use the unit isomorphism of the monoidal functor
explicitly, so that they can invoke the monoidality of the two comparisons.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.Foundations Masullo.Complete.CrystallineSite
  CrystallineSite.PairedSite MonoidalCategory CrystalTower RawSitePullback
  Masullo.Complete.Globalisation
attribute [local instance] HasDerivedCategory.standard
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "ι₊" => DerivedCategory.Plus.ι
local notation "Sh(" X ")" => Sheaf (topology X) ModH
local notation "Tw(" X ")" => ℕᵒᵖ ⥤ Sh(X)
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace GlobalPull
open ChartSite

section Restriction
variable {I K : Type} [SmallCategory I] [SmallCategory K]
  (v : K ⥤ I) (E : I ⥤ CommAlgCat.{0} Habiro)

local notation "R" => PairedSite.restrictSheaf Habiro v E
local notation "Q" => PairedSite.quotientProjection
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

/-- The sheaf quotients on a chart diagram, including exponent zero. -/
@[expose] def quotients : ℕᵒᵖ ⥤ Sheaf (EtaleChart.topology E) ModH :=
  Functor.ofOpSequence (X := fun s => PairedSite.quotientSheaf E s) (quotientMap E)

section

private def restrictLevel (s : ℕ) :
    (R).obj (PairedSite.quotientSheaf E s) ≅ PairedSite.quotientSheaf (v ⋙ E) s :=
  PreservesCokernel.iso R ((H ^ s) • 𝟙 (EtaleChart.structureSheaf E))

private theorem restrictLevel_eq (s : ℕ) :
    (restrictLevel v E s).hom = quotientRestrict E v s := by
  apply (UnitSpan.uniqueLeg v E s).unique
  · exact PreservesCokernel.π_iso_hom R ((H ^ s) • 𝟙 (EtaleChart.structureSheaf E))
  · exact quotientProjection_restrict E v s

private theorem reduce_project (s : ℕ) :
    Q E (s+1) ≫ quotientMap E s = Q E s :=
  cokernel.π_desc _ _ _

private theorem restrict_reduce (s : ℕ) :
    (R).map (quotientMap E s) ≫ quotientRestrict E v s =
      quotientRestrict E v (s+1) ≫ quotientMap (v ⋙ E) s := by
  have : Epi (Q E (s+1)) := inferInstanceAs (Epi (cokernel.π _))
  apply (cancel_epi ((R).map (Q E (s+1)))).mp
  rw [← Category.assoc, ← Functor.map_comp, reduce_project, quotientProjection_restrict,
    ← Category.assoc, quotientProjection_restrict]
  exact (reduce_project (v ⋙ E) s).symm

end

/-- Restriction at every finite order, compatible with all the transition maps. -/
def quotientLeg : quotients E ⋙ R ≅ quotients (v ⋙ E) :=
  let a : quotients E ⋙ R ⟶ quotients (v ⋙ E) :=
    NatTrans.ofOpSequence (fun s => (restrictLevel v E s).hom) (fun s => by
      simp only [Functor.comp_map, quotients, Functor.ofOpSequence_map_homOfLE_succ,
        restrictLevel_eq]
      exact restrict_reduce v E s)
  NatIso.ofComponents (fun n => restrictLevel v E n.unop) (fun f => a.naturality f)

theorem quotientLeg_app (s : ℕ) :
    (quotientLeg v E).hom.app (op s) = quotientRestrict E v s :=
  restrictLevel_eq v E s

/-- Positive powers index the crystal tower. -/
def positiveLeg : (successor ⋙ quotients E) ⋙ R ≅ successor ⋙ quotients (v ⋙ E) :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft successor (quotientLeg v E)

theorem positiveLeg_app (s : ℕ) :
    (positiveLeg v E).hom.app (op s) = quotientRestrict E v (s+1) := by
  exact (Category.id_comp _).trans (quotientLeg_app v E (s+1))

/-- Restrict a section of the joint completion to the positive quotient
tower. This cone is formed before identifying the branch quotients. -/
def restrictLimit : (R).obj (hatSheaf E) ⟶ limit ((successor ⋙ quotients E) ⋙ R) :=
  limit.post (quotients E) R ≫ limit.pre (quotients E ⋙ R) successor

theorem restrictLimit_π (s : ℕ) :
    restrictLimit v E ≫ limit.π ((successor ⋙ quotients E) ⋙ R) (op s) =
      (R).map (hatProjection E (s+1)) := by
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (limit.pre_π (quotients E ⋙ R) successor (op s))).trans
      (limit.post_π (quotients E) R (successor.obj (op s))))

/-- Passing to the limit of the finite leg recovers the completed
restriction. Equality is checked at every positive power. -/
theorem restrictLimit_leg :
    restrictLimit v E ≫ lim.map (positiveLeg v E).hom ≫
      (Functor.Initial.limitIso successor (quotients (v ⋙ E))).hom =
      hatRestrict E v := by
  apply (cancel_mono (Functor.Initial.limitIso successor (quotients (v ⋙ E))).inv).mp
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Functor.Initial.limitIso_inv]
  refine limit.hom_ext fun n => ?_
  erw [Category.assoc, lim_map, limMap_π, ← Category.assoc, restrictLimit_π,
    positiveLeg_app, Category.assoc, limit.pre_π]
  exact (hatRestrict_hatProjection E v (n.unop+1)).symm

end Restriction

/-- Derived limit of sheaf towers on a fixed site, followed by derived global sections. -/
@[expose] def realize (S : SmSch) : Tw(S) ⥤ DerivedCategory ModH :=
  CrystalTower.derivedLimit S ⋙ derivedGlobalSections Habiro (topology S) ⋙ ι₊

/-- Global sections of the ordinary inverse limit placed in degree zero. -/
@[expose] def ordinary (S : SmSch) : Tw(S) ⥤ DerivedCategory ModH :=
  lim ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedGlobalSections Habiro (topology S) ⋙ ι₊

section Realization
variable {I K : Type} [SmallCategory I] [SmallCategory K]
  (v : K ⥤ I) (E : I ⥤ CommAlgCat.{0} Habiro)

local notation "R" => PairedSite.restrictSheaf Habiro v E
local notation "T" => (successor ⋙ quotients E) ⋙ R

/-- Restriction to the limit of the restricted positive system. -/
def restrictSections :
    (ι₊).obj (hatCohomology E) ⟶ (ι₊).obj
      ((derivedGlobalSections Habiro (EtaleChart.topology (v ⋙ E))).obj
        (DerivedCategory.Plus.Q.obj (inDegreeZero (limit T)))) :=
  (ι₊).map (PairedSite.restrictCohomology v E (restrictLimit v E))

/-- Comparison of ordinary limits on the branch by exact restriction
of cokernels and initiality of the positive exponents. -/
def compareLimit : limit T ≅ hatSheaf (v ⋙ E) :=
  lim.mapIso (positiveLeg v E) ≪≫ Functor.Initial.limitIso successor (quotients (v ⋙ E))

/-- Cohomology of the preceding comparison, still in degree-zero sheaf models. -/
def compareSections :
    (ι₊).obj ((derivedGlobalSections Habiro (EtaleChart.topology (v ⋙ E))).obj
        (DerivedCategory.Plus.Q.obj (inDegreeZero (limit T)))) ≅
      (ι₊).obj (hatCohomology (v ⋙ E)) :=
  ((DerivedCategory.Plus.singleFunctor _ 0) ⋙
    derivedGlobalSections Habiro (EtaleChart.topology (v ⋙ E)) ⋙ ι₊).mapIso (compareLimit v E)

theorem restrictSections_compare :
    restrictSections v E ≫ (compareSections v E).hom = (ι₊).map (hatRestriction v E) := by
  have h := derivedValue_natural (PairedSite.sectionsRestriction (A := Habiro) v E)
    (𝟙 (hatSheaf E)) (compareLimit v E).hom (restrictLimit v E) (hatRestrict E v)
    (by rw [CategoryTheory.Functor.map_id, Category.id_comp]; exact (restrictLimit_leg v E).symm)
  have h₁ : degreeZeroMap (𝟙 (hatSheaf E)) = 𝟙 _ := by
    exact ObjectProperty.hom_ext _ ((CochainComplex.singleFunctor _ 0).map_id _)
  rw [h₁, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact ((ι₊).map_comp _ _).symm.trans (congrArg (ι₊).map h.symm)

end Realization

section Branch
variable {I K : Type} [SmallCategory I] [SmallCategory K]
  (v : K ⥤ I) (E : I ⥤ CommAlgCat.{0} Habiro) {F : K ⥤ CommAlgCat.{0} Habiro}

local notation "Shv" B:arg => Sheaf (EtaleChart.topology B) ModH

/-- Restriction with the diagram of the branch identified explicitly. -/
def branchRestriction (h : v ⋙ E = F) : Shv E ⥤ Shv F :=
  by subst F; exact PairedSite.restrictSheaf Habiro v E

local notation "R(" a ")" => branchRestriction v E a
local notation "T(" a ")" => (successor ⋙ quotients E) ⋙ R(a)

instance branchLeft (h : v ⋙ E = F) : (R(h)).IsLeftAdjoint := by
  subst F
  exact PairedSite.restrictSheaf_isLeftAdjoint (A := Habiro) v E

def branchIso (h : v ⋙ E = F) : T(h) ≅ successor ⋙ quotients F := by
  subst F
  exact positiveLeg v E

def branchSections (h : v ⋙ E = F) :
    (ι₊).obj (hatCohomology E) ⟶ (ι₊).obj
      ((derivedGlobalSections Habiro (EtaleChart.topology F)).obj
        (DerivedCategory.Plus.Q.obj (inDegreeZero (limit T(h))))) := by
  subst F
  exact restrictSections v E

theorem branchSections_eq (h : v ⋙ E = F) :
    branchSections v E h ≫
      (DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedGlobalSections Habiro
        (EtaleChart.topology F) ⋙ ι₊).map
        ((lim.mapIso (branchIso v E h) ≪≫ Functor.Initial.limitIso successor (quotients F)).hom) =
      (ι₊).map (hatRestriction v E ≫ eqToHom (congrArg (fun B => hatCohomology B) h)) := by
  subst F
  rw [eqToHom_refl, Category.comp_id]
  exact restrictSections_compare v E

end Branch

section Presentation
variable (S : SmSch) {T T' : Tw(S)}
local notation "U" => CategoryTheory.Functor.obj (crystalSheaves S) (unitHatCrys S)

/-- The ordinary limit of the unit tower is the completed structure sheaf. -/
def ordinaryUnit : (ordinary S).obj U ≅ (ι₊).obj (completedSiteCohomology S) :=
  (ordinary S).mapIso (crystalSheavesUnit S) ≪≫
    (DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedGlobalSections Habiro (topology S) ⋙
      ι₊).mapIso (Functor.Initial.limitIso successor (CrystallineSite.quotientTower S))

/-- The given comparison, with its source written as a realized tower. -/
@[expose] def unitComparison : (realize S).obj U ≅ (ι₊).obj (completedSiteCohomology S) :=
  crystalCohomologyUnit S

/-- Use the unit comparison on a presentation of the positive tower.
Both functors act on the presentation, in opposite directions. -/
def comparePresentation (e : T ≅ U) : (ordinary S).obj T ≅ (realize S).obj T :=
  (ordinary S).mapIso e ≪≫ ordinaryUnit S ≪≫ (unitComparison S).symm ≪≫
    (realize S).mapIso e.symm

/-- Naturality for a morphism respecting the presentations. -/
theorem comparePresentation_natural (e : T ≅ U) (e' : T' ≅ U) (a : T ⟶ T')
    (ha : a ≫ e'.hom = e.hom) :
    (comparePresentation S e).hom ≫ (realize S).map a =
      (ordinary S).map a ≫ (comparePresentation S e').hom := by
  have h : e.inv ≫ a = e'.inv := by
    rw [← cancel_mono e'.hom, Category.assoc, ha, Iso.inv_hom_id, Iso.inv_hom_id]
  simp only [comparePresentation, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc, ← (realize S).map_comp, h]
  rw [← Category.assoc ((ordinary S).map a), ← (ordinary S).map_comp, ha]

theorem comparePresentation_unit (e : T ≅ U) :
    (comparePresentation S e).hom ≫ (realize S).map e.hom ≫ (unitComparison S).hom =
      (ordinary S).map e.hom ≫ (ordinaryUnit S).hom := by
  rw [← Category.assoc, comparePresentation_natural S e (Iso.refl _) _ (Category.comp_id _)]
  simp only [comparePresentation, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.refl_hom, Iso.refl_inv, CategoryTheory.Functor.map_id, Category.assoc, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]

end Presentation

section
variable {B D L : Type*} [Category* B] [Category* D] [Category* L]
private def readTarget (F : B ⥤ D) (G : D ⥤ B) (a : F ⋙ G ≅ 𝟭 B) (M : B) :
    G.obj (F.obj M) ≅ M := a.app M
private def readSource (F : B ⥤ D) (G : D ⥤ L) (H : B ⥤ L) (a : F ⋙ G ≅ H) (M : B) :
    G.obj (F.obj M) ≅ H.obj M := a.app M
end

/-- Evaluate the target comparison at the tensor unit. -/
def targetCoefficient {X Y : SmSch} (f : X ⟶ Y) :
    (toTarget f).obj ((GlobalPull.pullJoint f).obj (unitHatCrys Y)) ≅ unitHatCrys Y :=
  readTarget _ _ (GlobalPull.pullJoint_target f) (unitHatCrys Y)

/-- Evaluate the source comparison at the tensor unit. -/
def sourceCoefficient {X Y : SmSch} (f : X ⟶ Y) :
    (toSource f).obj ((GlobalPull.pullJoint f).obj (unitHatCrys Y)) ≅ (GlobalPull.pullHat f).obj (unitHatCrys Y) :=
  readSource _ _ _ (GlobalPull.pullJoint_source f) (unitHatCrys Y)

section
variable {X Y : SmSch} (f : X ⟶ Y)

local notation "E" => chartAlgebras (jointRings f)
local notation "J" => successor ⋙ quotients E
local notation "hy" => towerReindex_chartAlgebras (targetCharts f) (jointRings f)
local notation "hx" => towerReindex_chartAlgebras (sourceCharts f) (jointRings f)
local notation "ShJ" => Sheaf (EtaleChart.topology E) ModH

/-- The two restrictions, with codomains expressed in the scheme sites. -/
def targetSite : ShJ ⥤ Sh(Y) := branchRestriction (targetTower f) E (F := diagram Y) hy

def sourceSite : ShJ ⥤ Sh(X) := branchRestriction (sourceTower f) E (F := diagram X) hx

local notation "Ty" => targetSite f
local notation "Tx" => sourceSite f
local notation:max "U" S:arg => CategoryTheory.Functor.obj (crystalSheaves S) (unitHatCrys S)
local notation "P" => CategoryTheory.Functor.obj (GlobalPull.pullHat f) (unitHatCrys Y)
local notation "A" => CategoryTheory.Functor.obj (GlobalPull.pullJoint f) (unitHatCrys Y)
local notation:max "C" S:arg => CategoryTheory.Functor.obj (crystalCohomology S) (unitHatCrys S)
local notation "G" => CategoryTheory.Functor.obj (ι₊) (hatCohomology E)

def targetQuotients : (J) ⋙ Ty ≅ successor ⋙ CrystallineSite.quotientTower Y :=
  branchIso (targetTower f) E (F := diagram Y) hy

def sourceQuotients : (J) ⋙ Tx ≅ successor ⋙ CrystallineSite.quotientTower X :=
  branchIso (sourceTower f) E (F := diagram X) hx

/-- Restriction to the target charts of the joint positive system. -/
def targetRegular : (J) ⋙ Ty ≅ U Y :=
  targetQuotients f ≪≫ (crystalSheavesUnit Y).symm

/-- Restriction to the source charts of the joint positive system. -/
def sourceRegular : (J) ⋙ Tx ≅ U X :=
  sourceQuotients f ≪≫ (crystalSheavesUnit X).symm

section
open TestPull
private def restrictUnit {B D : Type*} [Category* B] [Category* D]
    [MonoidalCategory B] [MonoidalCategory D]
    (F : B ⥤ D) [F.Monoidal] {M : B} (u : M ≅ 𝟙_ B) : F.obj M ≅ 𝟙_ D :=
  F.mapIso u ≪≫ (Functor.Monoidal.εIso F).symm
end

/-- Identify the target restriction with the unit by restricting the
joint trivialization. Does not use the target comparison. -/
def jointTargetUnit : (toTarget f).obj A ≅ unitHatCrys Y := by
  unfold unitHatCrys
  letI : (toTarget f).Braided := TestPull.alongBraided _ _ (targetIndex_rings f)
  exact restrictUnit (toTarget f) (GlobalPull.pullJointUnit f)

/-- Identify the source restriction by the same joint trivialization,
before using either the source comparison or the pullback unit. -/
def jointSourceUnit : (toSource f).obj A ≅ unitHatCrys X := by
  unfold unitHatCrys
  letI : (toSource f).Braided := TestPull.alongBraided _ _ (sourceIndex_rings f)
  exact restrictUnit (toSource f) (GlobalPull.pullJointUnit f)

/-- The two coefficient comparisons give presentations of the respective
endpoints relative to the joint unit. -/
def targetFrame : unitHatCrys Y ≅ unitHatCrys Y :=
  (targetCoefficient f).symm ≪≫ jointTargetUnit f

def sourceFrame : P ≅ unitHatCrys X :=
  (sourceCoefficient f).symm ≪≫ jointSourceUnit f

/-- The joint tower read in the two coefficient systems. -/
def jointTarget : (J) ⋙ Ty ≅ U Y :=
  targetRegular f ≪≫ (crystalSheaves Y).mapIso (jointTargetUnit f).symm ≪≫
    (crystalSheaves Y).mapIso (targetCoefficient f)

def jointSource : (J) ⋙ Tx ≅ (crystalSheaves X).obj P :=
  sourceRegular f ≪≫ (crystalSheaves X).mapIso (jointSourceUnit f).symm ≪≫
    (crystalSheaves X).mapIso (sourceCoefficient f)

section
private theorem recover {B D : Type*} [Category* B] [Category* D] (F : B ⥤ D)
    {L : D} {A₀ P₀ W : B} (r : L ≅ F.obj W) (u : A₀ ≅ W) (a : A₀ ≅ P₀) :
    (r ≪≫ F.mapIso u.symm ≪≫ F.mapIso a).hom ≫ F.map (a.symm ≪≫ u).hom = r.hom := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]
end

theorem jointTarget_map :
    (jointTarget f).hom ≫ (crystalSheaves Y).map (targetFrame f).hom = (targetRegular f).hom :=
  recover _ (targetRegular f) (jointTargetUnit f) (targetCoefficient f)

theorem jointSource_map :
    (jointSource f).hom ≫ (crystalSheaves X).map (sourceFrame f).hom = (sourceRegular f).hom :=
  recover _ (sourceRegular f) (jointSourceUnit f) (sourceCoefficient f)

/-- Present both ends of the restriction on the regular unit. -/
def targetLeg : (J) ⋙ Ty ≅ U Y :=
  jointTarget f ≪≫ (crystalSheaves Y).mapIso (targetFrame f)

/-- Change the presentation on the source to the specified identification. -/
def sourceLeg (e : P ≅ unitHatCrys X) :
    (J) ⋙ Tx ≅ (crystalSheaves X).obj P :=
  jointSource f ≪≫ (crystalSheaves X).mapIso (sourceFrame f ≪≫ e.symm)

theorem targetLeg_hom :
    (targetLeg f).hom = (targetRegular f).hom :=
  jointTarget_map f

theorem sourceLeg_hom (e : P ≅ unitHatCrys X) :
    (sourceLeg f e).hom ≫ (crystalSheaves X).map e.hom = (sourceRegular f).hom := by
  simp only [sourceLeg, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, Category.comp_id]
  exact jointSource_map f

theorem sourceLeg_joint : (sourceLeg f (sourceFrame f)).hom = (jointSource f).hom := by
  simp only [sourceLeg, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]


/-- Right adjoint of the source restriction on sheaves. -/
def sourcePush : Sh(X) ⥤ ShJ :=
  @CategoryTheory.Functor.rightAdjoint _ _ _ _ Tx
    (branchLeft (sourceTower f) E (F := diagram X) hx)

def sourceAdjunction : Tx ⊣ sourcePush f :=
  @Adjunction.ofIsLeftAdjoint _ _ _ _ Tx
    (branchLeft (sourceTower f) E (F := diagram X) hx)

section
variable {L M N : Type*} [Category* L] [Category* M] [Category* N]

private def postMap (F : L ⥤ M) (H : M ⥤ N) (T : ℕᵒᵖ ⥤ L)
    (B : ℕᵒᵖ ⥤ M) (a : B ⟶ T ⋙ F) :
    B ⋙ H ⟶ ((Functor.whiskeringRight ℕᵒᵖ _ _).obj F ⋙
      (Functor.whiskeringRight ℕᵒᵖ _ _).obj H).obj T :=
  Functor.whiskerRight a H
end

/-- Push a tower from the source site to the joint site by the right
adjoint to restriction, then restrict it to the target site. -/
@[expose] def directImage : Tw(X) ⥤ Tw(Y) :=
  (Functor.whiskeringRight ℕᵒᵖ _ _).obj (sourcePush f) ⋙
    (Functor.whiskeringRight ℕᵒᵖ _ _).obj Ty

/-- The adjunction applied pointwise to the positive towers. -/
def sourceEquiv :
    ((J) ⋙ Tx ⟶ (crystalSheaves X).obj P) ≃
      ((J) ⟶ (crystalSheaves X).obj P ⋙ sourcePush f) :=
  ((sourceAdjunction f).whiskerRight ℕᵒᵖ).homEquiv (J) ((crystalSheaves X).obj P)

def readJointMap (a : (J) ⟶ (crystalSheaves X).obj P ⋙ sourcePush f) :
    (J) ⋙ Ty ⟶ (directImage f).obj ((crystalSheaves X).obj P) :=
  by
    unfold directImage
    exact postMap (sourcePush f) (targetSite f) ((crystalSheaves X).obj P) (J) a

/-- The map on the joint site adjoint to the source leg. -/
def jointMap (e : P ≅ unitHatCrys X) :
    J ⟶ (crystalSheaves X).obj P ⋙ (sourcePush f) :=
  (sourceEquiv f) (sourceLeg f e).hom

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The actual morphism of
sheaf towers before deriving either functor. -/
def towerPullback (e : P ≅ unitHatCrys X) :
    U Y ⟶ (directImage f).obj ((crystalSheaves X).obj P) :=
  (targetLeg f).inv ≫ readJointMap f (jointMap f e)

theorem towerPullback_joint (e : P ≅ unitHatCrys X) :
    (targetLeg f).hom ≫ towerPullback f e = readJointMap f (jointMap f e) := by
  exact Iso.hom_inv_id_assoc (targetLeg f) (readJointMap f (jointMap f e))

theorem jointMap_source (e : P ≅ unitHatCrys X) :
    (sourceEquiv f).symm (jointMap f e) =
      (sourceLeg f e).hom :=
  Equiv.symm_apply_apply _ _

/-- The map to the direct image on applying the two derived functors. -/
def realizedTowerPullback (e : P ≅ unitHatCrys X) :
    (realize Y).obj (U Y) ⟶ (realize Y).obj ((directImage f).obj ((crystalSheaves X).obj P)) :=
  (realize Y).map (towerPullback f e)

/-- The restriction of the joint arrow yields the same derived map. -/
theorem realizedTowerPullback_joint (e : P ≅ unitHatCrys X) :
    (realize Y).map (targetLeg f).hom ≫ realizedTowerPullback f e =
      (realize Y).map (readJointMap f (jointMap f e)) := by
  exact ((realize Y).map_comp (targetLeg f).hom (towerPullback f e)).symm.trans
    (congrArg (realize Y).map (towerPullback_joint f e))

def toTargetLimit : G ⟶ (ordinary Y).obj ((J) ⋙ Ty) :=
  branchSections (targetTower f) E (F := diagram Y) hy

def toSourceLimit : G ⟶ (ordinary X).obj ((J) ⋙ Tx) :=
  branchSections (sourceTower f) E (F := diagram X) hx

/-- Derived sections of the target leg of the joint tower. -/
def targetSections : G ⟶ C Y :=
  toTargetLimit f ≫ (comparePresentation Y (targetRegular f)).hom ≫
    (realize Y).map (targetLeg f).hom

/-- Derived sections of the source leg, obtained from the adjoint
of the same joint morphism that defines the direct image map. -/
def sourceSections (e : P ≅ unitHatCrys X) :
    G ⟶ (crystalCohomology X).obj P :=
  toSourceLimit f ≫ (comparePresentation X (sourceRegular f)).hom ≫
    (realize X).map ((sourceEquiv f).symm (jointMap f e))

section
private theorem compare_regular {S : SmSch} {T : Tw(S)}
    (a : T ≅ successor ⋙ CrystallineSite.quotientTower S) :
    (ordinary S).map (a ≪≫ (crystalSheavesUnit S).symm).hom ≫ (ordinaryUnit S).hom =
      (DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedGlobalSections Habiro (topology S) ⋙
        ι₊).map ((lim.mapIso a ≪≫
          Functor.Initial.limitIso successor (CrystallineSite.quotientTower S)).hom) := by
  simp only [ordinaryUnit, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  erw [Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom, ← Category.assoc,
    ← (ordinary S).map_comp, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, CategoryTheory.Functor.map_comp]
  rfl

private theorem regular_result (S : SmSch) {T : Tw(S)}
    {B : DerivedCategory ModH} (r : B ⟶ (ordinary S).obj T)
    (a : T ≅ successor ⋙ CrystallineSite.quotientTower S)
    (u : T ≅ U S) (hu : u = a ≪≫ (crystalSheavesUnit S).symm)
    (b : T ⟶ U S) (hb : b = u.hom) :
    (r ≫ (comparePresentation S u).hom ≫ (realize S).map b) ≫ (unitComparison S).hom =
      r ≫ (DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedGlobalSections Habiro (topology S) ⋙
        ι₊).map ((lim.mapIso a ≪≫
          Functor.Initial.limitIso successor (CrystallineSite.quotientTower S)).hom) := by
  rw [hb, Category.assoc, Category.assoc, comparePresentation_unit, hu, compare_regular]
  rfl

private theorem source_result (S : SmSch) {T T' : Tw(S)}
    {B : DerivedCategory ModH} (r : B ⟶ (ordinary S).obj T)
    (u : T ≅ U S) (b : T ⟶ T') (k : T' ⟶ U S) (hb : b ≫ k = u.hom) :
    (r ≫ (comparePresentation S u).hom ≫ (realize S).map b) ≫
        (realize S).map k ≫ (unitComparison S).hom =
      (r ≫ (comparePresentation S u).hom ≫ (realize S).map u.hom) ≫ (unitComparison S).hom := by
  rw [Category.assoc, Category.assoc, ← Category.assoc ((realize S).map _),
    ← (realize S).map_comp, hb, Category.assoc, Category.assoc]

end

theorem targetSections_eq :
    targetSections f ≫ (unitComparison Y).hom = (ι₊).map (targetRestriction f) := by
  refine (regular_result Y (toTargetLimit f) (targetQuotients f) (targetRegular f)
    rfl _ (targetLeg_hom f)).trans ?_
  exact (branchSections_eq (targetTower f) E (F := diagram Y) hy).trans (by
    unfold targetRestriction hatLabelRestriction
    exact congrArg (ι₊).map (congrArg (_ ≫ ·) (Category.comp_id _).symm))

theorem sourceSections_eq (e : P ≅ unitHatCrys X) :
    sourceSections f e ≫ (crystalCohomology X).map e.hom ≫
      (unitComparison X).hom = (ι₊).map (sourceRestriction f) := by
  refine (source_result X (toSourceLimit f) (sourceRegular f)
    ((sourceEquiv f).symm (jointMap f e)) ((crystalSheaves X).map e.hom)
    (by rw [jointMap_source, sourceLeg_hom])).trans ?_
  refine (regular_result X (toSourceLimit f) (sourceQuotients f) (sourceRegular f)
    rfl _ rfl).trans ?_
  exact (branchSections_eq (sourceTower f) E (F := diagram X) hx).trans (by
    unfold sourceRestriction hatLabelRestriction
    exact congrArg (ι₊).map (congrArg (_ ≫ ·) (Category.comp_id _).symm))

instance targetSections_isIso : IsIso (targetSections f) := by
  have h : IsIso (targetRestriction f) := targetRestriction_isIso f
  have h' : IsIso (targetSections f ≫ (crystalCohomologyUnit Y).hom) := by
    rw [show targetSections f ≫ (crystalCohomologyUnit Y).hom =
      (ι₊).map (targetRestriction f) from targetSections_eq f]
    exact Functor.map_isIso (ι₊) (targetRestriction f)
  exact IsIso.of_isIso_comp_right _ (crystalCohomologyUnit Y).hom

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. Compute the map of
derived sections by the span on the joint site. Only the target leg
on derived sections needs to be inverted. -/
def fromJoint (e : P ≅ unitHatCrys X) :
    C Y ⟶ (crystalCohomology X).obj P :=
  inv (targetSections f) ≫ sourceSections f e

theorem fromJoint_map (e : P ≅ unitHatCrys X) :
    fromJoint f e ≫ (crystalCohomology X).map e.hom = crystalUnitPullback f := by
  apply (cancel_epi (targetSections f)).mp
  apply (cancel_mono (crystalCohomologyUnit X).hom).mp
  have ht : targetSections f ≫ (crystalCohomologyUnit Y).hom = (ι₊).map (targetRestriction f) :=
    targetSections_eq f
  rw [fromJoint, Category.assoc (inv _), IsIso.hom_inv_id_assoc, Category.assoc,
    Category.assoc, crystalUnitPullback_natural, ← Category.assoc (targetSections f), ht]
  exact (sourceSections_eq f e).trans
    ((congrArg (ι₊).map (unit_joint f).symm).trans ((ι₊).map_comp _ _))

section
variable (F : HatCrys Y ⥤ HatCrys X)
@[expose] def unitAt (e : F.obj (𝟙_ (HatCrys Y)) ≅ 𝟙_ (HatCrys X)) :
    F.obj (unitHatCrys Y) ≅ unitHatCrys X := by
  unfold unitHatCrys
  exact e

theorem unitAt_map (e : F.obj (𝟙_ (HatCrys Y)) ≅ 𝟙_ (HatCrys X)) :
    (cohomologyUnitMap F e).hom = (crystalCohomology X).map (unitAt F e).hom := by rfl

end

/-- The named unit comparison written using the unit crystal. -/
def namedUnit : P ≅ unitHatCrys X :=
  unitAt (GlobalPull.pullHat f) (GlobalPull.pullHatUnit f)

/-- The cohomological map with the named global coefficient identification. -/
def crystalCohomologyPullbackUnit :
    C Y ⟶ (crystalCohomology X).obj P :=
  fromJoint f (namedUnit f)

theorem crystalCohomologyPullbackUnit_map :
    GlobalPull.crystalCohomologyPullbackUnit f ≫
        (cohomologyUnitMap (GlobalPull.pullHat f) (GlobalPull.pullHatUnit f)).hom = crystalUnitPullback f := by
  rw [unitAt_map, GlobalPull.crystalCohomologyPullbackUnit, namedUnit, fromJoint_map]

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The substitutions on the
joint unit, both restrictions of the completed sheaf, and the completed
raw pullback with the global coefficient endpoints. -/
theorem crystalCohomologyPullbackUnit_joint_raw :
    JointUnitLaw f (GlobalPull.pullJointUnit f) ∧
    (ι₊).map (targetRestriction f) ≫ (crystalCohomologyUnit Y).inv ≫
        GlobalPull.crystalCohomologyPullbackUnit f ≫
        (cohomologyUnitMap (GlobalPull.pullHat f) (GlobalPull.pullHatUnit f)).hom ≫
          (crystalCohomologyUnit X).hom = (ι₊).map (sourceRestriction f) ∧
    GlobalPull.crystalCohomologyPullbackUnit f ≫
        (cohomologyUnitMap (GlobalPull.pullHat f) (GlobalPull.pullHatUnit f)).hom ≫
        crystalCohomologyUnitIso.hom.app (op X) =
      crystalCohomologyUnitIso.hom.app (op Y) ≫ taylorCompletionFunctor.map ((ι₊).map (rawPB f)) := by
  refine ⟨GlobalPull.pullJointUnit_map f, ?_, ?_⟩
  · erw [← Category.assoc (GlobalPull.crystalCohomologyPullbackUnit f), GlobalPull.crystalCohomologyPullbackUnit_map,
      crystalUnitPullback_natural, Iso.inv_hom_id_assoc, ← (ι₊).map_comp, unit_joint]
    rfl
  · erw [← Category.assoc, GlobalPull.crystalCohomologyPullbackUnit_map]
    exact crystalCohomologyUnitIso.hom.naturality f.op

theorem crystalCohomologyPullbackUnit_completion :
    crystalCompletion Y ≫ GlobalPull.crystalCohomologyPullbackUnit f ≫
      (cohomologyUnitMap (GlobalPull.pullHat f) (GlobalPull.pullHatUnit f)).hom =
      (ι₊).map (rawPB f) ≫ crystalCompletion X := by
  rw [GlobalPull.crystalCohomologyPullbackUnit_map, crystalUnitPullback_raw]

theorem crystalCohomologyPullbackUnit_sections
    (M : HyperModel ⊥ (chartRule X)) (N : HyperModel ⊥ (chartRule Y)) :
    GlobalPull.crystalCohomologyPullbackUnit f ≫
        (cohomologyUnitMap (GlobalPull.pullHat f) (GlobalPull.pullHatUnit f)).hom ≫
        crystalCohomologyUnitIso.hom.app (op X) ≫
        taylorCompletionFunctor.map (SiteMultiplication.e X M).hom =
      crystalCohomologyUnitIso.hom.app (op Y) ≫
        taylorCompletionFunctor.map (SiteMultiplication.e Y N).hom ≫
          taylorCompletionFunctor.map (rawSectionsPullback f M N) := by
  erw [← Category.assoc, GlobalPull.crystalCohomologyPullbackUnit_map]
  exact crystalUnitPullback_sections f M N

/-- The geometric legs on the two branches before identifying either
endpoint with the regular crystal. -/
def targetFromJoint : G ⟶ C Y :=
  toTargetLimit f ≫ (comparePresentation Y (targetRegular f)).hom ≫
    (realize Y).map (jointTarget f).hom

def sourceFromJoint : G ⟶ (crystalCohomology X).obj P :=
  toSourceLimit f ≫ (comparePresentation X (sourceRegular f)).hom ≫
    (realize X).map (jointSource f).hom

section
private theorem change_frame {B D : Type*} [Category* B] [Category* D] (F : B ⥤ D)
    {K L : D} {T V W : B} (r : K ⟶ L) (m : L ⟶ F.obj T) (a : T ⟶ V) (k : V ⟶ W)
    (b : T ⟶ W) (h : a ≫ k = b) :
    (r ≫ m ≫ F.map a) ≫ F.map k = r ≫ m ≫ F.map b := by
  rw [Category.assoc, Category.assoc, ← F.map_comp, h]
end

theorem targetFromJoint_map :
    targetFromJoint f ≫ (crystalCohomology Y).map (targetFrame f).hom = targetSections f :=
  change_frame (realize Y) (toTargetLimit f) (comparePresentation Y (targetRegular f)).hom
    (jointTarget f).hom ((crystalSheaves Y).map (targetFrame f).hom) (targetLeg f).hom
    ((jointTarget_map f).trans (targetLeg_hom f).symm)

theorem sourceFromJoint_eq :
    sourceFromJoint f = sourceSections f (sourceFrame f) := by
  unfold sourceSections sourceFromJoint
  rw [jointMap_source, sourceLeg_joint]

instance targetFromJoint_isIso : IsIso (targetFromJoint f) := by
  have hi : IsIso ((crystalCohomology Y).map (targetFrame f).hom) :=
    Functor.map_isIso _ _
  have : IsIso (targetFromJoint f ≫ (crystalCohomology Y).map (targetFrame f).hom) := by
    rw [targetFromJoint_map]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((crystalCohomology Y).map (targetFrame f).hom)

/-- The cohomological map in the original joint coefficient presentations.
It uses the restriction of the joint trivialization and the two endpoint
comparisons. No choice of an identification of the pullback unit is needed. -/
def geometricPullback : C Y ⟶ (crystalCohomology X).obj P :=
  inv (targetFromJoint f) ≫ sourceFromJoint f

/-- The map of towers in the original joint presentations. The right
adjoint is evaluated at each positive power. -/
def geometricTower :
    U Y ⟶ (directImage f).obj ((crystalSheaves X).obj P) :=
  (jointTarget f).inv ≫ readJointMap f ((sourceEquiv f) (jointSource f).hom)

/-- The same joint arrow gives the map into the direct image on the
target and, by adjunction, the geometric map on source sections.
Both equalities are after derived inverse limit and derived sections. -/
theorem geometricTower_naturality :
    let a := (sourceEquiv f) (jointSource f).hom
    (realize Y).map (jointTarget f).hom ≫ (realize Y).map (geometricTower f) =
      (realize Y).map (readJointMap f a) ∧
    targetFromJoint f ≫ geometricPullback f =
      toSourceLimit f ≫ (comparePresentation X (sourceRegular f)).hom ≫
        (realize X).map ((sourceEquiv f).symm a) := by
  dsimp only
  constructor
  · rw [← (realize Y).map_comp, geometricTower, Iso.hom_inv_id_assoc]
  · rw [geometricPullback, IsIso.hom_inv_id_assoc, Equiv.symm_apply_apply]
    rfl

/-- Change from the two joint presentations to the specified endpoint units. -/
theorem geometricPullback_map :
    geometricPullback f ≫ (crystalCohomology X).map (sourceFrame f).hom =
      (crystalCohomology Y).map (targetFrame f).hom ≫ crystalUnitPullback f := by
  apply (cancel_epi (targetFromJoint f)).mp
  rw [geometricPullback, Category.assoc (inv _), IsIso.hom_inv_id_assoc, sourceFromJoint_eq,
    ← Category.assoc (targetFromJoint f), targetFromJoint_map,
    ← fromJoint_map f (sourceFrame f)]
  rw [fromJoint, Category.assoc (inv _), IsIso.hom_inv_id_assoc]

/-- Agreement of the geometric map and the global unit pullback on
cohomology, using the explicit identifications of the two unit lines. -/
theorem geometricPullback_named :
    geometricPullback f ≫ (crystalCohomology X).map (sourceFrame f).hom =
      (crystalCohomology Y).map (targetFrame f).hom ≫
        GlobalPull.crystalCohomologyPullbackUnit f ≫
          (cohomologyUnitMap (GlobalPull.pullHat f) (GlobalPull.pullHatUnit f)).hom := by
  rw [geometricPullback_map, GlobalPull.crystalCohomologyPullbackUnit_map]

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. In the presentations
coming directly from the joint crystal the cohomological pullback is
the derived completion of the raw crystalline pullback. -/
theorem geometricPullback_raw :
    geometricPullback f ≫ (crystalCohomology X).map (sourceFrame f).hom ≫
      crystalCohomologyUnitIso.hom.app (op X) =
    (crystalCohomology Y).map (targetFrame f).hom ≫
      crystalCohomologyUnitIso.hom.app (op Y) ≫ taylorCompletionFunctor.map ((ι₊).map (rawPB f)) := by
  erw [← Category.assoc, geometricPullback_map, Category.assoc]
  exact congrArg ((crystalCohomology Y).map (targetFrame f).hom ≫ ·)
    (crystalCohomologyUnitIso.hom.naturality f.op)

/-- The joint restriction equation in the two presentations furnished
by the coefficient comparisons. -/
theorem geometricPullback_joint :
    (ι₊).map (targetRestriction f) ≫ (crystalCohomologyUnit Y).inv ≫
      (crystalCohomology Y).map (targetFrame f).inv ≫ geometricPullback f ≫
        (crystalCohomology X).map (sourceFrame f).hom ≫
          (crystalCohomologyUnit X).hom = (ι₊).map (sourceRestriction f) := by
  rw [← Category.assoc (geometricPullback f), geometricPullback_map, Category.assoc,
    ← Category.assoc ((crystalCohomology Y).map (targetFrame f).inv),
    ← (crystalCohomology Y).map_comp, Iso.inv_hom_id, (crystalCohomology Y).map_id,
    Category.id_comp, crystalUnitPullback_natural]
  erw [Iso.inv_hom_id_assoc, ← (ι₊).map_comp, unit_joint]
  rfl

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. On affine étale
models the geometric map gives the completed pullback on sections. -/
theorem geometricPullback_sections
    (M : HyperModel ⊥ (chartRule X)) (N : HyperModel ⊥ (chartRule Y)) :
    geometricPullback f ≫ (crystalCohomology X).map (sourceFrame f).hom ≫
        crystalCohomologyUnitIso.hom.app (op X) ≫
          taylorCompletionFunctor.map (SiteMultiplication.e X M).hom =
      (crystalCohomology Y).map (targetFrame f).hom ≫
        crystalCohomologyUnitIso.hom.app (op Y) ≫
          taylorCompletionFunctor.map (SiteMultiplication.e Y N).hom ≫
            taylorCompletionFunctor.map (rawSectionsPullback f M N) := by
  erw [← Category.assoc, geometricPullback_map, Category.assoc, crystalUnitPullback_sections f M N]
  rfl

end

section Functoriality
open Functor.LaxMonoidal
variable {X Y Z : SmSch}

section
variable {B D L : Type*} [Category* B] [Category* D] [Category* L]
    [MonoidalCategory B] [MonoidalCategory D] [MonoidalCategory L]

private theorem identity_unit (F : B ⥤ B) [F.Monoidal] (u : F ≅ 𝟭 B)
    (hu : u.hom.IsMonoidal) :
    (Functor.Monoidal.εIso F).symm.inv ≫ u.hom.app (𝟙_ B) = 𝟙 _ :=
  (NatTrans.IsMonoidal.unit (τ := u.hom)).trans id_ε

private theorem composite_unit (F : B ⥤ D) (G : D ⥤ L) (H : B ⥤ L)
    [F.Monoidal] [G.Monoidal] [H.Monoidal] (u : F ⋙ G ≅ H) (hu : u.hom.IsMonoidal) :
    (Functor.Monoidal.εIso G).symm.inv ≫ G.map (Functor.Monoidal.εIso F).symm.inv ≫
      (readSource F G H u (𝟙_ B)).hom = (Functor.Monoidal.εIso H).symm.inv := by
  unfold readSource
  rw [← Category.assoc]
  exact (congrArg (· ≫ u.hom.app (𝟙_ B)) (comp_ε F G).symm).trans
    (NatTrans.IsMonoidal.unit (τ := u.hom))
end

/-- The monoidal presentation of the pulled-back unit. -/
@[expose] def monoidalUnit (f : X ⟶ Y) :
    (GlobalPull.pullHat f).obj (unitHatCrys Y) ≅ unitHatCrys X := by
  unfold unitHatCrys
  exact (Functor.Monoidal.εIso (GlobalPull.pullHat f)).symm

theorem monoidalUnit_id (X : SmSch) :
    (GlobalPull.monoidalUnit (𝟙 X)).inv ≫ (GlobalPull.pullHatId X).hom.app (unitHatCrys X) = 𝟙 _ := by
  unfold GlobalPull.monoidalUnit unitHatCrys
  exact identity_unit _ _ (GlobalPull.pullHatId_monoidal X)

/-- The composition comparison evaluated at the tensor unit. -/
def unitComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (GlobalPull.pullHat f).obj ((GlobalPull.pullHat g).obj (unitHatCrys Z)) ≅
      (GlobalPull.pullHat (f ≫ g)).obj (unitHatCrys Z) :=
  readSource _ _ _ (GlobalPull.pullHatComp f g) (unitHatCrys Z)

theorem monoidalUnit_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (GlobalPull.monoidalUnit f).inv ≫ (GlobalPull.pullHat f).map (GlobalPull.monoidalUnit g).inv ≫
        (unitComp f g).hom = (GlobalPull.monoidalUnit (f ≫ g)).inv := by
  unfold GlobalPull.monoidalUnit unitComp unitHatCrys
  simp only [id_eq]
  have h := composite_unit (GlobalPull.pullHat g) (GlobalPull.pullHat f)
    (GlobalPull.pullHat (f ≫ g)) (GlobalPull.pullHatComp f g) (GlobalPull.pullHatComp_monoidal f g)
  exact h

theorem fromJoint_formula (f : X ⟶ Y) (e : (GlobalPull.pullHat f).obj (unitHatCrys Y) ≅ unitHatCrys X) :
    fromJoint f e = crystalUnitPullback f ≫ (crystalCohomology X).map e.inv := by
  rw [← fromJoint_map f e, Category.assoc, ← (crystalCohomology X).map_comp, Iso.hom_inv_id,
    (crystalCohomology X).map_id, Category.comp_id]

/-- Changing the named coefficient presentation to the monoidal one
gives the map used in the identity and composition diagrams below. -/
theorem crystalCohomologyPullbackUnit_monoidal (f : X ⟶ Y) :
    GlobalPull.crystalCohomologyPullbackUnit f ≫
      (cohomologyUnitMap (GlobalPull.pullHat f) (GlobalPull.pullHatUnit f)).hom ≫
        (crystalCohomology X).map (GlobalPull.monoidalUnit f).inv =
      fromJoint f (GlobalPull.monoidalUnit f) := by
  rw [← Category.assoc, GlobalPull.crystalCohomologyPullbackUnit_map, fromJoint_formula]

theorem fromJoint_id (X : SmSch) :
    fromJoint (𝟙 X) (GlobalPull.monoidalUnit (𝟙 X)) ≫
      (crystalCohomology X).map ((GlobalPull.pullHatId X).hom.app (unitHatCrys X)) = 𝟙 _ := by
  rw [fromJoint_formula, Category.assoc, ← (crystalCohomology X).map_comp, monoidalUnit_id,
    (crystalCohomology X).map_id, Category.comp_id]
  exact crystalUnitFunctor.map_id (op X)

theorem fromJoint_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    fromJoint (f ≫ g) (GlobalPull.monoidalUnit (f ≫ g)) =
      fromJoint g (GlobalPull.monoidalUnit g) ≫
        (crystalCohomology Y).map (GlobalPull.monoidalUnit g).hom ≫
        fromJoint f (GlobalPull.monoidalUnit f) ≫
        (crystalCohomology X).map ((GlobalPull.pullHat f).map (GlobalPull.monoidalUnit g).inv) ≫
        (crystalCohomology X).map ((unitComp f g).hom) := by
  have h : crystalUnitPullback (f ≫ g) = crystalUnitPullback g ≫ crystalUnitPullback f :=
    crystalUnitFunctor.map_comp g.op f.op
  rw [← Category.assoc (fromJoint g _), fromJoint_map, fromJoint_formula, h, fromJoint_formula,
    Category.assoc, Category.assoc, ← (crystalCohomology X).map_comp,
    ← (crystalCohomology X).map_comp, monoidalUnit_comp]

/-- Read the geometric map using the monoidal unit constraint. -/
def geometricMonoidal (f : X ⟶ Y) :
    (crystalCohomology Y).obj (unitHatCrys Y) ⟶
      (crystalCohomology X).obj ((GlobalPull.pullHat f).obj (unitHatCrys Y)) :=
  (crystalCohomology Y).map (targetFrame f).inv ≫ geometricPullback f ≫
    (crystalCohomology X).map (sourceFrame f).hom ≫
      (crystalCohomology X).map (GlobalPull.monoidalUnit f).inv

theorem geometricMonoidal_eq (f : X ⟶ Y) :
    geometricMonoidal f = fromJoint f (GlobalPull.monoidalUnit f) := by
  rw [geometricMonoidal, ← Category.assoc (geometricPullback f), geometricPullback_map,
    Category.assoc, ← Category.assoc, ← (crystalCohomology Y).map_comp, Iso.inv_hom_id,
    (crystalCohomology Y).map_id, Category.id_comp, fromJoint_formula]

theorem geometricMonoidal_id (X : SmSch) :
    geometricMonoidal (𝟙 X) ≫
      (crystalCohomology X).map ((GlobalPull.pullHatId X).hom.app (unitHatCrys X)) = 𝟙 _ := by
  rw [geometricMonoidal_eq, fromJoint_id]

theorem geometricMonoidal_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    geometricMonoidal (f ≫ g) =
      geometricMonoidal g ≫ (crystalCohomology Y).map (GlobalPull.monoidalUnit g).hom ≫
        geometricMonoidal f ≫
        (crystalCohomology X).map ((GlobalPull.pullHat f).map (GlobalPull.monoidalUnit g).inv) ≫
        (crystalCohomology X).map (unitComp f g).hom := by
  rw [geometricMonoidal_eq, geometricMonoidal_eq, geometricMonoidal_eq, fromJoint_comp]

end Functoriality

section Pairs
open Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting ModuleCat

/-- Scalar actions carried to one another by the given extension isomorphism. -/
@[expose] def CarriesScalar {R S : Type} [CommRing R] [CommRing S]
    (p : R →+* S) {M : ModuleCat.{0} R} {N : ModuleCat.{0} S}
    (a : (extendScalars p).obj M ≅ N) (x : R) (y : S) : Prop :=
  (extendScalars p).map (x • 𝟙 M) ≫ a.hom = a.hom ≫ (y • 𝟙 N)

section
private def pairRead {B D L N : Type*} [Category* B] [Category* D] [Category* L] [Category* N]
    (F : B ⥤ D) (G : D ⥤ N) (H : B ⥤ L) (K : L ⥤ N) (a : F ⋙ G ≅ H ⋙ K) (b : B) :
    G.obj (F.obj b) ≅ K.obj (H.obj b) := a.app b

private theorem extended_scalar {R S : Type} [CommRing R] [CommRing S]
    (p : R →+* S) (M : ModuleCat.{0} R) (N : ModuleCat.{0} S)
    (a : (extendScalars p).obj M ≅ N) (x : R) :
    CarriesScalar p a x (p x) := by
  unfold CarriesScalar
  refine Step.gen_ext p fun y => ?_
  exact (congrArg a.hom (Step.map_gen p (x • 𝟙 M) y)).trans
    ((congrArg a.hom (Step.gen_smul p x y)).trans (a.hom.hom.map_smul _ _))
end

variable {X Y : SmSch} (f : X ⟶ Y)
local notation:max "Ix" S:arg => (Index (etaleRings S) × ℕ+)
variable {i : Ix Y} {j : Ix X}
local notation "A" => CategoryTheory.Functor.obj (GlobalPull.pullJoint f) (unitHatCrys Y)
local notation "M" => CategoryTheory.Functor.obj (evalHat Y i) (CategoryTheory.Functor.obj (toTarget f) A)
local notation "N" => CategoryTheory.Functor.obj (evalHat X j) (CategoryTheory.Functor.obj (toSource f) A)

/-- The pair comparison between the two actual restrictions of the joint crystal. -/
def jointPairIso (p : PairMap f i j) :
    (extendScalars (pairSubstitution f p).hom).obj M ≅ N :=
  (extendScalars (pairSubstitution f p).hom).mapIso
      ((evalHat Y i).mapIso (targetCoefficient f)) ≪≫
    pairRead _ _ _ _ (GlobalPull.onPair f p) (unitHatCrys Y) ≪≫
      (evalHat X j).mapIso (sourceCoefficient f).symm

/-- On the endomorphisms given by multiplication, the pair comparison
acts by precisely the displayed substitution. This description of the
structure sheaf does not depend on a choice of basis of either line. -/
theorem jointPairIso_scalar (p : PairMap f i j)
    (x : (modRings (etaleRings Y)).obj (op i)) :
    CarriesScalar (pairSubstitution f p).hom (jointPairIso f p) x (pairSubstitution f p x) :=
  extended_scalar _ _ _ (jointPairIso f p) x

/-- On every cross arrow the new scalar is the transition of the
joint quotient diagram, in the rings of the two branches. -/
theorem jointPairIso_cross (g : (sourceIndex f).obj j ⟶ (targetIndex f).obj i)
    (x : (modRings (etaleRings Y)).obj (op i)) :
    let p := jointPair f (i := i) (j := j) g
    CarriesScalar (pairSubstitution f p).hom (jointPairIso f p) x
        (TestPull.substAlong (modRings (jointRings f)) (targetIndex f) (targetIndex_rings f)
          (sourceIndex f) (sourceIndex_rings f) (i := op i) (j := op j) g.op x) := by
  dsimp only
  rw [← pairSubstitution_joint]
  exact jointPairIso_scalar _ _ _

section
variable {a b : Index (jointRings f) × ℕ+}

private def actOnUnit {T : Sys (jointRings f)} (e : T ≅ jointUnit f)
    (g : b ⟶ a) (x : (modRings (jointRings f)).obj (op a)) :
    (modRings (jointRings f)).obj (op b) :=
  e.hom.hom.app (op b) (T.obj.map g.op (e.inv.hom.app (op a) x))

private theorem actOnUnit_eq {T : Sys (jointRings f)} (e : T ≅ jointUnit f)
    (h : JointUnitLaw f e) (g : b ⟶ a) (x : (modRings (jointRings f)).obj (op a)) :
    actOnUnit f e g x = (modRings (jointRings f)).map g.op x := by
  obtain ⟨y, rfl⟩ := modRes_surjective a.1 a.2 x
  exact (h g.1 g.2 y).trans (modRings_map_mk g.1 g.2 y).symm

/-- The map of quotient sections read from the joint coefficient system,
using its identification with the regular modules. -/
def jointAction (g : b ⟶ a) (x : (modRings (jointRings f)).obj (op a)) :
    (modRings (jointRings f)).obj (op b) :=
  actOnUnit f (GlobalPull.pullJointUnit f) g x

theorem jointAction_eq (g : b ⟶ a) (x : (modRings (jointRings f)).obj (op a)) :
    jointAction f g x = (modRings (jointRings f)).map g.op x := by
  exact actOnUnit_eq f _ (GlobalPull.pullJointUnit_map f) g x

end

/-- Read a scalar on a pair by moving it to the joint target,
applying the actual transition of the joint crystal and reading
the result in the ring of the source. -/
def pairAction (g : (sourceIndex f).obj j ⟶ (targetIndex f).obj i)
    (x : (modRings (etaleRings Y)).obj (op i)) :
    (modRings (etaleRings X)).obj (op j) :=
  let a := eqToHom (congrArg (fun D => D.obj (op i)) (targetIndex_rings f).symm)
  let b := eqToHom (congrArg (fun D => D.obj (op j)) (sourceIndex_rings f))
  b (jointAction f g (a x))

theorem pairAction_eq (g : (sourceIndex f).obj j ⟶ (targetIndex f).obj i)
    (x : (modRings (etaleRings Y)).obj (op i)) :
    pairAction f (i := i) (j := j) g x =
      TestPull.substAlong (modRings (jointRings f)) (targetIndex f) (targetIndex_rings f)
        (sourceIndex f) (sourceIndex_rings f) (i := op i) (j := op j) g.op x := by
  unfold pairAction
  dsimp only
  rw [jointAction_eq, TestPull.substAlong, CommRingCat.comp_apply, CommRingCat.comp_apply]

/-- In particular the `onPair` comparison transports multiplication
by x to multiplication by the scalar computed using `pullJointUnit`. -/
theorem jointPairIso_action (g : (sourceIndex f).obj j ⟶ (targetIndex f).obj i)
    (x : (modRings (etaleRings Y)).obj (op i)) :
    let p := jointPair f (i := i) (j := j) g
    CarriesScalar (pairSubstitution f p).hom (jointPairIso f p) x
      (pairAction f (i := i) (j := j) g x) := by
  dsimp only
  rw [pairAction_eq]
  exact jointPairIso_cross f (i := i) (j := j) g x

section
private theorem scalar_one {R S : CommRingCat.{0}} (a : R ⟶ S) : a 1 = 1 :=
  a.hom.map_one
end

/-- The geometric map on scalars sends the unit section to the unit
section, including on an arrow between different families of charts. -/
theorem pairAction_one (g : (sourceIndex f).obj j ⟶ (targetIndex f).obj i) :
    pairAction f (i := i) (j := j) g 1 = 1 := by
  rw [pairAction_eq]
  exact scalar_one (TestPull.substAlong (modRings (jointRings f)) (targetIndex f)
    (targetIndex_rings f) (sourceIndex f) (sourceIndex_rings f) (i := op i) (j := op j) g.op)

section
variable {R S : Type} [CommRing R] [CommRing S]
    (p : R →+* S) {M₀ : ModuleCat.{0} R} {N₀ : ModuleCat.{0} S}
    (a : (extendScalars p).obj M₀ ≅ N₀) (u : N₀ ≅ ModuleCat.of S S)

/-- Recover the scalar as the image of one under the transported
multiplication endomorphism. -/
def readScalar (x : R) : S :=
  u.hom (a.hom (((extendScalars p).map (x • 𝟙 M₀)) (a.inv (u.inv (1 : S)))))

theorem readScalar_eq (x : R) (y : S) (hy : CarriesScalar p a x y) :
    readScalar p a u x = y := by
  have h : a.inv ≫ (extendScalars p).map (x • 𝟙 M₀) ≫ a.hom = y • 𝟙 N₀ := by
    unfold CarriesScalar at hy
    rw [hy, Iso.inv_hom_id_assoc]
  have h' := congrArg (fun k : N₀ ⟶ N₀ => u.hom (k (u.inv (1 : S)))) h
  have hu : u.hom (u.inv (1 : S)) = (1 : S) :=
    congrArg (fun k : ModuleCat.of S S ⟶ ModuleCat.of S S => k (1 : S)) u.inv_hom_id
  refine h'.trans ?_
  change u.hom (y • u.inv (1 : S)) = y
  rw [u.hom.hom.map_smul, hu]
  exact mul_one y
end

section
private def regularLine (X : SmSch) (j : Ix X) :
    (evalHat X j).obj (unitHatCrys X) ≅
      ModuleCat.of ((modRings (etaleRings X)).obj (op j))
        ((modRings (etaleRings X)).obj (op j)) :=
  Iso.refl _
end

/-- The map of scalars extracted from `onPair` itself on the
two restrictions of the joint crystal. -/
def pairPullback (p : PairMap f i j) (x : (modRings (etaleRings Y)).obj (op i)) :
    (modRings (etaleRings X)).obj (op j) :=
  readScalar (pairSubstitution f p).hom (jointPairIso f p)
    ((evalHat X j).mapIso (jointSourceUnit f) ≪≫ regularLine X j) x

theorem pairPullback_eq (p : PairMap f i j) (x : (modRings (etaleRings Y)).obj (op i)) :
    pairPullback f p x = pairSubstitution f p x :=
  readScalar_eq _ (jointPairIso f p)
    ((evalHat X j).mapIso (jointSourceUnit f) ≪≫ regularLine X j) x _
    (jointPairIso_scalar f p x)

/-- Computing on the unit line by the pair comparison or on quotient
sections by the transition in the joint system gives the same scalar. -/
theorem pairPullback_joint (g : (sourceIndex f).obj j ⟶ (targetIndex f).obj i)
    (x : (modRings (etaleRings Y)).obj (op i)) :
    pairPullback f (jointPair f (i := i) (j := j) g) x =
      pairAction f (i := i) (j := j) g x :=
  readScalar_eq _ (jointPairIso f (jointPair f (i := i) (j := j) g))
    ((evalHat X j).mapIso (jointSourceUnit f) ≪≫ regularLine X j) x _
    (jointPairIso_action f (i := i) (j := j) g x)

end Pairs

end GlobalPull
end Masullo.Complete.Crystals
