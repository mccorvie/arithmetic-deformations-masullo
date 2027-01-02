module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalSequence
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalResolution

/-!
# Identifying the derived restriction with the marked fibre map

Complete II.3.8.4.1, p. 211. Resolve the two columns together. The
augmentation cancels integrally, before any change of precision.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.FormalSections

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation.NearbyCycles Masullo.ADIV.Interpolation.NearbyCycles.Descent
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard ResidueFibre.enough pushAdditive

universe u

local notation "Z" => ComplexShape.up ℤ

open FixedNatural Stacks.DerivedIndexing
attribute [local implicit_reducible] mappingCocone

local notation "E" => ComplexShape.embeddingUpNat

section Transport

variable {C B : Type*} [Category* C] [Category* B] [Abelian C] [Abelian B]
    (L : C ⥤ B) [L.Additive] [L.PreservesHomology]
    {M : C} {V : B} (c : V ≅ L.obj M) (I : InjectiveResolution M)

private theorem column_square (inj : ∀ X, Injective X → Injective (L.obj X)) :
    singleChange L c.inv ≫ (transportResolution L c I inj).ι' =
      (L.mapHomologicalComplex Z).map I.ι' ≫ (mapExtendIso L E I.cocomplex).inv := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = 0
  · subst i
    erw [comp_f, singleChange_zero, comp_f _ (mapExtendIso L E I.cocomplex).inv,
      InjectiveResolution.ι'_f_zero,
      transportResolution_zero, Functor.mapHomologicalComplex_map_f,
      InjectiveResolution.ι'_f_zero, mapExtendIso_inv_f_eq L E _ (i := 0) rfl,
      assoc, assoc, Iso.inv_hom_id_assoc, assoc, Iso.inv_hom_id_assoc]
    erw [L.map_comp, L.map_comp, assoc, assoc,
      ← L.map_comp_assoc _ (extendXIso I.cocomplex E (i := 0) rfl).hom,
      InjectiveResolution.cochainComplexXIso, Iso.inv_hom_id,
      L.map_id (I.cocomplex.X 0), id_comp]
    rfl
  · exact (L.map_isZero (isZero_single_obj_X Z 0 M i hi)).eq_of_src _ _

end Transport

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    {R S : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    (g : target P S ⟶ target P R) {e : P.obj.carrier}

local notation "U" => Functor.op (pullPerfect g)
local notation:max "J" A:arg => LiftConstants.testTopology p A
local notation:max "Δ" A:arg => ResidueFibre.sheafSequence p A e
local notation:max "Γ" A:arg => ResidueFibre.sections p A
local notation:max "D" A:arg => ResidueFibre.derivedSections p A
local notation "F" => formalSheafRestriction g

variable [(pullPerfect g).op.IsContinuous (LiftConstants.testTopology p S)
    (LiftConstants.testTopology p R)]
    [(pullPerfect g).op.IsCocontinuous (LiftConstants.testTopology p S)
    (LiftConstants.testTopology p R)]

variable [PreservesFiniteLimits ((pullPerfect g).op.sheafPushforwardContinuous
    AddCommGrpCat.{u+1} (LiftConstants.testTopology p S) (LiftConstants.testTopology p R))]
  [PreservesFiniteColimits ((pullPerfect g).op.sheafPushforwardContinuous
    AddCommGrpCat.{u+1} (LiftConstants.testTopology p S) (LiftConstants.testTopology p R))]

section

attribute [local instance] restrictionAdditive

local instance homology : (formalSheafRestriction g).PreservesHomology :=
  inferInstanceAs ((U).sheafPushforwardContinuous AddCommGrpCat.{u+1} (J S) (J R)).PreservesHomology

variable (W : Model p R e)
local notation "Y" => formalFibreModel g (fibreData g e) W
local notation:max "δ" V:arg =>
  𝟙 (InjectiveResolution.cochainComplex (Model.I V)) - InjectiveResolution.Hom.hom' (Model.v V)
local notation "x" => Iso.inv (mapExtendIso F E (InjectiveResolution.cocomplex (Model.I W)))

private theorem resolved_comm :
    ((F).mapHomologicalComplex Z).map (δ W) ≫ (x) = (x) ≫ (δ (Y)) := by
  erw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp]
  exact (extended_comm F W.I.cocomplex W.v.hom).symm

private def resolvedMap : (reindex g).obj (resolved W.v) ⟶ resolved (Y).v :=
  ObjectProperty.homMk (coneChange F (δ W) (δ (Y)) (x) (resolved_comm g W))

private theorem difference (R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
    (e : P.obj.carrier) :
    (ResidueFibre.sheafSequence p R e).g =
      𝟙 ((presheafToSheaf (J R) AddCommGrpCat.{u+1}).obj (FixedRecovery.coefficients p R e)) -
        (presheafToSheaf (J R) AddCommGrpCat.{u+1}).map (operator p R e) := by
  change (presheafToSheaf (J R) AddCommGrpCat.{u+1}).map (𝟙 (FixedRecovery.coefficients p R e) - operator p R e) = _
  erw [Functor.map_sub, CategoryTheory.Functor.map_id]

local notation:max "aug" T:arg V:arg =>
  augmentation (Model.v V) (ShortComplex.f (Δ T)) (ShortComplex.zero (Δ T)) (difference T e)

private theorem resolved_square :
    fibreMap g e ≫ aug S (Y) = (reindex g).map (aug R W) ≫ resolvedMap g W := by
  apply ObjectProperty.hom_ext
  exact coneChange_square F _ _ _ _ (singleChange F (column g e)) (x) W.I.ι' (Y).I.ι'
    (singleChange_comm F (Δ R).g (Δ S).g (operator_comm g)) (resolved_comm g W)
    (augmentation_comm W.v (difference R e)) (augmentation_comm (Y).v (difference S e))
    (column_square F (fibreData g e).comparison W.I (fibreData g e).injective)

-- Both restrictions are limit.pre on each term, so the exchange
-- square already uses the cochain map of the resolved cone.
private theorem cochains_square :
    Q.map (exchange W.v (Γ R)) ≫ Q.map (cochains g (resolvedMap g W)) =
      induced (formalFibreFamilies_comm g (fibreData g e) W) ≫ Q.map (exchange (Y).v (Γ S)) := by
  unfold induced
  erw [← Q.map_comp, ← Q.map_comp]
  apply Q.congr_map
  have h := formalFibreFamilies_comm g (fibreData g e) W
  have k := congrArg (fun f => extendMap f E) h
  simp only [extendMap_comp] at k
  exact exchange_square F (Γ R) (Γ S) (formalFamilyMap g) W.I.cocomplex (δ W) (δ (Y))
    _ _ (resolved_comm g W) (extended_comm (Γ R) _ W.v.hom) (extended_comm (Γ S) _ (Y).v.hom)
    (FiniteFixed.sub_comm _ _ _ k)

private theorem compute_realization (W : Model p R e) :
    (realization W).hom ≫ (D R).map (aug R W) =
      Q.map (exchange W.v (Γ R)) ≫ GenericUnit.derive (Γ R) (resolved W.v) :=
  computation W.v (Δ R).f (Γ R) (Δ R).zero (difference R e)

/-- Paper: Complete II.3.8.4.1, p. 211. Restriction on the two-term sheaf
complex is computed by restricting the strict families of a single model. -/
theorem along_fibre :
    along g (fibreMap g e) = formalFibreMap g (fibreData g e) W := by
  have h : IsIso ((D S).map (aug S (Y))) :=
    augmentation_iso (Y).v (Δ S).f (Γ S) (Δ S).zero (difference S e)
  apply (cancel_mono ((D S).map (aug S (Y)))).mp
  apply (cancel_epi (realization W).hom).mp
  erw [along_square g _ _ _ _ (resolved_square g W), ← assoc, compute_realization,
    assoc, along_unit, ← assoc, cochains_square, assoc, ← compute_realization,
    formalFibreMap, assoc, Iso.hom_inv_id_assoc, assoc]
  rfl

end

end Masullo.Foundations.PrismaticSite.NearbyAssembly.FormalSections
