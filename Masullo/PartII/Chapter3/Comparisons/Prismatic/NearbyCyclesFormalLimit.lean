module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalLift
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalResolution

/-!
# One arc resolution for both markings

Complete II.3.8.4.1, p. 211. The identity on the restricted resolution
acts on its compatible families by precomposition. Compare it with both
derived units before passing to finite coefficients.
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

open GenericNatural LiftConstants

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    {R S : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    (g : target P S ⟶ target P R)

local notation:max "Γ" A:arg => ResidueFibre.sections p A
local notation:max "D" A:arg => ResidueFibre.derivedSections p A

variable [(pullPerfect g).op.IsContinuous (LiftConstants.testTopology p S)
    (LiftConstants.testTopology p R)]
    [(pullPerfect g).op.IsCocontinuous (LiftConstants.testTopology p S)
    (LiftConstants.testTopology p R)]

variable [PreservesFiniteLimits ((pullPerfect g).op.sheafPushforwardContinuous
    AddCommGrpCat.{u+1} (LiftConstants.testTopology p S) (LiftConstants.testTopology p R))]
  [PreservesFiniteColimits ((pullPerfect g).op.sheafPushforwardContinuous
    AddCommGrpCat.{u+1} (LiftConstants.testTopology p S) (LiftConstants.testTopology p R))]

local notation:max "red" r:arg => FiniteFixed.derivedReduction ((Subtype.val p) ^ r)
local notation:max "res" A:arg h:arg K:arg => onMarked P.obj.prism A (DeltaRing.IsPerfect.bijective h) K

section Families

variable {I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ}

/-- On the same arc resolution, changing the marking is the identity
on each term evaluated at the underlying prism. -/
@[expose] def resolutionMap (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ) :
    (reindex g).obj (res R hp I) ⟶ res S hp I :=
  ObjectProperty.homMk (𝟙 (res S hp I).obj)

theorem resolutionMap_cochains (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ) :
    cochains g (resolutionMap g hp I) = formalFamilies I hp g := by
  apply HomologicalComplex.hom_ext
  intro i
  apply limit.hom_ext
  intro X
  exact (cochains_π g (resolutionMap g hp I) i X).trans
    ((comp_id _).trans (formalFamilies_pi I hp g i X.unop.unop).symm)

theorem replacement_square (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (t : ArcResolution.sheaves p.val ⟶ I) :
    genericMap g ≫ replace P.obj.prism S hp.bijective t =
      (reindex g).map (replace P.obj.prism R hp.bijective t) ≫ resolutionMap g hp I := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro i
  apply Sheaf.hom_ext
  have h := (Iso.inv_comp_eq (formalGenericModelIso hp g)).mpr (formalReplace hp g t).symm
  have q := HomologicalComplex.congr_hom h i
  erw [comp_f] at q
  erw [comp_f, comp_f]
  change ((genericMap g).hom.f i).hom ≫ ((replace P.obj.prism S hp.bijective t).hom.f i).hom =
    (((reindex g).map (replace P.obj.prism R hp.bijective t)).hom.f i).hom ≫ 𝟙 _
  erw [genericMap_under g hp, comp_id]
  exact q

variable [∀ n, Injective (I.X n)]

private theorem replace_iso (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (t : ArcResolution.sheaves p.val ⟶ I) (R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
    (ht : QuasiIso t) :
    IsIso ((D R).map (replace P.obj.prism R hp.bijective t)) :=
  derived_iso (Γ R) _ (replace_quasi P.obj.prism R hp.bijective t ht)

variable (R) in
theorem familiesIso_replace (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (t : ArcResolution.sheaves p.val ⟶ I) (ht : QuasiIso t) :
    (familiesIso R hp t ht).hom ≫ (D R).map (replace P.obj.prism R hp.bijective t) =
      GenericUnit.derive (Γ R) (res R hp I) := by
  have i := replace_iso hp t R ht
  have := families_iso P.obj.prism R hp.bijective I
  erw [familiesIso, Iso.trans_hom, Iso.symm_hom, arcIso_hom P.obj.prism hp.bijective t ht i,
    Functor.mapIso_inv, asIso_inv, ← assoc, ← Q.map_comp,
    IsIso.inv_hom_id, CategoryTheory.Functor.map_id, id_comp, assoc, IsIso.inv_hom_id, comp_id]

/-- Before reduction, the derived generic restriction is computed by
the literal family map between the two copies of the resolution. -/
theorem along_generic_families (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (t : ArcResolution.sheaves p.val ⟶ I) (ht : QuasiIso t) :
    (familiesIso R hp t ht).hom ≫ along g (genericMap g) =
      Q.map (formalFamilies I hp g) ≫ (familiesIso S hp t ht).hom := by
  have := replace_iso hp t S ht
  apply (cancel_mono ((D S).map (replace P.obj.prism S hp.bijective t))).mp
  erw [assoc (familiesIso R hp t ht).hom, assoc (Q.map (formalFamilies I hp g)),
    along_square g _ _ _ _ (replacement_square g hp t), ← assoc (familiesIso R hp t ht).hom,
    familiesIso_replace R hp t ht, familiesIso_replace S hp t ht, along_unit, resolutionMap_cochains]
  rfl

end Families

/-- Paper: Complete II.3.8.4.1, p. 211. The formal generic map at each
precision is induced by the sheafification map on the integral models. -/
theorem along_generic (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ) :
    (red r).map (along g (genericMap g)) = formalGeneric hp g r := by
  obtain ⟨I, hi, t, ht⟩ := ArcResolution.exists_injective.{u} p.val
  apply (cancel_epi ((red r).map (familiesIso R hp t ht).hom)).mp
  erw [← Functor.map_comp, along_generic_families, Functor.map_comp, formalGeneric_families hp t ht g r]
  rfl

end Masullo.Foundations.PrismaticSite.NearbyAssembly.FormalSections
