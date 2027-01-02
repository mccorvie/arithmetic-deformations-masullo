module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixedComparison_Modules

/-!
# Inversion of the generator on a Laurent chart modulo prime powers

Complete, Theorem II.3.8.4.1 and Equation (II.3.8.4.3), p. 211 (`2:thm:p-etale`,
lines 17487–17504).

The Laurent rings of a chart are localizations of the pushouts at the whole Frobenius orbit of the
generator `e`. Their alternating cochains form an object of the derived category of the perfect
prism. We prove that the localization map from the affine complex of the pushouts becomes an
inversion of `e` after derived reduction modulo every `p ^ r`, including the torsion term of the
reduction. The proof passes through the rings in which only `e` is inverted, and compares them with
the Laurent rings only after reduction. The localization map commutes with the semilinear Frobenius
maps, and on underlying groups it is `affineLocalization`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open CategoryTheory CategoryTheory.Limits SemilinearBaseChange FiniteFixed ElementInversion
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
    {T : PerfectTarget p N B'} {D : MarkedDiagram N V p} (L : LaurentChart T D)

local notation "φT" => PerfectTarget.frobenius T
local notation "Rng" => forget₂ (CommAlgCat B') CommRingCat
local notation "Grp" => forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat
local notation "Mdl" => forget₂ (CommAlgCat B') (AlgCat B') ⋙ forget₂ (AlgCat B') (ModuleCat B')
local notation "Fgt" => forget₂ (ModuleCat B') AddCommGrpCat
local notation:max "res" r:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars r)

section Localization

/-- The localization maps at `e` alone, as a map of cosimplicial rings. -/
@[expose] def awayLocalization : L.charts ⋙ Rng ⟶ L.away where
  app a := CommRingCat.ofHom (algebraMap (L.charts.obj a)
    (Localization.Away (algebraMap B' (L.charts.obj a) T.e)))
  naturality _ _ θ := CommRingCat.hom_ext (RingHom.ext fun x => (L.awayMap_apply θ x).symm)

/-- The localization at the Frobenius orbit factors through the localization at `e`. -/
theorem awayLocalization_comparison : L.awayLocalization ≫ L.comparison = L.localization :=
  NatTrans.ext (funext fun a => CommRingCat.hom_ext (RingHom.ext fun x =>
    L.awayToLaurent_apply a x))

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The affine complex of the Laurent rings, as an
object of the derived category of the perfect prism. -/
@[expose] def laurentComplex : DerivedCategory (ModuleCat.{u} B') :=
  affineComplex (underAlgebras L.localization)

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The localization map from the affine complex of
the pushouts to the affine complex of the Laurent rings. -/
@[expose] def toLaurentComplex : affineComplex L.charts ⟶ L.laurentComplex :=
  DerivedCategory.Q.map (cochainsMap (Functor.whiskerRight (toUnder L.localization) Mdl))

private def toAway : affineComplex L.charts ⟶ affineComplex (underAlgebras L.awayLocalization) :=
  DerivedCategory.Q.map (cochainsMap (Functor.whiskerRight (toUnder L.awayLocalization) Mdl))

private def awayToLaurentComplex :
    affineComplex (underAlgebras L.awayLocalization) ⟶ L.laurentComplex :=
  DerivedCategory.Q.map (cochainsMap (Functor.whiskerRight
    (underMap L.awayLocalization L.localization L.comparison L.awayLocalization_comparison) Mdl))

private theorem toAway_comp : L.toAway ≫ L.awayToLaurentComplex = L.toLaurentComplex := by
  have h : cochainsMap (Functor.whiskerRight (toUnder L.awayLocalization) Mdl) ≫
      cochainsMap (Functor.whiskerRight (underMap L.awayLocalization L.localization L.comparison
        L.awayLocalization_comparison) Mdl) =
      cochainsMap (Functor.whiskerRight (toUnder L.localization) Mdl) := by
    apply alternatingCochains_hom_ext
    intro n x
    have h₁ := cochainsMap_cochain (Functor.whiskerRight (toUnder L.awayLocalization) Mdl) n x
    have h₂ := cochainsMap_cochain (Functor.whiskerRight (underMap L.awayLocalization
      L.localization L.comparison L.awayLocalization_comparison) Mdl) n
        ((Functor.whiskerRight (toUnder L.awayLocalization) Mdl).app ⦋n⦌ x)
    have h₃ := cochainsMap_cochain (Functor.whiskerRight (toUnder L.localization) Mdl) n x
    exact (congrArg ((cochainsMap (Functor.whiskerRight (underMap L.awayLocalization
      L.localization L.comparison L.awayLocalization_comparison) Mdl)).f _) h₁).trans
        (h₂.trans ((congrArg (cochain _ n) (L.awayToLaurent_apply ⦋n⦌ x)).trans h₃.symm))
  exact (DerivedCategory.Q.map_comp _ _).symm.trans (congrArg DerivedCategory.Q.map h)

private theorem toAway_isInversion : IsInversion T.e L.toAway :=
  isInversion_of_terms _ (cochainsMap_localized _ _ fun n =>
    toUnder_localized L.awayLocalization T.e (fun a => by
      have h : (L.awayLocalization.app a).hom.toAlgebra =
          (inferInstance : Algebra (L.charts.obj a)
            (Localization.Away (algebraMap B' (L.charts.obj a) T.e))) :=
        Algebra.algebra_ext _ _ fun _ => rfl
      rw [h]
      exact (inferInstance : IsLocalization.Away (algebraMap B' (L.charts.obj a) T.e)
        (Localization.Away (algebraMap B' (L.charts.obj a) T.e)))) ⦋n⦌)

private theorem isIso_awayToLaurent (r : ℕ) :
    IsIso ((FiniteFixed.derivedReduction (p.val ^ r)).map L.awayToLaurentComplex) :=
  isIso_reduction_of_groups (p.val ^ r) _ (underGroups L.awayLocalization).hom
    (underGroups L.localization).hom inferInstance inferInstance
    (Functor.whiskerRight L.comparison Grp) (fun _ _ => rfl) (L.comparison_quasiIso_modPow r)

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. After derived reduction modulo `p ^ r` the
localization of the affine complex at the whole Frobenius orbit of `e` is its localization at `e`.
This holds for the two-term reduction, without regularity of `p` on the pushouts. -/
theorem toLaurentComplex_isInversion (r : ℕ) :
    IsInversion T.e ((FiniteFixed.derivedReduction (p.val ^ r)).map L.toLaurentComplex) := by
  have := L.isIso_awayToLaurent r
  rw [← L.toAway_comp, Functor.map_comp]
  exact (L.toAway_isInversion.reduce (p.val ^ r)).comp_isIso _

end Localization

section Frobenius

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The Frobenius of the Laurent rings, as a
semilinear cosimplicial map. -/
@[expose] def laurentCosimplicialFrobenius (hD : D.IsCechAlexander) :
    underAlgebras L.localization ⋙ Mdl ⟶
      (underAlgebras L.localization ⋙ Mdl) ⋙ ModuleCat.restrictScalars φT :=
  underSemilinear φT L.localization (L.ringFrobenius hD) L.stage_frobenius_algebraMap L.frob
    (L.ringFrobenius_localization hD)

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The semilinear Frobenius of the affine complex of
the Laurent rings. -/
@[expose] def laurentSemilinearFrobenius (hD : D.IsCechAlexander) :
    L.laurentComplex ⟶ (res φT).obj L.laurentComplex :=
  derivedMap φT (semilinearCochains φT (L.laurentCosimplicialFrobenius hD))

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The localization map commutes with the semilinear
Frobenius maps of the pushouts and of the Laurent rings. -/
theorem toLaurentComplex_frobenius (hD : D.IsCechAlexander) :
    L.affineFrobenius hD ≫ (res φT).map L.toLaurentComplex =
      L.toLaurentComplex ≫ L.laurentSemilinearFrobenius hD :=
  semilinear_square φT (L.cosimplicialFrobenius hD) (L.laurentCosimplicialFrobenius hD) _
    fun a x => (L.frob_loc a x).symm

end Frobenius

section Groups

/-- The underlying complex of the affine complex of the Laurent rings is the complex in the
definition of the fixed points. -/
@[expose] def laurentGroups :
    (Fgt).mapDerivedCategory.obj L.laurentComplex ≅ DerivedCategory.Q.obj L.laurentAbCochains :=
  @asIso _ _ _ _ (derivedGroupMap (underGroups L.localization).hom)
    (derivedGroupMap_isIso _ inferInstance)

/-- On underlying groups the localization map is `affineLocalization`. -/
theorem toLaurentComplex_groups :
    (Fgt).mapDerivedCategory.map L.toLaurentComplex ≫ L.laurentGroups.hom = L.affineLocalization :=
  derivedGroupMap_comp _ _ _ fun _ _ => rfl

/-- On underlying groups the semilinear Frobenius is the one in the definition of the fixed
points. -/
theorem laurentGroups_frobenius (hD : D.IsCechAlexander) :
    underlying φT (L.laurentSemilinearFrobenius hD) ≫ L.laurentGroups.hom =
      L.laurentGroups.hom ≫ DerivedCategory.Q.map L.laurentAbFrobenius :=
  (Category.assoc _ _ _).trans (derivedGroupMap_square (L.laurentCosimplicialFrobenius hD)
    (underGroups L.localization).hom (Functor.whiskerRight L.frob Grp) fun _ _ => rfl)

/-- Paper: Complete Equation (II.3.8.4.3), p. 211. The underlying complex of the derived reduction
of the affine complex of the Laurent rings is the cone in the definition of the fixed points. -/
@[expose] def laurentReductionGroups (r : ℕ) :
    (Fgt).mapDerivedCategory.obj
        ((FiniteFixed.derivedReduction (p.val ^ r)).obj L.laurentComplex) ≅
      DerivedCategory.Q.obj ((reduction (p.val ^ r)).obj L.laurentAbCochains) :=
  (mapReduction Fgt (p.val ^ r)).symm.app L.laurentComplex ≪≫
    (FiniteFixed.derivedReduction (p.val ^ r)).mapIso L.laurentGroups ≪≫
      (derivedReductionIso (p.val ^ r)).app L.laurentAbCochains

/-- The identification of derived reductions takes the semilinear Frobenius to the action in the
definition of the fixed points. -/
theorem laurentReductionGroups_frobenius (hD : D.IsCechAlexander) (r : ℕ) :
    underlying φT (reducedSemilinear φT (p.val ^ r) (L.laurentSemilinearFrobenius hD)) ≫
        (L.laurentReductionGroups r).hom =
      (L.laurentReductionGroups r).hom ≫
        DerivedCategory.Q.map ((reduction (p.val ^ r)).map L.laurentAbFrobenius) := by
  have h₁ := underlying_reducedSemilinear φT (p.val ^ r) (L.laurentSemilinearFrobenius hD)
  have h₂ := congrArg (FiniteFixed.derivedReduction (p.val ^ r)).map (L.laurentGroups_frobenius hD)
  have h₃ := (derivedReductionIso (p.val ^ r)).hom.naturality L.laurentAbFrobenius
  rw [← cancel_epi ((mapReduction Fgt (p.val ^ r)).hom.app L.laurentComplex)]
  simp only [Functor.map_comp, Functor.comp_map] at h₂ h₃
  simp only [laurentReductionGroups, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc]
  rw [reassoc_of% h₁, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc, reassoc_of% h₂, h₃]

end Groups

end Masullo.ADIV.PrimeComparison.LaurentChart
