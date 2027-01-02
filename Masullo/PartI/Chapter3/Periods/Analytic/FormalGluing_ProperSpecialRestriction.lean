module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Class
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_Model
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstantSheafVanishingTransport
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_EtalePullback
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.StrictlyHenselianFibreSections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ProperBaseChangeTheoremUnconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedSectionsRestrictionOfExt
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionInverseImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.TorsionConstantSheaf
import StacksFrontier.RingTheory.Valuation.StrictlyHenselian
import StacksFrontier.RingTheory.Henselian.Quotient

/-!
# Étale restriction from the proper integral model to its reduction modulo p

Paper: Complete I.3.5.3.2–3, pp. 103–104. This auxiliary comparison concerns the
integral model. Proper base change [SP, Tag 095T] identifies the cohomology of
both models with that of their common geometric closed fibre. The proof uses
the residue field of the quotient, with no nilpotence hypothesis on the kernel
of its residue map.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
open IntegralEtale ProperBetaBMS57

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasDerivedCategory.standard
  isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

section Fibre

private theorem closedRestriction {R : Type} [CommRing R] [StrictlyHenselianLocalRing R]
    {K : Type} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Spec (.of R))
    (hx : x (default : Spec (.of K)) = IsLocalRing.closedPoint R)
    {X Y : Scheme.{0}} (s : X ⟶ Spec (.of R)) [IsProper s]
    {i : Y ⟶ X} {t : Y ⟶ Spec (.of K)} (sq : IsPullback i t s x)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) (q : ℕ) :
    IsBijectiveOnExt (etaleAbelianInverseImage.{0,0} i) (smallEtaleConstantInt X) F q := by
  refine (isBijectiveOnExt_congr (smallEtalePullbackAbIsoInverseImage i) _ _ q).mp ?_
  refine isBijectiveOnExt_of_isIso_smallEtaleDerivedGlobalSectionsRestriction_single i F ?_ q
  exact isIso_smallEtaleDerivedGlobalSectionsRestriction_of_cohomologyCommutesWithBaseChange
    x hx s i t (cohomologyCommutesWithBaseChange_of_isProper s) sq
    ((DerivedCategory.singleFunctor _ 0).obj F) 0 inferInstance
    (Stacks.Torsion.torsionCohomologyProperty_singleFunctor _ F hF)

private theorem cancelRestriction {X Y Z : Scheme.{0}} (i : Y ⟶ X) (j : Z ⟶ Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) (q : ℕ)
    (hj : IsBijectiveOnExt (etaleAbelianInverseImage.{0,0} j) (smallEtaleConstantInt Y)
      ((etaleAbelianInverseImage.{0,0} i).obj F) q)
    (hc : IsBijectiveOnExt (etaleAbelianInverseImage.{0,0} (j ≫ i)) (smallEtaleConstantInt X) F q) :
    IsBijectiveOnExt (etaleAbelianInverseImage.{0,0} i) (smallEtaleConstantInt X) F q := by
  refine (isBijectiveOnExt_comp_iff _ (etaleAbelianInverseImage.{0,0} j) _ _ q ?_).mp
    ((isBijectiveOnExt_congr (etaleAbelianInverseImageCompIso.{0,0} j i) _ _ q).mp hc)
  exact (isBijectiveOnExt_congr_obj _
    ((etaleAbelianInverseImageConstantIso.{0,0} i).app (AddCommGrpCat.of (ULift.{1} ℤ)))
    (Iso.refl _) q).mpr hj

end Fibre

section Quotient
open IsLocalRing

private theorem residueClosed {R S : Type} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [IsAlgClosed (ResidueField R)]
    (f : R →+* S) [IsLocalHom f] (hf : Function.Surjective f) :
    IsAlgClosed (ResidueField S) := by
  refine IsAlgClosed.of_ringEquiv (ResidueField R) _
    (RingEquiv.ofBijective (ResidueField.map f) ⟨(ResidueField.map f).injective, ?_⟩)
  intro y
  obtain ⟨s, rfl⟩ := residue_surjective y
  obtain ⟨r, rfl⟩ := hf s
  exact ⟨residue R r, ResidueField.map_residue f r⟩

private theorem quotientRestriction {R : Type} [CommRing R] [StrictlyHenselianLocalRing R]
    [IsAlgClosed (ResidueField R)] (I : Ideal R) (hI : I ≠ ⊤)
    {X : Scheme.{0}} (s : X ⟶ Spec (.of R)) [IsProper s]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) (q : ℕ) :
    IsBijectiveOnExt (etaleAbelianInverseImage.{0,0}
      (pullback.fst s (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))))
      (smallEtaleConstantInt X) F q := by
  have : HenselianLocalRing (R ⧸ I) := Stacks.Henselian.henselianLocalRing_quotient hI
  have : IsLocalHom (Ideal.Quotient.mk I) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsAlgClosed (ResidueField (R ⧸ I)) :=
    residueClosed (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : StrictlyHenselianLocalRing (R ⧸ I) := { }
  let a := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let x := Spec.map (CommRingCat.ofHom (residue (R ⧸ I)))
  have hx : x (default : Spec (.of (ResidueField (R ⧸ I)))) = closedPoint (R ⧸ I) := by
    rw [Subsingleton.elim (default : Spec (.of (ResidueField (R ⧸ I))))
      (closedPoint (ResidueField (R ⧸ I)))]
    exact comap_closedPoint (residue (R ⧸ I))
  have ha : a (closedPoint (R ⧸ I)) = closedPoint R := comap_closedPoint (Ideal.Quotient.mk I)
  have sq := IsPullback.of_hasPullback (pullback.snd s a) x
  refine cancelRestriction (pullback.fst s a) (pullback.fst (pullback.snd s a) x) F q ?_ ?_
  · exact closedRestriction x hx (pullback.snd s a) sq _
      (torsionSheafProperty_etaleAbelianInverseImage.{0,0} _ F hF) q
  · exact closedRestriction (x ≫ a) (by rw [Scheme.Hom.comp_apply, hx, ha]) s
      (sq.paste_horiz (IsPullback.of_hasPullback s a)) F hF q

end Quotient

section Model

open scoped NormedField Valued
attribute [local instance 2000] NormedField.toValued
attribute [local instance] HasExt.standard

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
    {Z : Scheme.{0}} (g : Z ⟶ Spec (CommRingCat.of (Localization.Away (N : ℤ)))) [IsProper g]

local notation "Oₚ" => 𝒪[ℂ_[p.val]]
local notation "modP" => Spec.map (CommRingCat.ofHom
  (Ideal.Quotient.mk (Ideal.span {(p.val : Oₚ)})))
local notation "ι" => pullback.fst (ProperBetaBMS57.structureMap d g) modP
local notation "X₀" => Limits.pullback (ProperBetaBMS57.structureMap d g) modP
local notation "X" => Limits.pullback g (ProperBetaBMS57.base d)

private theorem modelRestriction (k q : ℕ) :
    IsBijectiveOnExt (etaleAbelianInverseImage.{0,0} ι) (smallEtaleConstantInt X)
      ((constantSheaf (X).smallEtaleTopology AddCommGrpCat.{1}).obj (coefficients p k)) q := by
  have : StrictlyHenselianLocalRing Oₚ :=
    strictlyHenselianLocalRing_of_isIntegrallyClosed Oₚ ℂ_[p.val]
  have : IsAlgClosed (IsLocalRing.ResidueField Oₚ) :=
    IsLocalRing.isAlgClosed_residueField_of_isIntegrallyClosed Oₚ ℂ_[p.val]
  have hI : Ideal.span {(p.val : Oₚ)} ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp d.nonunit.out
  have : NeZero (p.val ^ k) := ⟨pow_ne_zero _ p.property.ne_zero⟩
  have ht : IsAddTorsion (coefficients p k) :=
    isAddTorsion_of_finite (G := ULift.{1} (ZMod (p.val ^ k)))
  exact quotientRestriction _ hI (ProperBetaBMS57.structureMap d g) _
    (Stacks.Torsion.torsionSheafProperty_constantSheaf_of_isAddTorsion _ _ ht) q

/-- Paper: Complete I.3.5.3.2, p. 103. Restriction from the proper integral model to
its base change modulo `p` is bijective for the constant sheaf `ℤ/pᵏ` in every degree.
The target coefficient sheaf here is the inverse image, as in the affine comparison. -/
theorem properSpecialRestriction_bijective (k q : ℕ) :
    Function.Bijective (etaleCohomologyRestrictionMap.{0,0,1} ι
      ((constantSheaf (X).smallEtaleTopology AddCommGrpCat.{1}).obj (coefficients p k)) q) :=
  (etaleCohomologyRestrictionMap_bijective_iff_isBijectiveOnExt.{0,0,1} ι _ q).mpr
    (modelRestriction d g k q)

universe w

private theorem bijectiveMapIso {Y : Scheme.{0}}
    [HasExt.{w} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{1})]
    {F G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{1}} (e : F ≅ G) (q : ℕ) :
    Function.Bijective (Sheaf.H.map.{w} e.hom q) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨Sheaf.H.map.{w} e.inv q, ?_, ?_⟩
  · intro x
    rw [← Sheaf.H.map_comp_apply, e.hom_inv_id, Sheaf.H.map_id_apply]
  · intro y
    rw [← Sheaf.H.map_comp_apply, e.inv_hom_id, Sheaf.H.map_id_apply]

/-- Paper: Complete I.3.5.3.2, pp. 103–104. The pullback with constant coefficients on
both models is bijective in every degree. The Ext universe can be either the one used
for affine rigidity or the one used for the finite levels of integral cohomology. -/
theorem properSpecial_constantPullback_bijective
    [HasExt.{w} (Sheaf (X).smallEtaleTopology AddCommGrpCat.{1})]
    [HasExt.{w} (Sheaf (X₀).smallEtaleTopology AddCommGrpCat.{1})] (k q : ℕ) :
    Function.Bijective (constantPullback.{w} ι (coefficients p k) q) := by
  have h := (etaleCohomologyRestrictionMap_bijective_iff_isBijectiveOnExt.{0,0,w} ι _ q).mpr
    (modelRestriction d g k q)
  exact (bijectiveMapIso.{w}
    ((etaleAbelianInverseImageConstantIso.{0,0} ι).app (coefficients p k)) q).comp h

/-- Paper: Complete I.3.5.3.2, pp. 103–104. Bijectivity for the pullback used on the
actual finite levels of integral étale cohomology. -/
theorem properSpecial_finiteEtaleMap_bijective (k q : ℕ) :
    Function.Bijective ((finiteEtaleMap ι q).app (coefficients p k)) := by
  have he : ⇑((finiteEtaleMap ι q).app (coefficients p k)) =
      ⇑(constantPullback.{2} ι (coefficients p k) q) :=
    funext (KummerCircle.finiteEtaleMap_eq_constantPullback ι q (coefficients p k))
  rw [he]
  exact properSpecial_constantPullback_bijective.{2} d g k q

end Model

end Masullo.Complete.BettiLattices.FormalGluing
