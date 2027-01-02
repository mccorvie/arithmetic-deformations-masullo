module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperPuncturedCochains_Cover
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_BigSmall
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# From global rigidity to punctured completed Čech cochains

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. This algebraic comparison uses reduction
on the whole model as its input. The closed and open fibres may be given by any pullback
squares over the base ring. Only the supported comparison and rigidity of already complete
rings are used termwise. The fixed torsion cochain convention places ordinary finite
coefficient cohomology in degrees one higher.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ProperPunctured
open CategoryTheory Limits HomologicalComplex Opposite AlgebraicGeometry
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Generic ArcSupport LiftConstants
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns
universe u

open Support

variable (p m : ℕ) {R : CommRingCat.{u}} {X Y Z : Scheme.{u}}
  {D : SimplexCategory ⥤ CommRingCat.{u}}
  (a : (Functor.const SimplexCategory).obj (op X) ⟶ spectra D)
  {f : X ⟶ Spec R}
  {s : Z ⟶ X} {z : Z ⟶ Spec ((Sharp.modFunctor p).obj R)}
  {j : Y ⟶ X} {y : Y ⟶ Spec ((away p).obj R)}

private theorem reduction_epi (S : CommRingCat.{u}) : Epi ((reduction p).app S) := by
  constructor
  intro T g h e
  exact CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (congrArg CommRingCat.Hom.hom e))

private theorem away_loc (S : CommRingCat.{u}) :
    @IsLocalization.Away S _ (p : S) ((away p).obj S) _ ((toAway p).app S).hom.toAlgebra := by
  change @IsLocalization.Away S _ (p : S) (Localization.Away (p : S)) _
    (algebraMap S (Localization.Away (p : S))).toAlgebra
  rw [toAlgebra_algebraMap]
  infer_instance

/-- Localization at p commutes with base change. -/
theorem away_pushout {S : CommRingCat.{u}} (r : R ⟶ S) :
    IsPushout ((toAway p).app R) r ((away p).map r) ((toAway p).app S) :=
  ArcCechBase.away p _ _ _ _ ((toAway p).naturality r).symm (away_loc p R) (away_loc p S)

/-- Global reduction gives reduction on totals by descent on the two models. -/
theorem reduction_total [NeZero m] (ha : Cover a)
    (hs : IsPullback s z f (Spec.map ((reduction p).app R)))
    (h : QuasiIso ((sections m).map s.op)) :
    QuasiIso (totalRestriction (Functor.whiskerLeft D (reduction p)) (etale m)) := by
  have hb := fibre_cover a (reduction p) ha hs (reduction_epi p R) (ArcCechBase.mod_pushout p)
  have hmodel := descent m ha.nerve ha.covers
  have hfibre := descent m hb.nerve hb.covers
  apply (quasiIso_iff_comp_left (totalAugmentation (cechAug a (sections m))) _).mp
  rw [fibre_square a (reduction p) m hs (reduction_epi p R) (ArcCechBase.mod_pushout p)]
  exact quasiIso_comp _ _ (hφ := h) (hφ' := hfibre)

/-- Alternating Čech total of étale cochains on the punctured completed rings. -/
@[expose] def completedTotal (D : SimplexCategory ⥤ CommRingCat.{u}) :
    CochainComplex AddCommGrpCat.{u+1} ℕ :=
  (totalCochains _).obj ((D ⋙ completion p) ⋙ away p ⋙ etale m)

/-- The cochain map first restricts to the algebraic generic charts, then along
R[1/p] → (R completed at p)[1/p] on every level. -/
@[expose] def restrictGeneric (hj : IsPullback j y f (Spec.map ((toAway p).app R))) :
    (sections m).obj (op Y) ⟶ completedTotal p m D :=
  totalAugmentation (cechAug (fibreAug a (toAway p) hj (ArcSupport.epi p R)
    (away_pushout p)) (sections m)) ≫
    totalRestriction (Functor.whiskerLeft D (unit p)) (away p ⋙ etale m)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Given global rigidity, the actual map
from algebraic generic cochains to the punctured completed total is a quasi-isomorphism. -/
theorem generic_quasi [NeZero m] (ha : Cover a)
    (hs : IsPullback s z f (Spec.map ((reduction p).app R)))
    (hj : IsPullback j y f (Spec.map ((toAway p).app R)))
    (h : QuasiIso ((sections m).map s.op)) :
    QuasiIso (restrictGeneric p m a hj) := by
  have hb := fibre_cover a (toAway p) ha hj (ArcSupport.epi p R) (away_pushout p)
  have hfibre := descent m hb.nerve hb.covers
  have hcomplete := punctured p m D (reduction_total p m a ha hs h)
  unfold restrictGeneric
  exact (quasiIso_iff_comp_right _ (totalRestriction (Functor.whiskerLeft D (unit p))
    (away p ⋙ etale m))).mpr hfibre

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The comparison for any finite affine open
cover of a proper model with coefficients of prime power order. -/
theorem proper_quasi [Fact p.Prime] (k : ℕ) [IsProper f]
    (U : Scheme.OpenCover.{u} X) [Finite U.I₀] [∀ i, IsAffine (U.X i)]
    (hs : IsPullback s z f (Spec.map ((reduction p).app R)))
    (hj : IsPullback j y f (Spec.map ((toAway p).app R)))
    (h : QuasiIso ((sections (p ^ k)).map s.op)) :
    QuasiIso (restrictGeneric p (p ^ k) (chartAug U f) hj) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact generic_quasi p _ _ (chartCover U f) hs hj h

section Small
open CategoryTheory.Abelian
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard
universe w
variable [Fact p.Prime] (k : ℕ) {A : CommRingCat.{0}} {V G S : Scheme.{0}}
  {b : V ⟶ Spec A} [IsProper b] (U : Scheme.OpenCover.{0} V) [Finite U.I₀]
  [∀ i, IsAffine (U.X i)]
  {c : S ⟶ V} {d : S ⟶ Spec ((Sharp.modFunctor p).obj A)}
  {i : G ⟶ V} {l : G ⟶ Spec ((away p).obj A)}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Ordinary small étale cohomology of the
generic fibre maps isomorphically to the shifted cohomology of the total by restriction. -/
def etaleComparison (hs : IsPullback c d b (Spec.map ((reduction p).app A)))
    (hj : IsPullback i l b (Spec.map ((toAway p).app A)))
    (h : QuasiIso ((sections (p ^ k)).map c.op))
    [HasExt.{w} (Sheaf G.smallEtaleTopology AddCommGrpCat.{1})] (n : ℕ) :
    Sheaf.H.{w} ((constantSheaf G.smallEtaleTopology AddCommGrpCat.{1}).obj
      (AddCommGrpCat.of (ULift.{1} (ZMod (p ^ k))))) n ≃+
      (completedTotal p (p ^ k) (chartRings U)).homology (n + 1) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have := proper_quasi p k U hs hj h
  let e := asIso (homologyMap (restrictGeneric p (p ^ k) (chartAug U b) hj) (n+1))
  exact (bigSmallEquiv.{w} (p ^ k) integers G n).symm.trans e.addCommGroupIsoToAddEquiv

/-- The small-site comparison sends the class of a big-site cocycle to its actual
restriction in the punctured completed total. -/
theorem etaleComparison_apply (hs : IsPullback c d b (Spec.map ((reduction p).app A)))
    (hj : IsPullback i l b (Spec.map ((toAway p).app A)))
    (h : QuasiIso ((sections (p ^ k)).map c.op))
    [HasExt.{w} (Sheaf G.smallEtaleTopology AddCommGrpCat.{1})] (n : ℕ)
    (x : ((sections (p ^ k)).obj (op G)).homology (n + 1)) :
    etaleComparison p k U hs hj h n (bigSmallEquiv.{w} (p ^ k) integers G n x) =
      homologyMap (restrictGeneric p (p ^ k) (chartAug U b) hj) (n + 1) x := by
  let e := bigSmallEquiv.{w} (p ^ k) integers G n
  exact congrArg (homologyMap (restrictGeneric p (p ^ k) (chartAug U b) hj) (n + 1))
    (e.symm_apply_apply x)

/-- The torsion cochain model has no extra class in degree zero. -/
theorem total_zero (hs : IsPullback c d b (Spec.map ((reduction p).app A)))
    (hj : IsPullback i l b (Spec.map ((toAway p).app A)))
    (h : QuasiIso ((sections (p ^ k)).map c.op)) :
    IsZero ((completedTotal p (p ^ k) (chartRings U)).homology 0) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have := proper_quasi p k U hs hj h
  exact (bigTorsion_zero (p ^ k) integers G).of_iso
    (asIso (homologyMap (restrictGeneric p (p ^ k) (chartAug U b) hj) 0)).symm

end Small
end Masullo.Complete.BettiLattices.FormalGluing.ProperPunctured
