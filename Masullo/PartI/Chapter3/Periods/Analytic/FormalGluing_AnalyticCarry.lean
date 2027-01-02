module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_GluedAgreement
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_SpecFunctions
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ShiftedResolution
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaAnalyticBMS57Leg_FiniteMap
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_EtalePullback

/-!
# Analytification of the classes of big étale cycles

Paper: Complete Theorem I.3.5.3.2 and Proposition I.3.5.3.3, pp. 103–104.
Transpose the locally glued comparison, then compute both endpoints of the
carried extension. Only the maps on agreeing charts use scheme morphisms
from spectra of analytic functions.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCarry

open CategoryTheory Limits Abelian Opposite TauCeti
open AlgebraicGeometry (Scheme Spec)
open Stacks.ConstantSheaf Stacks.EtaleCohomology
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite
open ProperBeta ShiftedResolution

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard
attribute [local instance] inverseLimits inverseColimits inverseAdditive

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "BigÉt" => (Scheme.etaleTopology : GrothendieckTopology (Scheme : Type 1))
local notation "BigSh" => Sheaf BigÉt Ab₁
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : Ab₁)
local notation "Zmod(" m ")" => (AddCommGrpCat.of (ULift (ZMod m)) : Ab₁)

section Cover

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of K)} (D : SchemeCover s) [Geometry D]

local notation "J" => X.smallEtaleTopology
local notation "W" => AnalyticEtale.topology D.space
local notation "U" => Scheme.Etale.mk (𝟙 X)
local notation "V₀" => AnalyticEtale.base (locallyNoetherian D)
local notation "v₀" => AnalyticEtale.baseIsTerminal (locallyNoetherian D)
local notation "L" => Functor.sheafPullback (anEtale D) Ab₁ J W
local notation "adj" => Functor.sheafAdjunctionContinuous (anEtale D) Ab₁ J W
local notation "F" => specFunctionsPullback D.space
local notation "G" => Functor.op (specFunctions D.space)
local notation "E(" V ")" => Functor.obj (sheafSections W Ab₁) (op V)

/-- Paper: Complete I.3.5.3.2, p. 103. The adjoint of the glued comparison
for the unit of analytic sheafification. -/
def comparison : restrictSmall X ⋙ L ⟶ F where
  app P := ((adj).homEquiv _ _).symm ⟨GluedAgreement.unitComparison D P.obj⟩
  naturality P Q f := by
    apply ((adj).homEquiv _ _).injective
    refine ((adj).homEquiv_naturality_left _ _).trans ?_
    refine Eq.trans ?_ ((adj).homEquiv_naturality_right _ _).symm
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Sheaf.hom_ext (GluedAgreement.unitComparison_natural D f.hom).symm

/-- The transpose evaluates to the prescribed transformation on presheaves. -/
theorem comparison_apply (P : BigSh) :
    ((adj).homEquiv _ _ ((comparison D).app P)).hom =
      GluedAgreement.unitComparison D P.obj := by
  exact congrArg (fun f => f.hom) (Equiv.apply_symm_apply ((adj).homEquiv
    ((restrictSmall X).obj P) ((F).obj P)) ⟨GluedAgreement.unitComparison D P.obj⟩)

/-- Paper: Complete I.3.5.3.2, p. 103. Evaluate on the identity étale scheme
and restrict along the canonical analytic arrow. -/
def onSections (V : AnalyticEtale D.space) : atScheme (op X) ⟶ F ⋙ E(V) where
  app P := (GluedAgreement.unitComparison D P.obj).app (op U) ≫
    ((F).obj P).obj.map (GluedAgreement.toIdentity D V).op
  naturality P Q f := by
    have h := NatTrans.congr_app (GluedAgreement.unitComparison_natural D f.hom).symm (op U)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) (((F).map f).hom.naturality (GluedAgreement.toIdentity D V).op).symm

/-- The section transformation, including its restriction to the terminal analytic object. -/
theorem onSections_apply (V : AnalyticEtale D.space) (P : BigSh) :
    (onSections D V).app P = (GluedAgreement.unitComparison D P.obj).app (op U) ≫
      ((F).obj P).obj.map (GluedAgreement.toIdentity D V).op := by rfl

/-- Restricting the global comparison to any analytic object gives the
same transformation as evaluating there directly. -/
theorem onSections_restrict (P : BigSh) {V T : AnalyticEtale D.space} (b : T ⟶ V) :
    (onSections D V).app P ≫ ((F).obj P).obj.map b.op = (onSections D T).app P := by
  have ht : IsTerminal ((anEtale D).obj U) :=
    (etaleSiteTerminalIsTerminal X).isTerminalObj (anEtale D) _
  rw [onSections_apply, onSections_apply]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (((F).obj P).obj.map_comp _ _).symm.trans ?_
  exact congrArg (fun f => ((F).obj P).obj.map (Quiver.Hom.op f))
    (ht.hom_ext (b ≫ GluedAgreement.toIdentity D V) (GluedAgreement.toIdentity D T))

/-- On agreeing charts the only operations are restriction and sheafification. -/
theorem onSections_agrees (V : AnalyticEtale D.space) (P : BigSh)
    (f : (specFunctions D.space).obj V ⟶ X) (h : Agrees D V.π f) :
    (onSections D V).app P =
      P.obj.map f.op ≫ (toSheafify W (G ⋙ P.obj)).app (op V) :=
  GluedAgreement.unitComparison_identity D V f h

local notation "ι" => constantIso J W (anEtale D) (etaleSiteTerminalIsTerminal X) v₀

/-- The map from an analytic constant sheaf specified by a map to global sections. -/
@[expose] def global (P : BigSh) (A : Ab₁) (a : A ⟶ P.obj.obj (op X)) :
    (constantSheaf W Ab₁).obj A ⟶ (F).obj P :=
  ((constantSheafAdj W Ab₁ v₀).homEquiv _ _).symm (a ≫ (onSections D V₀).app P)

section
private theorem transpose_section (P : BigSh) (A : Ab₁) (a : A ⟶ P.obj.obj (op X))
    (b : (constantSheaf W Ab₁).obj A ⟶ (F).obj P)
    (h : (ι).hom.app A ≫ b = (L).map (fromConstant X P A a) ≫ (comparison D).app P) :
    constantSheafSection W _ A ((anEtale D).obj U) ≫ b.hom.app (op ((anEtale D).obj U)) =
      a ≫ (GluedAgreement.unitComparison D P.obj).app (op U) := by
  have e := congrArg ((adj).homEquiv _ _) h
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left] at e
  refine (congrArg (· ≫ _) (constantIso_section J W (anEtale D)
    (etaleSiteTerminalIsTerminal X) v₀ A).symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun f => constantSheafSection J _ A U ≫ f.hom.app (op U)) e).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (fromConstant_section P A a U)).trans ?_
  change (a ≫ P.obj.map (𝟙 X).op) ≫ _ = _
  rw [op_id, P.obj.map_id, Category.comp_id, comparison_apply]
  rfl
end

/-- The inverse image of a map from a constant sheaf is computed by the glued
map on sections, with the canonical identification at the source. -/
theorem comparison_fromConstant (P : BigSh) (A : Ab₁) (a : A ⟶ P.obj.obj (op X)) :
    (ι).inv.app A ≫ (L).map (fromConstant X P A a) ≫ (comparison D).app P =
      global D P A a := by
  apply ((constantSheafAdj W Ab₁ v₀).homEquiv _ _).injective
  unfold global
  rw [Equiv.apply_symm_apply, constantSheafAdj_homEquiv_apply_eq,
    constantSheafSection_comp _ _ _ _ (GluedAgreement.toIdentity D V₀),
    transpose_section D P A a _ (Iso.hom_inv_id_app_assoc _ _ _)]
  exact Category.assoc _ _ _

section
private theorem constant_comparison (A : Ab₁) (H : Sheaf W Ab₁)
    (τ : (Functor.const _).obj A ⟶ H.obj) :
    GluedAgreement.comparison D (P := (Functor.const _).obj A) («F» := H) τ =
      Functor.whiskerLeft (anEtale D).op τ := by
  symm
  refine GluedAgreement.comparison_unique D (P := (Functor.const _).obj A) («F» := H) τ
    (Functor.whiskerLeft (anEtale D).op τ) fun T V i _ _ => ?_
  exact (τ.naturality i.op).symm

private theorem onSections_unit (A : Ab₁) (V : AnalyticEtale D.space) :
    constantSheafSection BigÉt _ A X ≫
        (onSections D V).app ((constantSheaf BigÉt Ab₁).obj A) =
      constantSheafSection BigÉt _ A ((specFunctions D.space).obj V) ≫
        (toSheafify W (G ⋙ ((constantSheaf BigÉt Ab₁).obj A).obj)).app (op V) := by
  let P := (constantSheaf BigÉt Ab₁).obj A
  let H := (F).obj P
  let u := toSheafify BigÉt ((Functor.const _).obj A)
  let τ := toSheafify W (G ⋙ P.obj)
  let σ : (Functor.const _).obj A ⟶ H.obj := Functor.whiskerLeft G u ≫ τ
  have e := (GluedAgreement.comparison_pre D («F» := H) (P := P.obj) τ u).trans
    (constant_comparison D A H σ)
  have hl := GluedAgreement.unitComparison_lift D (P := P.obj) («F» := H) τ
  have hid := sheafifyLift_unique W τ H.property (𝟙 _) (Category.comp_id _)
  erw [← hid, Functor.whiskerLeft_id, Category.comp_id] at hl
  rw [← hl] at e
  erw [onSections_apply, ← Category.assoc]
  refine (congrArg (· ≫ _) (NatTrans.congr_app e (op U))).trans ?_
  exact (σ.naturality (GluedAgreement.toIdentity D V).op).symm.trans (Category.id_comp _)
end

variable [(specFunctions D.space).IsCocontinuous (AnalyticEtale.topology D.space)
  Scheme.etaleTopology]

/-- The unit section of the big constant sheaf gives exactly the constant
identification for the spectrum-of-functions functor. -/
theorem global_unit (A : Ab₁) :
    global D ((constantSheaf BigÉt Ab₁).obj A) A (constantSheafSection BigÉt _ A X) =
      (specFunctionsConstant D.space).hom.app A := by
  apply ((constantSheafAdj W Ab₁ v₀).homEquiv _ _).injective
  unfold global
  rw [Equiv.apply_symm_apply, constantSheafAdj_homEquiv_apply_eq,
    specFunctionsConstant_section, onSections_unit]

variable (m : ℕ) [NeZero m]

/-- Canonical map from the coefficient group to the first cohomology sheaf
over any scheme, via the fixed big-site isomorphism. -/
@[expose] def unitSection (T : Scheme.{0}) : Zmod(m) ⟶ ((big m).homology 1).obj.obj (op T) :=
  constantSheafSection BigÉt _ Zmod(m) T ≫ (bigFirst m).inv.hom.app (op T)

instance unitSection_iso (T : Scheme.{0}) :
    IsIso (fromConstant T ((big m).homology 1) Zmod(m) (unitSection m T)) := by
  have := fromConstant_constant (X := T) Zmod(m)
  unfold unitSection
  erw [← fromConstant_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ this ((restrictSmall T).mapIso (bigFirst m)).isIso_inv

/-- Action of the comparison on the coefficient endpoint of the extension. -/
theorem comparison_coefficient :
    (L).map (inv (fromConstant X ((big m).homology 1) Zmod(m) (unitSection m X))) ≫
        (ι).hom.app Zmod(m) =
      (comparison D).app ((big m).homology 1) ≫
        (F).map (bigFirst m).hom ≫ (specFunctionsConstant D.space).inv.app Zmod(m) := by
  have hu := (comparison_fromConstant D _ _ (constantSheafSection BigÉt Ab₁ Zmod(m) X)).trans
    (global_unit D Zmod(m))
  have h := (comparison D).naturality (bigFirst m).hom
  rw [Functor.comp_map] at h
  erw [Functor.map_inv, IsIso.inv_comp_eq,
    ← Category.assoc ((comparison D).app _), ← h, ← Category.assoc, ← Category.assoc,
    ← Functor.map_comp, fromConstant_comp]
  have e : unitSection m X ≫ (bigFirst m).hom.hom.app (op X) =
      constantSheafSection BigÉt _ Zmod(m) X := by
    unfold unitSection
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) (congrArg (fun f => f.hom.app (op X))
      (bigFirst m).inv_hom_id)).trans (Category.comp_id _)
  erw [e, Category.assoc, ← cancel_epi ((ι).inv.app Zmod(m)), Iso.inv_hom_id_app]
  refine Eq.symm ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) hu).trans (Iso.hom_inv_id_app _ _)

section
private theorem multiples {A B : Ab₁} (f : A ⟶ B) (z : A) :
    (AddCommGrpCat.uliftZMultiplesAddEquiv A).symm z ≫ f =
      (AddCommGrpCat.uliftZMultiplesAddEquiv B).symm (f z) := by
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv B).injective
  rw [AddEquiv.apply_symm_apply]
  have h := (AddCommGrpCat.uliftZMultiplesAddEquiv A).apply_symm_apply z
  rw [AddCommGrpCat.uliftZMultiplesAddEquiv_apply] at h ⊢
  exact congrArg f h
end

/-- The analytic map from the constant integers classified by the image of a cycle. -/
@[expose] def cycle (P : BigSh) (z : P.obj.obj (op X)) :
    (constantSheaf W Ab₁).obj ℤ₁ ⟶ (F).obj P :=
  ((constantSheafAdj W Ab₁ v₀).homEquiv _ _).symm
    ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm ((onSections D V₀).app P z))

/-- Evaluate the analytic cycle on the canonical section over any object.
In particular, the local chart formula computes the restriction of the same
cycle used in the global extension class. -/
theorem cycle_section (P : BigSh) (z : P.obj.obj (op X)) (V : AnalyticEtale D.space) :
    constantSheafSection W _ ℤ₁ V ≫ (cycle D P z).hom.app (op V) =
      (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm z ≫ (onSections D V).app P := by
  let b := (v₀).from V
  refine (constantSheafSection_comp W _ _ _ b).trans ?_
  rw [← constantSheafAdj_homEquiv_apply_eq W _ v₀, cycle, Equiv.apply_symm_apply]
  refine (congrArg (· ≫ _) (multiples ((onSections D V₀).app P) z).symm).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (onSections_restrict D P b))

/-- The section endpoint of the extension, including the unit at the terminal object. -/
theorem comparison_cycle (P : BigSh) (z : P.obj.obj (op X)) :
    (ι).inv.app ℤ₁ ≫ (L).map (fromConstant X P ℤ₁
      ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm z)) ≫ (comparison D).app P =
      cycle D P z := by
  rw [comparison_fromConstant]
  exact congrArg _ (multiples _ _)

/-- The site comparison is the operation of carrying an extension along inverse image. -/
theorem algToAn_carry (n : ℕ) (A : Ab₁) (x : Sheaf.H.{2} ((constantSheaf J Ab₁).obj A) n) :
    (algToAn D n).app A x =
      carry.{2,2} L x ((ι).inv.app ℤ₁) ((ι).hom.app A) := by
  rw [algToAn_def D n (etaleSiteTerminalIsTerminal X)]
  exact (siteMap_apply J W (anEtale D) (etaleSiteTerminalIsTerminal X) v₀ n A x).trans
    (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm

/-- Paper: Complete I.3.5.3.2, p. 103. The image of a section class under the
actual comparison, with the coefficient map given by the first cohomology
isomorphism followed by the inverse of the constant identification. -/
theorem algToAn_cycle (n : ℕ) (z : ((big m).cycles (n + 1)).obj.obj (op X)) :
    (algToAn D n).app Zmod(m) (carry.{2,2} (restrictSmall X)
      (shiftClass (big_onlyFirst m) n)
      (fromConstant X ((big m).cycles (n + 1)) ℤ₁
        ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm z))
      (inv (fromConstant X ((big m).homology 1) Zmod(m) (unitSection m X)))) =
      carry.{2,2} F (shiftClass (big_onlyFirst m) n)
        (cycle D ((big m).cycles (n + 1)) z)
        ((F).map (bigFirst m).hom ≫ (specFunctionsConstant D.space).inv.app Zmod(m)) := by
  have := Masullo.ADIV.Interpolation.NearbyCycles.Descent.Big.enough.{0}
  erw [algToAn_carry]
  exact carry_natural.{2,2,2} (restrictSmall X) L F (comparison D)
    (shiftClass (big_onlyFirst m) n) _ _ _ _ _ _
    (comparison_cycle D _ z) (comparison_coefficient D m)

end Cover

section Field

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.extension
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {X : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of c.C)} (D : SchemeCover s)

section
private def fieldCover : SchemeCover (𝟙 (Spec (CommRingCat.of c.C))) where
  I := Unit
  U _ := {
    A := c.C
    j := 𝟙 _
    base_eq := (Category.id_comp _).trans (AlgebraicGeometry.Spec.map_id _).symm
    P := (Presentation.exists_of_finiteType c.C c.C
      (Huber.IsTateRing.exists_isPseudoUniformizer (A := c.C)).choose_spec).choose }
  cover x := ⟨(), x, rfl⟩

private def toGround : D.space ⟶ (ground c.C).space := by
  let Q := fieldCover c
  let i : Q.I := ()
  have hi := Q.atlas.incl_open i
  let e : Q.space.obj ⟶ Q.space.obj := 𝟙 _
  have h : Set.range e.base ⊆ Set.range (Q.atlas.incl i).base := by
    intro x _
    obtain ⟨j, hj⟩ := Q.atlas.cover x
    have he : j = i := @Subsingleton.elim Unit _ j i
    exact he ▸ hj
  let r : Q.space ⟶ (Q.U i).P.affine :=
    ObjectProperty.homMk (@PreAdicSpace.IsOpenImmersion.lift _ _ _ (Q.atlas.incl i) hi e h)
  exact D.map Q s (Category.comp_id s) ≫ r ≫ (Q.U i).P.projection
end

/-- The cover supplies the structural map needed for cocontinuity, by
analytifying its map to the one-chart presentation of the ground field. -/
theorem cover_cocontinuous :
    (specFunctions D.space).IsCocontinuous (AnalyticEtale.topology D.space) BigÉt :=
  specFunctions_cocontinuous c (locallyNoetherian D) (toGround c D)

/-- The characteristic-zero base supplies the local étale description of
analytification, without a choice of period pair. -/
theorem cover_geometry : Geometry D := by
  refine geometry_of_standard (standardCharts (p := p.val) ?_) D
  rw [Huber.isPseudoUniformizer_iff_norm_lt_one, ← map_natCast (algebraMap ℚ_[p.val] c.C),
    norm_algebraMap']
  exact ⟨(map_ne_zero _).mpr (Nat.cast_ne_zero.mpr p.property.ne_zero), Padic.norm_p_lt_one⟩

attribute [local instance] cover_geometry cover_cocontinuous

/-- Paper: Complete I.3.5.3.2, p. 103. The specified component for every prime
power over the given field, including exponent zero. -/
theorem algToAn_primePower (k n : ℕ)
    (z : ((big (p.val ^ k)).cycles (n + 1)).obj.obj (op X)) :
    (algToAn D n).app (IntegralEtale.coefficients p k)
      (carry.{2,2} (restrictSmall X) (shiftClass (big_onlyFirst (p.val ^ k)) n)
        (fromConstant X ((big (p.val ^ k)).cycles (n + 1)) ℤ₁
          ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm z))
        (@inv _ _ _ _ _ (unitSection_iso (p.val ^ k) X))) =
      carry.{2,2} (specFunctionsPullback D.space) (shiftClass (big_onlyFirst (p.val ^ k)) n)
        (cycle D ((big (p.val ^ k)).cycles (n + 1)) z)
        ((specFunctionsPullback D.space).map (bigFirst (p.val ^ k)).hom ≫
          (specFunctionsConstant D.space).inv.app (IntegralEtale.coefficients p k)) :=
  algToAn_cycle D (p.val ^ k) n z

end Field

section Algebraic

variable (m : ℕ) [NeZero m] {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℕ)

private theorem unitSection_restrict :
    unitSection m Y ≫ ((big m).homology 1).obj.map f.op = unitSection m X :=
  (constantSheafSection_comp BigÉt _ Zmod(m) (bigFirst m).inv f).symm

/-- The actual algebraic pullback on a section class, before analytifying. -/
theorem finiteEtaleMap_sectionClass (z : ((big m).cycles (n + 1)).obj.obj (op Y)) :
    (IntegralEtale.finiteEtaleMap f n).app Zmod(m)
      (sectionClass.{2} (unitSection m) n Y (big_onlyFirst m) z) =
      sectionClass.{2} (unitSection m) n X (big_onlyFirst m)
        (((big m).cycles (n + 1)).obj.map f.op z) :=
  (KummerCircle.finiteEtaleMap_eq_constantPullback f n _ _).trans
    (sectionClass_natural.{2} (unitSection m) n (big_onlyFirst m) f (unitSection_restrict m f) z)

section
private local instance pull_additive : (etaleAbelianInverseImage.{0,0} f).Additive :=
  etaleAbelianInverseImage_additive.{0,0} _

private local instance pull_limits : PreservesFiniteLimits (etaleAbelianInverseImage.{0,0} f) :=
  etaleAbelianInverseImage_preservesFiniteLimits.{0,0} _

private theorem finite_carry (B : Ab₁) (x : Sheaf.H.{2} ((constantSheaf
    Y.smallEtaleTopology Ab₁).obj B) n) :
    (IntegralEtale.finiteEtaleMap f n).app B x =
      carry.{2,2} (etaleAbelianInverseImage.{0,0} f) x
        ((etaleAbelianInverseImageConstantIso.{0,0} f).inv.app ℤ₁)
        ((etaleAbelianInverseImageConstantIso.{0,0} f).hom.app B) :=
  (KummerCircle.finiteEtaleMap_eq_constantPullback f n _ _).trans rfl

private theorem finiteEtaleMap_cycle (z : ((big m).cycles (n + 1)).obj.obj (op Y)) :
    (IntegralEtale.finiteEtaleMap f n).app Zmod(m) (carry.{2,2} (restrictSmall Y)
      (shiftClass (big_onlyFirst m) n)
      (fromConstant Y ((big m).cycles (n + 1)) ℤ₁
        ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm z))
      (inv (fromConstant Y ((big m).homology 1) Zmod(m) (unitSection m Y)))) =
    carry.{2,2} (restrictSmall X) (shiftClass (big_onlyFirst m) n)
      (fromConstant X ((big m).cycles (n + 1)) ℤ₁
        ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm
          (((big m).cycles (n + 1)).obj.map f.op z)))
      (inv (fromConstant X ((big m).homology 1) Zmod(m) (unitSection m X))) := by
  have := Masullo.ADIV.Interpolation.NearbyCycles.Descent.Big.enough.{0}
  refine (finite_carry f n _ _).trans ?_
  refine carry_natural.{2,2,2} (restrictSmall Y) (etaleAbelianInverseImage.{0,0} f)
    (restrictSmall X) (restrictChange f) (shiftClass (big_onlyFirst m) n) _ _ _ _ _ _ ?_ ?_
  · refine (congrArg (_ ≫ ·) (restrictChange_fromConstant f _ _ _)).trans ?_
    refine (Iso.inv_hom_id_app_assoc _ _ _).trans ?_
    exact congrArg _ (multiples _ _)
  · have h := restrictChange_fromConstant f ((big m).homology 1) Zmod(m) (unitSection m Y)
    rw [unitSection_restrict] at h
    rw [Functor.map_inv, IsIso.inv_comp_eq, ← Category.assoc, h, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
end

end Algebraic

section Finite
open AOmega.InvertMu ProperBetaBMS57
open AlgebraicGeometry (Smooth)
open scoped NormedField Valued
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.extension

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
  {Z : Scheme.{0}} (g : Z ⟶ Spec (CommRingCat.of (Localization.Away (N : ℤ))))

local notation "X₀" => IntegralEtale.padicFiber p g
local notation "X" => Limits.pullback (structureMap d g) (sp (Subring.subtype 𝒪[ℂ_[p.val]]))

/-- The specialization to the period model factors through the algebraic
fibre isomorphism and the specified component of the analytic comparison. -/
theorem finiteMap_sectionClass (u : Smooth g) (k n : ℕ)
    (z : ((big (p.val ^ k)).cycles (n + 1)).obj.obj (op X₀)) :
    finiteMap d g u k n
        (sectionClass.{2} (unitSection (p.val ^ k)) n X₀ (big_onlyFirst (p.val ^ k)) z) =
      (algToAn (ModelCover.genericCover (model d g u)) n).app (IntegralEtale.coefficients p k)
        (sectionClass.{2} (unitSection (p.val ^ k)) n X (big_onlyFirst (p.val ^ k))
          (((big (p.val ^ k)).cycles (n + 1)).obj.map (fibreIso d g).hom.op z)) := by
  erw [finiteMap, ConcreteCategory.comp_apply, algToAnEtale_app]
  exact congrArg
    ((algToAn (ModelCover.genericCover (model d g u)) n).app (IntegralEtale.coefficients p k))
    (finiteEtaleMap_sectionClass (p.val ^ k) (fibreIso d g).hom n z)

/-- Paper: Complete I.3.5.3.2, pp. 103–104. Analytify the cycle restricted
along the fibre isomorphism. This computes the given finite map at every level. -/
theorem finiteMap_cycle (u : Smooth g) (k n : ℕ)
    (z : ((big (p.val ^ k)).cycles (n + 1)).obj.obj (op X₀)) :
    have : (specFunctions (SchemeCover.space (ModelCover.genericCover (model d g u)))).IsCocontinuous
        (AnalyticEtale.topology (SchemeCover.space (ModelCover.genericCover (model d g u)))) BigÉt :=
      cover_cocontinuous (cyclo d) (ModelCover.genericCover (model d g u))
    finiteMap d g u k n (carry.{2,2} (restrictSmall X₀)
      (shiftClass (big_onlyFirst (p.val ^ k)) n)
      (fromConstant X₀ ((big (p.val ^ k)).cycles (n + 1)) ℤ₁
        ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm z))
      (@inv _ _ _ _ _ (unitSection_iso (p.val ^ k) X₀))) =
      carry.{2,2} (specFunctionsPullback (SchemeCover.space (ModelCover.genericCover (model d g u))))
        (shiftClass (big_onlyFirst (p.val ^ k)) n)
        (cycle (ModelCover.genericCover (model d g u)) ((big (p.val ^ k)).cycles (n + 1))
          (((big (p.val ^ k)).cycles (n + 1)).obj.map (fibreIso d g).hom.op z))
        ((specFunctionsPullback (SchemeCover.space (ModelCover.genericCover (model d g u)))).map
          (bigFirst (p.val ^ k)).hom ≫
          (specFunctionsConstant (SchemeCover.space (ModelCover.genericCover (model d g u)))).inv.app
            (IntegralEtale.coefficients p k)) := by
  let D := ModelCover.genericCover (model d g u)
  let Y := SchemeCover.space D
  have : (specFunctions Y).IsCocontinuous (AnalyticEtale.topology Y) BigÉt :=
    cover_cocontinuous (cyclo d) D
  erw [finiteMap, ConcreteCategory.comp_apply, algToAnEtale_app]
  refine (congrArg ((algToAn D n).app (IntegralEtale.coefficients p k))
    (finiteEtaleMap_cycle (p.val ^ k) (fibreIso d g).hom n z)).trans ?_
  exact algToAn_cycle D (p.val ^ k) n _

end Finite

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCarry
