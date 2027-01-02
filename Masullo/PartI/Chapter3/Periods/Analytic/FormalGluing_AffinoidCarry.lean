module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Affinoid
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_SpecFunctions
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ShiftedResolution
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_Restrict
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

/-!
# The affinoid comparison on classes of big étale cycles

Paper: Complete I.3.5.3.2–3, pp. 103–104. A section over the spectrum of the
affinoid ring gives a class on the joined site. Its two restrictions compute
the comparison on the same extension class with the same coefficients.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AffinoidCarry
open CategoryTheory Limits Abelian Opposite Stacks.ConstantSheaf
open AlgebraicGeometry (Scheme Spec Etale)
open TauCeti TauCeti.AdicSpace TauCeti.Huber
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open ShiftedResolution

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard KummerCircle.sheaves_enoughInjectives
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "BigÉt" => (Scheme.etaleTopology : GrothendieckTopology (Scheme : Type 1))
local notation "Sh" => Sheaf BigÉt Ab₁
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : Ab₁)

section Sites
variable {C B S : Type 1} [Category.{0} C] [Category.{0} B] [Category.{0} S]
  (a : C ⥤ S) (b : B ⥤ S)

/-- The common value functor uses the given morphism on each cross arrow. -/
@[expose] def joined : Bridge a b ⥤ S where
  obj
    | .first x => a.obj x
    | .second y => b.obj y
  map {x y} := match x, y with
    | .first _, .first _ => fun f => a.map f
    | .first _, .second _ => fun f => f
    | .second _, .first _ => fun f => f.elim
    | .second _, .second _ => fun f => b.map f
  map_id := by
    rintro (x | y)
    · exact a.map_id x
    · exact b.map_id y
  map_comp := by
    rintro (_ | _) (_ | _) (_ | _) f g
    · exact a.map_comp f g
    · rfl
    · exact g.elim
    · rfl
    · exact f.elim
    · exact f.elim
    · exact g.elim
    · exact b.map_comp f g

end Sites

private theorem small_cover (X : Scheme.{0}) :
    (Scheme.Etale.forget X ⋙ Over.forget X).IsCocontinuous X.smallEtaleTopology BigÉt := by
  have h : MorphismProperty.IsMultiplicative (@Etale.{0}) := inferInstance
  have : MorphismProperty.IsStableUnderComposition (@Etale.{0}) := h.toIsStableUnderComposition
  have := Scheme.locallyCoverDense_of_le (P := @Etale.{0}) (Q := @Etale.{0}) X le_rfl
  have : (Scheme.Etale.forget X).IsCocontinuous X.smallEtaleTopology
      (Scheme.etaleTopology.over X) := by
    change (Scheme.Etale.forget X).IsCocontinuous
      ((Scheme.Etale.forget X).restrictedTopology (Scheme.etaleTopology.over X)) _
    infer_instance
  exact isCocontinuous_comp _ _ _ (Scheme.etaleTopology.over X)

section Affinoid
variable (D : Test) [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ}
local notation "X" => Spec (CommRingCat.of D.R)
local notation "An" => AnalyticEtale.topology D.space

/-- Cover lifting on the joined site is tested in the component of the target. -/
theorem joined_cocontinuous [(specFunctions D.space).IsCocontinuous An BigÉt]
    (hp : IsPseudoUniformizer (p : D.R)) :
    (joined (functionSpace D) (Scheme.Etale.forget X) ⋙ Over.forget X).IsCocontinuous
      (affinoidSite D hp) BigÉt where
  cover_lift := by
    rintro (U | U) R hR
    · have h : (functionSpace D ⋙ Over.forget X).IsCocontinuous An BigÉt := by
        rw [← specFunctions_affinoid]
        infer_instance
      exact h.cover_lift (U := U) hR
    · exact (small_cover X).cover_lift (U := U) hR

open Masullo.Foundations.PrismaticSite
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.extension

/-- The joined site of a chart over the given field lifts big étale covers. -/
theorem joined_over {q : Nat.Primes} [Fact q.val.Prime] (c : Cyclo q)
    (u : D.space ⟶ (ground c.C).space) (hp : IsPseudoUniformizer (p : D.R)) :
    (joined (functionSpace D) (Scheme.Etale.forget X) ⋙ Over.forget X).IsCocontinuous
      (affinoidSite D hp) BigÉt := by
  have := specFunctions_cocontinuous c (test_noetherian D) u
  exact joined_cocontinuous D hp

end Affinoid

section Sections
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  {X : Scheme.{0}} (G : C ⥤ Over X)

local notation "π" => (G ⋙ Over.forget X)
local notation "F" => Functor.sheafPullbackCocontinuous π Ab₁ J BigÉt

/-- Restrict a section along the structure maps before sheafification. -/
@[expose] def presheafSection (Z : Sh) {A : Ab₁} (z : A ⟶ Z.obj.obj (op X)) :
    (Functor.const Cᵒᵖ).obj A ⟶ (π).op ⋙ Z.obj where
  app U := z ≫ Z.obj.map (G.obj U.unop).hom.op
  naturality U V f := by
    change 𝟙 A ≫ _ = _ ≫ Z.obj.map (G.map f.unop).left.op
    rw [Category.id_comp, Category.assoc, ← Functor.map_comp, ← op_comp, Over.w]

/-- The section on the site given by restriction to each object followed by sheafification. -/
@[expose] def sectionMap (Z : Sh) {A : Ab₁} (z : A ⟶ Z.obj.obj (op X)) :
    (constantSheaf J Ab₁).obj A ⟶ (F).obj Z :=
  (presheafToSheaf J Ab₁).map (presheafSection G Z z)

/-- Formula on canonical sections. -/
theorem sectionMap_section (Z : Sh) {A : Ab₁} (z : A ⟶ Z.obj.obj (op X)) (U : C) :
    constantSheafSection J Ab₁ A U ≫ (sectionMap J G Z z).hom.app (op U) =
      (z ≫ Z.obj.map (G.obj U).hom.op) ≫
        (toSheafify J ((π).op ⋙ Z.obj)).app (op U) :=
  NatTrans.congr_app (toSheafify_naturality J (presheafSection G Z z)).symm (op U)

private theorem unit_iso (u : C ⥤ Scheme.{0}) [u.IsCocontinuous J BigÉt]
    (P : Scheme.{0}ᵒᵖ ⥤ Ab₁) :
    IsIso ((presheafToSheaf J Ab₁).map (Functor.whiskerLeft u.op (toSheafify BigÉt P))) := by
  let e : (Functor.whiskeringLeft Cᵒᵖ _ Ab₁).obj u.op ⋙ presheafToSheaf J Ab₁ ≅
      presheafToSheaf BigÉt Ab₁ ⋙ u.sheafPullbackCocontinuous Ab₁ J BigÉt :=
    Adjunction.leftAdjointUniq
      (((u.op.ranAdjunction Ab₁).comp (sheafificationAdjunction J Ab₁)).ofNatIsoRight
        (u.sheafPushforwardCocontinuousCompSheafToPresheafIso Ab₁ J BigÉt).symm)
      ((sheafificationAdjunction BigÉt Ab₁).comp
        (u.sheafAdjunctionPullbackCocontinuous Ab₁ J BigÉt))
  exact (NatIso.isIso_map_iff e ((sheafificationAdjunction BigÉt Ab₁).unit.app P)).mpr
    (inferInstanceAs (IsIso ((u.sheafPullbackCocontinuous Ab₁ J BigÉt).map
      ((presheafToSheaf BigÉt Ab₁).map ((sheafificationAdjunction BigÉt Ab₁).unit.app P)))))

variable [hc : (G ⋙ Over.forget X).IsCocontinuous J BigÉt]

private def coeff (A : Ab₁) :
    (constantSheaf J Ab₁).obj A ≅ (F).obj ((constantSheaf BigÉt Ab₁).obj A) :=
  @asIso _ _ _ _ _ (@unit_iso C _ J π hc ((Functor.const _).obj A))

private theorem coeff_section (A : Ab₁) (U : C) :
    constantSheafSection J Ab₁ A U ≫ (coeff J G A).hom.hom.app (op U) =
      constantSheafSection BigÉt Ab₁ A ((π).obj U) ≫
        (toSheafify J ((π).op ⋙ ((constantSheaf BigÉt Ab₁).obj A).obj)).app (op U) :=
  NatTrans.congr_app (toSheafify_naturality J (Functor.whiskerLeft (π).op
    (toSheafify BigÉt ((Functor.const _).obj A)))).symm (op U)

private local instance pullAdditive : (F).Additive :=
  (F).additive_of_preserves_binary_products

variable {B : Type 1} [Category.{0} B] (K : GrothendieckTopology B)
  (i : B ⥤ C) [i.IsContinuous K J] [i.IsCocontinuous K J]

local notation "L" => siteRestrict K J i
local notation "d" => constantRestrict K J i

private def comparePull :
    (i ⋙ π).sheafPullbackCocontinuous Ab₁ K BigÉt ≅ F ⋙ L :=
  Functor.isoWhiskerLeft (sheafToPresheaf BigÉt Ab₁ ⋙
    (Functor.whiskeringLeft _ _ Ab₁).obj (π).op)
    (i.pushforwardContinuousSheafificationCompatibility Ab₁ K J)

private theorem comparePull_unit (Z : Sh) (U : B) :
    (toSheafify K ((i ⋙ π).op ⋙ Z.obj)).app (op U) ≫
      ((comparePull J G K i).hom.app Z).hom.app (op U) =
    (toSheafify J ((π).op ⋙ Z.obj)).app (op (i.obj U)) :=
  NatTrans.congr_app (i.toSheafify_pullbackSheafificationCompatibility Ab₁ K J
    ((π).op ⋙ Z.obj)) (op U)

private theorem paste {A B D E R T : Ab₁} (x : A ⟶ B) (y : B ⟶ D) (z : D ⟶ T)
    (u : B ⟶ E) (v : E ⟶ T) (p : A ⟶ D) (q : A ⟶ R) (f : R ⟶ E) (g : R ⟶ T)
    (h₁ : x ≫ y = p) (h₂ : p ≫ z = q ≫ g) (h₃ : x ≫ u = q ≫ f) (h₄ : f ≫ v = g) :
    x ≫ y ≫ z = x ≫ u ≫ v := by
  rw [← Category.assoc, h₁, h₂, ← Category.assoc x, h₃, Category.assoc, h₄]

private theorem section_restrict (Z : Sh) {A : Ab₁} (z : A ⟶ Z.obj.obj (op X)) :
    (d).hom.app A ≫ (L).map (sectionMap J G Z z) =
      sectionMap K (i ⋙ G) Z z ≫ (comparePull J G K i).hom.app Z := by
  refine KummerCircle.constantSheaf_hom_ext K _ _ fun U ↦ ?_
  exact paste _ _ _ _ _ _ _ _ _ (constantRestrict_section K J i A U)
    (sectionMap_section J G Z z (i.obj U)) (sectionMap_section K (i ⋙ G) Z z U)
    (comparePull_unit J G K i Z U)

private theorem coeff_restrict (A : Ab₁)
    (c : (constantSheaf K Ab₁).obj A ≅
      ((i ⋙ π).sheafPullbackCocontinuous Ab₁ K BigÉt).obj ((constantSheaf BigÉt Ab₁).obj A))
    (h : ∀ U : B, constantSheafSection K Ab₁ A U ≫ c.hom.hom.app (op U) =
      constantSheafSection BigÉt Ab₁ A ((π).obj (i.obj U)) ≫
        (toSheafify K ((i ⋙ π).op ⋙ ((constantSheaf BigÉt Ab₁).obj A).obj)).app (op U)) :
    (d).hom.app A ≫ (L).map (coeff J G A).hom =
      c.hom ≫ (comparePull J G K i).hom.app ((constantSheaf BigÉt Ab₁).obj A) := by
  refine KummerCircle.constantSheaf_hom_ext K _ _ fun U ↦ ?_
  exact paste _ _ _ _ _ _ _ _ _ (constantRestrict_section K J i A U)
    (coeff_section J G A (i.obj U)) (h U)
    (comparePull_unit J G K i ((constantSheaf BigÉt Ab₁).obj A) U)

variable (P : Sh ⥤ Sheaf K Ab₁) [P.Additive] [PreservesFiniteLimits P]
  [PreservesFiniteColimits P]

private theorem restrict_carry (r : P ≅ F ⋙ L)
    {Z H : Sh} {n : ℕ} (e : Ext.{2} Z H n) (z : ℤ₁ ⟶ Z.obj.obj (op X))
    {A : Ab₁} (a : H ⟶ (constantSheaf BigÉt Ab₁).obj A)
    (s : (constantSheaf K Ab₁).obj ℤ₁ ⟶ P.obj Z)
    (c : (constantSheaf K Ab₁).obj A ≅ P.obj ((constantSheaf BigÉt Ab₁).obj A))
    (hs : (d).hom.app ℤ₁ ≫ (L).map (sectionMap J G Z z) = s ≫ r.hom.app Z)
    (ha : (d).hom.app A ≫ (L).map (coeff J G A).hom =
      c.hom ≫ r.hom.app ((constantSheaf BigÉt Ab₁).obj A)) :
    restrictH.{2} K J i n A (carry F e (sectionMap J G Z z)
      ((F).map a ≫ (coeff J G A).inv)) = carry P e s (P.map a ≫ c.inv) := by
  refine carry_natural F L P r.inv e _ _ s _ _ _ ?_ ?_
  · rw [← Category.assoc, hs, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  · have hh : (L).map (coeff J G A).inv ≫ (d).inv.app A =
        r.inv.app _ ≫ c.inv := by
      have he : (d).app A ≪≫ (L).mapIso (coeff J G A) = c ≪≫ r.app _ := Iso.ext ha
      exact congrArg Iso.inv he
    rw [Functor.map_comp, Category.assoc, hh, ← Category.assoc]
    exact (congrArg (· ≫ c.inv) (r.inv.naturality a)).trans (Category.assoc _ _ _)

end Sections

section Small
variable (X : Scheme.{0})
local notation "Et" => X.smallEtaleTopology
local notation "G" => Scheme.Etale.forget X

private def smallIso : restrictSmall X ≅
    (G ⋙ Over.forget X).sheafPullbackCocontinuous Ab₁ Et BigÉt :=
  NatIso.ofComponents (fun Z => sheafificationIso ((restrictSmall X).obj Z)) (by
    intro Z W f
    apply Sheaf.hom_ext
    exact toSheafify_naturality Et ((restrictSmall X).map f).hom)

private theorem small_section (Z : Sh) {A : Ab₁} (z : A ⟶ Z.obj.obj (op X)) :
    sectionMap Et G Z z = fromConstant X Z A z ≫ (smallIso X).hom.app Z := by
  refine KummerCircle.constantSheaf_hom_ext Et _ _ fun U ↦ ?_
  refine (sectionMap_section Et G Z z U).trans ?_
  exact (congrArg (· ≫ ((smallIso X).hom.app Z).hom.app (op U))
    (fromConstant_section Z A z U).symm).trans (Category.assoc _ _ _)

attribute [local instance] fromConstant_constant

/-- The big constant restricted to the small étale site, with its canonical section. -/
@[expose] def smallConstant (A : Ab₁) : (constantSheaf Et Ab₁).obj A ≅
    (restrictSmall X).obj ((constantSheaf BigÉt Ab₁).obj A) :=
  asIso (fromConstant X _ A (constantSheafSection BigÉt Ab₁ A X))

private theorem small_coeff (A : Ab₁) (U : X.Etale) :
    constantSheafSection Et Ab₁ A U ≫
      ((smallConstant X A ≪≫ (smallIso X).app _).hom).hom.app (op U) =
    constantSheafSection BigÉt Ab₁ A U.left ≫ (toSheafify Et
      ((G ⋙ Over.forget X).op ⋙ ((constantSheaf BigÉt Ab₁).obj A).obj)).app (op U) := by
  refine (Category.assoc _ ((smallConstant X A).hom.hom.app (op U))
    (((smallIso X).hom.app _).hom.app (op U))).symm.trans ?_
  exact congrArg (· ≫ _) ((fromConstant_section _ A (constantSheafSection BigÉt Ab₁ A X) U).trans
    (constantSheafSection_restrict BigÉt Ab₁ A U.hom))

end Small

section Comparison
variable (D : Test) [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ}
local notation "X" => Spec (CommRingCat.of D.R)
local notation "An" => AnalyticEtale.topology D.space
local notation "Et" => Scheme.smallEtaleTopology X
local notation "G" => joined (functionSpace D) (Scheme.Etale.forget X)
local notation "j₁" => Bridge.inFirst (functionSpace D) (Scheme.Etale.forget X)
local notation "j₂" => Bridge.inSecond (functionSpace D) (Scheme.Etale.forget X)
variable [hD : (specFunctions D.space).IsCocontinuous (AnalyticEtale.topology D.space)
  Scheme.etaleTopology]

/-- Paper: Complete I.3.5.3.2, p. 103. Comparison for any big extension
with a section at its source and a map to a constant at its target. -/
theorem affinoidMap_carry (hp : IsPseudoUniformizer (p : D.R))
    {Z H : Sh} {n : ℕ} (e : Ext.{2} Z H n) (z : ℤ₁ ⟶ Z.obj.obj (op X))
    {A : Ab₁} (a : H ⟶ (constantSheaf BigÉt Ab₁).obj A) :
    affinoidMap D hp n A (carry.{2,2} (restrictSmall X) e (fromConstant X Z ℤ₁ z)
      ((restrictSmall X).map a ≫ (smallConstant X A).inv)) =
    carry.{2,2} (specFunctionsPullback D.space) e (sectionMap An (functionSpace D) Z z)
      ((specFunctionsPullback D.space).map a ≫ (specFunctionsConstant D.space).inv.app A) := by
  have := joined_cocontinuous D hp
  let J := affinoidSite D hp
  let r := smallIso X ≪≫ comparePull J G Et j₂
  have h₂ := restrict_carry J G Et j₂ (restrictSmall X) r e z a (fromConstant X Z ℤ₁ z)
    (smallConstant X A) (by
      refine (section_restrict J G Et j₂ Z z).trans ?_
      exact (congrArg (· ≫ (comparePull J G Et j₂).hom.app Z)
        (small_section X Z z)).trans (Category.assoc _ _ _)) (by
      refine (coeff_restrict J G Et j₂ A (smallConstant X A ≪≫ (smallIso X).app _)
        (small_coeff X A)).trans ?_
      exact Category.assoc _ _ _)
  have h₁ := restrict_carry J G An j₁ (specFunctionsPullback D.space)
    (comparePull J G An j₁) e z a (sectionMap An (functionSpace D) Z z)
    ((specFunctionsConstant D.space).app A) (section_restrict J G An j₁ Z z)
    (coeff_restrict J G An j₁ A _ (specFunctionsConstant_section D.space A))
  exact (congrArg (affinoidMap D hp n A) h₂.symm).trans
    ((affinoidMap_restrict D hp n A _).trans h₁)

local notation "M(" m ")" => (AddCommGrpCat.of (ULift (ZMod m)) : Ab₁)
local notation "Z(" m "," n ")" => HomologicalComplex.cycles (big m) (n + 1)

/-- Paper: Complete I.3.5.3.2–3, pp. 103–104. On a cycle of the fixed
integral torsion model the affinoid comparison carries the shifted class
to the analytic shifted class with the prescribed coefficient identification.
The exponent can be zero. -/
theorem affinoidMap_shiftClass [Fact p.Prime] (hp : IsPseudoUniformizer (p : D.R))
    (k n : ℕ) (z : (Z(p ^ k,n)).obj.obj (op X)) :
    affinoidMap D hp n M(p ^ k)
      (carry.{2,2} (restrictSmall X) (shiftClass.{2} (big_onlyFirst (p ^ k)) n)
        (fromConstant X _ ℤ₁ ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm z))
        ((restrictSmall X).map (bigFirst (p ^ k)).hom ≫ (smallConstant X M(p ^ k)).inv)) =
    carry.{2,2} (specFunctionsPullback D.space) (shiftClass.{2} (big_onlyFirst (p ^ k)) n)
      (sectionMap An (functionSpace D) _ ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm z))
      ((specFunctionsPullback D.space).map (bigFirst (p ^ k)).hom ≫
        ((specFunctionsConstant D.space).symm.app M(p ^ k)).hom) :=
  affinoidMap_carry D hp (shiftClass.{2} (big_onlyFirst (p ^ k)) n)
    ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm z) (bigFirst (p ^ k)).hom

end Comparison

end Masullo.Complete.BettiLattices.FormalGluing.AffinoidCarry
