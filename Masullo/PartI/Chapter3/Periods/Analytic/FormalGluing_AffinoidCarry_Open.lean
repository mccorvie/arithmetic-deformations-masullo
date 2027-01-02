module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AffinoidCarry
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperAnalyticCech

/-!
# Evaluation of the fixed analytic resolution on an open

Paper: Complete I.3.5.3.2–3, pp. 103–104. We evaluate the same comparison
on all charts. The section used on an affinoid is the restriction of the
given cycle followed by the unit, transported to the ambient sheaf.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AffinoidCarry
open CategoryTheory Limits Abelian Opposite Stacks.ConstantSheaf HomologicalComplex
open AlgebraicGeometry (Scheme Spec)
open TauCeti TauCeti.AdicSpace TauCeti.Huber
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open ShiftedResolution

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard specFunctionsChart_continuous
  specFunctionsChart_cocontinuous
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "BigÉt" => (Scheme.etaleTopology : GrothendieckTopology (Scheme : Type 1))
local notation "Sh" => Sheaf BigÉt Ab₁
local notation "An(" Y ")" => AnalyticEtale.topology Y
local notation "M(" m ")" => (AddCommGrpCat.of (ULift (ZMod m)) : Ab₁)

section Evaluation
variable {Y : AdicSpace.{0}} (V : AnalyticEtale Y) {X : Scheme.{0}}

/-- Evaluation of analytic abelian sheaves on an étale object. -/
@[expose] def atAnalytic : Sheaf An(Y) Ab₁ ⥤ Ab₁ :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op V)

instance atAnalytic_additive : (atAnalytic V).Additive := ⟨by intros; rfl⟩

/-- Restrict along the map from the spectrum of functions, then sheafify. -/
@[expose] def unitAt (f : (specFunctions Y).obj V ⟶ X) :
    atScheme (op X) ⟶ specFunctionsPullback Y ⋙ atAnalytic V where
  app Z := Z.obj.map f.op ≫
    (toSheafify An(Y) ((specFunctions Y).op ⋙ Z.obj)).app (op V)
  naturality Z W a := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (a.hom.naturality f.op).symm).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (Z.obj.map f.op ≫ ·)
      (NatTrans.congr_app (toSheafify_naturality An(Y)
        (Functor.whiskerLeft (specFunctions Y).op a.hom)) (op V))).trans
          (Category.assoc _ _ _).symm)

/-- The ambient comparison, evaluated without resolving again on the chart. -/
@[expose] def evaluateComparison [(specFunctions Y).IsCocontinuous
    (AnalyticEtale.topology Y) Scheme.etaleTopology]
    (f : (specFunctions Y).obj V ⟶ X) (m : ℕ) [NeZero m]
    (J : InjectiveResolution (analyticConstant Y m)) :
    (ProperPunctured.sections m).obj (op X) ⟶
      (Support.sect (Support.shifted J.cocomplex)).obj (op V) :=
  onSections (specFunctionsPullback Y) m ((specFunctionsConstant Y).symm.app M(m))
    J (atAnalytic V) (unitAt V f)

end Evaluation

section Chart
variable {Y W : AdicSpace.{0}}

/-- Both descriptions give the same map into the restriction of the ambient sheaf. -/
theorem unitAt_chart (hY : Y.IsLocallyNoetherianAnalytic)
    (i : W ⟶ Y) [PreAdicSpace.IsOpenImmersion i.hom]
    (V : AnalyticEtale W) {X : Scheme.{0}}
    (f : (specFunctions W).obj V ⟶ X) (Z : Sh) :
    (unitAt V f).app Z ≫ ((specFunctionsRestrict i hY).hom.app Z).hom.app (op V) =
      (unitAt ((specFunctionsChart hY i).obj V) f).app Z :=
  (Category.assoc _ _ _).trans (congrArg (Z.obj.map f.op ≫ ·)
    (NatTrans.congr_app (specFunctionsRestrict_unit i hY Z) (op V)))

variable {D : Test}
local notation "X" => Spec (CommRingCat.of D.R)

/-- The section used by the affinoid carry formula becomes the ambient unit
on every analytic étale object over the chart. -/
theorem sectionMap_chart (hY : Y.IsLocallyNoetherianAnalytic)
    (j : D.space ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom]
    (V : AnalyticEtale D.space) (Z : Sh)
    {A : Ab₁} (z : A ⟶ Z.obj.obj (op X)) :
    constantSheafSection An(D.space) Ab₁ A V ≫
        (sectionMap An(D.space) (functionSpace D) Z z).hom.app (op V) ≫
          ((specFunctionsRestrict j hY).hom.app Z).hom.app (op V) =
      z ≫ (unitAt ((specFunctionsChart hY j).obj V) ((functionSpace D).obj V).hom).app Z := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (sectionMap_section An(D.space) (functionSpace D) Z z V)).trans ?_
  refine (congrArg (· ≫ _) (Category.assoc _ _ _)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (z ≫ ·)
    (unitAt_chart hY j V ((functionSpace D).obj V).hom Z))

end Chart

section Shift
variable (K : CochainComplex Ab₁ ℕ)

/-- Drop the initial zero differential. In degree one the comparison is
the canonical identification of the two kernels. -/
@[expose] def dropZero (h : K.d 0 1 = 0) (n : ℕ) :
    K.homology (n + 1) ≅ (CochainComplex.truncate.obj K).homology n := by
  let L := CochainComplex.truncate.obj K
  cases n with
  | zero =>
    exact (K.isoHomologyπ 0 1 (CochainComplex.prev_nat_succ 0) h).symm ≪≫
      ((K.cyclesIsKernel 1 2 (CochainComplex.next ℕ 1)).conePointUniqueUpToIso
        (L.cyclesIsKernel 0 1 (CochainComplex.next ℕ 0))) ≪≫ L.isoHomologyπ₀
  | succ n =>
    exact K.homologyIsoSc' (n+1) (n+2) (n+3) (CochainComplex.prev_nat_succ _)
      (CochainComplex.next ℕ _) ≪≫
      (L.homologyIsoSc' n (n+1) (n+2) (CochainComplex.prev_nat_succ _)
        (CochainComplex.next ℕ _)).symm

end Shift

section EvaluationOpen
variable {Y W : AdicSpace.{0}} {m : ℕ}
  (J : InjectiveResolution (analyticConstant Y m)) {V : AnalyticEtale Y}
local notation "S" => Support.sect (Support.shifted (InjectiveResolution.cocomplex J))

/-- Evaluation preserves the zero differential into degree one. -/
theorem initial_zero (U : AnalyticEtale Y) :
    ((S).obj (op U)).d 0 1 = 0 := by
  change (atAnalytic U).map ((Support.shifted J.cocomplex).d 0 1) = 0
  exact (atAnalytic U).map_zero _ _

/-- Read a class of the shifted ambient resolution on any presentation of
an open, using the slice equivalence for the unshifted resolution. -/
@[expose] def shiftedOpenEquiv (hY : Y.IsLocallyNoetherianAnalytic)
    (i : W ⟶ Y) [PreAdicSpace.IsOpenImmersion i.hom]
    (e : V ≅ ProperAnalytic.obj hY i) (n : ℕ) :
    ((S).obj (op V)).homology (n+1) ≃+ Sheaf.H.{2} (analyticConstant W m) n :=
  (dropZero _ (initial_zero J V) n).addCommGroupIsoToAddEquiv.trans
    (ProperAnalytic.sectionsEquiv (A := M(m)) J hY i e n)

variable [(specFunctions Y).IsCocontinuous (AnalyticEtale.topology Y) Scheme.etaleTopology]
  [NeZero m]

/-- Paper: Complete I.3.5.3.2–3, pp. 103–104. The map from the punctured
model to cohomology on a completed open via the fixed ambient comparison. -/
@[expose] def onOpen (hY : Y.IsLocallyNoetherianAnalytic)
    (i : W ⟶ Y) [PreAdicSpace.IsOpenImmersion i.hom]
    (e : V ≅ ProperAnalytic.obj hY i) {X : Scheme.{0}}
    (f : (specFunctions Y).obj V ⟶ X) (n : ℕ) :
    ((ProperPunctured.sections m).obj (op X)).homology (n+1) →+
      Sheaf.H.{2} (analyticConstant W m) n :=
  (shiftedOpenEquiv J hY i e n).toAddMonoidHom.comp
    (homologyMap (evaluateComparison V f m J) (n+1)).hom

/-- Changing the algebraic base of the section is precomposition with
restriction, already on complexes. -/
theorem evaluateComparison_restrict {X T : Scheme.{0}}
    (f : (specFunctions Y).obj V ⟶ X) (g : X ⟶ T) :
    (ProperPunctured.sections m).map g.op ≫ evaluateComparison V f m J =
      evaluateComparison V (f ≫ g) m J := by
  have h : restriction g.op ≫ unitAt V f = unitAt V (f ≫ g) := by
    refine NatTrans.ext (funext fun Z => ?_)
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (Z.obj.map_comp g.op f.op).symm)
  exact (onSections_restrict (specFunctionsPullback Y) m
    ((specFunctionsConstant Y).symm.app M(m)) J (atAnalytic V) g (unitAt V f)).trans
      (congrArg (onSections (specFunctionsPullback Y) m
        ((specFunctionsConstant Y).symm.app M(m)) J (atAnalytic V)) h)

end EvaluationOpen

section

private theorem pasteComparison {A B C E G H I : Ab₁}
    (z : A ⟶ B) (u : B ⟶ C) (v : C ⟶ B) (a : B ⟶ G) (b : G ⟶ H)
    (c : A ⟶ E) (d : E ⟶ I) (r : I ⟶ G)
    (h : u ≫ v = 𝟙 B) (e : c ≫ d ≫ r = z ≫ a) :
    z ≫ u ≫ v ≫ a ≫ b = c ≫ d ≫ r ≫ b := by
  rw [← Category.assoc u, h, Category.id_comp, ← Category.assoc, ← e,
    Category.assoc, Category.assoc]

end

section Affinoid
variable {Y : AdicSpace.{0}} {D : Test}
  [(specFunctions Y).IsCocontinuous (AnalyticEtale.topology Y) Scheme.etaleTopology]
local notation "X" => Spec (CommRingCat.of D.R)
local notation "F" => specFunctionsPullback Y
local notation "C" => specFunctionsConstant Y

/-- On the ambient resolution, the cochain in degree n is obtained from
the affinoid section by chart comparison and the fixed resolution map. -/
theorem evaluateComparison_chart (hY : Y.IsLocallyNoetherianAnalytic)
    (j : D.space ⟶ Y) [PreAdicSpace.IsOpenImmersion j.hom]
    (V : AnalyticEtale D.space)
    (m : ℕ) [NeZero m] (J : InjectiveResolution (analyticConstant Y m)) (n : ℕ)
    {A : Ab₁} (z : A ⟶ ((big m).X (n+1)).obj.obj (op X)) :
    z ≫ (sectionsIso m (op X)).hom.f (n+1) ≫
      (evaluateComparison ((specFunctionsChart hY j).obj V) ((functionSpace D).obj V).hom
        m J).f (n+1) =
    constantSheafSection An(D.space) Ab₁ A V ≫
      (sectionMap An(D.space) (functionSpace D) _ z).hom.app (op V) ≫
      ((specFunctionsRestrict j hY).hom.app ((big m).X (n+1))).hom.app (op V) ≫
      ((toResolution F m ((C).symm.app M(m)) J).f (n+1)).hom.app
        (op ((specFunctionsChart hY j).obj V)) := by
  let U := (specFunctionsChart hY j).obj V
  let f : (specFunctions Y).obj U ⟶ X := ((functionSpace D).obj V).hom
  have h := onSections_succ F m ((C).symm.app M(m)) J (atAnalytic U) (unitAt U f) n
  have hi : (sectionsIso m (op X)).hom.f (n+1) ≫ (sectionsIso m (op X)).inv.f (n+1) =
      𝟙 _ := HomologicalComplex.congr_hom (sectionsIso m (op X)).hom_inv_id _
  unfold evaluateComparison
  rw [h]
  exact pasteComparison _ _ _ _ _ _ _ _ hi (sectionMap_chart hY j V _ z)

end Affinoid

section Naturality
variable {Y : AdicSpace.{0}} {U V : AnalyticEtale Y} {X : Scheme.{0}}

/-- Restriction on analytic objects commutes with the unit on each big sheaf. -/
theorem unitAt_map (f : (specFunctions Y).obj V ⟶ X) (g : U ⟶ V) (Z : Sh) :
    (unitAt V f).app Z ≫ ((specFunctionsPullback Y).obj Z).obj.map g.op =
      (unitAt U ((specFunctions Y).map g ≫ f)).app Z := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (Z.obj.map f.op ≫ ·)
    ((toSheafify An(Y) ((specFunctions Y).op ⋙ Z.obj)).naturality g.op).symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (Z.obj.map_comp f.op ((specFunctions Y).map g).op).symm)

private theorem pasteMap {A B C D E G : Ab₁} (z : A ⟶ B) (a : B ⟶ C) (b : B ⟶ D)
    (u : C ⟶ E) (v : D ⟶ G) (r : C ⟶ D) (s : E ⟶ G)
    (h : a ≫ r = b) (e : r ≫ v = u ≫ s) :
    (z ≫ a ≫ u) ≫ s = z ≫ b ≫ v := by
  rw [Category.assoc, Category.assoc, ← e, ← Category.assoc a, h]

/-- Paper: Complete I.3.5.3.2–3, pp. 103–104. Restricting the fixed comparison
to any étale object, including a completed open, gives the local cochain map. -/
theorem evaluateComparison_map
    [(specFunctions Y).IsCocontinuous (AnalyticEtale.topology Y) Scheme.etaleTopology]
    (f : (specFunctions Y).obj V ⟶ X) (g : U ⟶ V) (m : ℕ) [NeZero m]
    (J : InjectiveResolution (analyticConstant Y m)) :
    evaluateComparison V f m J ≫ (Support.sect (Support.shifted J.cocomplex)).map g.op =
      evaluateComparison U ((specFunctions Y).map g ≫ f) m J := by
  apply HomologicalComplex.hom_ext
  intro n
  let t := toResolution (specFunctionsPullback Y) m
    ((specFunctionsConstant Y).symm.app M(m)) J
  exact pasteMap ((sectionsIso m (op X)).inv.f n) _ _ _ _ _ _
    (unitAt_map f g ((big m).X n)) ((t.f n).hom.naturality g.op)

end Naturality

end Masullo.Complete.BettiLattices.FormalGluing.AffinoidCarry
