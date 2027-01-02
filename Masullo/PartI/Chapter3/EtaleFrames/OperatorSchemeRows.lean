module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeFamily
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeRestrictionWitt
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalSite
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalArrow

/-!
# Strict comparison of the ambient rows

Paper: Complete I.3.5.3.1, pp. 102–103. Form the diagram of ambient Witt complexes and
compare it with the geometric rows. The resulting strict maps commute with changes of
family.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace Huber
open AnalyticSite AnalyticEtale ProEtale PrincipalCech LocalizedTower
open scoped NormedField Valued
open KummerTorus Masullo.ADI.Scholze FormalLeg ProperPullback Analytification GlobalComparison FixedCech
open DerivedCategory DerivedCech Stacks.DerivedFunctor PullbackClosure DirectComparison
open ConstantsAssembly PrincipalOpens FormalLeg.PushComposition CoverRows
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] HasDerivedCategory.standard legSheafGrothendieck
attribute [local instance 10000] directSheafify
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] towerLimitAdditive

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

open Principal Principal.Tuple AtlasOpens PointwiseEta
attribute [local instance] uliftCategory
variable {I J : Type} [SmallCategory I] [SmallCategory J]
  {R S : Space c} {s : I ⥤ Factor} {t : J ⥤ Factor}
local notation "V" => (ModuleCat (ULift (Ainf c) : Type 1) : Type 2)
local notation "alt" => AlgebraicTopology.alternatingCofaceMapComplex V

namespace Family
variable {c} (A : Family c R s)

open Masullo.Complete.EInfinity
open AlgebraicTopology
local notation "ρ" v:max => Functor.obj (Functor.whiskeringLeft _ _ V) v
local notation "extZ" => ComplexShape.embeddingUpNat.extendFunctor V
local notation "K" => (alt ⋙ extZ)
local notation "M" U:max => siteAinfModules c U
local notation "Z" U:max L:max => nerveModules (M U) (Family.nerves L)
/-- Sections on all the selected ambient powers. -/
@[expose] def ambientRows : I ⥤ CosimplicialObject V :=
  choose I ⋙ (Z R A).flip

/-- The strict ambient complexes, indexed by the tuples. -/
@[expose] def ambientComplexes : I ⥤ CochainComplex V ℤ :=
  ambientRows A ⋙ K

variable {A} {B : Family c S t} (w : Change A B)

/-- Restrict the Witt presheaf and then pull sections along the change of nerves. -/
@[expose] def modulesChange : Z R A ⋙ ρ (parent w).op ⟶ Z S B :=
  siteModulesChange (parent w) (M R) (M S) (A.nerves) (B.nerves) _
    (siteWittBase c w.site) (changeNerves w)

/-- The selected cosimplicial change. -/
@[expose] def ambientRowsChange :
    w.index ⋙ ambientRows A ⟶ ambientRows B :=
  Functor.whiskerRight (rowIndex w) (Z R A).flip ≫
    Functor.whiskerLeft (choose J) ((flipFunctor _ _ _).map (modulesChange w))

theorem ambientRowsChange_app (i : J) :
    (ambientRowsChange w).app i = Column.ambientChange w.site (w.link i) := by
  change (Z R A).flip.map (𝟙 _) ≫ _ = _
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- Alternating cochains and extension by zero on the selected change. -/
@[expose] def ambientArrow : w.index ⋙ ambientComplexes A ⟶ ambientComplexes B :=
  Functor.whiskerRight (ambientRowsChange w) (K)

variable (A) in
/-- Each local geometric complex is the alternating complex of the selected row. -/
@[expose] def geometricRows (h : ∀ T, Marked.CoverCriterion c T) :
    ambientRows A ⋙ alt ≅ s ⋙ localCoefficients c h :=
  NatIso.ofComponents (fun i => @asIso _ _ _ _ _ ((A.column i).toWitt_iso h))
    (fun u => Column.within_square h (A.along u))

theorem geometricRows_change (h : ∀ T, Marked.CoverCriterion c T) (i : J) :
    (alt).map ((ambientRowsChange w).app i) ≫ (geometricRows B h).hom.app i =
      (geometricRows A h).hom.app (w.index.obj i) ≫
        (localCoefficients c h).map (w.selection.app i) := by
  rw [ambientRowsChange_app]
  exact Column.along_square w.site h (w.link i)

variable (A) in
/-- Comparison with the padded Kummer complexes over the large ring. -/
@[expose] def strictRows (h : ∀ T, Marked.CoverCriterion c T) :
    ambientComplexes A ≅ s ⋙ raisedFactors c :=
  Functor.isoWhiskerRight (geometricRows A h) (extZ) ≪≫
    Functor.isoWhiskerLeft (s) (raisedIso c h).symm

theorem strictRows_change (h : ∀ T, Marked.CoverCriterion c T) :
    ambientArrow w ≫ (strictRows B h).hom =
      Functor.whiskerLeft w.index (strictRows A h).hom ≫
        Functor.whiskerRight w.selection (raisedFactors c) := by
  apply NatTrans.ext
  funext i
  have u := congrArg (extZ).map (geometricRows_change w h i)
  rw [(extZ).map_comp, (extZ).map_comp] at u
  have t := (raisedIso c h).inv.naturality (w.selection.app i)
  change (extZ).map ((alt).map ((ambientRowsChange w).app i)) ≫
      (extZ).map ((geometricRows B h).hom.app i) ≫ (raisedIso c h).inv.app _ =
    ((extZ).map ((geometricRows A h).hom.app (w.index.obj i)) ≫
      (raisedIso c h).inv.app _) ≫ (raisedFactors c).map (w.selection.app i)
  erw [← Category.assoc, u, Category.assoc, t]
  exact (Category.assoc _ _ _).symm

end Family

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient
