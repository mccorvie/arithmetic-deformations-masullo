module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Unit
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeMove

/-!
# Simultaneous transfer on all the embedded tuples

Paper: Complete I.3.5.3.2, pp. 103–104. Use the embeddings of the framed spectra to compare
the analytic Čech complexes with sections on the corresponding formal opens.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

open CategoryTheory Limits Opposite DerivedCategory
open Masullo.ADII Masullo.Complete.BettiLattices Masullo.Complete.EInfinity
open IntegralQPeriod IntegralQPeriod.Principal Tuple Ambient
open AnalyticSite ProEtale Analytification PointwiseEta
open PullbackClosure PullbackFinal ProperPullback FormalLeg FormalLeg.PushComposition
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic pushModuleGrothendieck
attribute [local instance 10000] directSheafify

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
variable {p : Nat.Primes} [Fact p.val.Prime] {c : Cyclo p}
  {X Y : SmSch} {I J : Type} [SmallCategory I] [SmallCategory J]
  {s : I ⥤ Factor} {t : J ⥤ Factor}
  (A : Charts Y (s ⋙ Factor.rings)) (D : QIntegralModel c Y)
  (B : Charts X (t ⋙ Factor.rings)) (E : QIntegralModel c X)

local notation "R₀" => (ULift (Ainf c) : Type 1)
local notation "V" => (ModuleCat R₀ : Type 2)
local notation "ind" z:max => Functor.mapDerivedCategory
  (Functor.obj (Functor.whiskeringLeft _ _ V) z)
local notation "μ" => periodMu c
local notation "x" => Charts.opens A D
local notation "y" => Charts.opens B E
local notation "R" => rigid c (QIntegralModel.atlas D)
local notation "N" => ν_formal (QIntegralModel.atlas D)

/-- The embedded analytic nerves of the entire diagram. -/
@[expose] def family : Family c R s where
  projection i := ⟨(A.chart i).embed D, (A.chart i).embed_scalars D⟩
  opened i := (A.chart i).embed_open D
  comm {i j} u := by
    have h := (A.chart i).embed_map D (A.chart j) D (Factor.rings.map (s.map u))
      (𝟙 _) (𝟙 _) (Category.id_comp _) ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((A.comm u).trans (Category.comp_id _).symm)
    erw [formalMap_id, Category.comp_id] at h
    exact h

/-- The augmentation objects are the analytic inverse images under specialization. -/
@[expose] def bases (i : I) :
    ((x ⋙ (N).op).obj i).unop ≅ ((family A D).column i).analyticProObject :=
  Chart.columnIso D (s.obj i) (A.chart i)

/-- The selected map from ambient cochains to sections of the period complex. -/
@[expose] def analytic :
    (family A D).raw ⟶ (sectionsOn R₀
      (ProEtale.analyticTopology D.atlas.rigid (rigid_analytic D.atlas)) (x ⋙ (N).op)).obj
        (formalPeriodComplex c D.atlas) :=
  Family.analytic (family A D) (x ⋙ (N).op) (bases A D) (resolve c R)

/-- The actual comparison on the ambient Witt cochains. -/
@[expose] def toFormal :
    (derived μ I).obj (family A D).raw ⟶ Ambient.etaRows c D.atlas x :=
  (derived μ I).map (analytic A D) ≫ Ambient.transfer c D.atlas x

theorem toFormal_iso : IsIso (toFormal A D) :=
  IsIso.comp_isIso' (Family.analytic_iso (family A D) (x ⋙ (N).op) (bases A D) (resolve c R))
    (Ambient.transfer_iso c D.atlas x (charts_unit s A D))

variable (f : X.obj ⟶ Y.obj) (k : J ⥤ I) (u : k ⋙ s ⟶ t)
  (v : E.Z ⟶ D.Z)

/-- Change on the selected embeddings with the specified model morphism. -/
@[expose] def changeFamily (h : A.Over B f k (Functor.whiskerRight u Factor.rings))
    (ha : v ≫ D.a = E.a) (hπ : v ≫ D.π = E.π ≫ f) :
    Family.Change (family A D) (family B E) where
  site := rigidMap c E.atlas D.atlas v ha
  index := k
  selection := u
  square j := (A.chart (k.obj j)).embed_map D (B.chart j) E (Factor.rings.map (u.app j))
    f v ha hπ (h j)

/-- The coefficient change after sheafification, before lowering the scalars. -/
@[expose] def etaChange (ha : v ≫ D.a = E.a) (l : (k ⋙ x) ⋙ (formalOpenMap v ha).op ⟶ y) :
    (ind k).obj (Ambient.etaRows c D.atlas x) ⟶ Ambient.etaRows c E.atlas y :=
  refineRows R₀ (formalZariski D.a) k x (k ⋙ x) (𝟙 _)
    ((sheafifiedEta (formalZariski D.a) R₀ μ).obj
      ((RνFormal R₀ D.atlas).obj (formalPeriodComplex c D.atlas))) ≫
    Ambient.etaAlong c E.atlas D.atlas v ha (k ⋙ x) y l

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
