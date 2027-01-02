module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Formal
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Identity
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeUniversal

/-!
# Descent and independence of the system of principal covers

Paper: Complete I.3.5.3.2, pp. 103–104. The ordinary cover is held fixed
while the systems of labelled principal opens change. Comparing the same
identity refinement twice suffices for independence. This avoids any
assumption that restriction along that refinement is a strict identity.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

open CategoryTheory DerivedCategory
open Masullo.ADII Masullo.Complete.BettiLattices FiniteAffines
open IntegralQPeriod IntegralQPeriod.Principal Tuple
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "W" t:max => Functor.obj (Functor.whiskeringLeft _ _ N) t
local notation "D" t:max => Functor.mapDerivedCategory (W t)
local notation "cmp" t:max u:max => Functor.mapDerivedCategoryCompIso (W t) (W u)
local notation "KF" => AtlasOpens.kummerOnFactors c

/-- Data before descent, on the category of elements of all the principal
tuples. The compatibility is required only for compatible selections. -/
structure RowData where
  iso : ∀ {Y : SmSch} {U : FiniteAffines Y.obj} (A : CoverDiagram (rings Y U))
    (E : QIntegralModel c Y),
    Q.obj (collectQ.obj (incidence A.atlas ⋙ KF)) ≅ formalRows A E
  change : ∀ {X Y : SmSch} {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj}
    (A : CoverDiagram (rings Y U)) (B : CoverDiagram (rings X V)) (f : X ⟶ Y)
    (r : Refinement V U f.hom)
    (w : CoverDiagram.Change (r.ringMap f) (A.restrict r.reindex) B)
    (F : QIntegralModel c X) (E : QIntegralModel c Y) (v : F.Z ⟶ E.Z)
    (ha : v ≫ E.a = F.a) (hπ : v ≫ E.π = F.π ≫ f.hom),
    DiagramRoof.change (reselect r.reindex (atlasMap f r A B w))
        (moveFactors r.reindex (atlasMap f r A B w)) (KF) ≫ (iso B F).hom =
      (D (reselect r.reindex (atlasMap f r A B w))).map (iso A E).hom ≫
        formalRowsPull A B f r w F E v ha hπ

/-- The mapping property for the two specified augmentations. -/
structure DescentData : Prop where
  source : ∀ {Y : SmSch} {U : FiniteAffines Y.obj} (A : CoverDiagram (rings Y U)),
    Effective (D (outer A.atlas)) (qToRows c A.atlas)
  target : ∀ {Y : SmSch} {U : FiniteAffines Y.obj} (A : CoverDiagram (rings Y U))
    (E : QIntegralModel c Y), Effective (D (outer A.atlas)) (formalToRows A E)

variable {c}

/-- Descent with fixed labels. -/
@[expose] def comparison (e : RowData c) (d : DescentData c)
    {Y : SmSch} {U : FiniteAffines Y.obj} (A : CoverDiagram (rings Y U))
    (E : QIntegralModel c Y) :
    qDiagram (.period c) Y U ⟶ formalCoverDiagram c Y U E :=
  (d.target A E).descend (qToRows c A.atlas ≫ (e.iso A E).hom)

theorem comparison_iso (e : RowData c) (d : DescentData c)
    {Y : SmSch} {U : FiniteAffines Y.obj} (A : CoverDiagram (rings Y U))
    (E : QIntegralModel c Y) : IsIso (comparison e d A E) :=
  Effective.descends_iso (d.source A) (d.target A E) (e.iso A E)

theorem comparison_fac (e : RowData c) (d : DescentData c)
    {Y : SmSch} {U : FiniteAffines Y.obj} (A : CoverDiagram (rings Y U))
    (E : QIntegralModel c Y) :
    (D (outer A.atlas)).map (comparison e d A E) ≫ formalToRows A E =
    qToRows c A.atlas ≫ (e.iso A E).hom :=
  (d.target A E).fac _

theorem selected_square (e : RowData c) (d : DescentData c)
    {X Y : SmSch} {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj}
    (A : CoverDiagram (rings Y U)) (B : CoverDiagram (rings X V))
    (f : X ⟶ Y) (r : Refinement V U f.hom)
    (w : CoverDiagram.Change (r.ringMap f) (A.restrict r.reindex) B)
    (F : QIntegralModel c X) (E : QIntegralModel c Y) (v : F.Z ⟶ E.Z)
    (ha : v ≫ E.a = F.a) (hπ : v ≫ E.π = F.π ≫ f.hom) :
    qDiagramPullMap (.period c) f r ≫ comparison e d B F =
      (D r.reindex).map (comparison e d A E) ≫ formalCoverPull c f r F E v ha hπ :=
  Effective.square (cmp r.reindex (outer B.atlas)).symm
    (cmp (outer A.atlas) (reselect r.reindex (atlasMap f r A B w))).symm
    (e.iso A E).hom (e.iso B F).hom (comparison e d A E) (comparison e d B F)
    (qDiagramPullMap (.period c) f r) (formalCoverPull c f r F E v ha hπ)
    (DiagramRoof.change _ (moveFactors r.reindex (atlasMap f r A B w)) (KF))
    (formalRowsPull A B f r w F E v ha hπ) (d.target B F)
    (comparison_fac e d A E) (comparison_fac e d B F) (qPull_square f r A B w c)
    (formalPull_square A B f r w F E v ha hπ) (e.change A B f r w F E v ha hπ)

theorem vertical (e : RowData c) (d : DescentData c)
    {X : SmSch} {V : FiniteAffines X.obj} (B : CoverDiagram (rings X V))
    (C : CoverDiagram (rings X V))
    (w : CoverDiagram.Change (𝟙 (rings X V)) B C) (F : QIntegralModel c X) :
    comparison e d B F = comparison e d C F := by
  let u : CoverDiagram.Change (𝟙 (rings X V)) B B :=
    ⟨fun _ x => x, fun _ _ => rfl, fun i x => ((B.cover i).piece x).ident⟩
  have := identity_q (.period c) X V
  apply (cancel_epi (qDiagramPullMap (.period c) (𝟙 X) (FiniteAffines.refl V))).mp
  have h : 𝟙 F.Z ≫ F.π = F.π ≫ 𝟙 X.obj :=
    (Category.id_comp _).trans (Category.comp_id _).symm
  exact (selected_square e d B B (𝟙 X) (FiniteAffines.refl V) (identityChange B B u)
    F F (𝟙 F.Z) (Category.id_comp _) h).trans
      (selected_square e d B C (𝟙 X) (FiniteAffines.refl V) (identityChange B C w)
        F F (𝟙 F.Z) (Category.id_comp _) h).symm

/-- Naturality for arbitrary systems, with no compatibility between
the choices on the two schemes. -/
theorem comparison_natural (e : RowData c) (d : DescentData c)
    {X Y : SmSch} {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj}
    (A : CoverDiagram (rings Y U)) (B : CoverDiagram (rings X V))
    (f : X ⟶ Y) (r : Refinement V U f.hom)
    (F : QIntegralModel c X) (E : QIntegralModel c Y) (v : F.Z ⟶ E.Z)
    (ha : v ≫ E.a = F.a) (hπ : v ≫ E.π = F.π ≫ f.hom) :
    qDiagramPullMap (.period c) f r ≫ comparison e d B F =
      (D r.reindex).map (comparison e d A E) ≫ formalCoverPull c f r F E v ha hπ := by
  obtain ⟨C, ⟨u⟩, ⟨w⟩⟩ := common f r A B
  rw [vertical e d B C w F]
  exact selected_square e d A C f r u F E v ha hπ

theorem independent (e : RowData c) (d : DescentData c)
    {X : SmSch} {V : FiniteAffines X.obj} (B : CoverDiagram (rings X V))
    (C : CoverDiagram (rings X V)) (F : QIntegralModel c X) :
    comparison e d B F = comparison e d C F := by
  obtain ⟨T, ⟨u⟩, ⟨w⟩⟩ := CoverDiagram.common (𝟙 (rings X V)) B C
  exact (vertical e d B T u F).trans (vertical e d C T w F).symm

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
