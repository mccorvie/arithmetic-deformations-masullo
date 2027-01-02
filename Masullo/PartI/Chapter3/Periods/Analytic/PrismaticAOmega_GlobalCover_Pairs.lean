module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Change
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Reading
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalPairs

/-!
# The raised pair comparison before scalar restriction

Paper: Complete I.3.5.3.2, pp. 103–104. Apply décalage to the comparison of the raised
complexes and prove its compatibility with changes of charts.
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

section

private theorem pasteEta {A B Y Z : Type*} [Category* A] [Category* B] [Category* Y] [Category* Z]
    (F : A ⥤ B) (G : Y ⥤ Z) (L : A ⥤ Y) (R : B ⥤ Z) (t : L ⋙ G ⟶ F ⋙ R)
    {a b : A} {d e : B} {u : F.obj a ⟶ d} {v : F.obj b ⟶ e}
    (i : a ≅ b) (j : d ≅ e) (p₀ : u ≫ j.hom = F.map i.hom ≫ v)
    {l m : Y} {n o : Z} {x : G.obj l ⟶ n} {y : G.obj m ⟶ o}
    (s : L.obj a ≅ l) (r : R.obj d ≅ n) (w : L.obj b ≅ m) (q : R.obj e ≅ o)
    (h : t.app a ≫ R.map u ≫ r.hom = G.map s.hom ≫ x)
    (g : t.app b ≫ R.map v ≫ q.hom = G.map w.hom ≫ y) :
    x ≫ (r.symm ≪≫ R.mapIso j ≪≫ q).hom =
      G.map (s.symm ≪≫ L.mapIso i ≪≫ w).hom ≫ y := by
  have ht : G.map (L.map i.hom) ≫ t.app b = t.app a ≫ R.map (F.map i.hom) :=
    t.naturality i.hom
  apply (cancel_epi (G.map s.hom)).mp
  change _ ≫ x ≫ r.inv ≫ R.map j.hom ≫ q.hom =
    _ ≫ G.map (s.inv ≫ L.map i.hom ≫ w.hom) ≫ y
  rw [← Category.assoc, ← h, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc (G.map s.hom), ← G.map_comp, Iso.hom_inv_id_assoc, G.map_comp,
    Category.assoc, ← g, ← Category.assoc (G.map (L.map _)), ht, Category.assoc,
    ← Category.assoc (R.map u), ← R.map_comp, p₀, R.map_comp, Category.assoc]

end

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

open Masullo.ADI.Scholze OperatorEmpty.Boundary
open CoverRows BEDecalage FixedCech CechLimit.Restriction
local notation "T" a:max => (a ⋙ AtlasOpens.raisedFactors c)
local notation "C" a:max => (T a ⋙ etaComplex μ)
local notation "H" => Marked.coverCriterion c

/-- Comparison before scalar restriction using the actual presentation of AΩ. -/
@[expose] def pairs :
    Q.obj (collectQ.obj (C s)) ≅ Ambient.etaRows c D.atlas x :=
  (onStrict μ (T s)).symm ≪≫
    (derived μ I).mapIso (Family.raisedToRaw (family A D) H) ≪≫
      @asIso _ _ _ _ _ (toFormal_iso A D)

variable (f : X.obj ⟶ Y.obj) (k : J ⥤ I) (u : k ⋙ s ⟶ t)
  (v : E.Z ⟶ D.Z)

variable (c) in
/-- The change of selection on the raised pair complexes. -/
@[expose] def pairArrow : k ⋙ C s ⟶ C t :=
  Functor.whiskerRight (Functor.whiskerRight u (AtlasOpens.raisedFactors c)) (etaComplex μ)

theorem pairs_change (h : A.Over B f k (Functor.whiskerRight u Factor.rings))
    (ha : v ≫ D.a = E.a) (hπ : v ≫ D.π = E.π ≫ f)
    (l : (k ⋙ x) ⋙ (formalOpenMap v ha).op ⟶ y) :
    strictArrow k (pairArrow c k u) ≫ (pairs B E).hom =
      (ind k).map (pairs A D).hom ≫ etaChange A D B E k v ha l :=
  pasteEta (ind k) (ind k) (derived μ I) (derived μ J)
    (PointwiseEta.reindex μ k).hom (Family.raisedToRaw (family A D) H)
    (Family.raisedToRaw (family B E) H)
    (Family.raisedToRaw_change (changeFamily A D B E f k u v h ha hπ) H)
    (onStrict μ (T s)) (onStrict μ (T t))
    (@asIso _ _ _ _ _ (toFormal_iso A D)) (@asIso _ _ _ _ _ (toFormal_iso B E))
    (strictArrow_eta k μ («T» := T s) (U := T t)
      (Functor.whiskerRight u (AtlasOpens.raisedFactors c)))
    (toFormal_change A D B E f k u v h ha hπ l)

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
