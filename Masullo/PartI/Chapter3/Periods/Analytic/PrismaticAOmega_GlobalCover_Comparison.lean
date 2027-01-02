module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Pairs
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeSections

/-!
# Lowering coefficients to the actual diagram of Kummer complexes

Paper: Complete I.3.5.3.2, pp. 103–104. Restrict scalars on the whole diagram and identify
the resulting source with the original Kummer pairs.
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

private theorem pasteLower {A B Y Z : Type*} [Category* A] [Category* B] [Category* Y] [Category* Z]
    (F : A ⥤ B) (G : Y ⥤ Z) (L₀ : A ⥤ Y) (R : B ⥤ Z) (t : L₀ ⋙ G ⟶ F ⋙ R)
    {a b : A} {d e : B} {u : F.obj a ⟶ d} {v : F.obj b ⟶ e}
    (i : a ≅ b) (j : d ≅ e) (p₀ : u ≫ j.hom = F.map i.hom ≫ v)
    {l : Y} {n : Z} {x : G.obj l ⟶ n}
    (s : l ≅ L₀.obj a) (r : n ≅ R.obj d)
    (h : x ≫ r.hom = G.map s.hom ≫ t.app a ≫ R.map u) :
    x ≫ (r ≪≫ R.mapIso j).hom = G.map (s ≪≫ L₀.mapIso i).hom ≫ t.app b ≫ R.map v := by
  have ht : G.map (L₀.map i.hom) ≫ t.app b = t.app a ≫ R.map (F.map i.hom) :=
    t.naturality i.hom
  change x ≫ r.hom ≫ R.map j.hom = G.map (s.hom ≫ L₀.map i.hom) ≫ t.app b ≫ R.map v
  rw [← Category.assoc, h, Category.assoc, Category.assoc, ← R.map_comp, p₀, R.map_comp,
    G.map_comp, Category.assoc, ← Category.assoc (G.map (L₀.map i.hom)), ht, Category.assoc]

end
section

private theorem unpaste {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B)
    {a b d : A} {i j l : B} {u : F.obj a ⟶ i} {v : F.obj b ⟶ j} {w : F.obj d ⟶ l}
    (s : a ≅ d) (t : i ≅ l) (x : b ≅ d) (y : j ≅ l)
    (h : u ≫ t.hom = F.map s.hom ≫ w) (e : v ≫ y.hom = F.map x.hom ≫ w) :
    u ≫ (t ≪≫ y.symm).hom = F.map (s ≪≫ x.symm).hom ≫ v := by
  apply (cancel_mono y.hom).mp
  rw [Category.assoc, Category.assoc, e, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, h, F.map_comp,
    Category.assoc, ← Category.assoc (F.map x.inv), ← F.map_comp, Iso.inv_hom_id, F.map_id,
    Category.id_comp]

private theorem pasteFactors {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B)
    {a b d : A} {i j l : B} {u : F.obj a ⟶ i} {v : F.obj b ⟶ j} {w : F.obj d ⟶ l}
    {x : a ⟶ b} {y : i ⟶ j} {g : b ⟶ d} {t : j ⟶ l}
    (h : u ≫ y = F.map x ≫ v) (e : v ≫ t = F.map g ≫ w) :
    u ≫ y ≫ t = F.map (x ≫ g) ≫ w := by
  rw [← Category.assoc, h, Category.assoc, e, F.map_comp, Category.assoc]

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

local notation "ψ" => RingEquiv.symm (ULift.ringEquiv (R := Ainf c))
local notation "L" i:max => Equivalence.functor (coverScalars (I := i) R₀ ψ)
local notation "der" F:max => Functor.mapDerivedCategory F
local notation "N₀" => (ModuleCat (Ainf c) : Type 2)
local notation "res" z:max => Functor.mapDerivedCategory
  (Functor.obj (Functor.whiskeringLeft _ _ N₀) z)
local notation "low" => Functor.mapHomologicalComplex
  (ModuleCat.restrictScalars (RingEquiv.toRingHom ψ) : V ⥤ N₀) (ComplexShape.up ℤ)
local notation "P₀" => AtlasOpens.raisedFactors c ⋙ etaComplex μ ⋙ low
local notation "KF" => AtlasOpens.kummerOnFactors c
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F

/-- The large-ring comparison to the named formal object. -/
@[expose] def largeComparison : Q.obj (collectQ.obj (C s)) ≅ atRows A D :=
  pairs A D ≪≫ (reading A D).symm

/-- Restriction of scalars of the comparison with its canonical factor. -/
@[expose] def lowerComparison :
    Q.obj (collectQ.obj (s ⋙ P₀)) ≅ (der (L I)).obj (atRows A D) :=
  ((φ (L I)).app (collectQ.obj (C s))).symm ≪≫
    (der (L I)).mapIso (largeComparison A D)

/-- Simultaneous comparison on an arbitrary diagram of embedded factors. -/
@[expose] def factorComparison :
    Q.obj (collectQ.obj (s ⋙ KF)) ≅ (der (L I)).obj (atRows A D) :=
  Q.mapIso (collectQ.mapIso (Functor.isoWhiskerLeft s (AtlasOpens.pairComparison c))) ≪≫
    lowerComparison A D
variable (f : X.obj ⟶ Y.obj) (k : J ⥤ I) (u : k ⋙ s ⟶ t)
  (v : E.Z ⟶ D.Z)

theorem largeComparison_change (h : A.Over B f k (Functor.whiskerRight u Factor.rings))
    (ha : v ≫ D.a = E.a) (hπ : v ≫ D.π = E.π ≫ f)
    (l : (k ⋙ x) ⋙ (formalOpenMap v ha).op ⟶ y) :
    strictArrow k (pairArrow c k u) ≫ (largeComparison B E).hom =
      (ind k).map (largeComparison A D).hom ≫ rowsAcross A D B E k v ha l :=
  unpaste (ind k) (pairs A D) (pairs B E) (reading A D) (reading B E)
    (pairs_change A D B E f k u v h ha hπ l) (reading_change A D B E k v ha l)

theorem lowerComparison_change (h : A.Over B f k (Functor.whiskerRight u Factor.rings))
    (ha : v ≫ D.a = E.a) (hπ : v ≫ D.π = E.π ≫ f)
    (l : (k ⋙ x) ⋙ (formalOpenMap v ha).op ⟶ y) :
    DiagramRoof.change k u P₀ ≫ (lowerComparison B E).hom =
      (res k).map (lowerComparison A D).hom ≫ lowerArrow ψ k (rowsAcross A D B E k v ha l) :=
  pasteLower (ind k) (res k) (der (L I)) (der (L J))
    (scalarExchange ψ k).hom (largeComparison A D) (largeComparison B E)
    (largeComparison_change A D B E f k u v h ha hπ l) ((φ (L I)).app (collectQ.obj (C s))).symm
    ((φ (L J)).app (collectQ.obj (C t))).symm
    (strictArrow_lower k ψ (pairArrow c k u))

variable (c) in
theorem pairComparison_change :
    DiagramRoof.change k u KF ≫
        Q.map (collectQ.map (Functor.whiskerLeft t (AtlasOpens.pairComparison c).hom)) =
      (res k).map (Q.map (collectQ.map
        (Functor.whiskerLeft s (AtlasOpens.pairComparison c).hom))) ≫ DiagramRoof.change k u P₀ :=
  strictArrow_square k (Functor.whiskerLeft s (AtlasOpens.pairComparison c).hom)
    (Functor.whiskerLeft t (AtlasOpens.pairComparison c).hom)
    (Functor.whiskerRight u (KF)) (Functor.whiskerRight u (P₀))
    (NatTrans.ext (funext fun i => (AtlasOpens.pairComparison c).hom.naturality (u.app i)))

theorem factorComparison_change (h : A.Over B f k (Functor.whiskerRight u Factor.rings))
    (ha : v ≫ D.a = E.a) (hπ : v ≫ D.π = E.π ≫ f)
    (l : (k ⋙ x) ⋙ (formalOpenMap v ha).op ⟶ y) :
    DiagramRoof.change k u KF ≫ (factorComparison B E).hom =
      (res k).map (factorComparison A D).hom ≫ lowerArrow ψ k (rowsAcross A D B E k v ha l) :=
  pasteFactors (res k) (pairComparison_change c k u)
    (lowerComparison_change A D B E f k u v h ha hπ l)

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
