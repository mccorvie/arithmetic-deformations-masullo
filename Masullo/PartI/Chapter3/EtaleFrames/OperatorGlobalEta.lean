module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalSource

/-!
# The two-entry complexes and formal sections

Paper: Complete I.3.5.3.1, pp. 102–103. Use décalage on the
whole diagram before restricting scalars. Both changes of index use the
same derived comparison with the strict two-entry complex.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens

open CategoryTheory Limits Opposite DerivedCategory
open Masullo.Complete.EInfinity Masullo.ADI.Scholze OperatorEmpty.Boundary
open Principal.Tuple hiding pull pull_comp pull_id
open PointwiseEta CoverRows BEDecalage FixedCech FormalLeg
open CechLimit.Restriction
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "Idx" A:max => (Functor.Elements (TupleSupport.labels (Cover.ι (Atlas.cover A))))ᵒᵖ
local notation "V" => (ModuleCat (ULift (Ainf c) : Type 1) : Type 2)
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "R₀" => (ULift (Ainf c) : Type 1)
local notation "ρ" k:max => Functor.obj (Functor.whiskeringLeft _ _ V) k
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "S" => RingEquiv.symm (ULift.ringEquiv (R := Ainf c))
local notation "E" i:max => Equivalence.functor (coverScalars (I := i) R₀ S)
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "low" => H (ModuleCat.restrictScalars (largeUp (Ainf c)) : V ⥤ N)
local notation "μ" => periodMu c
local notation "η" i:max => derived μ i
local notation "T" A:max => (factors A ⋙ raisedFactors c)
local notation "C" A:max => (T A ⋙ etaComplex μ)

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

/-- The prescribed morphism on the two-entry complexes of the raised diagram. -/
@[expose] def pairArrow {A B : Atlas} (f : A ⟶ B) :
    pull f ⋙ C A ⟶ C B :=
  Functor.whiskerRight (Functor.whiskerRight (factorChange f) (raisedFactors c))
    (etaComplex μ)

/-- After décalage, the raised pair diagram computes formal sections. -/
@[expose] def pairsToEta (h : ∀ W, Marked.CoverCriterion c W) (A : Atlas) :
    Q.obj (collectQ.obj (C A)) ≅ etaRows c A.base (tA c A) :=
  (onStrict μ (T A)).symm ≪≫ (η (Idx A)).mapIso (raisedToRaw c h A) ≪≫
    @asIso _ _ _ _ _ (toFormal_iso c h A)

/-- Transport in the entire receiving diagram, over the large period ring. -/
theorem pairsToEta_change (h : ∀ W, Marked.CoverCriterion c W) {A B : Atlas} (f : A ⟶ B) :
    strictArrow (pull f) (pairArrow c f) ≫ (pairsToEta c h B).hom =
      (D (ρ (pull f))).map (pairsToEta c h A).hom ≫ etaChange c f :=
  pasteEta (D (ρ (pull f))) (D (ρ (pull f))) (η (Idx A)) (η (Idx B))
    (PointwiseEta.reindex μ (pull f)).hom (raisedToRaw c h A) (raisedToRaw c h B)
    (raisedToRaw_change c f h) (onStrict μ (T A)) (onStrict μ (T B))
    (@asIso _ _ _ _ _ (toFormal_iso c h A)) (@asIso _ _ _ _ _ (toFormal_iso c h B))
    (strictArrow_eta (pull f) μ («T» := T A) (U := T B)
      (Functor.whiskerRight (factorChange f) (raisedFactors c)))
    (toFormal_change c f)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens
