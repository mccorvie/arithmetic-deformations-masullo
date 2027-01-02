module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalNamed
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalAlgebra

/-!
# The two named maps in small-site coordinates

Paper: Complete I.3.5.3.1, pp. 102–103. Keep the completed base change
map and the small-envelope comparison fixed when changing presentations.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple

open CategoryTheory Masullo.Complete.EInfinity Masullo.ADII.Higher
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "P" => Atlas.underlying
local notation "Q₀" => qSections (QBase.period c)
local notation "F₀" => IntegralLift.formalFunctor c
local notation "mark" h:max => AtlasOpens.targetMarking c h

section Completed

open Masullo.ADII Masullo.ADII.Scholze Masullo.ADII.Hab.TaylorBaseChange
open DerivedCompletion
open scoped NormedField Valued

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

local instance globalPeriodNonunit :
    Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit

local instance globalPeriodComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "B" => periodBase p.val c.C c.ε c.roots
local notation "J" => ![(p.val : W), xi p.val c.C c.ε c.roots]

/-- The first arrow is induced by the Taylor base change transformation,
completed at the indicated pair of parameters. -/
theorem firstComparison_completed :
    (firstComparison c).hom = Functor.whiskerRight
      (Functor.whiskerRight (baseChangeMap B) (derivedCompletionFunctor W J))
      (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory :=
  congrArg (Functor.whiskerRight · (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory)
    (periodComparison_hom p.val c.C c.ε c.roots)

end Completed

section

private theorem coherent_restrictions {A E : Type*} [Category* A] [Category* E]
    {F G : A ⥤ E} (d : F ≅ G) (N : A → E)
    (r : ∀ R, G.obj R ⟶ N R) [∀ R, IsIso (r R)] :
    compatibleTotals F G N r (fun R => d.app R ≪≫ asIso (r R)) := by
  intro R T f
  refine ⟨inv (r R) ≫ G.map f ≫ r T, ?_, (IsIso.hom_inv_id_assoc _ _).symm⟩
  change F.map f ≫ d.hom.app T ≫ r T =
    (d.hom.app R ≫ r R) ≫ inv (r R) ≫ G.map f ≫ r T
  rw [Category.assoc, IsIso.hom_inv_id_assoc, d.hom.naturality_assoc]

private theorem match_restrictions {A E : Type*} [Category* A] [Category* E]
    {F G : A ⥤ E} (d : F ≅ G) (N : A → E)
    (r : ∀ R, G.obj R ⟶ N R) [∀ R, IsIso (r R)] :
    matchTotals F G N r (fun R => d.app R ≪≫ asIso (r R)) (coherent_restrictions d N r) = d := by
  apply Iso.ext
  ext R
  change (d.hom.app R ≫ r R) ≫ inv (r R) = d.hom.app R
  rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end

variable (t : (R : smoothZ.FullSubcategory) → QPresentation (.period c) R)
  [∀ R, SmallEnvelopes (.period c) R (t R)]
  [∀ R, IsIso (smallRes (.period c) R (t R))]

/-- The small total identifications induced by the fixed Taylor comparison. -/
@[expose] def periodTotals (R : smoothZ.FullSubcategory) :
    (taylorOverPeriod c).obj R ≅ nerveTotal (smallNerve (.period c) R (t R)) :=
  (taylorQ c).app R ≪≫ asIso (smallRes (.period c) R (t R))

theorem periodTotals_compatible :
    smallCompatible (.period c) t (taylorOverPeriod c) (periodTotals c t) :=
  coherent_restrictions (taylorQ c) (fun R => nerveTotal (smallNerve (.period c) R (t R)))
    (fun R => smallRes (.period c) R (t R))

theorem periodTotals_site :
    taylorToSite c t (periodTotals c t) (periodTotals_compatible c t) = taylorQ c :=
  match_restrictions (taylorQ c) (fun R => nerveTotal (smallNerve (.period c) R (t R)))
    (fun R => smallRes (.period c) R (t R))

variable {I J : Type 1} [SmallCategory I] [SmallCategory J]
  (π : I ⥤ J) (j : J ⥤ AsSmall.{1} smoothZ.FullSubcategory)
  (D V : I ⥤ CochainComplex (ModuleCat.{0} (Ainf c)) ℤ)
  (X : (i : I) → WittChart c (AsSmall.down.obj (j.obj (π.obj i))))

local notation "C" => chartSections π j (Ainf c)
local notation "on" => onChart c π j D V X
local notation "via" u:max v:max k:max a:max =>
  Iso.hom (a) ≫ CategoryTheory.Functor.map C (comparisonDiagram c π j D V X u v k)

local notation "named" u:max v:max k:max a:max e:max =>
  secondComparison c t (periodTotals c t) π j D V X (periodTotals_compatible c t) u v k a e

/-- For compatible Witt charts and these small totals, the very same second
arrow is obtained in the two presentations of formal sections. -/
theorem secondComparison_period (h : ∀ X, Marked.CoverCriterion c X)
    (u : ∀ i, D.obj i = (X i).source) (v : ∀ i, V.obj i = (X i).target)
    (k : ∀ i m (f : i ⟶ m), D.map f ≫ on u v m = on u v i ≫ V.map f)
    (a : Q₀ ≅ (C).obj D)
    (e : ∀ R, ((C).obj V).obj R ≅ bmsSectionsObj c R)
    (b : targetTotal c ≅ P ⋙ (C).obj V)
    (hb : Functor.whiskerLeft P (via u v k a) =
      (qMarking c).hom ≫ strictComparison c ≫ b.hom) :
    ∃ w : F₀ ≅ bmsSectionsDerived c π j V e,
      (secondPeriod c h).hom ≫ w.hom = named u v k a e ∧
      (habiroPeriod c h).hom ≫ w.hom = (firstComparison c).hom ≫ named u v k a e := by
  obtain ⟨w, hw, _⟩ := chart_presentation c π j D V X h u v k a e b hb
  have hs : (secondPeriod c h).hom ≫ w.hom = named u v k a e := by
    refine (Category.assoc (taylorQ c).hom (globalIso c h).hom w.hom).trans ?_
    exact (congrArg ((taylorQ c).hom ≫ ·) hw).trans
      (congrArg (fun i => Iso.hom i ≫ periodMapDerived c π j D V X u v k a e)
        (periodTotals_site c t).symm)
  exact ⟨w, hs, (Category.assoc _ _ _).trans (congrArg ((firstComparison c).hom ≫ ·) hs)⟩

section

private theorem at_target {A B E : Type*} [Category* A] [Category* B] [Category* E]
    (p : A ⥤ B) {F G H : B ⥤ E} {U V : A ⥤ E}
    {f : F ⟶ G} {g : F ⟶ H} (w : G ≅ H) (hw : f ≫ w.hom = g)
    {x : p ⋙ F ⟶ U} {i : U ⟶ V} {z : V ≅ p ⋙ G}
    (hi : x ≫ i ≫ z.hom = Functor.whiskerLeft p f) :
    x ≫ i ≫ (z ≪≫ Functor.isoWhiskerLeft p w).hom = Functor.whiskerLeft p g := by
  rw [Iso.trans_hom, Functor.isoWhiskerLeft_hom, ← Category.assoc i,
    ← Category.assoc x, hi, ← Functor.whiskerLeft_comp, hw]

end

open SSet CechLimit OperatorSingleton
open scoped Simplicial

local notation "D₀" => TotalLoc.derivedAlgebras (CommRingCat.of (Ainf c))
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "Ex" => Rows.Realization Atlas.projection (toEnvelope c) (toWitt c)
local notation "R" => Marked.readModules c
local notation "L" => ULiftHom.down

/-- Paper: Complete I.3.5.3.1, p. 102. Application to the two named maps
in the presence of a compatible chart computation. The algebra edges and
the first two module identifications are unchanged. -/
theorem named_period_equivalences (h : ∀ X, Marked.CoverCriterion c X)
    (u : ∀ i, D.obj i = (X i).source) (v : ∀ i, V.obj i = (X i).target)
    (k : ∀ i m (f : i ⟶ m), D.map f ≫ on u v m = on u v i ≫ V.map f)
    (a : Q₀ ≅ (C).obj D)
    (e : ∀ A, ((C).obj V).obj A ≅ bmsSectionsObj c A)
    (b : targetTotal c ≅ P ⋙ (C).obj V)
    (hb : Functor.whiskerLeft P (via u v k a) =
      (qMarking c).hom ≫ strictComparison c ≫ b.hom) :
    ∃ (s : Ex) (U : nerve (ULiftHom.{1} smoothZ.FullSubcategory) ⟶ (D₀).obj)
      (i : Edge pt(U) pt(s.descent.source)) (d : Edge pt(U) pt(s.descent.target))
      (x : L ⋙ habiroOverPeriod c ≅ read U ⋙ (R))
      (y : L ⋙ taylorOverPeriod c ≅ read s.descent.source ⋙ (R))
      (z : read s.descent.target ⋙ (R) ≅ L ⋙ bmsSectionsDerived c π j V e),
      Rows.Joint s i d ∧ i.IsEquivalence ∧ s.descent.arrow.IsEquivalence ∧ d.IsEquivalence ∧
      x.hom ≫ periodModules c i = Functor.whiskerLeft L (firstComparison c).hom ≫ y.hom ∧
      y.hom ≫ smoothComparison c s ≫ z.hom = Functor.whiskerLeft L (named u v k a e) ∧
      x.hom ≫ periodModules c d ≫ z.hom =
        Functor.whiskerLeft L ((firstComparison c).hom ≫ named u v k a e) := by
  obtain ⟨w, hw, hd⟩ := secondComparison_period c t π j D V X h u v k a e b hb
  obtain ⟨s, U, i, d, _, _, x, y, z, hs, hi, hj, hm, _, _, _, _, _, _, hf, hg, hk⟩ :=
    period_algebra_comparisons c h
  exact ⟨s, U, i, d, x, y, z ≪≫ Functor.isoWhiskerLeft L w, hs, hi, hj, hm,
    hf, at_target L w hw hg, at_target L w hd hk⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple
