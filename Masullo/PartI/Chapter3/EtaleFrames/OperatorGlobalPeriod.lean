module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalLift
public import Masullo.PartI.Chapter2.Globalisation.PrimePowerNamedComparisons_Periods

/-!
# The two period maps on smooth algebras

Paper: Complete I.3.5.3.1, pp. 102–103. Use the completed scalar
extension map, the Taylor identification with q-sections, and the descended
comparison with formal sections, in that order.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple

open CategoryTheory Limits Masullo.Complete.EInfinity
open Masullo.ADII.Higher SSet AlgebraRoof.Family CechLimit OperatorDescent
open scoped Simplicial
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "RW" => CommRingCat.of (Ainf c)
local notation "D₀" => TotalLoc.derivedAlgebras RW
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "Sm" => ULiftHom smoothZ.FullSubcategory
local notation "Ex" => Rows.Realization Atlas.projection (toEnvelope c) (toWitt c)
local notation "Q₀" => qSections (QBase.period c)
local notation "F₀" => IntegralLift.formalFunctor c
local notation "readM" => Marked.readModules c
local notation "mark" h:max => AtlasOpens.targetMarking c h

open Masullo.Complete.Globalisation GlobalComparison PullbackClosure

/-- Paper: Complete I.3.5.3.1, p. 102. The second arrow, from completed
Taylor cochains through the q-site to formal sections. -/
@[expose] def secondPeriod (h : ∀ X, Marked.CoverCriterion c X) :
    taylorOverPeriod c ≅ F₀ :=
  taylorQ c ≪≫ globalIso c h

/-- Paper: Complete I.3.5.3.1, p. 102. The composite starts with the
completed scalar extension of the Habiro complex. -/
@[expose] def habiroPeriod (h : ∀ X, Marked.CoverCriterion c X) :
    habiroOverPeriod c ≅ F₀ :=
  firstComparison c ≪≫ secondPeriod c h

/-- The second arrow on covers is the actual Čech fraction preceded by
Taylor base change and followed by the formal-sections marking. -/
theorem secondPeriod_atlas (h : ∀ X, Marked.CoverCriterion c X) :
    Functor.whiskerLeft Atlas.underlying (secondPeriod c h).hom =
      Functor.whiskerLeft Atlas.underlying (taylorQ c).hom ≫
        (qMarking c).hom ≫ strictComparison c ≫ (mark h).hom := by
  rw [← globalIso_marked c h]
  exact Functor.whiskerLeft_comp _ _ _

/-- Naturality uses the geometric pullback on the formal models. -/
theorem secondPeriod_natural (h : ∀ X, Marked.CoverCriterion c X)
    {A B : smoothZ.FullSubcategory} (f : A ⟶ B) :
    (taylorOverPeriod c).map f ≫ (secondPeriod c h).hom.app B =
      (secondPeriod c h).hom.app A ≫ formalSections_pullback c
        (smoothModel c B) (smoothModel c A) (smoothModelMap c f) (smoothModelMap_over c f) :=
  (secondPeriod c h).hom.naturality f

/-- The same pullback square starting with completed Habiro cohomology. -/
theorem habiroPeriod_natural (h : ∀ X, Marked.CoverCriterion c X)
    {A B : smoothZ.FullSubcategory} (f : A ⟶ B) :
    (habiroOverPeriod c).map f ≫ (habiroPeriod c h).hom.app B =
      (habiroPeriod c h).hom.app A ≫ formalSections_pullback c
        (smoothModel c B) (smoothModel c A) (smoothModelMap c f) (smoothModelMap_over c f) :=
  (habiroPeriod c h).hom.naturality f

/-- The first arrow also has the presentation through h-factorial coefficients. -/
@[expose] def factorialComparison : habiroOverPeriod c ≅ taylorOverPeriod c :=
  @asIso _ _ _ _ (overPeriodChange c ≫ firstComparisonF c)
    (by rw [firstComparisonF_change]; exact (firstComparison c).isIso_hom)

theorem factorialComparison_eq : (factorialComparison c).hom = (firstComparison c).hom :=
  firstComparisonF_change c

theorem factorialPeriod_change (h : ∀ X, Marked.CoverCriterion c X) :
    overPeriodChange c ≫ firstComparisonF c ≫ (secondPeriod c h).hom = (habiroPeriod c h).hom ∧
    IsIso (firstComparisonF c ≫ (secondPeriod c h).hom) := by
  exact ⟨(Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (secondPeriod c h).hom) (firstComparisonF_change c)),
    IsIso.comp_isIso' (firstComparisonF_iso c) (secondPeriod c h).isIso_hom⟩

/-- Both arrows are invertible for any strict algebra spans presenting these
specific period maps. The conditions concern only the left legs and the
agreement of the spans with the prescribed module maps. -/
theorem period_roofs (h : ∀ X, Marked.CoverCriterion c X)
    {H T B Z₁ Z₂ : smoothZ.FullSubcategory ⥤ ChainAlgebra (Ainf c)}
    (iH : H ⋙ chainValue (Ainf c) ≅ habiroOverPeriod c)
    (iT : T ⋙ chainValue (Ainf c) ≅ taylorOverPeriod c)
    (iB : B ⋙ chainValue (Ainf c) ≅ F₀)
    (l₁ : Z₁ ⟶ H) (r₁ : Z₁ ⟶ T) (l₂ : Z₂ ⟶ T) (r₂ : Z₂ ⟶ B)
    (h₁ : IAlgebra.diagramEquivalences (chainWeak (Ainf c)) _ l₁)
    (h₂ : IAlgebra.diagramEquivalences (chainWeak (Ainf c)) _ l₂)
    (s₁ : ∀ R, (chainValue (Ainf c)).map (r₁.app R) ≫ iT.hom.app R =
      (chainValue (Ainf c)).map (l₁.app R) ≫ iH.hom.app R ≫ (firstComparison c).hom.app R)
    (s₂ : ∀ R, (chainValue (Ainf c)).map (r₂.app R) ≫ iB.hom.app R =
      (chainValue (Ainf c)).map (l₂.app R) ≫ iT.hom.app R ≫ (secondPeriod c h).hom.app R) :
    IsIso (algebraRoof (Ainf c) l₁ r₁ h₁) ∧ IsIso (algebraRoof (Ainf c) l₂ r₂ h₂) :=
  ⟨algebraRoof_isIso _ l₁ r₁ iH iT (firstComparison c).hom h₁ (firstComparison c).isIso_hom s₁,
    algebraRoof_isIso _ l₂ r₂ iT iB (secondPeriod c h).hom h₂ (secondPeriod c h).isIso_hom s₂⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple
