module

public import Masullo.PartI.Chapter2.Globalisation.PrimePowerNamedComparisons_Taylor
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite

/-!
# Arithmetic comparison on the small site

Use the adjoint of the F Taylor map and complete at the two arithmetic
parameters. The Taylor, small-site and Witt-chart objects from this point
on are common to both constructions. The comparison of the composites
does not require the Witt-chart map to be invertible.
-/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Scholze Masullo.ADII.Hab
open Masullo.Foundations.PrismaticSite Masullo.ADII.Higher
open CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped NormedField Valued TensorProduct
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "W(" p "," c ")" => WittVector (Subtype.val p) (PreTilt (valuationRing (Cyclo.C c)) (Subtype.val p))
local notation "B(" p "," c ")" => periodBase (Subtype.val p) (Cyclo.C c) (Cyclo.ε c) (Cyclo.roots c)
local notation "params(" p "," c ")" =>
  ![((Subtype.val p : ℕ) : W(p,c)), xi (Subtype.val p) (Cyclo.C c) (Cyclo.ε c) (Cyclo.roots c)]

local instance periodNonunitF
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance periodCompleteF
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

/-- The arithmetic specialized F functor in the universe of small-site sections. -/
@[expose] def envelopeOverPeriod
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) :
    smoothZ.FullSubcategory ⥤ DerivedCategory (ModuleCat.{1} (QBase.period c).ring) :=
  ((envelopeCohomology dataF ⋙ (totalDerivedExtensionScalars.{0,0,0}
    ((B(p,c)).comp taylor)).functor) ⋙ derivedCompletionFunctor W(p,c) params(p,c)) ⋙
      (ModuleCat.uliftFunctor.{1,0} W(p,c)).mapDerivedCategory

@[expose] def overPeriodChange
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) : habiroOverPeriod c ⟶ envelopeOverPeriod c :=
  Functor.whiskerRight (Functor.whiskerRight (Functor.whiskerRight cohomologyChange
    (totalDerivedExtensionScalars.{0,0,0} ((B(p,c)).comp taylor)).functor)
    (derivedCompletionFunctor W(p,c) params(p,c))) (ModuleCat.uliftFunctor.{1,0} W(p,c)).mapDerivedCategory

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. First arrow in the F model. -/
@[expose] def firstComparisonF
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) : envelopeOverPeriod c ⟶ taylorOverPeriod c :=
  Functor.whiskerRight (Functor.whiskerRight (baseChangeMapF B(p,c))
    (derivedCompletionFunctor W(p,c) params(p,c))) (ModuleCat.uliftFunctor.{1,0} W(p,c)).mapDerivedCategory

theorem firstComparisonF_change
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) :
    overPeriodChange c ≫ firstComparisonF c = (firstComparison c).hom := by
  let L := (ModuleCat.uliftFunctor.{1,0} W(p,c)).mapDerivedCategory
  exact (Functor.whiskerRight_comp _ _ L).symm.trans
    (congrArg (Functor.whiskerRight · L) (periodComparisonF p.val c.C c.ε c.roots).2)

theorem firstComparisonF_iso
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) : IsIso (firstComparisonF c) := by
  exact (Functor.isoWhiskerRight (@asIso _ _ _ _ _ (periodComparisonF p.val c.C c.ε c.roots).1)
    (ModuleCat.uliftFunctor.{1,0} W(p,c)).mapDerivedCategory).isIso_hom


/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The two paths to
the specified Witt-chart target coincide, for each compatible choice of
the two geometric computations. Under the isomorphism hypothesis of the
small-site comparison both F arrows compose to an isomorphism. -/
theorem secondComparison_change
    {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    (t : (R : smoothZ.FullSubcategory) → QPresentation (.period c) R)
    [∀ R, SmallEnvelopes (.period c) R (t R)]
    (n : (R : smoothZ.FullSubcategory) → (taylorOverPeriod c).obj R ≅ nerveTotal (smallNerve (.period c) R (t R)))
    [∀ R, IsIso (smallRes (.period c) R (t R))]
    {I J : Type 1} [SmallCategory I] [SmallCategory J]
    (π : I ⥤ J) (j : J ⥤ AsSmall.{1} smoothZ.FullSubcategory)
    (D V : I ⥤ CochainComplex (ModuleCat.{0} (Ainf c)) ℤ)
    (X : (i : I) → WittChart c (AsSmall.down.obj (j.obj (π.obj i))))
    (hn : smallCompatible (.period c) t (taylorOverPeriod c) n)
    (u : ∀ i, D.obj i = (X i).source) (v : ∀ i, V.obj i = (X i).target)
    (compat : ∀ i i' (f : i ⟶ i'), D.map f ≫ onChart c π j D V X u v i' =
      onChart c π j D V X u v i ≫ V.map f)
    (a : qSections (.period c) ≅ (chartSections π j (Ainf c)).obj D)
    (e : ∀ R, ((chartSections π j (Ainf c)).obj V).obj R ≅ bmsSectionsObj c R) :
    let b := secondComparison c t n π j D V X hn u v compat a e
    overPeriodChange c ≫ firstComparisonF c ≫ b = (firstComparison c).hom ≫ b ∧
      (IsIso (periodMapDerived c π j D V X u v compat a e) → IsIso (firstComparisonF c ≫ b)) := by
  intro b
  refine ⟨(Category.assoc _ _ _).symm.trans (congrArg (· ≫ b) (firstComparisonF_change c)), ?_⟩
  intro h
  exact IsIso.comp_isIso' (firstComparisonF_iso c)
    (secondComparison_isIso c t n π j D V X hn u v compat a e h)

end Masullo.Complete.Globalisation
