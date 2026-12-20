module

public import Masullo.Foundations.PrismaticSite.QCrystalline
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Envelope
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Site
public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Common
public import Masullo.PartI.Chapter3.Periods.PeriodRing.TaylorBaseChange
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Algebra

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Masullo.ADII Masullo.ADII.Scholze
open scoped NormedField Valued TensorProduct

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)

local instance nerveNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit

local instance nerveComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

open Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization
  Hab.TaylorBaseChange Scholze.ToricNerve Higher
open CochainComplex.DerivedExtensionScalars DerivedCompletion
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "B" => periodBase p.val c.C c.ε c.roots
local notation "J" => ![(p.val : W), xi p.val c.C c.ε c.roots]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Completed Habiro sections. -/
@[expose] def habiroOverPeriod : SmoothZ ⥤ DerivedCategory (ModuleCat.{1} (QBase.period c).ring) :=
  ((habiroCohomology ⋙ (totalDerivedExtensionScalars.{0,0,0}
    ((B).comp taylor)).functor) ⋙ derivedCompletionFunctor W J) ⋙ (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Completed Taylor sections. -/
@[expose] def taylorOverPeriod : SmoothZ ⥤ DerivedCategory (ModuleCat.{1} (QBase.period c).ring) :=
  ((taylorCochains ⋙ (totalDerivedExtensionScalars.{0,0,0} B).functor) ⋙
    derivedCompletionFunctor W J) ⋙ (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The first arrow after
lifting modules to the universe of the small site. -/
@[expose] def firstComparison : habiroOverPeriod c ≅ taylorOverPeriod c :=
  Functor.isoWhiskerRight (periodComparison p.val c.C c.ε c.roots) _

private theorem viaIso_fac {C : Type*} [Category* C] {X Y Z T : C} (i : X ≅ Y)
    (j : Y ≅ Z) (r : T ⟶ Z) [IsIso r] :
    (i ≪≫ j ≪≫ (asIso r).symm).hom ≫ r = i.hom ≫ j.hom := by
  simp

section Labelled
variable {R : Type} [CommRing R] [Algebra (Polynomial ℤ) R] {l : ℕ}
  {V : ToricPresentation l R} (q : Equations V)
  (A : SmoothZ) (φ : (R ⧸ Ideal.span {algebraMap (Polynomial ℤ) R h}) ≃+* A.obj)

local notation "QW" => Functor.comp
  (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat (ModuleCat W)) DerivedCategory.Q

/-- The normalized cochains of the labelled period envelope, in the
universe of derived sections. -/
@[expose] def labelledPeriod (q : Equations V) : DerivedCategory (ModuleCat.{1} (QBase.period c).ring) :=
  (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.obj
    ((periodCochains p c.C c.ε c.roots ⋙ QW).obj (cech q))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The part of the second
arrow computed by the common toric resolution. -/
@[expose] def labelledComparison (q : Equations V)
    (A : SmoothZ) (φ : (R ⧸ Ideal.span {algebraMap (Polynomial ℤ) R h}) ≃+* A.obj) :
    (taylorOverPeriod c).obj A ≅ labelledPeriod c q :=
  (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.mapIso
    (commonPeriodComparison p c.C c.ε q c.roots A φ)

/-- At a labelled presentation the missing identification has source
the *normalized* period cochains and target the *derived limit* on Δ.
Once it is supplied, the arrow to site sections uses inverse restriction. -/
@[expose] def labelledToSite (q : Equations V)
    (A : SmoothZ) (φ : (R ⧸ Ideal.span {algebraMap (Polynomial ℤ) R h}) ≃+* A.obj)
    (t : QPresentation (.period c) A) [SmallEnvelopes (.period c) A t]
    (n : labelledPeriod c q ≅ nerveTotal (smallNerve (.period c) A t))
    [IsIso (smallRes (.period c) A t)] :
    (taylorOverPeriod c).obj A ≅ (qSections (.period c)).obj A :=
  labelledComparison c q A φ ≪≫ n ≪≫ (asIso (smallRes (.period c) A t)).symm

theorem labelledToSite_restrict (t : QPresentation (.period c) A)
    [SmallEnvelopes (.period c) A t]
    (n : labelledPeriod c q ≅ nerveTotal (smallNerve (.period c) A t))
    [IsIso (smallRes (.period c) A t)] :
    (labelledToSite c q A φ t n).hom ≫ smallRes (.period c) A t =
      (labelledComparison c q A φ).hom ≫ n.hom :=
  viaIso_fac (labelledComparison c q A φ) n (smallRes (.period c) A t)

variable {R' : Type} [CommRing R'] [Algebra (Polynomial ℤ) R'] {k : ℕ}
  {V' : ToricPresentation k R'} (q' : Equations V') {A' : SmoothZ}

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Compatibility with
labelled substitutions survives the universe change. The two labelled
presentations can be chosen separately for each morphism. -/
theorem labelledComparison_natural (f : A ⟶ A')
    (ψ : (R' ⧸ Ideal.span {algebraMap (Polynomial ℤ) R' h}) ≃+* A'.obj)
    (v : Fin l → Fin k)
    (hv : ∀ i, (ψ.symm.toRingHom.comp (f.hom.hom.comp φ.toRingHom))
      (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X i))) =
        Ideal.Quotient.mk _ (V'.ε (MvPolynomial.X (v i)))) :
    (taylorOverPeriod c).map f ≫ (labelledComparison c q' A' ψ).hom =
      (labelledComparison c q A φ).hom ≫ (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map
        ((periodCochains p c.C c.ε c.roots ⋙ QW).map
          (ToricNerve.substitution q q' _ v hv)) :=
  ((ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map_commSq
    (CommSq.mk (commonPeriodComparison_natural p c.C c.ε q q' f φ ψ v c.roots hv))).w

end Labelled

section Descent

variable (b : QBase p)

/-- Both families of arrows carry a map to the same transition. -/
@[expose] def compatibleTotals {C S : Type*} [Category* C] [Category* S]
    (F G : S ⥤ C) (N : S → C) (r : ∀ R, G.obj R ⟶ N R)
    (n : ∀ R, F.obj R ≅ N R) : Prop :=
  ∀ {R T : S} (f : R ⟶ T), ∃ g : N R ⟶ N T,
      F.map f ≫ (n T).hom = (n R).hom ≫ g ∧ G.map f ≫ r T = r R ≫ g

/-- Glue isomorphisms by checking their squares on a common family of objects. -/
@[expose] def matchTotals {C S : Type*} [Category* C] [Category* S]
    (F G : S ⥤ C) (N : S → C) (r : ∀ R, G.obj R ⟶ N R)
    (n : ∀ R, F.obj R ≅ N R)
    (h : compatibleTotals F G N r n)
    [∀ R, IsIso (r R)] : F ≅ G :=
  NatIso.ofComponents (fun R => n R ≪≫ (asIso (r R)).symm) (by
    intro R T f
    obtain ⟨g, hg, hq⟩ := h f
    apply (cancel_mono (r T)).mp
    simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc, hq,
      IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id, hg])

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. When the toric computation
has descended, naturality can be verified on *simultaneous* refinements.
For each map choose a comparison of the two totals compatible with the
restriction cones and with the computed Taylor identifications. No
functorial choice of regular equations or refinement maps is necessary. -/
@[expose] def isoViaSmallRes (t : ∀ R : SmoothZ, QPresentation b R)
    [∀ R, SmallEnvelopes b R (t R)] (F : SmoothZ ⥤ DerivedCategory (ModuleCat.{1} b.ring))
    (n : ∀ R, F.obj R ≅ nerveTotal (smallNerve b R (t R)))
    (h : compatibleTotals F (qSections b)
      (fun R => nerveTotal (smallNerve b R (t R))) (fun R => smallRes b R (t R)) n)
    [∀ R, IsIso (smallRes b R (t R))] :
    F ≅ qSections b :=
  matchTotals F (qSections b) (fun R => nerveTotal (smallNerve b R (t R)))
    (fun R => smallRes b R (t R)) n h

end Descent

end Masullo.Foundations.PrismaticSite
