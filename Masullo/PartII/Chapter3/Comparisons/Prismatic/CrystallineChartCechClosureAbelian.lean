module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCechClosureAbelian_Comparison
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Crystalline

/-!
# The crystalline arrow on X

Paper: Complete Theorem II.3.8.2.1, p. 208, (II.3.8.2.3). The crystalline arrow in
a marked presentation is the inverse of evaluation on the coherent tower, transported
to the marked sections. We separate this construction from the choice of presentation
of the prismatic sections of the twist.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.CechClosureAbelian

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory Crystalline TauCeti
open Masullo.Foundations.PrismaticSite
open ProjectionBC ProjectionDescent Prismatic Marked Coherent SiteTower
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation
attribute [local instance] HasDerivedCategory.standard crystallineBaseFactPrime

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes} {N : Normalization G}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "𝐐" => crystallineBP p N
local notation "𝐓" => twistedOver (PrismCat.prism (ObjectProperty.FullSubcategory.obj 𝐐))
  (crystallineBP_isCrystalline p N) (pullback.snd f (Spec.map (CommRingCat.ofHom
    (ordinaryResidue p G))))
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk Iₚ) ρ
local notation "special" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation:max "red" m:arg => Ideal.Quotient.mk (Iₚ ^ m)
local notation:max "PD" m:arg => finitePDQuotientDiagram p N f m

variable (p N f) in
/-- The middle term of (II.3.8.2.3) with its coefficient category written over S. -/
@[expose] def twistedPrismaticSections : DerivedCategory (ModuleCat.{u+1} S) :=
  RGammaDelta 𝐐 𝐓

section Composition

private theorem change_model {C : Type*} [Category* C] {W X Y Z : C}
    (e : W ≅ X) (d : W ≅ Y) (b : X ≅ Z) (c : Y ≅ Z)
    (a : X ⟶ Y) (h : e.hom ≫ a = d.hom) (k : a ≫ c.hom = b.hom) :
    e ≪≫ b = d ≪≫ c := by
  apply Iso.ext
  rw [Iso.trans_hom, Iso.trans_hom, ← h, Category.assoc, k]

private theorem project_model {C : Type*} [Category* C] {W X Y Z : C}
    (e : W ≅ X) (b : X ≅ Y) {c : Y ⟶ Z} {d : X ⟶ Z} (k : b.hom ≫ c = d) :
    (e ≪≫ b).hom ≫ c = e.hom ≫ d := by
  rw [Iso.trans_hom, Category.assoc, k]

end Composition

section Presentation

variable {M M₂ : MarkedFamily p N f} (K : InjectiveResolution M.fibreModules)
  (e : twistedPrismaticSections p N f ≅ M.sections K)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The second equivalence of (II.3.8.2.3)
in D(S), computed in a specified marked presentation of the twisted prismatic sections. -/
@[expose] def prismaticCrystallineIso :
    twistedPrismaticSections p N f ≅
      @crystallineSections p S _ Iₚ γ _ special (crystallineBaseAlgebra p N)
        (Ideal.mem_span_singleton_self _) :=
  e ≪≫ canonicalCrystallineIso K

/-- Compatible presentations related by a label-preserving map give the same arrow. -/
theorem prismaticCrystallineIso_change
    {a : M.algebras ⟶ M₂.algebras} (ha : MarkedFamily.KeepsLabels a)
    {L : InjectiveResolution M₂.fibreModules}
    (x : InjectiveResolution.Hom K L (MarkedFamily.fibreModuleMap a))
    (d : twistedPrismaticSections p N f ≅ M₂.sections L) (h : e.hom ≫ largeMap x = d.hom) :
    prismaticCrystallineIso K e = prismaticCrystallineIso L d :=
  change_model e d (canonicalCrystallineIso K) (canonicalCrystallineIso L) (largeMap x) h
    (canonicalCrystallineIso_natural K ha x)

/-- The precision projection of the comparison agrees with the reduction of the
prismatic presentation after the actual Čech–Alexander map. -/
theorem prismaticCrystallineIso_precision (n : ℕ)
    (L : InjectiveResolution (M.quotientModules (n+1))) (H : InjectiveResolution (PD (n+1)))
    {T : InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
      ModuleCat.restrictScalars (red (n+1)))}
    (y : FibreExtension (chartEvaluation p N f) n T) :
    letI := crystallineBaseAlgebra p N
    (prismaticCrystallineIso K e).hom ≫ leg p γ special n ≫
      (finiteComplexIso p γ special n).hom ≫ Q.map (cechAlexander y) ≫
        (restrictedLevelIso (red (n+1)) T H).hom =
      e.hom ≫ M.sectionLeg n K L ≫
        (Functor.mapDerivedCategory (ModuleCat.restrictScalars.{u+1} (red (n+1)))).map
          (M.levelSectionIso n L H).hom :=
  project_model e (canonicalCrystallineIso K) (canonicalCrystallineIso_precision K n L H y)

end Presentation

variable (p N f)

/-- The default marked family used to present the twist. -/
def globalFamily : MarkedFamily p N f :=
  (markedFamily_nonempty p N f).some

/-- A choice of the prismatic presentation supplied by marked descent. -/
def globalPresentation :
    twistedPrismaticSections p N f ≅ (globalFamily p N f).sections (globalFamily p N f).fibreResolution :=
  (MarkedDescent.markedTwistSections (globalFamily p N f) (globalFamily p N f).fibreResolution).some

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The global equivalence in D(S) for
smooth X, using the chosen prismatic presentation and canonical crystalline map. -/
def globalCrystallineIso :
    twistedPrismaticSections p N f ≅
      @crystallineSections p S _ Iₚ γ _ special (crystallineBaseAlgebra p N)
        (Ideal.mem_span_singleton_self _) :=
  prismaticCrystallineIso (globalFamily p N f).fibreResolution (globalPresentation p N f)

/-- Recover the canonical comparison by expressing the global arrow in its marked model. -/
theorem globalCrystallineIso_factor :
    (globalPresentation p N f).inv ≫ (globalCrystallineIso p N f).hom =
      (canonicalCrystallineIso (globalFamily p N f).fibreResolution).hom :=
  Iso.inv_hom_id_assoc (globalPresentation p N f)
    (canonicalCrystallineIso (globalFamily p N f).fibreResolution).hom

end Masullo.ADIV.PrimeComparison.CrystallineTower.CechClosureAbelian
