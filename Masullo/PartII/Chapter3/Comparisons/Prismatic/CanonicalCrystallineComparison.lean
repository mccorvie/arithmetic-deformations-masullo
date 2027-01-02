module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartCechClosureAbelian
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedSourceComparison
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedFibreComparison
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionChoices_Primewise

/-!
# The canonical additive comparison with crystalline sections

Paper: Complete Theorem II.3.8.2.1, pp. 208–209, (II.3.8.2.3). The two arrows
are computed in D(S). Changes of labels act on the integral row, its reduction
and the resolved sections. The last map is inverse to Čech–Alexander evaluation
on the coherent tower.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CanonicalComparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory Crystalline TauCeti
open Masullo.Foundations.PrismaticSite
open ProjectionBC ProjectionDescent Prismatic MarkedDescent
open CrystallineTower CrystallineTower.Marked CrystallineTower.Coherent CrystallineTower.SiteTower
open CrystallineTower.Finite CrystallineTower.Evaluation CrystallineTower.CechClosureAbelian
attribute [local instance] HasDerivedCategory.standard crystallineBaseFactPrime

universe u

section Global

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes} {N : Normalization G}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]

local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk Iₚ) ρ
local notation "special" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "Crys" => @crystallineSections p S _ Iₚ γ _ special (crystallineBaseAlgebra p N)
  (Ideal.mem_span_singleton_self _)
local notation "π" => crystallineProjection p N
local notation "ΔΓ" => RGammaDelta (completedBP p N) (adamsOver p N f)

variable (M : MarkedFamily p N f) (K : InjectiveResolution M.fibreModules)

section Twisted

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The marked presentation of
the twisted prismatic sections commutes with every lift of the label change. -/
theorem twistedPresentation_change {P : MarkedFamily p N f}
    {L : InjectiveResolution P.fibreModules}
    (x : InjectiveResolution.Hom K L (MarkedFamily.fibreModuleMap (M.change P))) :
    (Fibre.twistedSectionsIso M K (markedSourceComparison M)).hom ≫ Marked.largeMap x =
      (Fibre.twistedSectionsIso P L (markedSourceComparison P)).hom :=
  Fibre.twistedSectionsIso_change _ _ (markedSourceComparison_change M P) x

/-- The comparison computed with the named twisted sections isomorphism. -/
def twistedComparison : twistedPrismaticSections p N f ≅ Crys :=
  prismaticCrystallineIso K (Fibre.twistedSectionsIso M K (markedSourceComparison M))

/-- The lift used in the square exists for every pair of resolutions. -/
theorem twistedComparison_change (P : MarkedFamily p N f)
    (L : InjectiveResolution P.fibreModules) :
    twistedComparison M K = twistedComparison P L :=
  let x := Coherent.extension (MarkedFamily.fibreModuleMap (M.change P)) K L
  prismaticCrystallineIso_change K _ (M.change_keepsLabels P) x _
    (twistedPresentation_change M K x)

variable (p N f) in
/-- There is exactly one comparison agreeing with every named presentation.
The default marked family and its fibre resolution supply a test for uniqueness. -/
theorem twistedComparison_unique :
    ∃! e : twistedPrismaticSections p N f ≅ Crys, ∀ (P : MarkedFamily p N f)
      (L : InjectiveResolution P.fibreModules), e = twistedComparison P L := by
  let P := globalFamily p N f
  exact ⟨twistedComparison P P.fibreResolution, twistedComparison_change P P.fibreResolution,
    fun _ h => h P P.fibreResolution⟩

end Twisted

/-- The three factors of the marked presentation, kept visible for cancellation
against the first arrow. The defining equation of `Fibre.twistedSectionsIso`
is unavailable across the module boundary. -/
@[expose] def markedPresentation : twistedPrismaticSections p N f ≅ M.sections K := by
  let := instCocontinuous_of_bs_3_12 (π)
  exact (globalProjectionComparison p N f (Iso.refl (ΔΓ))).symm ≪≫
    (ext π).mapIso (markedSourceComparison M) ≪≫ Fibre.sectionsIso M K

section Naturality

private theorem paste {C : Type*} [Category* C] {U V W Y Z T : C}
    (b : U ≅ V) (a : V ≅ W) (d : V ≅ Y) (s : W ≅ Z) (t : Y ≅ T)
    {g : W ⟶ Y} {r : Z ⟶ T} (h : a.hom ≫ g = d.hom)
    (w : g ≫ t.hom = s.hom ≫ r) :
    (b ≪≫ a ≪≫ s).hom ≫ r = (b ≪≫ d ≪≫ t).hom := by
  simp only [Iso.trans_hom, Category.assoc]
  rw [← w, ← Category.assoc a.hom, h]

/-- The integral square after scalar extension pastes with the resolution
square, for every map of resolutions over the given change of labels. -/
theorem markedPresentation_change {P : MarkedFamily p N f}
    {L : InjectiveResolution P.fibreModules}
    (x : InjectiveResolution.Hom K L (MarkedFamily.fibreModuleMap (M.change P))) :
    (markedPresentation M K).hom ≫ Marked.largeMap x = (markedPresentation P L).hom := by
  let := instCocontinuous_of_bs_3_12 (π)
  exact paste (globalProjectionComparison p N f (Iso.refl (ΔΓ))).symm
    ((ext π).mapIso (markedSourceComparison M)) ((ext π).mapIso (markedSourceComparison P))
    (Fibre.sectionsIso M K) (Fibre.sectionsIso P L)
    (markedSourceComparison_ext_change M P) (Fibre.sectionsIso_change x)

end Naturality

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The second arrow via the
marked complex for any choice of labels and resolution. -/
@[expose] def markedComparison : twistedPrismaticSections p N f ≅ Crys :=
  prismaticCrystallineIso K (markedPresentation M K)

/-- Simultaneous independence of the marked family and its fibre resolution. -/
theorem markedComparison_change (P : MarkedFamily p N f)
    (L : InjectiveResolution P.fibreModules) :
    markedComparison M K = markedComparison P L :=
  let x := Coherent.extension (MarkedFamily.fibreModuleMap (M.change P)) K L
  prismaticCrystallineIso_change K _ (M.change_keepsLabels P) x _
    (markedPresentation_change M K x)

variable (p N f) in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The canonical second arrow
from sections of the twist to crystalline sections of the original special fibre. -/
def canonicalComparison : twistedPrismaticSections p N f ≅ Crys :=
  let P := globalFamily p N f
  markedComparison P P.fibreResolution

/-- Every presentation computes the canonical arrow. -/
theorem canonicalComparison_eq :
    canonicalComparison p N f = markedComparison M K :=
  markedComparison_change _ _ M K

variable (p N f) in
/-- The prescription on all marked presentations determines the isomorphism uniquely. -/
theorem canonicalComparison_unique (e : twistedPrismaticSections p N f ≅ Crys)
    (h : ∀ (P : MarkedFamily p N f) (L : InjectiveResolution P.fibreModules),
      e = markedComparison P L) :
    e = canonicalComparison p N f :=
  h (globalFamily p N f) (globalFamily p N f).fibreResolution

/-- The canonical map agrees with the named presentation in every resolution. -/
theorem canonicalComparison_twisted :
    canonicalComparison p N f = twistedComparison M K := by
  refine (canonicalComparison_eq M K).trans ?_
  exact congrArg (prismaticCrystallineIso K)
    (Fibre.twistedSectionsIso_factor M K (markedSourceComparison M)).symm

section Precision

local notation:max "red" m:arg => Ideal.Quotient.mk (Iₚ ^ m)
local notation:max "PD" m:arg => finitePDQuotientDiagram p N f m

/-- At precision n+1 the twisted sections presentation gives the reduction
map after applying the given Čech–Alexander extension. -/
theorem twistedComparison_precision (n : ℕ) (L : InjectiveResolution (M.quotientModules (n+1)))
    (H : InjectiveResolution (PD (n+1)))
    {T : InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
      ModuleCat.restrictScalars (red (n+1)))}
    (y : FibreExtension (chartEvaluation p N f) n T) :
    letI := crystallineBaseAlgebra p N
    (twistedComparison M K).hom ≫ leg p γ special n ≫
      (finiteComplexIso p γ special n).hom ≫ Q.map (cechAlexander y) ≫
        (restrictedLevelIso (red (n+1)) T H).hom =
      (Fibre.twistedSectionsIso M K (markedSourceComparison M)).hom ≫ M.sectionLeg n K L ≫
        (Functor.mapDerivedCategory (ModuleCat.restrictScalars.{u+1} (red (n+1)))).map
          (M.levelSectionIso n L H).hom :=
  prismaticCrystallineIso_precision K _ n L H y

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Projection of the canonical
comparison followed by Čech–Alexander evaluation is the marked reduction at
every positive precision, for every extension and choice of resolutions. -/
theorem canonicalComparison_precision (n : ℕ) (L : InjectiveResolution (M.quotientModules (n+1)))
    (H : InjectiveResolution (PD (n+1)))
    {T : InjectiveResolution ((pdPrecision p N f).diagram (n+1) ⋙
      ModuleCat.restrictScalars (red (n+1)))}
    (y : FibreExtension (chartEvaluation p N f) n T) :
    letI := crystallineBaseAlgebra p N
    (canonicalComparison p N f).hom ≫ leg p γ special n ≫
      (finiteComplexIso p γ special n).hom ≫ Q.map (cechAlexander y) ≫
        (restrictedLevelIso (red (n+1)) T H).hom =
      (markedPresentation M K).hom ≫ M.sectionLeg n K L ≫
        (Functor.mapDerivedCategory (ModuleCat.restrictScalars.{u+1} (red (n+1)))).map
          (M.levelSectionIso n L H).hom := by
  rw [canonicalComparison_eq M K]
  exact prismaticCrystallineIso_precision K (markedPresentation M K) n L H y

end Precision
end Global

section Composition

private theorem cancelProjection {C : Type*} [Category* C] {U V W Z : C}
    {a : U ≅ W} {c : W ≅ Z} (i : U ≅ V) (b : V ≅ W) (s : V ≅ Z)
    (ha : a = i ≪≫ b) (hc : c = b.symm ≪≫ s) :
    a ≪≫ c = i ≪≫ s := by
  rw [ha, hc, Iso.trans_assoc, Iso.self_symm_id_assoc]

end Composition

section Joint

open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted
attribute [local instance] instCocontinuous_of_bs_3_12

variable (p : Nat.Primes) {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  (J : JointCompletion N) [Smooth f]

local notation "π" => crystallineProjection p J.normalization
local notation "f̂" => J.structureMap f
local notation "ΔΓ" => RGammaDelta (completedBP p J.normalization)
  (adamsOver p J.normalization f̂)
local notation "α" => adamsAlphaB f N k p J
local notation "first" => globalPrimewiseProjection p f N k J
local notation "second" => canonicalComparison p J.normalization f̂
local notation "baseChange" => globalProjectionComparison p J.normalization f̂ (Iso.refl (ΔΓ))

local instance smoothJoint : Smooth f̂ := (J.smooth_structureMap_iff f).mpr inferInstance

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The first arrow is inverse
primewise descent followed by geometric base change for the Adams pullback. -/
theorem first_factor :
    first = (ext π).mapIso (α).symm ≪≫ baseChange := by
  symm
  have h := globalProjectionComparison_change p J.normalization f̂ (α) (Iso.refl (ΔΓ))
    (α).symm (Iso.self_symm_id _)
  refine h.trans (Iso.ext ?_)
  exact (globalProjectionComparison_hom p J.normalization f̂ (α)).trans
    (globalPrimewiseProjection_hom p f N k J).symm

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Factoring both named arrows
of (II.3.8.2.3) on the joint completion cancels geometric base change from
their composite. The formula holds for every marked family and resolution. -/
theorem comparison_pair :
    first = (ext π).mapIso (α).symm ≪≫ baseChange ∧
    ∀ (M : MarkedFamily p J.normalization f̂) (K : InjectiveResolution M.fibreModules),
      second = (baseChange).symm ≪≫ (ext π).mapIso (markedSourceComparison M) ≪≫
        Fibre.sectionsIso M K ≪≫ canonicalCrystallineIso K ∧
      first ≪≫ second = (ext π).mapIso (α).symm ≪≫
        (ext π).mapIso (markedSourceComparison M) ≪≫
        Fibre.sectionsIso M K ≪≫ canonicalCrystallineIso K := by
  refine ⟨first_factor p f N k J, fun M K => ?_⟩
  have hs : second = (baseChange).symm ≪≫ (ext π).mapIso (markedSourceComparison M) ≪≫
      Fibre.sectionsIso M K ≪≫ canonicalCrystallineIso K := by
    refine (canonicalComparison_eq M K).trans ?_
    exact (Iso.trans_assoc _ _ _).trans (congrArg (Iso.trans (baseChange).symm)
      (Iso.trans_assoc _ _ _))
  exact ⟨hs, cancelProjection _ _ _ (first_factor p f N k J) hs⟩

section Changes

private theorem transport {C : Type*} [Category* C] {U V W Z : C}
    (t : U ≅ V) (a : U ≅ W) (b : V ≅ W) (c : W ≅ Z) (h : t ≪≫ b = a) :
    t ≪≫ b = a ∧ (a.symm ≪≫ t ≪≫ b) ≪≫ c = c ∧ t ≪≫ b ≪≫ c = a ≪≫ c := by
  refine ⟨h, ?_, ?_⟩
  · rw [h, Iso.symm_self_id, Iso.refl_trans]
  · rw [← Iso.trans_assoc, h]

/-- Under any isomorphism to another chart system the induced identification
of the middle term fixes the second arrow, and the composite commutes with
the same change of cochains as the first arrow. -/
theorem comparison_charts {k₁ : AllOrders.Choice} (M : MarkedCharts f N k₁ p J)
    (r : (markedCharts f N k p J).test ≅ M.test) :
    let t := (ext π).mapIso ((total (CompletedBase J.prism p)).mapIso (chartAlgebraIso r))
    t ≪≫ projectionOnCharts M = first ∧
    ((first).symm ≪≫ t ≪≫ projectionOnCharts M) ≪≫ second = second ∧
    t ≪≫ projectionOnCharts M ≪≫ second = first ≪≫ second :=
  transport _ _ _ _ (globalPrimewiseProjection_charts f N k p J M r)

/-- Changing fractions respects both arrows and the composite, with the
transition on the reduced source induced by the marked cochains. -/
theorem comparison_fractions (k₁ : AllOrders.Choice) :
    let t := (ext π).mapIso (chartTransition (markedCharts f N k p J) (markedCharts f N k₁ p J))
    let b := globalPrimewiseProjection p f N k₁ J
    t ≪≫ b = first ∧ ((first).symm ≪≫ t ≪≫ b) ≪≫ second = second ∧
    t ≪≫ b ≪≫ second = first ≪≫ second :=
  transport _ _ _ _ (globalPrimewiseProjection_fractions f N k k₁ p J)

/-- The unique identification of joint completions respects both arrows
and their composite, including the coefficient category. -/
theorem comparison_joint (J₁ : JointCompletion N) :
    HEq first (globalPrimewiseProjection p f N k J₁) ∧
    HEq second (canonicalComparison p J₁.normalization (J₁.structureMap f)) ∧
    HEq (first ≪≫ second) (globalPrimewiseProjection p f N k J₁ ≪≫
      canonicalComparison p J₁.normalization (J₁.structureMap f)) := by
  refine ⟨globalPrimewiseProjection_joint p f N k J J₁, ?_⟩
  obtain rfl := jointCompletion_unique J J₁
  exact ⟨HEq.rfl, HEq.rfl⟩

end Changes

/-- Paper: Complete Theorem II.3.8.2.1, pp. 208–209, (II.3.8.2.3).
For every smooth scheme, the named pair of additive equivalences has the
following factorizations and simplified composite. The same identifications
of charts, fractions and joint completions preserve the entire pair. -/
theorem canonicalCrystallineComparison :
    Nonempty (JointCompletion N) ∧
    ∀ (c : AllOrders.Choice) (D : JointCompletion N),
      let g := D.structureMap f
      let q := crystallineProjection p D.normalization
      let a := globalPrimewiseProjection p f N c D
      let b := canonicalComparison p D.normalization g
      let i := (ext q).mapIso (adamsAlphaB f N c p D).symm
      let d := globalProjectionComparison p D.normalization g
        (Iso.refl (RGammaDelta (completedBP p D.normalization) (adamsOver p D.normalization g)))
      a = i ≪≫ d ∧
      (∀ (M : MarkedFamily p D.normalization g) (K : InjectiveResolution M.fibreModules),
        let s := (ext q).mapIso (markedSourceComparison M) ≪≫
          Fibre.sectionsIso M K ≪≫ canonicalCrystallineIso K
        b = d.symm ≪≫ s ∧ a ≪≫ b = i ≪≫ s) ∧
      (∀ {c₁ : AllOrders.Choice} (M : MarkedCharts f N c₁ p D)
          (r : (markedCharts f N c p D).test ≅ M.test),
        let t := (ext q).mapIso ((total (CompletedBase D.prism p)).mapIso (chartAlgebraIso r))
        t ≪≫ projectionOnCharts M = a ∧
        (a.symm ≪≫ t ≪≫ projectionOnCharts M) ≪≫ b = b ∧
        t ≪≫ projectionOnCharts M ≪≫ b = a ≪≫ b) ∧
      (∀ c₁ : AllOrders.Choice,
        let t := (ext q).mapIso (chartTransition (markedCharts f N c p D) (markedCharts f N c₁ p D))
        let a₁ := globalPrimewiseProjection p f N c₁ D
        t ≪≫ a₁ = a ∧ (a.symm ≪≫ t ≪≫ a₁) ≪≫ b = b ∧ t ≪≫ a₁ ≪≫ b = a ≪≫ b) ∧
      (∀ D₁ : JointCompletion N,
        let a₁ := globalPrimewiseProjection p f N c D₁
        let b₁ := canonicalComparison p D₁.normalization (D₁.structureMap f)
        HEq a a₁ ∧ HEq b b₁ ∧ HEq (a ≪≫ b) (a₁ ≪≫ b₁)) := by
  refine ⟨exists_jointCompletion N, fun c D => ?_⟩
  obtain ⟨ha, hb⟩ := comparison_pair p f N c D
  exact ⟨ha, hb, fun {_} M r => comparison_charts p f N c D M r,
    comparison_fractions p f N c D, comparison_joint p f N c D⟩

end Joint

end Masullo.ADIV.PrimeComparison.CanonicalComparison
