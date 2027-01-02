module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPrismaticAOmega_Pull
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Ready
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization

/-!
# The coherent finite-cover form of BS Theorem 17.2

Paper: Complete Theorems I.3.5.3.1–I.3.5.3.3, pp. 102–105; BS Theorem 17.2
(`PrismaticAOmegaComp`), pp. 117–120. The comparison is stated on the common
intersection poset of a finite affine cover, between the coherent q-crystalline
diagram and the coherent diagram of derived formal AΩ sections. The affine
isomorphism is extracted on the one-chart cover of a spectrum. No literature
theorem is asserted in this module.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Limits Opposite AlgebraicGeometry
open Stacks.DerivedFunctor
open Masullo.ADII Hab.TaylorNatural Masullo.Complete.BettiLattices FiniteAffines
open Masullo.Foundations.PrismaticSite PullbackClosure IntegralQPeriod InvertMu
open EnlargedKummer
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "Sp(" R ")" => smoothSpec.obj (op R)

section Pasting

variable {C : Type*} [Category* C]

private theorem pasteCover {A B B' F G G' SY SX : C}
    (p : A ⟶ B) (m : B ⟶ B') (iX : B' ⟶ G') (iY : A ⟶ F) (pf : F ⟶ G) (iY' : B ⟶ G)
    (n : G ⟶ G') (dX : SX ≅ G') (dY : SY ≅ F) (s : SY ⟶ SX)
    (hn : p ≫ iY' = iY ≫ pf) (hq : m ≫ iX = iY' ≫ n) (hc : s ≫ dX.hom = dY.hom ≫ pf ≫ n) :
    p ≫ m ≫ iX ≫ dX.inv = (iY ≫ dY.inv) ≫ s := by
  have hc' : dY.inv ≫ s = pf ≫ n ≫ dX.inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% hc, Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, hc', reassoc_of% hq, reassoc_of% hn]

private theorem pasteGlobal {P P' Q Q' R R' S S' : C}
    (g : P ⟶ P') (a : P ≅ Q) (a' : P' ≅ Q') (y : Q ⟶ Q') (b : Q ≅ R) (b' : Q' ≅ R')
    (z : R ⟶ R') (e : R ≅ S) (e' : R' ≅ S') (w : S ⟶ S')
    (h₁ : g ≫ a'.hom = a.hom ≫ y) (h₂ : y ≫ b'.hom = b.hom ≫ z) (h₃ : z ≫ e'.hom = e.hom ≫ w) :
    g ≫ (a' ≪≫ b' ≪≫ e').hom = (a ≪≫ b ≪≫ e).hom ≫ w := by
  simp only [Iso.trans_hom, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]

private theorem eq_id_of_square {X Y : C} (g : X ⟶ X) (e : X ≅ Y) (s : Y ⟶ Y)
    (hg : g = 𝟙 X) (h : g ≫ e.hom = e.hom ≫ s) : s = 𝟙 Y := by
  subst hg
  rw [Category.id_comp] at h
  exact (cancel_epi e.hom).mp (h.symm.trans (Category.comp_id _).symm)

private theorem iso_eq_of_square {X Y : C} (g : X ⟶ X) (e e' : X ≅ Y) (s : Y ⟶ Y)
    (hg : g = 𝟙 X) (hs : s = 𝟙 Y) (h : g ≫ e.hom = e'.hom ≫ s) : e = e' := by
  subst hg hs
  rw [Category.id_comp, Category.comp_id] at h
  exact Iso.ext h

end Pasting

section Spectrum

variable (R : SmoothZ)

/-- The unique intersection of the one-chart cover of a spectrum. -/
@[expose] def spectrumTop : (spectrumCover R).intersections :=
  ⟨Set.univ, ⟨(), trivial⟩⟩

/-- The unique intersection is initial. -/
def spectrumTopInitial : IsInitial (spectrumTop R) :=
  IsInitial.ofUniqueHom
    (fun t => homOfLE (fun x _ => by
      obtain ⟨y, hy⟩ := t.property
      have : x = y := Subsingleton.elim (α := Unit) x y
      exact this ▸ hy))
    (fun _ _ => Subsingleton.elim _ _)

/-- On the one-chart cover the restriction to the unique intersection is an
isomorphism of smooth algebras. -/
theorem spectrumTop_restriction_iso :
    IsIso (periodRestriction R (spectrumCover R) (spectrumTop R)) := by
  let g := (periodRestriction R (spectrumCover R) (spectrumTop R)).hom
  have h : IsIso (Scheme.Spec.map g.op) := by
    change IsIso (Spec.map (Spec.preimage ((charts Sp(R) (spectrumCover R)).obj
      (spectrumTop R)).unop.hom))
    erw [Spec.map_preimage]
    have aux (U : (Spec R.obj).Opens) (h : IsAffineOpen U) (ht : U = ⊤) :
        IsIso h.fromSpec := by
      subst U
      rw [IsAffineOpen.fromSpec_top]
      infer_instance
    exact aux _ ((spectrumCover R).affine_meet _) (top_unique
      ((spectrumCover R).le_meet (fun _ _ => le_rfl)))
  have : IsIso g.op := isIso_of_reflects_iso g.op Scheme.Spec
  have : IsIso g := isIso_of_op _
  exact ⟨ObjectProperty.homMk (inv g), ObjectProperty.hom_ext _ (IsIso.hom_inv_id g),
    ObjectProperty.hom_ext _ (IsIso.inv_hom_id g)⟩

end Spectrum

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

/-- Paper: Complete I.3.5.3.2, p. 103. On the one-chart cover of a spectrum the
unbounded derived limit is derived evaluation at the unique intersection. -/
def coverDerivedLimitUniqueIso (E : SmoothZ) :
    coverDerivedLimit (spectrumCover E).intersections (Ainf c) ≅
      ((evaluation (spectrumCover E).intersections (ModuleCat.{1} (Ainf c))).obj
        (spectrumTop E)).mapDerivedCategory :=
  coverDerivedLimitInitialIso (Ainf c) (spectrumTopInitial E)

/-- Paper: BS Theorem 17.2, p. 117. The affine isomorphism extracted from a
coherent diagram isomorphism on the one-chart cover of a spectrum. -/
def affineIsoOfCoherent
    (α : ∀ (Y : SmSch) (U : FiniteAffines Y.obj) (D : QIntegralModel c Y),
      qDiagram (.period c) Y U ≅ formalCoverDiagram c Y U D)
    (E : SmoothZ) :
    (qSections (.period c)).obj E ≅ formalSections c (smoothModel c E) :=
  have := spectrumTop_restriction_iso E
  (qSections (.period c)).mapIso (asIso (periodRestriction E (spectrumCover E) (spectrumTop E))) ≪≫
    (qDiagramAt (.period c) Sp(E) (spectrumCover E) (spectrumTop E)).symm ≪≫
    (coverDerivedLimitUniqueIso c E).symm.app (qDiagram (.period c) Sp(E) (spectrumCover E)) ≪≫
    (coverDerivedLimit (spectrumCover E).intersections (Ainf c)).mapIso
      (α Sp(E) (spectrumCover E) (.ofAffine c E)) ≪≫
    (formalCoverDescent c Sp(E) (spectrumCover E) (.ofAffine c E)).symm

/-- Paper: BS Theorem 17.2 (`PrismaticAOmegaComp`), pp. 117–120 (`prisms.tex:3646–3741`).
Coherent comparison on the common finite-cover intersection poset `U.intersections` between
the q-crystalline diagram `qDiagram (.period c) Y U` and the formal `AΩ` restriction diagram
`formalCoverDiagram c Y U D`, natural in all refinements of covers and compatible morphisms
of integral models, and normalized on every very-small framed affine enlargement by the
explicit q-crystalline → continuous Witt → pro-étale Čech arrow after inverting `μ`. -/
structure CoherentPrismaticAOmegaComparisonData where
  iso : ∀ (Y : SmSch) (U : FiniteAffines Y.obj) (D : QIntegralModel c Y),
    qDiagram (.period c) Y U ≅ formalCoverDiagram c Y U D
  natural : ∀ {X Y : SmSch} (f : X ⟶ Y)
    {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj}
    (r : Refinement V U f.hom)
    (D : QIntegralModel c X) (E : QIntegralModel c Y)
    (v : D.Z ⟶ E.Z) (ha : v ≫ E.a = D.a) (hπ : v ≫ E.π = D.π ≫ f.hom),
    qDiagramPullMap (.period c) f r ≫ (iso X V D).hom =
      ((Functor.whiskeringLeft V.intersections U.intersections
        (ModuleCat.{1} (Ainf c))).obj r.reindex).mapDerivedCategory.map (iso Y U E).hom ≫
      formalCoverPull c f r D E v ha hπ
  localized_eq : ∀ {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))],
    (invertMu (periodMu c)).map (affineIsoOfCoherent c iso E).hom ≫
        (formalToProEtaleLocalized c E).hom =
      (invertMu (periodMu c)).map (directContinuous c F s ≫ periodCechToModel c F s)

/-- Paper: BS Theorem 17.2 (`PrismaticAOmegaComp`), pp. 117–120.
Existence of the coherent finite-cover comparison data. -/
@[expose] def CoherentPrismaticAOmegaComparison : Prop :=
  Nonempty (CoherentPrismaticAOmegaComparisonData c)

/-- Paper: BS Theorem 17.2 (`PrismaticAOmegaComp`), pp. 117–120 (`prisms.tex:3646–3741`).
The canonical coherent finite-cover comparison and its affine specialization, tied
explicitly on every smooth integral algebra `E` via the one-chart extraction
`affineIsoOfCoherent`. No literature theorem is asserted here. -/
structure CombinedPrismaticAOmegaComparisonData where
  coherent : CoherentPrismaticAOmegaComparisonData c
  affine : PrismaticAOmegaComparisonData c
  agree : ∀ E : smoothZ.FullSubcategory,
    affine.iso E = affineIsoOfCoherent c coherent.iso E

/-- Paper: BS Theorem 17.2 (`PrismaticAOmegaComp`), pp. 117–120.
Existence of the combined canonical comparison data. -/
@[expose] def CombinedPrismaticAOmegaComparison : Prop :=
  Nonempty (CombinedPrismaticAOmegaComparisonData c)

/-- Paper: Complete I.3.5.3.2, pp. 103–104. The cover-level Taylor comparison:
finite descent of the completed site with period coefficients is the derived
limit of the coherent q-diagram, naturally in refinements. This record is an
input, with no assertion of existence. -/
structure CoverTaylorQData where
  iso : ∀ (Y : SmSch) (U : FiniteAffines Y.obj),
    periodCover c Y U ≅
      (coverDerivedLimit U.intersections (Ainf c)).obj (qDiagram (.period c) Y U)
  natural : ∀ {X Y : SmSch} (f : X ⟶ Y)
    {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj} (r : Refinement V U f.hom),
    periodCoverPull c f r ≫ (iso X V).hom =
      (iso Y U).hom ≫
        (coverDerivedLimitPull (Ainf c) r.reindex).app (qDiagram (.period c) Y U) ≫
        (coverDerivedLimit V.intersections (Ainf c)).map (qDiagramPullMap (.period c) f r)

namespace CoherentPrismaticAOmegaComparisonData

variable {c} (a : CoherentPrismaticAOmegaComparisonData c)

/-- The derived limit of the q-diagram is formal sections, by the coherent
comparison followed by Zariski descent of formal AΩ. -/
def coverComparison (Y : SmSch) (U : FiniteAffines Y.obj) (D : QIntegralModel c Y) :
    (coverDerivedLimit U.intersections (Ainf c)).obj (qDiagram (.period c) Y U) ≅
      formalSections c D.atlas :=
  (coverDerivedLimit U.intersections (Ainf c)).mapIso (a.iso Y U D) ≪≫
    (formalCoverDescent c Y U D).symm

/-- Naturality of the cover comparison, given the formal-side compatibility of
pullback with cover descent. -/
theorem coverComparison_natural (hc : FormalCoverPullbackCompatibility c)
    {X Y : SmSch} (f : X ⟶ Y) {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj}
    (r : Refinement V U f.hom) (D : QIntegralModel c X) (E : QIntegralModel c Y)
    (v : D.Z ⟶ E.Z) (ha : v ≫ E.a = D.a) (hπ : v ≫ E.π = D.π ≫ f.hom) :
    (coverDerivedLimitPull (Ainf c) r.reindex).app (qDiagram (.period c) Y U) ≫
        (coverDerivedLimit V.intersections (Ainf c)).map (qDiagramPullMap (.period c) f r) ≫
        (a.coverComparison X V D).hom =
      (a.coverComparison Y U E).hom ≫ formalSections_pullback c D.atlas E.atlas v ha := by
  refine pasteCover _ _ _ _ _ _ _ (formalCoverDescent c X V D) (formalCoverDescent c Y U E) _
    ((coverDerivedLimitPull (Ainf c) r.reindex).naturality (a.iso Y U E).hom).symm ?_
    (hc f r D E v ha hπ)
  exact ((coverDerivedLimit V.intersections (Ainf c)).map_comp _ _).symm.trans
    ((congrArg (coverDerivedLimit V.intersections (Ainf c)).map
      (a.natural f r D E v ha hπ)).trans
      ((coverDerivedLimit V.intersections (Ainf c)).map_comp _ _))

end CoherentPrismaticAOmegaComparisonData

section Global

variable {c} (a : CoherentPrismaticAOmegaComparisonData c) (t : CoverTaylorQData c)

/-- Paper: Complete I.3.5.3.2, pp. 103–104. Global sections of the completed
site with period coefficients are formal sections, computed through a finite
affine cover without q-site descent. -/
def globalViaCover (Y : SmSch) (U : FiniteAffines Y.obj) (D : QIntegralModel c Y) :
    periodGlobal c Y ≅ formalSections c D.atlas :=
  periodDescent c Y U ≪≫ t.iso Y U ≪≫ a.coverComparison Y U D

/-- Naturality along refinements and compatible maps of integral models. -/
theorem globalViaCover_natural (hc : FormalCoverPullbackCompatibility c)
    {X Y : SmSch} (f : X ⟶ Y) {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj}
    (r : Refinement V U f.hom) (D : QIntegralModel c X) (E : QIntegralModel c Y)
    (v : D.Z ⟶ E.Z) (ha : v ≫ E.a = D.a) (hπ : v ≫ E.π = D.π ≫ f.hom) :
    periodGlobalMap c f ≫ (globalViaCover a t X V D).hom =
      (globalViaCover a t Y U E).hom ≫ formalSections_pullback c D.atlas E.atlas v ha := by
  exact pasteGlobal _ _ _ _ _ _ _ _ _ _ (periodDescent_natural c f r) (t.natural f r)
    ((Category.assoc _ _ _).trans (a.coverComparison_natural hc f r D E v ha hπ))

/-- The existing pullback on formal sections is the identity for the identity
map of an integral model, as forced by the coherent comparison. -/
theorem formalSections_pullback_id_of_cover (a : CoherentPrismaticAOmegaComparisonData c)
    (t : CoverTaylorQData c) (hc : FormalCoverPullbackCompatibility c)
    {X : SmSch} (V : FiniteAffines X.obj) (D : QIntegralModel c X) :
    formalSections_pullback c D.atlas D.atlas (𝟙 D.Z) (Category.id_comp D.a) = 𝟙 _ := by
  have h := globalViaCover_natural a t hc (𝟙 X) (FiniteAffines.refl V) D D (𝟙 D.Z)
    (Category.id_comp D.a) ((Category.id_comp D.π).trans (Category.comp_id D.π).symm)
  exact eq_id_of_square _ _ _ ((periodGlobalFunctor c).map_id (op X)) h

/-- The comparison through a cover does not depend on the cover. -/
theorem globalViaCover_refine (hc : FormalCoverPullbackCompatibility c)
    {X : SmSch} {T V : FiniteAffines X.obj} (r : Refinement T V (𝟙 X.obj))
    (D : QIntegralModel c X) :
    globalViaCover a t X T D = globalViaCover a t X V D := by
  have h := globalViaCover_natural a t hc (𝟙 X) r D D (𝟙 D.Z)
    (Category.id_comp D.a) ((Category.id_comp D.π).trans (Category.comp_id D.π).symm)
  exact iso_eq_of_square _ _ _ _ ((periodGlobalFunctor c).map_id (op X))
    (formalSections_pullback_id_of_cover a t hc V D) h

/-- Naturality for arbitrary finite covers on source and target, using a common
refinement. -/
theorem globalViaCover_natural_anyCover (hc : FormalCoverPullbackCompatibility c)
    {X Y : SmSch} (f : X ⟶ Y) (V : FiniteAffines X.obj) (U : FiniteAffines Y.obj)
    (D : QIntegralModel c X) (E : QIntegralModel c Y)
    (v : D.Z ⟶ E.Z) (ha : v ≫ E.a = D.a) (hπ : v ≫ E.π = D.π ≫ f.hom) :
    periodGlobalMap c f ≫ (globalViaCover a t X V D).hom =
      (globalViaCover a t Y U E).hom ≫ formalSections_pullback c D.atlas E.atlas v ha := by
  obtain ⟨T, ⟨r₁⟩, ⟨r₂⟩⟩ := FiniteAffines.common V U f.hom
  rw [← globalViaCover_refine a t hc r₁ D]
  exact globalViaCover_natural a t hc f r₂ D E v ha hπ

end Global

/-- Objectwise global comparison from a cover-level Taylor comparison isomorphism
alone, without requiring refinement naturality or formal pullback compatibility. -/
def globalViaCoverOfIso {c : Cyclo p} (a : CoherentPrismaticAOmegaComparisonData c)
    (tIso : ∀ (Y : SmSch) (U : FiniteAffines Y.obj),
      periodCover c Y U ≅
        (coverDerivedLimit U.intersections (Ainf c)).obj (qDiagram (.period c) Y U))
    (Y : SmSch) (U : FiniteAffines Y.obj) (D : QIntegralModel c Y) :
    periodGlobal c Y ≅ formalSections c D.atlas :=
  periodDescent c Y U ≪≫ tIso Y U ≪≫ a.coverComparison Y U D

/-- Defining formula of `affineIsoOfCoherent` (additive, task 2479). -/
theorem affineIsoOfCoherent_hom
    (α : ∀ (Y : SmSch) (U : FiniteAffines Y.obj) (D : QIntegralModel c Y),
      qDiagram (.period c) Y U ≅ formalCoverDiagram c Y U D)
    (E : SmoothZ) :
    (affineIsoOfCoherent c α E).hom =
      (qSections (.period c)).map (periodRestriction E (spectrumCover E) (spectrumTop E)) ≫
        (qDiagramAt (.period c) Sp(E) (spectrumCover E) (spectrumTop E)).inv ≫
        (coverDerivedLimitUniqueIso c E).inv.app (qDiagram (.period c) Sp(E) (spectrumCover E)) ≫
        (coverDerivedLimit (spectrumCover E).intersections (Ainf c)).map
          (α Sp(E) (spectrumCover E) (.ofAffine c E)).hom ≫
        (formalCoverDescent c Sp(E) (spectrumCover E) (.ofAffine c E)).inv := by
  rfl

/-- Defining formula of `CoherentPrismaticAOmegaComparisonData.coverComparison` (additive,
task 2498). -/
theorem CoherentPrismaticAOmegaComparisonData.coverComparison_hom
    (a : CoherentPrismaticAOmegaComparisonData c) (Y : SmSch) (U : FiniteAffines Y.obj)
    (D : QIntegralModel c Y) :
    (a.coverComparison Y U D).hom =
      (coverDerivedLimit U.intersections (Ainf c)).map (a.iso Y U D).hom ≫
        (formalCoverDescent c Y U D).inv := by
  rfl

/-- Defining formula of `globalViaCover` (additive, task 2498). -/
theorem globalViaCover_hom (a : CoherentPrismaticAOmegaComparisonData c) (t : CoverTaylorQData c)
    (Y : SmSch) (U : FiniteAffines Y.obj) (D : QIntegralModel c Y) :
    (globalViaCover a t Y U D).hom =
      (periodDescent c Y U).hom ≫ (t.iso Y U).hom ≫ (a.coverComparison Y U D).hom := by
  rfl

/-- `globalViaCoverOfIso` along the isomorphisms of a cover-level Taylor datum is
`globalViaCover` (additive, task 2498). -/
theorem globalViaCoverOfIso_eq (a : CoherentPrismaticAOmegaComparisonData c)
    (t : CoverTaylorQData c) : globalViaCoverOfIso a t.iso = globalViaCover a t := by
  rfl

/-- Defining formula of `coverDerivedLimitUniqueIso` (additive, task 2527). -/
theorem coverDerivedLimitUniqueIso_eq (E : SmoothZ) :
    coverDerivedLimitUniqueIso c E =
      coverDerivedLimitInitialIso (Ainf c) (spectrumTopInitial E) := by rfl

end Masullo.Foundations.PrismaticSite.AOmega

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory Opposite
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite AOmega AOmega.InvertMu
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
local notation "T" => Localization.Away (PeriodData.μ d)
local notation "c" => cyclo d

section Pasting

variable {C : Type*} [Category* C]

private theorem pasteTwo {P Q R P' Q' R' : C} {x : P ⟶ P'} {y : Q ⟶ Q'} {z : R ⟶ R'}
    (l : P ≅ Q) (m : Q ≅ R) (l' : P' ≅ Q') (m' : Q' ≅ R')
    (h₁ : x ≫ l'.hom = l.hom ≫ y) (h₂ : y ≫ m'.hom = m.hom ≫ z) :
    x ≫ (l' ≪≫ m').hom = (l ≪≫ m).hom ≫ z := by
  simp only [Iso.trans_hom, Category.assoc, reassoc_of% h₁, h₂]

end Pasting

variable {Z : Scheme.{0}} (g : Z ⟶ Base(N)) {X Y : Over Base(N)}

/-- A proper smooth scheme over the arithmetic base has a finite affine cover. -/
theorem properCover (s : Smooth g) (h : IsProper g) :
    Nonempty (FiniteAffines (smoothScheme g s).obj) := by
  have := h
  have : CompactSpace Z := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace g
  refine @FiniteAffines.exists_cover _ _ g ?_ this
  exact h.toIsSeparated

variable (a : CoherentPrismaticAOmegaComparisonData (cyclo d)) (e : CoverTaylorQData (cyclo d))

/-- The integral comparison on the period complex of a proper scheme, computed
through a finite affine cover. -/
def properIntegralQOfCover (s : Smooth g) (h : IsProper g) :
    (liftW d).obj (completedDW d (siteD g s)) ≅
      formalSections c (integralModel d g s h).atlas :=
  completedDWPeriod d g s ≪≫
    globalViaCover a e (smoothScheme g s) (properCover g s h).some (integralModel d g s h)

/-- The integral square for every map over the arithmetic base. -/
theorem properIntegralQOfCover_natural (hc : FormalCoverPullbackCompatibility (cyclo d))
    (u : Smooth X.hom) (v : Smooth Y.hom) (hX : IsProper X.hom) (hY : IsProper Y.hom)
    (f : X ⟶ Y) :
    (liftW d).map (completedDWPullback d u v f) ≫ (properIntegralQOfCover d X.hom a e u hX).hom =
      (properIntegralQOfCover d Y.hom a e v hY).hom ≫
        PullbackClosure.formalSections_pullback c
          (integralModel d X.hom u hX).atlas (integralModel d Y.hom v hY).atlas
            (modelMap d f) (modelMap_over d f) :=
  pasteTwo (completedDWPeriod d Y.hom v) _ (completedDWPeriod d X.hom u) _
    (completedDWPeriod_natural d u v f)
    (globalViaCover_natural_anyCover a e hc (ObjectProperty.homMk f.left :
      smoothScheme X.hom u ⟶ smoothScheme Y.hom v) _ _ (integralModel d X.hom u hX)
      (integralModel d Y.hom v hY) (modelMap d f) (modelMap_over d f)
      (Limits.pullback.lift_fst _ _ _))

/-- Compare large localized complexes through the cover, then take cohomology. -/
def properLocalizedIsoOfCover (s : Smooth g) (h : IsProper g) (i : ℤ) :
    (ModuleCat.uliftFunctor.{1,0} T).obj (localizedQH d g s i) ≅ formalH d g s h i :=
  (ProperBetaMaster.localizationH d i).app (completedDW d (siteD g s)) ≪≫
    (ProperBetaMaster.localized d i).mapIso (properIntegralQOfCover d g a e s h)

/-- Equality of the two maps on large cohomology modules. -/
theorem properLocalizedIsoOfCover_natural (hc : FormalCoverPullbackCompatibility (cyclo d))
    (u : Smooth X.hom) (v : Smooth Y.hom) (hX : IsProper X.hom) (hY : IsProper Y.hom)
    (f : X ⟶ Y) (hp : ProperPullbackCompatibility d) (i : ℤ) :
    (ModuleCat.uliftFunctor.{1,0} T).map (localizedQMap d u v f i) ≫
      (properLocalizedIsoOfCover d X.hom a e u hX i).hom =
    (properLocalizedIsoOfCover d Y.hom a e v hY i).hom ≫
      ModuleCat.ofHom (formalPull d u v hX hY f i) := by
  have he := (ProperBetaMaster.localizationH d i).hom.naturality (completedDWPullback d u v f)
  have hm := congrArg (ProperBetaMaster.localized d i).map
    (properIntegralQOfCover_natural d a e hc u v hX hY f)
  have hs := ((ProperBetaMaster.localized d i).map_comp _ _).symm.trans
    (hm.trans ((ProperBetaMaster.localized d i).map_comp _ _))
  erw [hp u v hX hY f i] at hs
  exact pasteTwo ((ProperBetaMaster.localizationH d i).app (completedDW d (siteD Y.hom v)))
    ((ProperBetaMaster.localized d i).mapIso (properIntegralQOfCover d Y.hom a e v hY))
    ((ProperBetaMaster.localizationH d i).app (completedDW d (siteD X.hom u)))
    ((ProperBetaMaster.localized d i).mapIso (properIntegralQOfCover d X.hom a e u hX)) he hs

/-- Paper: Complete I.3.5.3.2, pp. 103–104. The coherent comparison and the
cover-level Taylor comparison give the q-side of the proper comparison after
localization. Neither the q-site augmentation nor q-site global sections enter.
The formal-side inputs are the compatibility of formal pullback with cover
descent and the specified pullback compatibility on proper models. -/
def localizedQOfCover (hc : FormalCoverPullbackCompatibility (cyclo d))
    (hp : ProperPullbackCompatibility d) : LocalizedQ d where
  compare g s h n :=
    (ULift.moduleEquiv (R := T) (M := localizedQH d g s n)).symm ≪≫ₗ
      (properLocalizedIsoOfCover d g a e s h n).toLinearEquiv
  natural u v hX hY f n x := by
    have h := properLocalizedIsoOfCover_natural d a e hc u v hX hY f hp n
    exact ConcreteCategory.congr_hom h (ULift.up x)

/-- Objectwise integral comparison on a proper smooth scheme from an objectwise
cover-level Taylor isomorphism alone (independent of refinement naturality and
formal pullback compatibility). -/
def properIntegralQOfIso
    (a : CoherentPrismaticAOmegaComparisonData (cyclo d))
    (tIso : ∀ (Y : Masullo.ADII.Descent.smoothSchemes.FullSubcategory)
      (U : Masullo.Complete.BettiLattices.FiniteAffines Y.obj),
      periodCover (cyclo d) Y U ≅
        (coverDerivedLimit U.intersections (Ainf (cyclo d))).obj
          (qDiagram (.period (cyclo d)) Y U))
    (s : Smooth g) (h : IsProper g) :
    (liftW d).obj (completedDW d (siteD g s)) ≅
      formalSections c (integralModel d g s h).atlas :=
  completedDWPeriod d g s ≪≫
    globalViaCoverOfIso a tIso (smoothScheme g s) (properCover g s h).some
      (integralModel d g s h)

/-- Objectwise localized cohomology comparison on a proper smooth scheme,
independent of pullback compatibility. -/
def properLocalizedIsoOfIso
    (a : CoherentPrismaticAOmegaComparisonData (cyclo d))
    (tIso : ∀ (Y : Masullo.ADII.Descent.smoothSchemes.FullSubcategory)
      (U : Masullo.Complete.BettiLattices.FiniteAffines Y.obj),
      periodCover (cyclo d) Y U ≅
        (coverDerivedLimit U.intersections (Ainf (cyclo d))).obj
          (qDiagram (.period (cyclo d)) Y U))
    (s : Smooth g) (h : IsProper g) (i : ℤ) :
    (ModuleCat.uliftFunctor.{1,0} T).obj (localizedQH d g s i) ≅ formalH d g s h i :=
  (ProperBetaMaster.localizationH d i).app (completedDW d (siteD g s)) ≪≫
    (ProperBetaMaster.localized d i).mapIso (properIntegralQOfIso d g a tIso s h)

/-- Defining formula of `properIntegralQOfIso` (additive, task 2498). -/
theorem properIntegralQOfIso_hom
    (a : CoherentPrismaticAOmegaComparisonData (cyclo d))
    (tIso : ∀ (Y : Masullo.ADII.Descent.smoothSchemes.FullSubcategory)
      (U : Masullo.Complete.BettiLattices.FiniteAffines Y.obj),
      periodCover (cyclo d) Y U ≅
        (coverDerivedLimit U.intersections (Ainf (cyclo d))).obj
          (qDiagram (.period (cyclo d)) Y U))
    (s : Smooth g) (h : IsProper g) :
    (properIntegralQOfIso d g a tIso s h).hom =
      (completedDWPeriod d g s).hom ≫
        (globalViaCoverOfIso a tIso (smoothScheme g s) (properCover g s h).some
          (integralModel d g s h)).hom := by
  rfl

/-- Defining formula of `properLocalizedIsoOfIso` (additive, task 2498). -/
theorem properLocalizedIsoOfIso_hom
    (a : CoherentPrismaticAOmegaComparisonData (cyclo d))
    (tIso : ∀ (Y : Masullo.ADII.Descent.smoothSchemes.FullSubcategory)
      (U : Masullo.Complete.BettiLattices.FiniteAffines Y.obj),
      periodCover (cyclo d) Y U ≅
        (coverDerivedLimit U.intersections (Ainf (cyclo d))).obj
          (qDiagram (.period (cyclo d)) Y U))
    (s : Smooth g) (h : IsProper g) (i : ℤ) :
    (properLocalizedIsoOfIso d g a tIso s h i).hom =
      ((ProperBetaMaster.localizationH d i).app (completedDW d (siteD g s))).hom ≫
        (ProperBetaMaster.localized d i).map
          (properIntegralQOfIso d g a tIso s h).hom := by
  rfl

/-- The proper integral comparison through a cover depends only on the objectwise
cover-level Taylor isomorphism `e.iso` (additive, task 2500). -/
theorem properIntegralQOfCover_eq_ofIso (s : Smooth g) (h : IsProper g) :
    properIntegralQOfCover d g a e s h = properIntegralQOfIso d g a e.iso s h := by
  rfl

/-- The localized cover comparison uses the same maps as the objectwise construction. -/
theorem localizedQOfCover_compare (hc : FormalCoverPullbackCompatibility (cyclo d))
    (hp : ProperPullbackCompatibility d) (s : Smooth g) (h : IsProper g) (n : ℕ) :
    (localizedQOfCover d a e hc hp).compare g s h n =
      (ULift.moduleEquiv (R := T) (M := localizedQH d g s n)).symm ≪≫ₗ
        (properLocalizedIsoOfIso d g a e.iso s h n).toLinearEquiv := by
  rfl

end Masullo.Complete.BettiLattices.ProperBetaBMS57
