module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_ProperModel
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Scalars
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Realizations
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly_Localization

/-!
# Coherent q-crystalline diagrams and the proper comparison

The comparison on proper schemes takes the global Taylor isomorphism
and the formal comparison as inputs. The last compatibility concerns
the two specific pullbacks on μ-inverted formal sections. It does not
involve the q-crystalline complex.
-/

public section
noncomputable section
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

variable {Z : Scheme.{0}} (g : Z ⟶ Base(N)) {X Y : Over Base(N)}

/-- Compatibility with the pullback through the generic fibre after
inverting μ. Only the induced maps on cohomology are needed. -/
@[expose] def ProperPullbackCompatibility : Prop :=
  ∀ {X Y : Over Base(N)} (u : Smooth X.hom) (v : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y) (i : ℤ),
    (ProperBetaMaster.localized d i).map (PullbackClosure.formalSections_pullback c
      (integralModel d X.hom u hX).atlas (integralModel d Y.hom v hY).atlas
        (modelMap d f) (modelMap_over d f)) = ModuleCat.ofHom (formalPull d u v hX hY f i)

/-- Input for the proper comparison. The Taylor isomorphism must be
natural on schemes for the given completed site pullback. -/
structure GlobalTaylorQData (b : Cyclo p) where
  iso : periodGlobalFunctor b ≅ qGlobalSections (.period b)

section Global
variable {b : Cyclo p} (k : GlobalPrismaticAOmegaComparisonData b)
  (t : GlobalTaylorQData b)
  {A B : Masullo.ADII.Descent.smoothSchemes.FullSubcategory}

private def global (D : QIntegralModel b A) :
    periodGlobal b A ≅ formalSections b D.atlas :=
  t.iso.app (op A) ≪≫ k.comparison A D

private theorem global_natural (f : A ⟶ B) (D : QIntegralModel b A) (E : QIntegralModel b B)
    (v : D.Z ⟶ E.Z) (ha : v ≫ E.a = D.a) (hπ : v ≫ E.π = D.π ≫ f.hom) :
    periodGlobalMap b f ≫ (global k t D).hom = (global k t E).hom ≫
      PullbackClosure.formalSections_pullback b D.atlas E.atlas v ha := by
  unfold global
  erw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, t.iso.hom.naturality f.op, Category.assoc,
    k.natural f D E v ha hπ, Category.assoc]
  rfl

end Global

/-- The integral comparison on the precise period complex of the
proper scheme, before inverting μ or taking cohomology. -/
def properIntegralQ (a : GlobalPrismaticAOmegaComparisonData (cyclo d))
    (e : GlobalTaylorQData (cyclo d)) (s : Smooth g) (h : IsProper g) :
    (liftW d).obj (completedDW d (siteD g s)) ≅
      formalSections c (integralModel d g s h).atlas :=
  let t := global (b := cyclo d) (A := smoothScheme g s) a e (integralModel d g s h)
  (completedDWPeriod d g s).trans t

section Pasting

variable {C : Type*} [Category* C] {P Q R P' Q' R' : C}

private theorem paste {x : P ⟶ P'} {y : Q ⟶ Q'} {z : R ⟶ R'}
    (l : P ≅ Q) (m : Q ≅ R) (l' : P' ≅ Q') (m' : Q' ≅ R')
    (h₁ : x ≫ l'.hom = l.hom ≫ y) (h₂ : y ≫ m'.hom = m.hom ≫ z) :
    x ≫ (l' ≪≫ m').hom = (l ≪≫ m).hom ≫ z := by
  simp only [Iso.trans_hom, Category.assoc, reassoc_of% h₁, h₂]

end Pasting

/-- The integral square for every map over the arithmetic base. -/
theorem properIntegralQ_natural (a : GlobalPrismaticAOmegaComparisonData (cyclo d))
    (e : GlobalTaylorQData (cyclo d)) (u : Smooth X.hom) (v : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y) :
    (liftW d).map (completedDWPullback d u v f) ≫ (properIntegralQ d X.hom a e u hX).hom =
      (properIntegralQ d Y.hom a e v hY).hom ≫
        PullbackClosure.formalSections_pullback c
          (integralModel d X.hom u hX).atlas (integralModel d Y.hom v hY).atlas
            (modelMap d f) (modelMap_over d f) :=
  paste (completedDWPeriod d Y.hom v) (global (b := cyclo d) a e (integralModel d Y.hom v hY))
    (completedDWPeriod d X.hom u) (global (b := cyclo d) a e (integralModel d X.hom u hX))
    (completedDWPeriod_natural d u v f)
    (global_natural a e (ObjectProperty.homMk f.left :
      smoothScheme X.hom u ⟶ smoothScheme Y.hom v) (integralModel d X.hom u hX)
      (integralModel d Y.hom v hY) (modelMap d f) (modelMap_over d f) (Limits.pullback.lift_fst _ _ _))

/-- Compare large localized complexes, then take their cohomology.
The left endpoint is the universe lift of the original small cohomology. -/
def properLocalizedIso (a : GlobalPrismaticAOmegaComparisonData (cyclo d))
    (e : GlobalTaylorQData (cyclo d)) (s : Smooth g) (h : IsProper g) (i : ℤ) :
    (ModuleCat.uliftFunctor.{1,0} T).obj (localizedQH d g s i) ≅ formalH d g s h i :=
  (ProperBetaMaster.localizationH d i).app (completedDW d (siteD g s)) ≪≫
    (ProperBetaMaster.localized d i).mapIso (properIntegralQ d g a e s h)

/-- Equality of the two maps on large cohomology modules. -/
theorem properLocalizedIso_natural (a : GlobalPrismaticAOmegaComparisonData (cyclo d))
    (e : GlobalTaylorQData (cyclo d)) (u : Smooth X.hom) (v : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y) (hp : ProperPullbackCompatibility d) (i : ℤ) :
    (ModuleCat.uliftFunctor.{1,0} T).map (localizedQMap d u v f i) ≫
      (properLocalizedIso d X.hom a e u hX i).hom =
    (properLocalizedIso d Y.hom a e v hY i).hom ≫
      ModuleCat.ofHom (formalPull d u v hX hY f i) := by
  have he := (ProperBetaMaster.localizationH d i).hom.naturality (completedDWPullback d u v f)
  have hm := congrArg (ProperBetaMaster.localized d i).map
    (properIntegralQ_natural d a e u v hX hY f)
  have hs := ((ProperBetaMaster.localized d i).map_comp _ _).symm.trans
    (hm.trans ((ProperBetaMaster.localized d i).map_comp _ _))
  erw [hp u v hX hY f i] at hs
  exact paste ((ProperBetaMaster.localizationH d i).app (completedDW d (siteD Y.hom v)))
    ((ProperBetaMaster.localized d i).mapIso (properIntegralQ d Y.hom a e v hY))
    ((ProperBetaMaster.localizationH d i).app (completedDW d (siteD X.hom u)))
    ((ProperBetaMaster.localized d i).mapIso (properIntegralQ d X.hom a e u hX)) he hs

/-- Paper: Complete I.3.5.3.2, pp. 103–104. The natural global Taylor and
formal identifications give the q-side of the proper comparison after
localization, with the specified pullback compatibility. -/
def localizedQOfGlobal (a : GlobalPrismaticAOmegaComparisonData (cyclo d))
    (e : GlobalTaylorQData (cyclo d)) (hp : ProperPullbackCompatibility d) : LocalizedQ d where
  compare g s h n :=
    (ULift.moduleEquiv (R := T) (M := localizedQH d g s n)).symm ≪≫ₗ
      (properLocalizedIso d g a e s h n).toLinearEquiv
  natural u v hX hY f n x := by
    have h := properLocalizedIso_natural d a e u v hX hY f hp n
    exact ConcreteCategory.congr_hom h (ULift.up x)

end Masullo.Complete.BettiLattices.ProperBetaBMS57
