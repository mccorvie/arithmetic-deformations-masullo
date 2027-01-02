module

public import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation_Cech
public import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation_Exact
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.SmallResComparison_Adjoin

/-!
# Completed unit comparisons on the small q-crystalline nerve

Paper: Complete I.3.5.3.1, p. 102, BS Remark 16.16, pp. 112–113
and Theorem 17.2, pp. 117–119.

The map on homogeneous cochains uses the integral polynomial refinement.
It needs neither ordinary representatives for extra units nor an existence
result for Laurent envelopes. For a list with exact representatives we
also construct the input of the existing Koszul comparison. The final
criterion isolates the remaining comparison with analytic descent.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Opposite TauCeti TauCeti.Perfectoid
open KummerTorus EtaleKummerTower EnlargedKummer PeriodChart
open scoped NormedField Valued nonZeroDivisors Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {R : smoothZ.FullSubcategory} (F : VerySmallFrame R.obj)
  (s t : Set.Ici (F.completedUnits (.period c)))

open Masullo.Foundations.ChartSite

attribute [local instance] HasDerivedCategory.standard chosenSmallEnvelopes

local notation "B" => QBase.period c
local notation "P" => framePolynomial (QBase.period c) F
local notation "Q" => qSections (QBase.period c)
local notation "N" => smallNerve (QBase.period c) R (framePolynomial (QBase.period c) F)
local notation "b" => coeff c F
local notation "U" => periodUnits c F s

/-- Paper: BS Remark 16.16, p. 113. Restriction to the integral refinement
is an isomorphism, for the same small envelopes used by the comparison. -/
def frameRestriction : (Q).obj R ≅ nerveTotal N :=
  letI := smallRes_isIso B R P
  asIso (smallRes B R P)

theorem frameRestriction_hom : (frameRestriction c F).hom = smallRes B R P := by rfl

variable [hs : Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

/-- Paper: Complete I.3.5.3.1, p. 102. The algebraic arrow up to the
homogeneous Witt cochains, before comparison with the analytic complex. -/
def taylorToWittCech : (taylorOverPeriod c).obj R ⟶ nerveTotal (wittCech c F s) :=
  (taylorQ c).hom.app R ≫ qToWittCech c F s

/-- Enlargement preserves the composite from the Taylor complex. -/
theorem taylorToWittCech_enlarge
    [Fact ¬IsUnit (p.val : Completed c b (periodUnits c F t))] (h : s ≤ t) :
    taylorToWittCech c F s ≫ nerveTotalMap (cechEnlargement c F s t h) =
      taylorToWittCech c F t := by
  exact (Category.assoc ((taylorQ c).hom.app R) (qToWittCech c F s)
    (nerveTotalMap (cechEnlargement c F s t h))).trans
      (congrArg (fun g => (taylorQ c).hom.app R ≫ g) (qToWittCech_enlarge c F s t h))

section

variable {C : Type*} [Category* C] {A₀ A₁ A₂ A₃ A₄ : C}

private theorem onRefinement (e : A₀ ≅ A₁) (i : A₁ ≅ A₂) (k : A₂ ⟶ A₃) :
    i.inv ≫ e.inv ≫ e.hom ≫ i.hom ≫ k = k := by
  rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]

private theorem compareRefinement (e : A₀ ≅ A₁) (i : A₁ ≅ A₂) (k : A₂ ⟶ A₃)
    (w : A₃ ⟶ A₄) (f : A₁ ⟶ A₄) :
    (e.hom ≫ i.hom ≫ k) ≫ w = e.hom ≫ f ↔ k ≫ w = i.inv ≫ f := by
  rw [Category.assoc, cancel_epi, Category.assoc, Iso.eq_inv_comp]

end

/-- The map from the Taylor side is computed directly on the polynomial
refinement by the homogeneous family of pointed envelope maps. -/
theorem taylorToWittCech_on_frame :
    (frameRestriction c F).inv ≫ (taylorQ c).inv.app R ≫ taylorToWittCech c F s =
      nerveTotalMap (cechComparison c F s) := by
  exact onRefinement ((taylorQ c).app R) (frameRestriction c F)
    (nerveTotalMap (cechComparison c F s))

/-- The period chart for an exactly represented list, using the chosen
small envelope in degree zero. -/
@[expose] def polynomialChart (a : OrdinaryCoordinates c F s) (e : TowerEquations c F s) :
    PointedChart c R :=
  exactPointedChart c F s a e (chosenSmall c (exactPolynomial c F s a) ⦋0⦌)

/-- Apply the period sheaf construction to a bundled Witt identification. -/
def comparisonOfWitt {V : QPresentation B R} (D : SmallEnvelope B R V ⦋0⦌)
    {Y : ((qPoints B).obj (op R)).Elements} (y : QLifts B R V ⦋0⦌ Y)
    (σ : Fin V.n → (Y ⟶ Y)) {A : Type} [CommRing A] [IsAdicComplete (Ideal.span {(p.val : A)}) A]
    (f : 𝒪[c.C] →+* A) (v : Fin V.n → Aˣ) [Fact ¬IsUnit (p.val : Completed c f v)]
    (w : WittData c y σ f v) :
    (decalage B).obj (koszul _ (difference_comm (PeriodChart.gamma D) (gamma_comm D))) ⟶
      towerDecalage c f v :=
  towerComparison c D y σ f v w.equiv w.teich w.action

/-- Paper: BS Theorem 17.2, p. 119. Apply the existing Koszul comparison
with the constructed point, lifts, identity equivalence and Kummer action. -/
def polynomialComparison (a : OrdinaryCoordinates c F s) (e : TowerEquations c F s)
    (D : SmallEnvelope B R (exactPolynomial c F s a) ⦋0⦌) :
    (decalage B).obj (koszul _ (difference_comm (PeriodChart.gamma D) (gamma_comm D))) ⟶
      towerDecalage c b U :=
  @comparisonOfWitt p _ c _ R _ D _ (exactLifts c F s a) (exactAction c F s) _ _ _
    b U hs (exactWittData c F s a e)

section Analytic

open ProEtale AnalyticSite AnalyticSite.AnalyticEtale

variable {I J : Type 1} [SmallCategory I] [SmallCategory J]
  (π : I ⥤ J) (j : J ⥤ AsSmall.{1} smoothZ.FullSubcategory)
  (D V : I ⥤ CochainComplex (ModuleCat.{0} (Ainf c)) ℤ)
  (Z : ∀ i, PointedChart c (AsSmall.down.obj (j.obj (π.obj i))))
  (u : ∀ i, D.obj i ≅ (Z i).source) (v : ∀ i, V.obj i ≅ (Z i).target)
  (H : DescentData c π j D V Z u v)
  [(adicFiniteEtale (toAdic (affineGeneric c R))).IsMultiplicative]
  [(adicFiniteEtale (toAdic (affineGeneric c R))).IsStableUnderBaseChange]
  {a₀ : 𝒪[c.C] →+* adicPlus.obj (op (affineGeneric c R))}
  (d : ((chartSections π j (Ainf c)).obj V).obj R ≅
    adicSections c (affineGeneric_isLocallyNoetherianAnalytic c R) a₀)

/-- Testing the analytic identification on the small nerve is necessary
and sufficient. A comparison of algebraic Witt cochains with analytic
sections still has to be supplied, as does the analytic descent datum. -/
theorem taylorToWittCech_fromQ_iff
    (w : nerveTotal (wittCech c F s) ⟶
      adicSections c (affineGeneric_isLocallyNoetherianAnalytic c R) a₀) :
    taylorToWittCech c F s ≫ w = (taylorQ c).hom.app R ≫ fromQ c π j D V Z u v H d ↔
      nerveTotalMap (cechComparison c F s) ≫ w =
        (frameRestriction c F).inv ≫ fromQ c π j D V Z u v H d := by
  exact compareRefinement ((taylorQ c).app R) (frameRestriction c F)
    (nerveTotalMap (cechComparison c F s)) w (fromQ c π j D V Z u v H d)

end Analytic

end Masullo.Foundations.PrismaticSite.AOmega
