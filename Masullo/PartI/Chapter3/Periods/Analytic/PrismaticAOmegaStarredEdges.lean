module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredCochains
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredTower
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredVertex

/-!
# Both maps out of the starred Taylor total

Paper: Complete, I.3.5.3.1, p. 102, via BS Theorem 17.2.
One equality is a square of complexes using the continuous Kummer
comparison. The other is the degreewise logarithmic formula.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred

open TauCeti TauCeti.Perfectoid KummerTorus EnlargedKummer Masullo.ADII MvPolynomial
open scoped nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "S" => Polynomial ℤ
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {A : Type} [CommRing A] [IsAdicComplete (Ideal.span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {r : ℕ} (V : Fin r → Aˣ)
  [Fact ¬IsUnit (p.val : Completed c b V)]
  {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation r R)

local notation "l" => p.val
local notation "O" => 𝒪[Cyclo.C c]
local notation "T" => Completed c b V
local notation "W" => WittVector p.val (PreTilt T p.val)
local notation "G" => gamma p.val r O
local notation "θ" => WittVector.fontaineTheta T p.val
local notation "φ" => DeltaRing.frobenius p.val (WittVector p.val (PreTilt T p.val))
local notation "a₀" => towerBase c b V
local notation "γ" => EtaleKummerTower.direction c r

open CategoryTheory TopRep PeriodChart Masullo.ADII.ToricPresentation
attribute [local instance] affineTensorSigns scalarTopology scalarDiscrete wNerve rNerve towerAlgebra
local notation "B" => WittVector l (PreTilt O l)
local notation "K" => kummerRepresentation c b V
local notation "H" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars (Starred.scalar c)) (ComplexShape.up ℕ)
local notation "μ" => WittVector.teichmuller l (Cyclo.ε c) - 1

theorem wittScalar_h [IsIntegralPerfectoid p.val (Completed c b V)] : wittScalar c a₀ h = towerScalars c b V (μ) := by
  rw [Masullo.ADII.h, map_sub, wittScalar_X, map_one, towerScalars_eq, map_sub, map_one]
  rfl

namespace TowerPoint

variable [IsIntegralPerfectoid p.val (Completed c b V)]
variable {c b V U} (D : TowerPoint c b V U)

/-- Ordinary Čech cochains evaluated on the successive ratios. -/
def ordinary : normalizedCochains U.cech ⟶ (H).obj (continuousCochains c b V) :=
  D.realization.ordinary (jointAction c b V)

theorem ordinary_apply (n : ℕ) (x : normalizedCoeff U.cech n) (t : Fin n → G) :
    (show C(Fin n → G, W) from (D.ordinary.f n) x) t =
      D.coordinates.val n (Fin.partialProd t) x.val :=
  (D.realization.ordinary_apply (jointAction c b V) n x t).trans (D.realization_apply _)

/-- Total comparison in the tower model of the Koszul complex. -/
def towerTotal : U.affineTotal ⟶ (H).obj (towerKoszul c b V) :=
  D.total ≫ (H).map (towerKoszulIso c b V).hom

/-- The total comparison has the same values in the tower model. -/
theorem towerTotal_f (n : ℕ) (x : U.affineTotal.X n) :
    (D.towerTotal.f n) x = (D.total.f n) x :=
  towerKoszulIso_hom_f c b V n _

/-- Equality of cochain maps on the Čech edge, before localization. -/
theorem towerTotal_iota :
    U.iota ≫ D.towerTotal = D.ordinary ≫ (H).map (towerCochainMap c b V) := by
  have hi : U.iota ≫ D.total =
      D.ordinary ≫ (H).map (continuousKoszulMap γ K (jointAction c b V)) :=
    by
      ext n : 1
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      exact D.total_iota n x (D.ordinary.f n x) (D.ordinary_apply n x)
  rw [towerTotal, ← Category.assoc, hi, Category.assoc]
  exact congrArg (D.ordinary ≫ ·)
    (((H).map_comp (continuousKoszulMap γ K (jointAction c b V))
      (towerKoszulIso c b V).hom).symm.trans
      (congrArg (H).map (towerKoszulIso_comparison c b V)))

/-- On the Jackson edge the logarithmic differential contributes
one factor of μ per exterior index, with the actual Teichmüller units. -/
theorem jackson_edge (n : ℕ) (x : U.K.X n) (I : Fin n ↪o Fin r) :
    (U.eta ≫ D.total).f n x I =
      towerScalars c b V (μ) ^ n * (∏ j, towerTeich c b V (I j)) *
        D.coordinates.vertex (x I) := by
  erw [D.total_eta, wittScalar_h, D.coordinates.vertex_star, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end TowerPoint
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
