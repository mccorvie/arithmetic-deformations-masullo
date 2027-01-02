module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredSection
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredEdges

/-!
# The actual section on the Jackson edge

Paper: Complete, I.3.2.3.1, p. 86, and I.3.5.3.1, p. 102.
After the formally étale section, reduction of the distinguished vertex
is the prescribed map on the entire original algebra.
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
  (b : 𝒪[c.C] →+* A) {d m : ℕ} (V : Fin (d+m) → Aˣ)
  [Fact ¬IsUnit (p.val : Completed c b V)]
  {R : Type} [CommRing R] [Algebra S R] (F : FramedPresentation d m R)

local notation "l" => p.val
local notation "O" => 𝒪[Cyclo.C c]
local notation "T" => Completed c b V
local notation "W" => WittVector p.val (PreTilt T p.val)
local notation "G" => gamma p.val (d+m) O
local notation "θ" => WittVector.fontaineTheta T p.val
local notation "φ" => DeltaRing.frobenius p.val (WittVector p.val (PreTilt T p.val))
local notation "a₀" => towerBase c b V
local notation "γ" => EtaleKummerTower.direction c (d+m)

namespace TowerPoint

local notation "H" => AdicCompletion (Ideal.span {algebraMap S R h}) R
local notation "U" => F.presentation
variable [IsIntegralPerfectoid p.val (Completed c b V)]
variable {c b V F} (D : TowerPoint c b V F.presentation)

theorem vertex_scalar (s : S) :
    D.coordinates.vertex ((U).polynomial (C s)) = wittScalar c a₀ s :=
  D.coordinates.vertex_C s

theorem vertex_generator (i : Fin (d+m)) :
    D.coordinates.vertex ((U).polynomial (X i)) = towerTeich c b V i :=
  D.coordinates.vertex_X i

theorem vertex_reduce (x : MvPolynomial (Fin (d+m)) S) :
    θ (D.coordinates.vertex ((U).polynomial x)) = D.reduce ((U).ε x) := by
  have he : ((θ).comp D.coordinates.vertex).comp (U).polynomial =
      D.reduce.comp (U).ε.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro s
      change θ (D.coordinates.vertex ((U).polynomial (C s))) = D.reduce ((U).ε (C s))
      rw [D.vertex_scalar, reduce_scalar c a₀ _ (wittScalar_X c a₀)]
      exact (congrArg D.reduce ((U).ε.commutes s)).trans (D.scalar s) |>.symm
    · intro i
      change θ (D.coordinates.vertex ((U).polynomial (X i))) = D.reduce ((U).ε (X i))
      rw [D.vertex_generator, towerTeich_theta, D.variable_eq]
  exact RingHom.congr_fun he x

/-- The map on the h-complete framed coefficient algebra. -/
def sectionValue : H →+* W := D.coordinates.vertex.comp F.sectionQ.toRingHom

theorem sectionValue_apply (x : H) :
    D.sectionValue x = D.coordinates.vertex (F.sectionQ x) := by rfl

theorem sectionValue_scalar (s : S) :
    D.sectionValue (algebraMap S H s) = wittScalar c a₀ s := by
  rw [D.sectionValue_apply, AlgHom.commutes, ← Coordinates.polynomial_C]
  exact D.vertex_scalar s

theorem sectionValue_coord (i : Fin d) :
    D.sectionValue (F.t i) = towerTeich c b V (Fin.castAdd m i) := by
  rw [D.sectionValue_apply, section_on_coordinate, D.vertex_generator]

theorem sectionValue_reduce (x : R) :
    θ (D.sectionValue (algebraMap R H x)) = D.reduce x := by
  have hr : D.reduce (algebraMap S R h) = 0 := by
    rw [D.scalar]
    simp [Masullo.ADII.h]
  exact section_reduce F ((θ).comp D.coordinates.vertex) D.reduce hr D.vertex_reduce x

end TowerPoint
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
