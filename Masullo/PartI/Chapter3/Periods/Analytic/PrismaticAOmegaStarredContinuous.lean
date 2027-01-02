module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredNerve
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredCoordinateTotal

/-!
# Continuity on the completed Taylor algebra

Paper: Complete, I.3.5.3.1, p. 102.
The universal tuple of translates lives in the completed function model of
the Kummer nerve. Specializing that Witt vector at a tuple recovers the
unique toric evaluation there. This proves continuity for every coefficient.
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

open EtaleKummerTower
local notation "P" => plus c b V
local notation "L" => GenericLimit c b V
local notation "H" k:max => (Fin k → G)
local notation "LC" k:max => LocallyConstant (H k) ↥P
local notation "N" k:max => PComp(l, LC k)
attribute [local instance] wNerve rNerve
local instance nComplete (k : ℕ) : IsAdicComplete (Ideal.span {(l : N k)}) (N k) :=
  KummerTorus.complete l (LC k)
attribute [local instance] nerve_nonunit
local notation "𝕐" k:max => WittVector l (PreTilt (N k) l)

namespace TowerPoint

variable {k : ℕ}

private def translates (j : Fin k) (i : Fin r) : C(H k, W) where
  toFun t := AOmega.wittAction c b V (t j) (towerTeich c b V i)
  continuous_toFun := by
    have ht : Continuous (fun t : H k => (t j, towerTeich c b V i)) :=
      (continuous_apply j).prodMk continuous_const
    exact (continuousWitt c b V).comp ht

/-- Translates as a single Witt vector in the completed function model. -/
def universal (j : Fin k) (i : Fin r) : 𝕐 k :=
  (nerveWittEquiv c b V k).symm (translates c b V j i)

theorem universal_apply (j : Fin k) (i : Fin r) (t : H k) :
    periodMap l (point c b V t) (universal c b V j i) =
      AOmega.wittAction c b V (t j) (towerTeich c b V i) := by
  refine (point_witt c b V (universal c b V j i) t).symm.trans ?_
  have he : nerveWittEquiv c b V k (universal c b V j i) = translates c b V j i :=
    (nerveWittEquiv c b V k).apply_symm_apply _
  exact congrArg (fun f : C(H k, W) => f t) he

theorem universal_frobenius (j : Fin k) (i : Fin r) :
    DeltaRing.frobenius l (𝕐 k) (universal c b V j i) = universal c b V j i ^ l := by
  apply (nerveWittEquiv c b V k).injective
  ext t : 1
  rw [point_witt, point_witt, (isDeltaMap_wittVector _).map_frobenius,
    map_pow, universal_apply, translate_frobenius]

variable [IsIntegralPerfectoid p.val (Completed c b V)]
variable {c b V U} (D : TowerPoint c b V U)

theorem universal_reduce (j : Fin k) (i : Fin r) :
    WittVector.fontaineTheta (N k) l (universal c b V j i) =
      diagonal c b V k (D.reduce (U.ε (X i))) := by
  apply point_ext c b V
  intro t
  rw [← periodMap_theta, universal_apply, D.translate_reduce, point_diagonal]

include D in
theorem continuous_value (n : ℕ) (x : (U.blocks n).coeff) :
    Continuous (fun t => D.coordinates.val n t x) := by
  let a := (diagonal c b V (n+1)).comp a₀
  let d := (diagonal c b V (n+1)).comp D.reduce
  have hd (s : S) : d (algebraMap S R s) = a (s.eval 1 : ℤ) := by
    rw [RingHom.comp_apply, D.scalar]; rfl
  let u : Fin ((n+1)*r) → 𝕐 (n+1) := fun i =>
    universal c b V (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  have hv (i : Fin ((n+1)*r)) : WittVector.fontaineTheta (N (n+1)) l (u i) =
      d ((U.blocks n).ε (X i)) := by
    rw [ToricPresentation.blocks_eval, ToricPresentation.blockEval, MvPolynomial.aeval_X]
    exact D.universal_reduce _ _
  have := perfectoid_nerve c b V (n+1)
  obtain ⟨f, hf, h⟩ := (witt_evaluation c a (U.blocks n) (reg_nerve c b V _) d hd u
    (fun i => universal_frobenius c b V _ _) hv).exists
  have he (t : H (n+1)) : D.coordinates.val n t = (periodMap l (point c b V t)).comp f := by
    apply D.coordinates.unique
    · intro s
      rw [RingHom.comp_apply, hf, wittScalar_apply, ← RingHom.comp_apply, ← periodMap_comp]
      have ha : (point c b V t).comp a = a₀ :=
        RingHom.ext fun y => point_diagonal c b V t (a₀ y)
      rw [ha]
      exact (wittScalar_apply c a₀ s).symm
    · intro j i
      rw [RingHom.comp_apply, h]
      simp only [u, Equiv.symm_apply_apply]
      exact universal_apply c b V j i t
  refine (nerveWittEquiv c b V (n+1) (f x)).continuous.congr fun t => ?_
  rw [he t, RingHom.comp_apply, point_witt]

end TowerPoint
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
