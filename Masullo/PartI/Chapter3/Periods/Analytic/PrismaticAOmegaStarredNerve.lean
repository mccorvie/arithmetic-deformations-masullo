module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Witt
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredKummer
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Powers

/-!
# Pointwise evaluation in the completed function model

Paper: Complete, I.3.5.3.1, p. 102. For arbitrary labelled towers the
weak continuous Witt model is given by the period maps induced by
evaluation on the perfectoid completed rings of locally constant functions.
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
local instance wNerve : TopologicalSpace W := weakTopology c b V
local instance rNerve : IsTopologicalRing W := topologicalWitt c b V
attribute [local instance] nerve_nonunit
local notation "𝕐" k:max => WittVector l (PreTilt (N k) l)

private theorem reg_plus : (l : P) ∈ (↥P)⁰ := by
  apply mem_nonZeroDivisors_of_injective (f := (P).val.toRingHom) (fun _ _ e => Subtype.ext e)
  rw [map_natCast]
  exact (prime_unit c b V).mem_nonZeroDivisors

theorem reg_nerve (k : ℕ) : (l : N k) ∈ (N k)⁰ :=
  completedLC_regular l (H k) (reg_plus c b V)

theorem perfectoid_nerve [IsIntegralPerfectoid p.val (Completed c b V)] (k : ℕ) :
    IsIntegralPerfectoid l (N k) := by
  have : IsAbsolutelyIntegrallyClosed 𝒪[c.C] := .of_isIntegrallyClosed_of_isAlgClosed c.C
  obtain ⟨a,ha⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (l : 𝒪[c.C])
    (Fact.out : Nat.Prime l).pos
  have e : algebraMap A P (b a) ^ l = l := by
    rw [← map_pow, ← map_pow, ha, map_natCast, map_natCast]
  have : IsIntegrallyClosedIn P L :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure A L) L)
  refine completedLC_perfectoid l (H k) (reg_plus c b V) _ e
    (frobeniusModPow_injective («B» := L) _ ?_) ((EnlargedKummer.perfectoid_iff c b V).mp inferInstance)
  apply (isUnit_pow_iff (Fact.out : Nat.Prime l).ne_zero).mp
  rw [← map_pow, e, map_natCast]
  exact prime_unit c b V

variable {k : ℕ}

/-- Completed evaluation at a homogeneous tuple of deck transformations. -/
def point (t : H k) : N k →+* T :=
  (KummerTorus.extend l (LocallyConstant.evalRingHom (Y := ↥P) t).toIntAlgHom).toRingHom

/-- Constant functions extended to the completed tower. -/
def diagonal (k : ℕ) : T →+* N k :=
  (KummerTorus.extend l (LocallyConstant.constRingHom : ↥P →+* LC k).toIntAlgHom).toRingHom

theorem point_diagonal (t : H k) (x : T) :
    point c b V t (diagonal c b V k x) = x := by
  let f : ↥P →+* LC k := LocallyConstant.constRingHom
  let g : LC k →+* ↥P := LocallyConstant.evalRingHom t
  have h : g.toIntAlgHom.comp f.toIntAlgHom = AlgHom.id ℤ ↥P := by ext y; rfl
  exact (KummerTorus.extend_comp l g.toIntAlgHom f.toIntAlgHom x).trans
    (by rw [h]; exact KummerTorus.extend_id l x (R := ℤ))

theorem point_ext {x y : N k} (h : ∀ t : H k, point c b V t x = point c b V t y) :
    x = y :=
  completedLC_ext l h

theorem point_witt (x : 𝕐 k) (t : H k) :
    nerveWittEquiv c b V k x t = periodMap l (point c b V t) x := by
  refine WittVector.ext fun i => PreTilt.ext fun j => ?_
  erw [nerveWittEquiv_coeff, periodMap_eq_map, WittVector.map_coeff, PreTilt.coeff_map]
  obtain ⟨y,hy⟩ := completionMod_surj l (LC k) (PreTilt.coeff j (x.coeff i))
  have h : point c b V t (algebraMap (LC k) (N k) y) =
      algebraMap (↥P) PComp(l, ↥P) (y t) :=
    KummerTorus.extend_of l (LocallyConstant.evalRingHom (Y := ↥P) t).toIntAlgHom y
  erw [← hy, ModP.map_mk, h, completedFunctionsMod_of]
  rfl

/-- Evaluation of an ordinary locally constant function inside the completion. -/
theorem point_of (t : H k) (f : LC k) :
    point c b V t (algebraMap (LC k) (N k) f) = finish c b V (f t) := by
  rw [finish_def]
  exact KummerTorus.extend_of l (LocallyConstant.evalRingHom (Y := ↥P) t).toIntAlgHom f

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
