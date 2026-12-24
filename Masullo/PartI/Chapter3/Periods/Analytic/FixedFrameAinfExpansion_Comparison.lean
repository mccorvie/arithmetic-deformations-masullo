module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Fibre
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Blocks
public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Tower

/-!
# Integral Koszul comparison for a fixed frame
-/
public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega
open Ideal TauCeti EtaleKummerTower KummerTorus
open scoped TensorProduct NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open EnlargedKummer TauCeti.Perfectoid FrameLift

open CategoryTheory PeriodChart
attribute [local instance] HasDerivedCategory.standard

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {R : Type} [CommRing R] (F : VerySmallFrame R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "Q" => WittVector.teichmuller q (Cyclo.ε c)
local notation "μ" => Q - 1
local notation "I" => Ideal.span {(q : W₀), Cyclo.ξ c}
local notation "B" => W₀ ⊗[ℤ] R
local notation "M" => AdicCompletion (Ideal.map (algebraMap W₀ B) I) B
local notation "j" => FrameLift.functionsIn I R
local notation "X" i:max => FrameLift.functionsIn I R (VerySmallFrame.x F (MvPolynomial.X i))
local notation "b" => EnlargedKummer.coeff c F
local notation "U" => frameUnits c F
local notation "T" => Completed c b U
local notation "W" => WittVector q (PreTilt T q)
local notation "A" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "L" => Limit(q, c, VerySmallFrame.d F, VerySmallFrame.torus F)
local notation "j₀" => functions q (stageMap c (VerySmallFrame.d F) 0) (VerySmallFrame.torus F)
local notation "t₀" => toric q (stageMap c (VerySmallFrame.d F) 0) (VerySmallFrame.torus F)
local notation "i₀" => intoLimit c (VerySmallFrame.d F) (VerySmallFrame.torus F) 0
local notation "w" => towerScalars c b U
local notation "θ" => WittVector.fontaineTheta T q
local notation "θ₀" => WittVector.fontaineTheta O q
local notation "e" => frameNormalization c F
local notation "J" => Subtype (fun z => z ∈ FrameLift.box q (VerySmallFrame.d F))
local notation "l" => lattice q (VerySmallFrame.d F)
local notation "τ" => toric q (limitMap c (VerySmallFrame.d F)) (VerySmallFrame.torus F)
local notation "D" => Torus(q, O, l)
local notation "σ" i:max => wittAction c b U (direction c (VerySmallFrame.d F) i)

/-- The nonunit witness needed to form the tilt follows from a nonzero model. -/
theorem frameNonunit [Nontrivial A] : Fact ¬IsUnit (q : T) := by
  have := limit_nontrivial c F.d F.torus F.torus_etale
  have : Nontrivial T := (e).injective.nontrivial
  exact ⟨IsAdicComplete.not_isUnit_of_mem («I» := span {(q : T)}) (mem_span_singleton_self _)⟩

/-- Paper: BMS §9. The commuting generator differences on the integral lift. -/
def frameDiff (i : Fin F.d) : Module.End W₀ M :=
  (frameGamma c F i).toLinearMap - LinearMap.id

theorem frameDiff_apply (i : Fin F.d) (x : M) : frameDiff c F i x = frameGamma c F i x - x := by rfl

theorem frameDiff_commute (i k : Fin F.d) :
    Function.Commute (frameDiff c F i) (frameDiff c F k) := by
  intro x
  simp only [frameDiff_apply,map_sub]
  rw [frameGamma_commute c F i k x]
  abel

section
variable (p d : ℕ) [Fact p.Prime]

private theorem slot_exists :
    ∃ s : ↥(box p d) → Option (Fin d), (∀ z, s z = none ↔ z = origin p d) ∧
      ∀ i z, s z = some i → ¬p ∣ numerator p d z i := by
  classical
  have h (z : ↥(box p d)) (hz : z ≠ origin p d) : ∃ i, z.val.val i ≠ 0 := by
    by_contra! hf
    exact hz (Subtype.ext (Subtype.ext (funext fun i => (hf i).trans (origin_zero p d i).symm)))
  refine ⟨fun z => if hz : z = origin p d then none else some (h z hz).choose,?_,?_⟩
  · intro z
    dsimp only
    split <;> simp_all
  · intro i z he
    dsimp only at he
    split at he
    · contradiction
    · rename_i hz
      cases Option.some.inj he
      exact (numerator_spec p d _ _).2.2 (h z hz).choose_spec
end

variable [Fact ¬IsUnit (p.val : Completed c (EnlargedKummer.coeff c F) (frameUnits c F))]
variable [PeriodPair c]

local instance koszulScalars : Algebra W₀ W := (w).toAlgebra
local notation "C" => AdicCompletion I (J →₀ M)

theorem frameDiff_action (i : Fin F.d) (x : M) :
    frameToWitt c F (frameDiff c F i x) = towerDiff c b U i (frameToWitt c F x) := by
  rw [frameDiff_apply,map_sub,frameToWitt_action,towerDiff_apply]

private theorem dividedDiff :
    ∃ δ : Fin F.d → Module.End W₀ M, ∀ i x, frameDiff c F i x = (μ) • δ i x := by
  choose f hf using fun i x => frameGamma_mod c F i x
  have h (i x) : (μ) • f i x = frameDiff c F i x := (hf i x).symm
  refine ⟨fun i => { toFun := f i, map_add' := ?_, map_smul' := ?_ },hf⟩
  · intro x y
    apply frameMu_regular c F
    dsimp only
    rw [smul_add,h,h,h,map_add]
  · intro a x
    apply frameMu_regular c F
    dsimp only
    rw [RingHom.id_apply,smul_comm (μ) a,h,h,map_smul]

private def twist (i : Fin F.d) (z : J) : Module.End W₀ M :=
  frameCharacter c F z i • (frameGamma c F i).toLinearMap - LinearMap.id

private theorem twist_apply (i : Fin F.d) (z : J) (x : M) : twist c F i z x =
    frameCharacter c F z i • frameGamma c F i x - x := by rfl

local notation "o" => origin q (VerySmallFrame.d F)
private theorem twist_zero (i : Fin F.d) (x : M) : twist c F i o x = frameDiff c F i x := by
  rw [twist_apply,frameCharacter_origin,one_smul,frameDiff_apply]

private theorem twist_action (i : Fin F.d) (z : J) (x : M) :
    towerDiff c b U i (frameExpansion c F (AdicCompletion.of I _ (Finsupp.single z x))) =
      frameExpansion c F (AdicCompletion.of I _ (Finsupp.single z (twist c F i z x))) := by
  rw [frameExpansion_single,frameExpansion_single,towerDiff_apply,map_mul,frameMonomial_action,
    twist_apply,map_sub,map_smul,frameToWitt_action,sub_mul]
  rw [Algebra.smul_def]
  change _ = w (frameCharacter c F z i) * _ * _ - _
  rw [mul_left_comm,← mul_assoc]

/-- Paper: BMS Theorem 9.4(iii). Inclusion of the integral summand on Koszul complexes. -/
def frameKoszulMap : koszul (frameDiff c F) (frameDiff_commute c F) ⟶ towerKoszul c b U :=
  koszulMap (frameDiff_commute c F) (towerDiff_commute c b U) (frameToWitt c F).toLinearMap
    (frameDiff_action c F)

/-- Paper: Complete I.3.5.3.1, p. 102, BMS §9.
No hypotheses on the expansion, its equivariance, or the fractional blocks are needed. -/
theorem frameIntegral_quasiIso :
    QuasiIso ((decalage (.period c)).map (frameKoszulMap c F)) := by
  let := frameComplete c (R := R)
  obtain ⟨s,hs,hn⟩ := slot_exists q F.d
  have hf (x : M) : (frameToWitt c F).toLinearMap x =
      frameExpansion c F (AdicCompletion.of I _ (Finsupp.single o x)) := by
    rw [frameExpansion_single,frameMonomial_origin,mul_one]; rfl
  obtain ⟨G,P,u',v',hc,hG,hP,hu,hv,hpf,hsum⟩ := splitSeries (frameIdeal_fg c)
    (frameExpansion c F) (towerDiff c b U) (towerDiff_commute c b U) (twist c F)
    (twist_action c F) o s hs _ hf
  obtain ⟨δ,hδ⟩ := dividedDiff c F
  have hI : cyclotomicQuotient c ∈ I := by
    rw [frameXi]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  refine towerIntegral_quasiIso c b U M I hI (frameMu_regular c F) (frameDiff c F)
    (frameDiff_commute c F) δ hδ (fun t => {z // s z = some t})
    (fun t z => denominator q F.d z.val t) (fun t z => numerator q F.d z.val t)
    (fun t z => hn t _ z.property) G hc ?_ (frameToWitt c F).toLinearMap
    (frameDiff_action c F) P ?_ u' v' hu hv hpf hsum
  · intro t x z
    rw [hG,twist_apply,frameCharacter_apply,frameDiff_apply,add_sub_cancel]
  · intro i x
    rw [hP,twist_zero]

private def isoOfMap {k : Type} [CommRing k] {K₁ K₂ : CochainComplex (ModuleCat k) ℤ}
    (f : K₁ ⟶ K₂) (h : QuasiIso f) : DerivedCategory.Q.obj K₁ ≅ DerivedCategory.Q.obj K₂ :=
  asIso (DerivedCategory.Q.map f)

/-- Paper: BMS Theorem 9.4(iii). The resulting isomorphism in the derived category. -/
def frameDecalageIso :
    DerivedCategory.Q.obj ((decalage (.period c)).obj
      (show CochainComplex (ModuleCat W₀) ℕ from koszul (frameDiff c F) (frameDiff_commute c F))) ≅
        DerivedCategory.Q.obj (towerDecalage c b U) := by
  let f := (decalage (.period c)).map (frameKoszulMap c F)
  have : QuasiIso f := frameIntegral_quasiIso c F
  exact isoOfMap f this

end Masullo.Foundations.PrismaticSite.AOmega
