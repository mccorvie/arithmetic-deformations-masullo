module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_General
import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Criterion_Imports

/-!
# Detecting the almost comparison on the reduction modulo μ

Paper: BhattBMS Lemma 5.14 and Example 5.15, p. 25. We use the telescope
argument of DecalageAinfComparison_Almost for the cone, and the signed
shift on pairs of DecalageAinfComparison_Bockstein for the boundary.
-/
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass

open CategoryTheory Limits Pretriangulated DerivedCategory CochainComplex Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard

open TauCeti
open scoped Pointwise

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open scoped NormedField Valued
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)

private theorem geom_congr (x : W) :
    ∃ b, ∑ j ∈ Finset.range q, x^j = (q : W) + b * (x - 1) := by
  have hd : x - 1 ∣ ∑ j ∈ Finset.range q, (x^j - 1) :=
    Finset.dvd_sum fun i _ => sub_one_dvd_pow_sub_one x i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hd
  obtain ⟨b,hb⟩ := hd
  exact ⟨b, by rw [mul_comm b, ← hb, add_sub_cancel]⟩

/-- The recurrence used to lift annihilation from the reduction modulo p. -/
public theorem fraction_rec (n : ℕ) :
    ∃ b, fractionalCharacter c n - 1 =
      ((q : W) + b * (fractionalCharacter c (n+1) - 1)) * (fractionalCharacter c (n+1) - 1) := by
  obtain ⟨b,hb⟩ := geom_congr c (fractionalCharacter c (n+1))
  exact ⟨b, by rw [← hb, geom_sum_mul, fractionalCharacter_step]⟩

local notation "D" => DerivedCategory (ModuleCat W)
local notation "H" i:max => homologyFunctor (ModuleCat W) i
local notation "a" n:max => (fractionalCharacter c n - 1)

/-- The intersection of the kernels of all squared inverse Frobenius translates is zero. -/
@[expose] public def NoSimultaneousTorsion (M : Type) [AddCommGroup M] [Module W M] : Prop :=
  ∀ x : M, (∀ n, (a n)^2 • x = 0) → x = 0

/-- Paper: BMS Lemma 9.12, pp. 75–76. Derived completeness promotes the almost
comparison modulo p to annihilation of every cohomology module of the cone. -/
public theorem almostCone {C E : D} (g : C ⟶ E)
    (hC : completeCohomology (q : W) C) (hE : completeCohomology (q : W) E)
    (ha : AlmostModPrime c g) :
    ∃ (Z : D) (v : E ⟶ Z) (w : Z ⟶ C⟦(1 : ℤ)⟧), Triangle.mk g v w ∈ distTriang _ ∧
      ∀ i n (x : (H i).obj Z), a n • x = 0 := by
  obtain ⟨Z,v,w,hT,B,s,t,hU,hB⟩ := ha
  exact Coefficient.almostCone q (fun n => a n) (fraction_rec c) g hC hE
    ⟨Z,v,w,hT,B,s,t,hU,fun i n => hB i _ (fraction_nonunit c n)⟩

/-- A cone annihilated on cohomology by these factors has zero décalage. -/
public theorem etaConeZero (Z : D) (h : ∀ i n (x : (H i).obj Z), a n • x = 0) :
    IsZero ((moduleLEta μ).obj Z) :=
  Coefficient.etaConeZero (fun n => a n) μ
    ⟨_, (dividedXi_mul c 0).symm.trans (mul_comm _ _)⟩ Z h

/-- Paper: BhattBMS Example 5.15, p. 25. The two outer terms in the
multiplication triangle are killed by aₙ, hence the middle one by aₙ². -/
public theorem modConeKilled (Z : D) (h : ∀ i n (x : (H i).obj Z), a n • x = 0)
    (i : ℤ) (n : ℕ) (x : (modHomology μ i).obj Z) : (a n)^2 • x = 0 :=
  Coefficient.modConeKilled (fun n => a n) μ Z h i n x

/-- Paper: BhattBMS Lemma 5.14, p. 25. The connecting map after reduction
lands in the common kernel, so vanishes under the torsion criterion. -/
public theorem boundaryZero {C Z : D} (w : Z ⟶ C⟦(1 : ℤ)⟧)
    (h : ∀ i n (x : (H i).obj Z), a n • x = 0)
    (ht : ∀ i, NoSimultaneousTorsion c ((modHomology μ i).obj C)) (i : ℤ) :
    (modHomology μ i).map w = 0 :=
  Coefficient.boundaryZero (fun n => a n) μ w h ht i

/-- Paper: Complete I.3.5.3.1, p. 102, via BhattBMS Lemma 5.14 and Example 5.15.
The mod-μ criterion implies the comparison without a separate injectivity assumption. -/
public theorem isIso_of_noSimultaneousTorsion {C E : D} (g : C ⟶ E)
    (hC : completeCohomology (q : W) C) (hE : completeCohomology (q : W) E)
    (ha : AlmostModPrime c g)
    (ht : ∀ i, NoSimultaneousTorsion c ((modHomology μ i).obj C)) :
    IsIso ((moduleLEta μ).map g) := by
  obtain ⟨Z,v,w,hT,h⟩ := almostCone c g hC hE ha
  obtain ⟨d,hd⟩ := moduleLEta_triangle μ _ hT (boundaryZero c w h ht)
  exact (Triangle.isZero₃_iff_isIso₁ _ hd).mp (etaConeZero c Z h)

end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass
