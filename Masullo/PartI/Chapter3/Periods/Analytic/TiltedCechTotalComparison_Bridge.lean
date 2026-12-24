module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Nerve
public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Almost

/-!
# Transfer to a small Witt-linear model of the comparison

The geometric cone has coefficients in the universe of sheaves. The
predicate used by the décalage criterion is on small Witt modules.
We specify exactly the scalar compatibility needed to transfer the
annihilation to such a model. An injection on cohomology suffices.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale DerivedCategory Pretriangulated
open TauCeti KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

section

private theorem transfer {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R] [CharP R p]
    [PerfectRing R p] {M : Type} [AddCommGroup M] [Module (WittVector p R) M]
    {N : AddCommGrpCat.{1}} (t : R → (N ⟶ N)) (i : ℤ)
    (ht : ∀ y, ¬ IsUnit y → ∀ k : ℕ, i < k → (End.of (t y) ^ k).asHom = 0)
    (j : M →+ N) (hj : Function.Injective j)
    (h : ∀ (a : WittVector p R) x, j (a • x) = t (a.coeff 0) (j x))
    (a : WittVector p R) (ha : ¬IsUnit (a.coeff 0)) (x : M) : a • x = 0 := by
  let k := p ^ i.toNat
  have hk : i < k := by
    have : i.toNat < p ^ i.toNat := Nat.lt_pow_self hp.out.one_lt
    unfold k
    omega
  obtain ⟨y,hy⟩ := (bijective_iterateFrobenius R p i.toNat).surjective (a.coeff 0)
  change y ^ k = a.coeff 0 at hy
  have hn : ¬ IsUnit y := fun u => ha (hy ▸ u.pow k)
  let b := WittVector.teichmuller p y
  have hb : b.coeff 0 = y := WittVector.teichmuller_coeff_zero _ _
  have e (r : ℕ) : j (b ^ r • x) = (End.of (t y) ^ r).asHom (j x) := by
    induction r with
    | zero => rw [pow_zero, one_smul, pow_zero, End.one_asHom]; rfl
    | succ r ih =>
      rw [pow_succ', mul_smul, h b, hb, ih, pow_succ', End.mul_asHom]
      rfl
  have hb' : (b ^ k).coeff 0 = a.coeff 0 := by
    change WittVector.constantCoeff (b ^ k) = _
    rw [map_pow, WittVector.constantCoeff_apply, hb, hy]
  apply hj
  rw [h, ← hb', ← h, e, ht y hn k hk, map_zero]
  rfl

end

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "A" => analyticTilted hn q
local notation "J" => ProEtale.analyticTopology X hn
local notation "u" => affineGenericBase c E
local notation "β" => analyticTiltScalars c (geometricScalars c u) hn
local notation "W" => WittVector q (PreTilt 𝒪[Cyclo.C c] q)
local notation "U" => periodDiagram c F s

local instance bridgeLimits : HasFiniteLimits (AnalyticEtale X) :=
  AnalyticEtale.finiteLimits hn

local instance bridgeGrothendieck {D : Type*} [Category* D] [EssentiallySmall.{1} D]
    (K : GrothendieckTopology D) [HasSheafify K AddCommGrpCat.{1}] :
    IsGrothendieckAbelian.{1} (Sheaf K AddCommGrpCat.{1}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} K AddCommGrpCat.{1}


/-- The scalar endomorphism from the standard lift to the injective resolution. -/
@[expose] def coneScalar (I : InjectiveResolution (additiveSheaf A)) (i : ℤ) (y : PreTilt 𝒪[c.C] q) :=
  HomologicalComplex.homologyMap (totalize.map
    (quotientAction J U I (scalarAction (F := A) β y))) i

/-- A small Witt-linear arrow with a reduced cone mapping injectively into
the total quotient in each degree, compatibly with the Witt scalar action.
This is a comparison of cohomology groups and specifies no vanishing. -/
@[expose] def ReducedConeModel (I : InjectiveResolution (additiveSheaf A))
    {C D : DerivedCategory (ModuleCat.{0} W)} (g : C ⟶ D) : Prop :=
  ∃ (Z : DerivedCategory (ModuleCat.{0} W)) (v : D ⟶ Z) (w : Z ⟶ C⟦(1 : ℤ)⟧),
    Triangle.mk g v w ∈ distTriang _ ∧
    ∃ (B : DerivedCategory (ModuleCat.{0} W)) (r : Z ⟶ B) (t : B ⟶ Z⟦(1 : ℤ)⟧),
      Triangle.mk (q • 𝟙 Z) r t ∈ distTriang _ ∧
      ∀ i, ∃ j : ((homologyFunctor (ModuleCat.{0} W) i).obj B) →+
          ((totalize.obj (cokernel (augmentation J U I))).homology i),
        Function.Injective j ∧ ∀ (a : W) x, j (a • x) = coneScalar c F s I i (a.coeff 0) (j x)

/-- Paper: BMS §9. Transfer to the exact predicate of the décalage
criterion whenever a compatible small reduced cone model is available. -/
theorem almostModPrime_of_model (I : InjectiveResolution (additiveSheaf A))
    {C D : DerivedCategory (ModuleCat.{0} W)} (g : C ⟶ D) (h : AdmissibleTiltedAcyclicity c hn u)
    (m : ReducedConeModel c F s I g) : AlmostModPrime c g := by
  obtain ⟨Z,v,w,hZ,B,r,t,hB,m⟩ := m
  refine ⟨Z,v,w,hZ,B,r,t,hB,fun i => ?_⟩
  obtain ⟨j,hj,he⟩ := m i
  refine transfer (coneScalar c F s I i) i ?_ j hj he
  intro y hy k hk
  exact total_quotient J U I (scalarAction (F := A) β y)
    (fun l n hpos => h.higher _ (periodFibrePowers_admissible c F s l) n hpos y hy) i k hk

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
