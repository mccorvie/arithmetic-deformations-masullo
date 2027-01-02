module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticFramedDescent
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticHigherVanishing
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticLocalRootsError
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticLocalRootsLift

/-!
# Higher comparison on the pro-étale object of a very small frame

Paper: Complete I.3.5.3.1–3, pp. 102–104, Sch1 §§3, 9 and BMS §5.
The algebraic side uses the integral perfectoid limit of the étale Kummer tower.
On the analytic side we identify the one-factor Čech power with the frame object,
invert the tilted parameter and use the Artin–Schreier sequence on the slice.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticFramedHigh

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.EtaleKummerTower
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Foundations.PrismaticSite.ProEtale
open Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
open Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity
open Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison
open Masullo.Complete.BettiLattices.ProperBeta
open AnalyticFramedDescent AnalyticASRoot AnalyticCoker AnalyticHigherVanishing
open scoped KummerTorus NormedField Valued
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "D" => fibreTest c E
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => analyticData X hn
local notation "Γ" => analyticPlus X
local notation "J" => ProEtale.analyticTopology X hn
local notation "V" => frameObject c F

section Algebra
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "B∞" => Limit((p : ℕ), c, VerySmallFrame.d F, VerySmallFrame.torus F)

/-- Paper: Complete I.3.5.3.2, p. 103, BS Theorem 9.1. The algebraic source of
`frameAlpha` vanishes in degrees at least two by tilting the completed Kummer tower. -/
theorem frameLimit_isZero [Nontrivial (fibreTest c E).R] (n : ℕ) (hi : 2 ≤ n) :
    IsZero ((affineEtale p.val n).obj (frameCocone c F).pt) := by
  have : Nontrivial (GenericRing p.val Model) := inferInstanceAs (Nontrivial (fibreTest c E).R)
  have : Nontrivial Model := (algebraMap Model (GenericRing p.val Model)).domain_nontrivial
  have := modelNonunit c F
  have := EtaleKummerTower.integral c F.d F.torus F.torus_etale
  rw [frameCocone_pt]
  exact KummerCircle.affineEtale_perfectoid_isZero (p := p) B∞ (Localization.Away (p.val : B∞)) n hi

end Algebra

section Geometry

private theorem oneFactorIso {C : Type*} [Category* C] {Y Z : C}
    {π : Fin (0 + 1) → (Z ⟶ Y)} (h : IsPower π) : Nonempty (Z ≅ Y) := by
  obtain ⟨s, hs, _⟩ := h Y (fun _ ↦ 𝟙 Y)
  refine ⟨⟨π 0, s, h.ext ?_, hs 0⟩⟩
  intro i
  rw [Category.assoc, hs, Category.comp_id, Category.id_comp, Fin.eq_zero i]

/-- The finite étale levels of the actual frame give a presentation by affinoids. -/
theorem frameObject_charts : V ∈ charts S (affinoids X) :=
  ⟨ℕᵒᵖ, inferInstance, inferInstance, sequenceStages (frameTower c F),
    fun f ↦ (frameSpaces c F).transition f, fun i ↦ (frameSpaces c F).space_affinoid i.unop⟩

/-- Paper: Complete I.3.5.3.1, p. 102, BMS §5. The integral model of the
one-factor Čech power supplies a perfectoid model for the frame object itself. -/
theorem frameObject_admissible : AdmissibleAffinoidPerfectoid hn p.val V := by
  refine ⟨⟨ℕᵒᵖ, inferInstance, inferInstance, sequenceStages (frameTower c F),
    fun f ↦ (frameSpaces c F).transition f, fun i ↦ ?_⟩, ?_⟩
  · obtain ⟨A, _, h⟩ := (frameSpaces c F).space_affinoid i.unop
    exact ⟨A, h⟩
  · obtain ⟨e⟩ := oneFactorIso (frameFibrePowers c F 0).power
    obtain ⟨R, ⟨a⟩, hR⟩ := (FixedCech.frameFibrePowers_admissible c E F 0).2
    exact ⟨R, ⟨(completedColimit S Γ p.val).mapIso e.op ≪≫ a⟩, hR⟩

end Geometry

/-- Finite limits on the étale site of the generic fibre. -/
local instance frameSiteLimits : HasFiniteLimits (AnalyticEtale X) :=
  AnalyticEtale.finiteLimits hn

section Roots

local notation "b₀" => analyticScalars c (affineGenericScalars c E) hn

variable (E) in
/-- Paper: Complete I.3.5.3.1–2, pp. 102–103, BMS §5. The rational tilt with
the parameter induced by the integral scalars of the affine generic fibre. -/
@[expose] def frameRational : Sheaf J CommRingCat.{1} :=
  rationalTilt S Γ c b₀ (primeFlat c)

/-- Paper: Complete I.3.5.3.2, p. 103, Sch1 §3. For a numerator with denominator
exponent `d`, solve `x ^ p - t ^ (m * (p - 1)) * x = t ^ (p * m - d) * a` locally
in coefficient `p * d` with `m = d` and `t = p♭`. -/
theorem frameCoefficientRoots : AnalyticLocalRootsError.LocalCoefficientRoots S Γ c b₀ V := by
  intro U _ a d
  let t := tiltParameter S Γ c b₀ (primeFlat c)
  refine ⟨d, p.val * d, Nat.le_mul_of_pos_left d hp.out.pos, Nat.lt_pow_self hp.out.one_lt, ?_⟩
  obtain ⟨R, hR, H⟩ := AnalyticLocalRoots.exists_tilted_root_at hn c b₀
    (prime_isUnit D (fibreTest_uniformizer c E) (𝟙 _)) (p.val * d) d
    (t.val (op U) ^ (p.val * d - d) * a)
  refine ⟨R, hR, fun W g hg ↦ ?_⟩
  obtain ⟨x, hx⟩ := H g hg
  have e : ((tiltedSheaf S Γ p.val).obj.map g.op).hom (t.val (op U)) = t.val (op W) :=
    t.map_val g.op
  refine ⟨x, hx.trans ?_⟩
  rw [map_mul, map_pow, e]

variable (E) in
/-- The integral functions of the affine generic fibre meet the stage hypotheses. -/
theorem frameGeometry : StageGeometry S Γ c b₀ :=
  letI := AnalyticEtale.finiteLimits (test_noetherian D)
  analytic_stageGeometry D c (fibreTest_uniformizer c E) b₀

/-- Paper: Complete I.3.5.3.2, p. 103, Sch1 §3. Correcting the integral error
gives local solutions of `y ^ p - y = a` on every object over the frame. -/
theorem frameLocalRoots : LocalRoots (frameRational c E) p.val V := by
  intro U f a
  exact AnalyticLocalRootsError.localRoots_of_coefficientRoots (frameGeometry c E)
    (frameCoefficientRoots c F) f a

/-- Paper: Complete I.3.5.3.2, p. 103. Artin–Schreier is epic on the framed slice. -/
theorem framePhi_slice_epi :
    Epi (slicePhi (frameRational c E) p.val (rationalTilt_prime (frameGeometry c E)) V) :=
  (localRoots_iff_epi _ _ _ _).mp (frameLocalRoots c F)

end Roots

/-- Paper: Complete I.3.5.3.2, p. 103, BMS §5. The additive rational tilt
restricted to the slice over the actual frame object. -/
@[expose] def frameSlice : Sheaf ((J).over V) AddCommGrpCat.{1} :=
  (siteRestrict ((J).over V) J (Over.forget V)).obj (additiveSheaf (frameRational c E))

section Vanishing
variable {c}

/-- Paper: Complete I.3.5.3.1–2, pp. 102–103, BMS §5. Inverting the image of
`p♭` kills the higher derived sections on the affinoid perfectoid frame object. -/
theorem frameRational_isZero_of_obligation
    {u : affineGeneric c E ⟶ (Analytification.ground c.C).space}
    (hu : affineGenericScalars c E = geometricScalars c («X» := affineGeneric c E) u)
    (h : PerfectoidCechObligation c hn u) (n : ℕ) (hi : 0 < n) :
    IsZero ((objectCohomology J V n).obj (additiveSheaf (frameRational c E))) := by
  obtain ⟨B, hB, H⟩ := h
  have hz := rational_isZero c H (hB _ (frameObject_admissible c F)) (frameObject_charts c F)
    (primeFlat c) (primeFlat_not_isUnit c) n hi
  unfold scalarSection at hz
  simp only [← hu] at hz
  exact hz

/-- Paper: Complete I.3.5.3.1–2, pp. 102–103, BMS §5. The rational tilted
sheaf on the slice over the frame has zero cohomology in every positive degree. -/
theorem frameSlice_subsingleton_of_obligation
    {u : affineGeneric c E ⟶ (Analytification.ground c.C).space}
    (hu : affineGenericScalars c E = geometricScalars c («X» := affineGeneric c E) u)
    (h : PerfectoidCechObligation c hn u) (n : ℕ) (hi : 0 < n) :
    Subsingleton (Sheaf.H.{2} (frameSlice c F) n) :=
  slice_subsingleton J V n hi _ (frameRational_isZero_of_obligation F (u := u) hu h)

/-- Paper: Complete I.3.5.3.2, p. 103, Sch1 Theorem 9.3. The Artin–Schreier
sequence gives vanishing for constant coefficients modulo `p` in degrees at least two. -/
theorem frameCohomology_isZero_of_obligation
    {u : affineGeneric c E ⟶ (Analytification.ground c.C).space}
    (hu : affineGenericScalars c E = geometricScalars c («X» := affineGeneric c E) u)
    (h : PerfectoidCechObligation c hn u) (n : ℕ) (hi : 2 ≤ n) :
    IsZero ((frameSpaces c F).limitCohomology p.val n) := by
  have G := frameGeometry c E
  have hz := constant_subsingleton p.val (rationalTilt_prime G) V (rationalTilt_nontrivial G)
    (rationalTilt_idempotents G) (frameLocalRoots c F)
    (frameSlice_subsingleton_of_obligation F (u := u) hu h) n hi
  exact @AddCommGrpCat.isZero_of_subsingleton _ hz

/-- Paper: Complete I.3.5.3.2, p. 103, Sch1 Theorem 9.3. The framed comparison
modulo `p` is an isomorphism in degrees at least two, since both groups vanish. -/
theorem frameAlpha_isIso_of_obligation [Nontrivial (fibreTest c E).R]
    {u : affineGeneric c E ⟶ (Analytification.ground c.C).space}
    (hu : affineGenericScalars c E = geometricScalars c («X» := affineGeneric c E) u)
    (h : PerfectoidCechObligation c hn u) (n : ℕ) (hi : 2 ≤ n) :
    letI : NeZero p.val := ⟨hp.out.ne_zero⟩
    IsIso (frameAlpha c F p.val n) :=
  isIso_of_isInitial (frameLimit_isZero c F n hi).isInitial
    (frameCohomology_isZero_of_obligation F (u := u) hu h n hi).isInitial _

end Vanishing

section StructureMaps

/-- Positive-degree acyclicity on the slice for the tilted Čech structure map. -/
theorem frameSlice_subsingleton_of_tiltedCech
    (h : PerfectoidCechObligation c hn (TiltedCech.affineGenericBase c E)) (n : ℕ) (hi : 0 < n) :
    Subsingleton (Sheaf.H.{2} (frameSlice c F) n) :=
  frameSlice_subsingleton_of_obligation F (u := TiltedCech.affineGenericBase c E)
    (affineGenericScalars_coordinate c E) h n hi

/-- Positive-degree acyclicity on the slice for the fixed-frame Čech structure map. -/
theorem frameSlice_subsingleton_of_fixedCech
    (h : PerfectoidCechObligation c hn (FixedCech.affineGenericBase c E)) (n : ℕ) (hi : 0 < n) :
    Subsingleton (Sheaf.H.{2} (frameSlice c F) n) :=
  frameSlice_subsingleton_of_obligation F (u := FixedCech.affineGenericBase c E)
    (affineGenericScalars_eq c E) h n hi

/-- Higher comparison for the tilted Čech structure map. -/
theorem frameAlpha_isIso_of_tiltedCech [Nontrivial (fibreTest c E).R]
    (h : PerfectoidCechObligation c hn (TiltedCech.affineGenericBase c E)) (n : ℕ) (hi : 2 ≤ n) :
    letI : NeZero p.val := ⟨hp.out.ne_zero⟩
    IsIso (frameAlpha c F p.val n) :=
  frameAlpha_isIso_of_obligation F (u := TiltedCech.affineGenericBase c E)
    (affineGenericScalars_coordinate c E) h n hi

/-- Higher comparison for the fixed-frame Čech structure map. -/
theorem frameAlpha_isIso_of_fixedCech [Nontrivial (fibreTest c E).R]
    (h : PerfectoidCechObligation c hn (FixedCech.affineGenericBase c E)) (n : ℕ) (hi : 2 ≤ n) :
    letI : NeZero p.val := ⟨hp.out.ne_zero⟩
    IsIso (frameAlpha c F p.val n) :=
  frameAlpha_isIso_of_obligation F (u := FixedCech.affineGenericBase c E)
    (affineGenericScalars_eq c E) h n hi

end StructureMaps

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticFramedHigh
