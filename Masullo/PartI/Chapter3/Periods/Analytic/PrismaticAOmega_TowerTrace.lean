module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTrace_Analytic
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TowerTrace_Homotopy

/-!
# Reduction of the single-step residue test to almost surjectivity of trace

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1, Lemmas 4.5 and 4.10 and BMS §5.
Only the trace-value assertion remains as input. No rank restriction occurs
in that assertion. The fixed-degree calculation records what weight one gives.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity TowerGeometry

open TauCeti AnalyticSite Analytification
open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {X : AdicSpace.{0}}

section OrdinaryPowers

variable {U : AnalyticEtale X} (E : Over U)
  [∀ n : ℕ, HasProduct (fun _ : Fin (n+1) => E)]

local notation "powAt" Z:max n:max => ∏ᶜ fun _ : Fin (n+1) => Z
local notation "O" => analyticPlus X

private theorem ordinaryChart (hX : X.IsLocallyNoetherianAnalytic)
    (h : (ProEtale.analyticData X hX).transition E.hom) (hu : U ∈ affinoids X) (n : ℕ) :
    (powAt E n).left ∈ affinoids X := by
  let := AnalyticEtale.finiteLimits hX
  have := analyticTransitionChange X hX
  induction n with
  | zero =>
    exact (analytic_charts X hX).transition _
      (MorphismProperty.of_isPullback (first_zero E) h) hu
  | succ n ih =>
    exact (analytic_charts X hX).transition _
      (MorphismProperty.of_isPullback (first_pullback E n) h) ih

private theorem ordinaryStep (hX : X.IsLocallyNoetherianAnalytic)
    (h : (ProEtale.analyticData X hX).transition E.hom) (n : ℕ) :
    (ProEtale.analyticData X hX).transition (face E n 0) := by
  have := analyticTransitionChange X hX
  exact MorphismProperty.of_isPullback (first_pullback E n) h

/-- Trace on an ordinary Čech power with weight on the first coordinate. -/
def ordinaryLower (hX : X.IsLocallyNoetherianAnalytic)
    (h : (ProEtale.analyticData X hX).transition E.hom) (hu : U ∈ affinoids X)
    (w : (O).obj (op E.left)) (n : ℕ) :
    (O).obj (op (powAt E (n+1)).left) →+ (O).obj (op (powAt E n).left) :=
  ((ordinary hX).tr (face E n 0) (ordinaryStep E hX h n) (ordinaryChart E hX h hu n)).comp
    (AddMonoidHom.mulLeft ((O).map (first E (n+1)).op w))

/-- The zeroth coface contributes the trace of the weight before taking any colimit. -/
theorem ordinaryLower_first (hX : X.IsLocallyNoetherianAnalytic)
    (h : (ProEtale.analyticData X hX).transition E.hom) (hu : U ∈ affinoids X)
    (w : (O).obj (op E.left)) (n : ℕ) (z : (O).obj (op (powAt E n).left)) :
    ordinaryLower E hX h hu w n ((O).map (face E n 0).op z) =
      (O).map (powAt E n).hom.op ((ordinary hX).tr E.hom h hu w) * z := by
  unfold ordinaryLower
  rw [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, Transfers.proj,
    (ordinary hX).change (first_pullback E n) h hu]

/-- Each other coface commutes with weighted trace after shifting its index. -/
theorem ordinaryLower_face (hX : X.IsLocallyNoetherianAnalytic)
    (h : (ProEtale.analyticData X hX).transition E.hom) (hu : U ∈ affinoids X)
    (w : (O).obj (op E.left)) (n : ℕ) (i : Fin (n+2))
    (z : (O).obj (op (powAt E (n+1)).left)) :
    ordinaryLower E hX h hu w (n+1) ((O).map (face E (n+1) i.succ).op z) =
      (O).map (face E n i).op (ordinaryLower E hX h hu w n z) := by
  have big : IsPullback (face E (n+1) i.succ ≫ first E (n+1))
      (face E (n+1) 0) E.hom (face E n i ≫ (powAt E n).hom) := by
    rw [face_first, face_over]
    exact first_pullback E (n+1)
  have square := big.of_right (face_square E n i) (first_pullback E n)
  have eq := (ordinary hX).change square (ordinaryStep E hX h n) (ordinaryChart E hX h hu n)
    (ordinaryStep E hX h (n+1)) (ordinaryChart E hX h hu (n+1))
    ((O).map (first E (n+1)).op w * z)
  rw [map_mul, ← (O).map_comp_apply, ← op_comp, face_first] at eq
  exact eq

/-- At degree zero the shifted coface is restriction from the base. -/
theorem ordinaryLower_zero (hX : X.IsLocallyNoetherianAnalytic)
    (h : (ProEtale.analyticData X hX).transition E.hom) (hu : U ∈ affinoids X)
    (w : (O).obj (op E.left)) (i : Fin 1) (z : (O).obj (op (powAt E 0).left)) :
    let hq : (ProEtale.analyticData X hX).transition (powAt E 0).hom := by
      have := analyticTransitionChange X hX
      exact MorphismProperty.of_isPullback (first_zero E) h
    ordinaryLower E hX h hu w 0 ((O).map (face E 0 i.succ).op z) =
      (O).map (powAt E 0).hom.op ((ordinary hX).tr (powAt E 0).hom hq hu
        ((O).map (first E 0).op w * z)) := by
  intro hq
  have big : IsPullback (face E 0 i.succ ≫ first E 0) (face E 0 0)
      E.hom ((powAt E 0).hom ≫ 𝟙 U) := by
    rw [face_first, Category.comp_id]
    exact first_pullback E 0
  have square := big.of_right ((face_over E 0 i.succ).trans (face_over E 0 0).symm) (first_zero E)
  have eq := (ordinary hX).change square hq hu (ordinaryStep E hX h 0) (ordinaryChart E hX h hu 0)
    ((O).map (first E 0).op w * z)
  rw [map_mul, ← (O).map_comp_apply, ← op_comp, face_first] at eq
  exact eq

end OrdinaryPowers

section Degree

/-- For a fixed-rank presentation the unweighted trace on the pro-object
still sends one to the degree. -/
theorem trace_one (hX : X.IsLocallyNoetherianAnalytic)
    {Y Z : AnalyticEtale X} {d : Y ⟶ Z} {U V : AnalyticProEtale X hX}
    {a : V ⟶ (ν (ProEtale.analyticData X hX)).obj Y} {q : V ⟶ U}
    {b : U ⟶ (ν (ProEtale.analyticData X hX)).obj Z}
    (s : Square (ProEtale.analyticData X hX) (affinoids X) d a q b)
    (hz : Z ∈ affinoids X) {n : ℕ} (h : Degree d n) :
    letI := AnalyticEtale.finiteLimits hX
    trace (analyticGeometry X hX) (ordinary hX) s 1 = n := by
  let := AnalyticEtale.finiteLimits hX
  have e := atStage (analyticGeometry X hX) (ordinary hX) s
    (IsPullback.of_id_fst (f := d)) s.trans hz a b
    (by erw [CategoryTheory.Functor.map_id, Category.comp_id])
    (by erw [CategoryTheory.Functor.map_id, Category.comp_id])
    ((objects (ProEtale.analyticData X hX)).hom_ext s.pb.w) 1
  rw [map_one, ordinary_one hX d s.trans hz h, map_natCast] at e
  exact e

/-- The unweighted first projection contracts with scalar equal to the degree.
This computes the diagonal term in every nonnegative degree. -/
theorem lower_unweighted (hX : X.IsLocallyNoetherianAnalytic) (p : ℕ) [Fact p.Prime]
    {Y Z : AnalyticEtale X} {d : Y ⟶ Z} {U : (objects (ProEtale.analyticData X hX)).FullSubcategory} (E : Over U)
    [∀ n : ℕ, HasProduct (fun _ : Fin (n+1) => E)]
    {a : E.left ⟶ (ν (ProEtale.analyticData X hX)).obj Y}
    {b : U ⟶ (ν (ProEtale.analyticData X hX)).obj Z}
    (s : Square (ProEtale.analyticData X hX) (affinoids X) d a E.hom b)
    (hz : Z ∈ affinoids X) {n : ℕ} (h : Degree d n) (i : ℕ) :
    letI := AnalyticEtale.finiteLimits hX
    let M := modPresheaf (ProEtale.analyticData X hX) (analyticPlus X) p
    ∀ z : M.obj (op (∏ᶜ fun _ : Fin (i+1) => E).left),
      lower E p (analyticGeometry X hX) (analytic_charts X hX) (ordinary hX) s 1 i
        (M.map (face E i 0).op z) = n • z := by
  let := AnalyticEtale.finiteLimits hX
  intro M z
  rw [lower_first, trace_one hX s hz h, map_natCast, map_natCast, nsmul_eq_mul]

end Degree

section Almost

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

/-- Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1, Lemma 4.10.
For each ordinary finite étale surjection pulled back to an affinoid
perfectoid chart, every nonunit constant occurs as an integral trace
after passing to an affinoid stage over the target. -/
@[expose] def AlmostTrace (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) : Prop :=
  letI := AnalyticEtale.finiteLimits hX
  ∀ U ∈ perfectoidCharts hX p.val, ∀ {Y Z : AnalyticEtale X} (d : Y ⟶ Z),
    (ProEtale.analyticData X hX).transition d →
    ∀ (b : U ⟶ (ν (ProEtale.analyticData X hX)).obj Z) (x : 𝒪[c.C]), ¬ IsUnit x →
      StageValue (ordinary hX) d b (analyticScalars c (geometricScalars c u) hX x)

/-- Paper: Complete I.3.5.3.1, pp. 102–103, via BMS §5.
A single weight on the source works simultaneously on all powers.
The conclusion is the residue test on the given arrow. -/
theorem stepExact_of_almostTrace (hX : X.IsLocallyNoetherianAnalytic)
    (u : X ⟶ (Analytification.ground c.C).space) (tr : AlmostTrace c hX u) :
    StepExact c hX u := by
  let := AnalyticEtale.finiteLimits hX
  intro U hu E he hprod x hx
  obtain ⟨Y, Z, d, a, b, hd, sq⟩ := (relative_iff _ _).mp he
  let S := ProEtale.analyticData X hX
  let l : E.left ⟶ (ν S).obj Y := ObjectProperty.homMk a
  let r : U ⟶ (ν S).obj Z := ObjectProperty.homMk b
  have s : Square S (affinoids X) d l E.hom r := ⟨hd, hu.1, sq⟩
  let k := analyticScalars c (geometricScalars c u) hX
  obtain ⟨w, hw⟩ := (trace_iff_stage (analyticGeometry X hX) (ordinary hX) s (k x)).mpr
    (tr U hu d hd r x hx)
  exact @exact_of_trace _ _ _ S (analyticPlus X) (affinoids X) Y Z d U r E hprod l p hp c k
    (analyticGeometry X hX) (analytic_charts X hX) (ordinary hX) s w x hw

end Almost

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerTrace
