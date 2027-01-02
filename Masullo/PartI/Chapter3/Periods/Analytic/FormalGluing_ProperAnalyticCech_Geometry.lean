module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticModelGluing
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperAnalyticCech_Rows
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperAnalyticCech_Restriction
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalFormalOpens_Site

/-!
# The completed cover and its ordered fibre products
Paper: Complete I.3.5.3.2, p. 103. Transport the completed atlas to the analytic
target using properness only there. The intersection calculation is on centres.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ProperAnalytic
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite AnalyticEtale
open AOmega.InvertMu AOmega.PrincipalOpens ProperBetaBMS57 ProperBeta IntegralEtale AnalyticModel
open scoped NormedField Valued TensorProduct
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section
variable {X : AdicSpace.{0}} {T : AnalyticEtale X} [HasFiniteLimits (AnalyticEtale X)]
  (E : PreZeroHypercover.{0} T) {n : ℕ} (x : Fin (n+1) → E.I₀)

/-- The fibre product of open objects is determined by its pointwise image. -/
def overlapIso (t : IsTerminal T) (V : AnalyticEtale X)
    (hV : PreAdicSpace.IsOpenImmersion V.π.hom)
    (h : ∀ i, PreAdicSpace.IsOpenImmersion (E.X i).π.hom)
    (e : ∀ z : X.obj, z ∈ Set.range V.π.hom.base ↔
      ∀ i, z ∈ Set.range (E.X (x i)).π.hom.base) :
    (overlap E x).left ≅ V := by
  let m (i : Fin (n+1)) : (overlap E x).left ⟶ E.X (x i) :=
    (Pi.π (fun j => Over.mk (E.f (x j))) i).left
  let a : (overlap E x).left ⟶ V := ((intoImmersion hV).mpr fun z hz =>
    (e z).mpr fun i => (intoImmersion (h _)).mp ⟨m i⟩ hz).some
  let b (i : Fin (n+1)) : V ⟶ E.X (x i) :=
    ((intoImmersion (h _)).mpr fun z hz => (e z).mp hz i).some
  let l : Over.mk (t.from V) ⟶ overlap E x :=
    Pi.lift (fun i => Over.homMk (b i) (t.hom_ext _ _))
  let u : overlap E x ⟶ Over.mk (t.from V) := Over.homMk a (t.hom_ext _ _)
  have hu : u ≫ l = 𝟙 _ := by
    refine Pi.hom_ext _ _ fun i => Over.OverMorphism.ext ?_
    exact immersionUnique (h (x i)) _ _
  exact ⟨a,l.left,congrArg (fun f => Over.Hom.left f) hu,immersionUnique hV _ _⟩

end

private theorem image_iso {X Y Z : AdicSpace.{0}} (f : Z ⟶ X) (e : X ≅ Y) (y : Y.obj) :
    y ∈ Set.range (f ≫ e.hom).hom.base ↔ e.inv.hom.base y ∈ Set.range f.hom.base := by
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨z,?_⟩
    rw [← AdicSpace.comp_hom_base_apply, Category.assoc, e.hom_inv_id, Category.comp_id]
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    rw [AdicSpace.comp_hom_base_apply, hz, ← AdicSpace.comp_hom_base_apply, e.inv_hom_id]
    rfl

local notation "Base(" N ")" => Spec (CommRingCat.of (Localization.Away ((N : ℕ+) : ℤ)))
variable {N : ℕ+} {Z : Scheme.{0}} (g : Z ⟶ Base(N)) [IsProper g]
  {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)

/-- A framed atlas together with the point-covering property on the proper model. -/
structure Atlas where
  smooth : Smooth g
  W : FiniteAffines Z
  framed : ∀ i, Nonempty (VerySmallFrame Γ(Z, W.opens i))
  covers : ∀ x : (model d g smooth).rigid.obj, ∃ i, x ∈ Set.range (completedChart g d
    (A := integralRing g smooth (W.affine i)) (W.affine i).fromSpec smooth).hom.base

/-- Paper: Complete I.3.5.3.2, p. 103. Select the finite atlas before completion. -/
def atlas (s : Smooth g) : Atlas g d :=
  let h := framed_atlas g d s
  ⟨s,h.choose,h.choose_spec.1,h.choose_spec.2⟩

namespace Atlas
variable {g d} (M : Atlas g d)
local notation "D" => ModelCover.genericCover (model d g M.smooth)
local notation "Ω" => SchemeCover.space D
local notation "hX" => locallyNoetherian D
local notation "B" => AnalyticEtale.base hX
local notation "R(" h ")" => integralRing g M.smooth h

/-- Bounded chart as an open in the proper analytification. -/
@[expose] def chart {U : Z.Opens} (h : IsAffineOpen U) :
    affineGeneric (cyclo d) R(h) ⟶ Ω :=
  completedChart g d (A := R(h)) h.fromSpec M.smooth ≫ (realization (model d g M.smooth)).hom

theorem chart_open {U : Z.Opens} (h : IsAffineOpen U) :
    PreAdicSpace.IsOpenImmersion (M.chart h).hom := by
  have := @completedChart_open _ _ g _ _ d R(h) h.fromSpec h.isOpenImmersion_fromSpec
    M.smooth inferInstance
  rw [chart, ObjectProperty.FullSubcategory.comp_hom]
  infer_instance

attribute [local instance] chart_open

/-- The actual family on the analytic étale site. -/
@[expose] def cover : PreZeroHypercover.{0} B where
  I₀ := M.W.ι
  X i := obj hX (M.chart (M.W.affine i))
  f i := AnalyticEtale.homMk (M.chart (M.W.affine i)) (Category.comp_id _)

theorem covering : M.cover.sieve₀ ∈ AnalyticEtale.topology Ω B := by
  refine (mem_topology hX).mpr fun y => ?_
  obtain ⟨i,hi⟩ := M.covers ((realization (model d g M.smooth)).inv.hom.base y)
  exact ⟨_,M.cover.f i,M.cover.sieve₀_f i,
    (image_iso _ (realization (model d g M.smooth)) y).mpr hi⟩

/-- Labels of a nonempty tuple, forgetting order only for taking the integral meet. -/
@[expose] def labels {n : ℕ} (x : Fin (n+1) → M.W.ι) : M.W.intersections :=
  ⟨Set.range x,Set.range_nonempty _⟩

theorem chart_range {n : ℕ} (x : Fin (n+1) → M.W.ι) (y : (Ω).obj) :
    y ∈ Set.range (M.chart (M.W.affine_meet (M.labels x))).hom.base ↔
      ∀ i, y ∈ Set.range (M.chart (M.W.affine (x i))).hom.base := by
  simp only [chart, image_iso, completed_overlap]
  constructor
  · exact fun h i => h ⟨x i,i,rfl⟩
  · rintro h ⟨j,i,rfl⟩
    exact h i

theorem limits : HasFiniteLimits (AnalyticEtale Ω) := finiteLimits hX

/-- Paper: Complete I.3.5.3.2, p. 103. The ordered fibre product is the completed
chart of the integral meet. -/
def orderedIso {n : ℕ} (x : Fin (n+1) → M.W.ι) :
    (@overlap _ _ M.limits B M.cover n x).left ≅ obj hX (M.chart (M.W.affine_meet (M.labels x))) :=
  @overlapIso _ _ M.limits M.cover n x (baseIsTerminal hX) (obj hX (M.chart (M.W.affine_meet (M.labels x))))
    (M.chart_open (M.W.affine_meet (M.labels x)))
    (fun i => M.chart_open (M.W.affine i)) (M.chart_range x)

end Atlas
end Masullo.Complete.BettiLattices.FormalGluing.ProperAnalytic
