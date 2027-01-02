module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OrderedCochains_Geometry

/-!
# Pullback on the bounded charts

Paper: Complete I.3.5.3.2, pp. 103–104. A map over the integral model
induces the analytic restriction on punctured completions.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.OrderedCochains
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Generic ArcSupport ProperPunctured ProperPuncturedModel ProperAnalytic
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite
open AOmega.InvertMu AOmega.PrincipalOpens ProperBetaBMS57 ProperBeta IntegralEtale AnalyticModel
open scoped NormedField Valued TensorProduct
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section
open Huber Filter Topology

private def onPairs (p : ℕ) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    Pair.Hom (GenericRing.pair p A) (GenericRing.pair p B) := by
  let u : GenericRing p A →+* GenericRing p B := loc p f
  have he (x : A) : u (algebraMap A (GenericRing p A) x) =
      algebraMap B (GenericRing p B) (f x) := loc_eq p f x
  refine ⟨u, ?_, ?_⟩
  · apply continuous_of_continuousAt_zero u
    rw [ContinuousAt, map_zero]
    apply tendsto_def.mpr
    intro W hW
    obtain ⟨k, _, hk⟩ := (GenericRing.basis p B).mem_iff.mp hW
    refine (GenericRing.basis p A).mem_iff.mpr ⟨k, trivial, fun y hy => hk ?_⟩
    obtain ⟨x, rfl⟩ := mem_awayNhd.mp hy
    rw [he, map_mul, map_pow, map_natCast]
    exact algebraMap_pow_mul_mem_awayNhd k _
  · let S := (GenericRing.presentation p A).ringOfDefinition
    have h : ∀ x ∈ S, u x ∈ (GenericRing.pair p B).plus := by
      rw [show S = _ from GenericRing.presentation_ring p A]
      rintro _ ⟨x, rfl⟩
      rw [he]
      exact GenericRing.map_mem _ _ _
    intro x hx
    have hi : IsIntegral S x := hx
    apply Subring.isIntegrallyClosedIn_iff.mp
      (GenericRing.pair p B).isRingOfIntegralElements.isIntegrallyClosedIn
    exact hi.map_of_comp_eq (u.restrict S (GenericRing.pair p B).plus h) u (RingHom.ext fun _ => rfl)

end

variable {N : ℕ+} {Z : Scheme.{0}}
  {g : Z ⟶ Spec (CommRingCat.of (Localization.Away (N : ℤ)))} [IsProper g]
  {p : Nat.Primes} [Fact p.val.Prime] {d : PeriodData N p} (M : Atlas g d)

local notation "q" => p.val
local notation "c" => cyclo d
local notation "O" => 𝒪[ℂ_[p.val]]
local notation "Sm" => smoothZ.FullSubcategory
local notation "raw(" A ")" => CommRingCat.of (O ⊗[ℤ] CommRingCat.carrier
  (ObjectProperty.FullSubcategory.obj (A : Sm)))
local notation "F(" A ")" => fibreTest c A

section
open Masullo.Foundations.PrismaticSite.ProEtale

private theorem functions_pull {A B : Test} (f : B.space ⟶ A.space) :
    Spec.map (globalFunctions.map f.op) ≫ Spec.map (testFunctions A).inv =
      Spec.map (testFunctions B).inv ≫ Spec.map (CommRingCat.ofHom (Test.pull f).toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply (cancel_mono (testFunctions B).hom).mp
  rw [Category.assoc, testFunctions_naturality, Iso.inv_hom_id_assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {A B : Sm} (i : Spec A.obj ⟶ Z) (j : Spec B.obj ⟶ Z)
local notation "η" => sp (Subring.subtype O)
local notation "v" => pullback.fst (structureMap d g) η
local notation "pt(" E "," i ")" => (sp (fibrePoint c E) ≫ genericChart g d (A := E) i)
local notation "P" => ProperPuncturedModel.punctured q

private theorem point_natural (r : raw(A) ⟶ raw(B))
    (hr : Spec.map r ≫ modelChart g d (A := A) i = modelChart g d (A := B) j) :
    Spec.map ((P).map r) ≫ pt(A,i) = pt(B,j) := by
  have := ArcSupport.epi q (CommRingCat.of O)
  have hv : Mono v := (generic_pullback g d).mono_fst_of_mono
    (inferInstanceAs (Mono (Scheme.Spec.map ((toAway q).app (CommRingCat.of O)).op)))
  have e : (toPunctured q).app raw(A) ≫ (P).map r = r ≫ (toPunctured q).app raw(B) :=
    ((toPunctured q).naturality r).symm
  apply (cancel_mono v).mp
  rw [Category.assoc]
  refine (congrArg (Spec.map ((P).map r) ≫ ·) (chart_over d g (A := A) i)).trans ?_
  refine Eq.trans ?_ (chart_over d g (A := B) j).symm
  rw [← Category.assoc, ← Spec.map_comp, e,
    Spec.map_comp, Category.assoc, hr]

private theorem paste_points {X Y Z W T : Scheme.{0}} {a : X ⟶ Y} {b : Y ⟶ Z}
    {u : X ⟶ W} {w : W ⟶ Z} {l : Z ⟶ T} {m : W ⟶ T}
    (h : a ≫ b = u ≫ w) (e : w ≫ l = m) : a ≫ b ≫ l = u ≫ m := by
  rw [← Category.assoc, h, Category.assoc, e]

private theorem chart_natural (r : raw(A) ⟶ raw(B))
    (hr : Spec.map r ≫ modelChart g d (A := A) i = modelChart g d (A := B) j)
    (f : (F(B)).space ⟶ (F(A)).space)
    (hf : CommRingCat.ofHom (Test.pull f).toRingHom = (P).map r) :
    f ≫ completedChart g d (A := A) i M.smooth ≫ (realization (model d g M.smooth)).hom =
      completedChart g d (A := B) j M.smooth ≫ (realization (model d g M.smooth)).hom := by
  have h := (GluedAgreement.completed_agrees g d (A := A) i M.smooth).pull f
  have k := GluedAgreement.completed_agrees g d (A := B) j M.smooth
  rw [Category.assoc] at h k
  have he := functions_pull (A := F(A)) (B := F(B)) f
  rw [hf] at he
  have hp := paste_points he (point_natural (A := A) (B := B) i j r hr)
  erw [hp] at h
  exact h.eq k

end

/-- A map in tensor coordinates over the integral model has punctured
completion equal to pullback along the inclusion of analytic charts. -/
theorem chart_pull {V W : Z.Opens} (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (r : raw(integralRing g M.smooth hV) ⟶ raw(integralRing g M.smooth hW))
    (hr : Spec.map r ≫ openChart d g M.smooth hV = openChart d g M.smooth hW)
    (f : affineGeneric c (integralRing g M.smooth hW) ⟶ affineGeneric c (integralRing g M.smooth hV))
    (hf : f ≫ M.chart hV = M.chart hW) :
    (ProperPuncturedModel.punctured q).map r =
      CommRingCat.ofHom (Test.pull (C := F(integralRing g M.smooth hV))
        (B := F(integralRing g M.smooth hW)) f).toRingHom := by
  let A := integralRing g M.smooth hV
  let B := integralRing g M.smooth hW
  let u : Huber.Pair.Hom (F(A)).pair (F(B)).pair :=
    onPairs q ((LiftConstants.completion q).map r).hom
  let b := Test.map (C := F(A)) (B := F(B)) u
  have e : CommRingCat.ofHom (Test.pull (C := F(A)) (B := F(B)) b).toRingHom =
      (ProperPuncturedModel.punctured q).map r :=
    congrArg (fun w => CommRingCat.ofHom (Huber.Pair.Hom.toRingHom w))
      (Test.pull_map (C := F(A)) (B := F(B)) u)
  have hb : b ≫ M.chart hV = M.chart hW :=
    chart_natural M (A := A) (B := B) hV.fromSpec hW.fromSpec r hr b e
  have := M.chart_open hV
  have eb : f = b := (cancel_mono (M.chart hV)).mp (hf.trans hb.symm)
  rw [eb]
  exact e.symm

end Masullo.Complete.BettiLattices.FormalGluing.OrderedCochains
