module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Geometry

/-!
# The geometric base map in coordinates

The geometric scalar on the affine chart is computed by the pullback on
Huber pairs applied to the ground section in chart coordinates. This
separates the normalization of ground sections from the geometry of the
framed algebra.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory Opposite ProEtale
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite Analytification
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

/-- The ground affinoid as a complete Tate chart. -/
@[expose] def groundChart (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] : TateChart.{0} where
  R := (ground K).R
  ring := (ground K).comm
  uniform := (ground K).uniform
  add := (ground K).add
  top := (ground K).top
  complete := (ground K).complete
  hausdorff := inferInstanceAs (T2Space K)
  tate := IsTateRing.of_nontriviallyNormedField K
  pair := (ground K).pair
  sheaf := (ground K).sheaf

/-- The coordinate of the upstream choice of ground section. -/
@[expose] def groundCoordinate (x : 𝒪[c.C]) : c.C :=
  (chartFunctions (groundChart c.C)).hom
    (show (ground c.C).space.obj.plusSubring ⊤ from Specialization.groundScalars c.C x).val

variable [PeriodPair c] (E : smoothZ.FullSubcategory)

/-- The coordinate of the geometrically defined scalar on the affine chart. -/
@[expose] def geometricCoordinate (x : 𝒪[c.C]) : (affineChart c E).R :=
  (chartFunctions (affineChart c E)).hom
    (show (affineGeneric c E).obj.plusSubring ⊤ from
      geometricScalars c (affineGenericBase c E) x).val

/-- The geometric scalar is pulled back along the same map of Huber
pairs as in the computation of the coefficient of the framed tower. -/
theorem geometricCoordinate_eq (x : 𝒪[c.C]) :
    geometricCoordinate c E x =
      (Test.pull (B := Period.test c E) (C := ground c.C)
        (affineGenericBase c E)).toRingHom (groundCoordinate c x) := by
  let f := affineGenericBase c E
  let φ := Test.pull (B := Period.test c E) (C := ground c.C) f
  have h := chartFunctions_naturality (A := groundChart c.C) (B := affineChart c E) φ
  have e : comapOfPair (groundChart c.C).sheaf (affineChart c E).sheaf φ = f :=
    Test.map_pull (B := Period.test c E) (C := ground c.C) f
  rw [e] at h
  let x₀ : (ground c.C).space.obj.plusSubring ⊤ := Specialization.groundScalars c.C x
  change (chartFunctions (affineChart c E)).hom
    (show (affineGeneric c E).obj.plusSubring ⊤ from adicPlus.map f.op x₀).val = _
  rw [adicPlus_val]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) x₀.val

variable {E} (F : VerySmallFrame E.obj)

/-- Ground normalization suffices for equality with the framed coefficient. -/
theorem geometricCoordinate_coeff (x : 𝒪[c.C]) (h : groundCoordinate c x = x.val) :
    geometricCoordinate c E x =
      affineGeneric.coefficient c E (EnlargedKummer.formalEquiv c F (coeff c F x)) := by
  rw [geometricCoordinate_eq, h]
  exact affineGenericBase_coeff c F x

/-- On a nonzero affine generic ring, agreement with the framed
coefficient also forces normalization on the ground field. -/
theorem geometricCoordinate_coeff_iff [Nontrivial (affineChart c E).R] (x : 𝒪[c.C]) :
    geometricCoordinate c E x =
      affineGeneric.coefficient c E (EnlargedKummer.formalEquiv c F (coeff c F x)) ↔
    groundCoordinate c x = x.val := by
  rw [geometricCoordinate_eq, ← affineGenericBase_coeff c F x]
  let f : c.C →+* (affineChart c E).R :=
    (Test.pull (B := Period.test c E) (C := ground c.C) (affineGenericBase c E)).toRingHom
  exact f.injective.eq_iff

/-- Under the canonical ground scalar map, the ground chart coordinate of every valuation-ring
element is its underlying field element. -/
theorem groundCoordinate_eq_val (x : 𝒪[c.C]) : groundCoordinate c x = x.val := by
  change (chartFunctions (groundChart c.C)).hom
    (show (ground c.C).space.obj.plusSubring ⊤ from Specialization.groundScalars c.C x).val = x.val
  rw [Specialization.groundScalars_val]
  exact chartFunctions_presentationLimitAppTop (groundChart c.C) x.val

/-- Unconditional identification of the geometric scalar coordinate on the affine chart with the
framed tower coefficient. -/
theorem geometricCoordinate_eq_coeff (x : 𝒪[c.C]) :
    geometricCoordinate c E x =
      affineGeneric.coefficient c E (EnlargedKummer.formalEquiv c F (coeff c F x)) :=
  geometricCoordinate_coeff c F x (groundCoordinate_eq_val c x)

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
