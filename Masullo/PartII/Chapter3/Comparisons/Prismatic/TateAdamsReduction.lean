module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateMayerVietoris_Prismatic
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateDiagonalUnits_Chart

/-!
# Reduction of the integral chart class

Complete II.3.8.1.2, p. 207. Track the class through universe extension,
extension by zero, scalar restriction and sheafification on the overlap.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.TateAdamsLog

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite DerivedCategory
open Masullo.Foundations.PrismaticSite SectionModels
open Masullo.Foundations.PrismaticSite.HodgeTate
open Masullo.Foundations.PrismaticSite.ContinuousForms
open SiteSquare CechCochains HodgeTateChart HodgeTateCup HodgeTateBockstein
open Prismatic LineCohomology.TwoCharts
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Cochains

variable {B : Type u} [CommRing B] (I : Ideal B) (D : CosimplicialObject (CommAlgCat.{u} B))

local notation "emb" => ComplexShape.embeddingUpNat
local notation "π" => Ideal.Quotient.mk I
local notation "ρ" => CechCochains.res π
local notation "K" => Functor.obj (affineCochains B) D
local notation "J" => Functor.obj (affineCochains (B ⧸ I)) (D ⋙ cartierFibre I)
local notation "X" => HomologicalComplex.extend (cech D) emb
local notation "Y" => HomologicalComplex.extend (cech (D ⋙ cartierFibre I)) emb

private theorem cocycle_up (x : D.obj ⦋1⦌) (hx : diagonalDifferential D 1 x = 0) :
    ∃ a : (X).X 1, ((cech D).extendXIso emb (i := 1) rfl).hom a = ULift.up x ∧
      (X).d 1 2 a = 0 := by
  let e := (cech D).extendXIso emb (i := 1) rfl
  refine ⟨e.inv (ULift.up x), ConcreteCategory.congr_hom e.inv_hom_id _, ?_⟩
  have hd : (cech D).d 1 2 (ULift.up x) = 0 :=
    ULift.ext ((affineCochains_d_apply D 1 x).trans hx)
  erw [(cech D).extend_d_eq emb (i := 1) (j := 2) rfl rfl]
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, ← ModuleCat.comp_apply e.inv e.hom,
    e.inv_hom_id, ModuleCat.id_apply, hd]
  exact map_zero ((cech D).extendXIso emb (i := 2) rfl).inv.hom

private theorem act_rep (a : (X).X 1) (z : (homologyFunctor (ModuleCat.{u + 1} B) 1).obj (Q.obj X)) (hz : Represents X 1 a z)
    (ha : (X).d 1 2 a = 0) :
    let t := extendAfter ρ (reduceMap I D)
    Represents Y 1 (t.f 1 a)
      (((ρ).mapDerivedCategoryHomologyIso 1).hom.app (Q.obj Y)
        ((homologyFunctor (ModuleCat.{u + 1} B) 1).map (act ρ (reduceMap I D)) z)) := by
  let t := extendAfter ρ (reduceMap I D)
  have hn := hz.map t
  have hd : (Y).d 1 2 (t.f 1 a) = 0 :=
    (ConcreteCategory.congr_hom (t.comm 1 2) a).trans
      ((congrArg (t.f 2) ha).trans (map_zero _))
  obtain ⟨y, hy⟩ := Represents.of_cocycle (C := Y) (n := 1) hd
  have he := Represents.functor ρ (fun _ z => z) (fun _ _ => rfl) hy hn
  dsimp only
  erw [act, Functor.map_comp, ModuleCat.comp_apply, he]
  exact hy

/-- The actual derived cohomology map on the quotient cochains. -/
@[expose] def reduceCech : (homologyFunctor (ModuleCat.{u + 1} B) 1).obj (real (cech D)) ⟶
    (ρ).obj ((homologyFunctor (ModuleCat.{u + 1} (B ⧸ I)) 1).obj (real (cech (D ⋙ cartierFibre I)))) :=
  (homologyFunctor (ModuleCat.{u + 1} B) 1).map (act ρ (reduceMap I D)) ≫ ((ρ).mapDerivedCategoryHomologyIso 1).hom.app _

/-- A representative of an integral class projects to the same representative
for the derived quotient under the actual cochain comparisons. -/
theorem reduceCech_apply (z : (homologyFunctor (ModuleCat.{u + 1} B) 1).obj (real (cech D))) (x : D.obj ⦋1⦌)
    (hz : (K).homologyι 1 ((liftedHomology K 1).hom z).down = project D 1 x) :
    (J).homologyι 1 ((liftedHomology J 1).hom (reduceCech I D z)).down =
      fibreProjection I D 1 x := by
  obtain ⟨a, ha, hd⟩ := cocycle_up D x
    ((homology_iff D 1 x).mp ⟨_, hz⟩)
  obtain ⟨y, hy⟩ := Represents.of_cocycle (C := X) (n := 1) hd
  have he : y = z := by
    apply (ModuleCat.mono_iff_injective (liftedHomology K 1).hom).mp inferInstance
    apply ULift.ext
    apply (ModuleCat.mono_iff_injective ((K).homologyι 1)).mp inferInstance
    exact (Represents.lifted K 1 hy).trans
      ((congrArg ((K).pOpcycles 1) (congrArg ULift.down ha)).trans hz.symm)
  subst z
  refine (Represents.lifted J 1 (act_rep I D a y hy hd)).trans
    (Eq.trans ?_ (fibreProjection_apply I D 1 x).symm)
  refine congrArg ((J).pOpcycles 1) (congrArg ULift.down ?_)
  exact (ConcreteCategory.congr_hom (extendAfter_f ρ (reduceMap I D) 1) a).trans
    ((congrArg ((reduceMap I D).f 1) ha).trans (reduceMap_f I D 1 (ULift.up x)))

end Cochains

section Chart

open DiagramExtension

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (U : X.AffineEtale) (M : Presentation N p (chartRing f U))

local notation "Pₚ" => completedBP p N
local notation "B" => CompletedBase G p
local notation "I" => Ideal.map (algebraMap A B) (G.J p)
local notation "π" => Ideal.Quotient.mk I
local notation "ρ" => CechCochains.res π
local notation "Y" => adamsOver p N f
local notation "Z" => Functor.obj (adamsCharts p N f) U
local notation "K" => Functor.obj (affineCochains B) M.D.algebras
local notation "J" => Functor.obj (affineCochains (B ⧸ I)) (M.D.algebras ⋙ cartierFibre I)
local notation "δ" => reductionToSheaf Y π

/-- The integral comparison on an induced chart, before the quotient. -/
@[expose] def chartIntegral :
    (evalDerived (op Z)).obj (chartDiagram Y) ≅ real (cech M.D.algebras) :=
  sectionDiagramAt Pₚ (forgetEt Y).op (op Z) ≪≫ diagonalSections M (chartRing_spec f U)

private theorem chart_unit :
    (evalDerived (op Z)).map δ ≫ (evalSquare (FormalEt Y)ᵒᵖ π (op Z)).app _ ≫
        (ρ).mapDerivedCategory.map (chartComplex p N f (U := U) M).hom =
    (chartIntegral p N f U M).hom ≫ act ρ (reduceMap I M.D.algebras) := by
  erw [← Category.assoc, reductionToSheaf_app, Category.assoc, Category.assoc,
    ← Functor.map_comp, chartComplex_unit, ← Category.assoc]
  rfl

/-- The degree-one integral cohomology on this chart. -/
@[expose] def chartIntegralClasses :
    (homologyFunctor (ModuleCat.{u + 1} B) 1).obj ((evalDerived (op Z)).obj (chartDiagram Y)) ≅
      (ModuleCat.uliftFunctor.{u + 1, u} B).obj ((K).homology 1) :=
  (homologyFunctor (ModuleCat.{u + 1} B) 1).mapIso (chartIntegral p N f U M) ≪≫
    liftedHomology K 1

private theorem chart_square :
    reduceAt π δ Z 1 ≫ (ρ).map (chartClasses p N f (U := U) M 1).hom =
      (homologyFunctor (ModuleCat.{u + 1} B) 1).map (chartIntegral p N f U M).hom ≫
        reduceCech I M.D.algebras ≫ (ρ).map (liftedHomology J 1).hom := by
  have he := ((ρ).mapDerivedCategoryHomologyIso 1).hom.naturality
    (chartComplex p N f (U := U) M).hom
  erw [reduceAt, chartClasses_hom, (ρ).map_comp, Category.assoc, ← Category.assoc
    (((ρ).mapDerivedCategoryHomologyIso 1).hom.app _), ← he, ← Category.assoc,
    ← Category.assoc, ← Functor.map_comp,
    Category.assoc ((evalDerived (op Z)).map δ), chart_unit p N f U M,
    Functor.map_comp, reduceCech]
  erw [Category.assoc, Category.assoc]

/-- The derived reduction followed by the chart comparison takes the
class of a cocycle to its termwise image. -/
theorem chart_reduction (x : M.D.algebras.obj ⦋1⦌) (y : (K).homology 1)
    (hy : (K).homologyι 1 y = project M.D.algebras 1 x) :
    (J).homologyι 1 ((chartClasses p N f (U := U) M 1).hom
      (reduceAt π δ Z 1 ((chartIntegralClasses p N f U M).inv (ULift.up y)))).down =
        fibreProjection I M.D.algebras 1 x := by
  let z := (chartIntegralClasses p N f U M).inv (ULift.up y)
  have he := ConcreteCategory.congr_hom (chart_square p N f U M) z
  refine (congrArg (fun w => (J).homologyι 1 w.down) he).trans ?_
  apply reduceCech_apply
  exact (congrArg (fun w => (K).homologyι 1 w.down)
    (ConcreteCategory.congr_hom (chartIntegralClasses p N f U M).inv_hom_id (ULift.up y))).trans hy

end Chart

end Masullo.ADIV.PrimeComparison.TateAdamsLog
