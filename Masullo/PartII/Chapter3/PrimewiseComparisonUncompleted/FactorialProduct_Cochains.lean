module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.FactorialProduct_Naturality
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.ChoiceIndependence_Realization
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Restriction

/-!
# The site cochains as a cosimplicial algebra over B

Paper: Complete II.3.7.1.2, pp. 202–203. On every string take the
completed factorial ring at the final vertex, with its own product.
The map from the original site is entrywise completion, and the
comparison to the marked envelope is multiplicative on every string.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
attribute [local instance] HasDerivedCategory.standard

universe u
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)
  (M : MarkedCharts f N k p J)

local notation "ℭ" => Masullo.PartII.Chapter2.Chart f
local notation "L" => ℭ × SimplexCategory
local notation "vars(" i ")" =>
  Masullo.PartII.Chapter2.Chart.Variables (Prod.fst i) (SimplexCategory.len (Prod.snd i))
local notation "F(" i ")" => (AllOrders.adams N vars(i) k
  (Masullo.PartII.Chapter2.Chart.kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))))
local notation "H(" i ")" => Ideal.map (algebraMap A F(i)) (Ideal.span {(p.val : A)} ⊔ G.I)
local notation "G₀(" i "," r ")" => N.factorialLevel k
  (Masullo.PartII.Chapter2.Chart.ideal_le_kernel (Prod.fst i) (SimplexCategory.len (Prod.snd i))) r
local notation "T(" i ")" => FactorialChartMap F(i) (fun r => G₀(i,r)) H(i) p
local notation "W" => projectionLift A
local notation "D" => Functor.curry.obj (levelModules f N k)
local notation "B" => CompletedBase J.prism p
local notation "Â" => AdicCompletion G.I A


local notation "R" => rings f N k
local notation "base" => (Ideal.span (singleton (p.val : A) : Set A) ⊔ G.I)
local notation "Y(" i ")" => (Functor.obj R i : CommAlgCat A)
local notation "joint(" i ")" => Ideal.map (algebraMap A Y(i)) base

local notation "Z(" i ")" => completedRing f N k p i
local notation "ι(" i ")" => completionUnit f N k p i
local notation "K(" i ")" => Ideal.map ι(i) joint(i)
local notation "α" => RingHom.comp (toCompletedBase J.prism p) (algebraMap A Â)
local notation "β(" i ")" => RingHom.comp ι(i) (algebraMap A Y(i))

open StringCobar
local notation "MF" => markedCharts f N k p J
local notation "P" => MarkedCharts.test MF ⋙ PrismTest.rings (J.structureMap f) J.normalization p
local notation "C" => completedRings f N k p J
local notation "Ad" => algebraModules (toCompletedBase J.prism p) C
local notation "Res" => ModuleCat.restrictScalars (algebraMap A Â)
local notation "Orig" => origDiagram f N k
local notation "Co" => Ad ⋙ Res
local notation "TC" => total B


/-- The site model before passage to a small algebra. -/
@[expose] def siteAlgebra : CosimplicialObject (CommAlgCat.{u+1} B) :=
  replacement C

private def extendUnit (i : L) :
    ((R) ⋙ algebraModule A ⋙ W).obj i ⟶ (Co).obj i :=
  ModuleCat.ofHom (X := ((R) ⋙ algebraModule A ⋙ W).obj i) (Y := (Co).obj i)
    { toFun := fun x => ULift.up (ι(i) x.down)
      map_add' := fun x y => congrArg ULift.up (map_add ι(i) x.down y.down)
      map_smul' := fun a x => by
        apply ULift.ext
        let y : Y(i) := x.down
        change ι(i) (a • y) = α a • ι(i) y
        rw [Algebra.smul_def a y, map_mul, Algebra.smul_def]
        exact congrArg (· * ι(i) y) (scalars_apply f N k p J i a).symm }

private def extendUnits : (R) ⋙ algebraModule A ⋙ W ⟶ Co where
  app i := extendUnit f N k p J i
  naturality _ _ g := ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg ULift.up (ringTransition_apply f N k p g x.down).symm)

/-- The completion map on the original uncompleted site diagram. -/
def diagramUnit : Orig ⟶ Co :=
  (Functor.whiskerRight (underlying f N k).inv W) ≫ extendUnits f N k p J

theorem diagramUnit_apply (i : L) (x : Y(i)) :
    ((diagramUnit f N k p J).app i).hom
      (ULift.up (((underlying f N k).hom.app i).hom x)) = ULift.up (ι(i) x) := by
  have h := ConcreteCategory.congr_hom ((underlying f N k).hom_inv_id_app i) x
  exact congrArg (fun y : Y(i) => ULift.up (ι(i) y)) h

variable [Smooth f]

/-- The comparison is induced by the algebra comparison at each last vertex. -/
def markedCochains : siteAlgebra f N k p J ≅ KpAlgebra f N k p J :=
  (replacement_change (markedIso f N k p J MF)).choose

theorem markedCochains_apply (a : SimplexCategory) (x : (siteAlgebra f N k p J).obj a)
    (s : Fin (a.len+1) ⥤ L) :
    ((markedCochains f N k p J).hom.app a).hom x s =
      ((markedIso f N k p J MF).hom.app (s.obj (Fin.last a.len))).hom (x s) :=
  (replacement_change (markedIso f N k p J MF)).choose_spec a x s

/-- The marked comparison on the modules over the adic base. -/
@[expose] def adicComparison : Ad ⟶ markedAdic f N k p J MF :=
  Functor.whiskerRight (markedIso f N k p J MF).hom
    ((modules B ⋙ ModuleCat.uliftFunctor.{u+1,u} B) ⋙
      ModuleCat.restrictScalars (toCompletedBase J.prism p))

theorem jointMap_factorization :
    diagramUnit f N k p J ≫ Functor.whiskerRight (adicComparison f N k p J) Res =
      jointMap f N k p J MF := by
  refine NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  obtain ⟨x⟩ := x
  obtain ⟨y, rfl⟩ := (asIso ((underlying f N k).hom.app i)).toLinearEquiv.surjective x
  exact (congrArg (Functor.whiskerRight (adicComparison f N k p J) Res |>.app i |>.hom)
    (diagramUnit_apply f N k p J i y)).trans (markedIso_unit f N k p J MF i y).symm

end Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct
