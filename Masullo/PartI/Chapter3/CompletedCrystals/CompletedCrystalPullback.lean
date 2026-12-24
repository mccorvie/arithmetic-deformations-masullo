module

public import Masullo.PartI.Chapter3.CompletedCrystals.CompletedCrystalPullback_Tests
public import Masullo.PartI.Chapter3.CompletedCrystals.CompletedCrystalPullback_Transport
public import Masullo.PartI.Chapter3.CompletedCrystals.CompletedCrystalPullback_Strat
public import Masullo.PartI.Chapter3.CompletedCrystals.CompletedCrystalPullback_Unit

/-! # Completed crystal pullback

Complete, Proposition I.3.4.3.1, pp. 97–98. On smooth affine tests the pullback
is strict postcomposition. Restricting the result to the affine étale basis
gives the functor on `HatCrys` under the explicit descent hypothesis
`TestPull.DescentAt`. The fixed-list construction and the cohomology of the
joint unit are independent of that hypothesis.

The two restriction isomorphisms at the end identify the end points of the
joint system of coefficients. On its unit the cross maps are the substitutions
of the joint diagram used in `unitSectionsPull`.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Δ" => SimplexCategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => Δ × J × J

namespace TestPull

/-- Reconstruction: descent from smooth affine tests to the affine étale basis.
This is the effectivity and uniqueness input to the global construction. -/
@[expose] def DescentAt (Y : SmSch) : Prop := (onCharts Y).IsEquivalence

end TestPull

open TestPull MonoidalCategory

section
variable {X Y Z W : SmSch}

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. Pullback on the affine
étale chart systems by descent from the smooth affine tests. -/
@[expose] def pullHat (f : X ⟶ Y) (hy : DescentAt Y) : HatCrys Y ⥤ HatCrys X :=
  TestPull.transport (back (onCharts Y) hy) (TestPull.pull f) (onCharts X)

instance pullHatBraided (f : X ⟶ Y) (hy : DescentAt Y) : (pullHat f hy).Braided :=
  transportBraided (onCharts Y) hy (TestPull.pull f) (onCharts X)

/-- The tensor identification is induced by the monoidal inverse of restriction. -/
def pullHatTensor (f : X ⟶ Y) (hy : DescentAt Y) (M N : HatCrys Y) :
    (pullHat f hy).obj (M ⊗ N) ≅ (pullHat f hy).obj M ⊗ (pullHat f hy).obj N :=
  (Functor.Monoidal.μIso (pullHat f hy) M N).symm

/-- The unit identification is induced by the same monoidal inverse. -/
def pullHatUnit (f : X ⟶ Y) (hy : DescentAt Y) :
    (pullHat f hy).obj (𝟙_ (HatCrys Y)) ≅ 𝟙_ (HatCrys X) :=
  (Functor.Monoidal.εIso (pullHat f hy)).symm

/-- Identity by restriction of the extension. -/
@[expose] def pullHatId (X : SmSch) (hx : DescentAt X) :
    pullHat (𝟙 X) hx ≅ 𝟭 (HatCrys X) :=
  transportIdEq (back (onCharts X) hx) (onCharts X) (backCounit (onCharts X) hx) (TestPull.pull_id X)

/-- Composition cancels the intermediate restriction and extension. -/
@[expose] def pullHatComp (f : X ⟶ Y) (g : Y ⟶ Z) (hy : DescentAt Y) (hz : DescentAt Z) :
    pullHat g hz ⋙ pullHat f hy ≅ pullHat (f ≫ g) hz :=
  transportCompEq (back (onCharts Z) hz) (TestPull.pull g) (onCharts Y)
    (back (onCharts Y) hy) (TestPull.pull f) (onCharts X) (backUnit (onCharts Y) hy)
    (TestPull.pull_comp f g)
end

section Coherence
variable {X Y Z W : SmSch}

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The left unit equation. -/
theorem pullHat_comp_id_source (f : X ⟶ Y) (hx : DescentAt X) (hy : DescentAt Y)
    (M : HatCrys Y) :
    SourceLaw (pullHat f hy) (pullHat (𝟙 X) hx) (pullHat (𝟙 X ≫ f) hy)
      (pullHatComp (𝟙 X) f hx hy) (pullHatId X hx) M
      (congrArg (fun a => (pullHat a hy).obj M) (Category.id_comp f)) :=
  transportSourceEq (back (onCharts Y) hy) (TestPull.pull f) (onCharts X) (back (onCharts X) hx)
    (backUnit (onCharts X) hx) (backCounit (onCharts X) hx) (backUnit_left (onCharts X) hx) M
    (TestPull.pull_id X) (TestPull.pull_comp (𝟙 X) f)
    (congrArg (fun a => (pullHat a hy).obj M) (Category.id_comp f))

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The right unit equation. -/
theorem pullHat_comp_id_target (f : X ⟶ Y) (hy : DescentAt Y) (M : HatCrys Y) :
    TargetLaw (pullHat f hy) (pullHat (𝟙 Y) hy) (pullHat (f ≫ 𝟙 Y) hy)
      (pullHatComp f (𝟙 Y) hy hy) (pullHatId Y hy) M
      (congrArg (fun a => (pullHat a hy).obj M) (Category.comp_id f)) :=
  transportTargetEq (onCharts Y) (back (onCharts Y) hy) (TestPull.pull f) (onCharts X)
    (backUnit (onCharts Y) hy) (backCounit (onCharts Y) hy) (backUnit_right (onCharts Y) hy) M
    (TestPull.pull_id Y) (TestPull.pull_comp f (𝟙 Y))
    (congrArg (fun a => (pullHat a hy).obj M) (Category.comp_id f))

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. Associativity is naturality
of the intermediate comparison with respect to the next comparison. -/
theorem pullHat_assoc (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z ⟶ W)
    (hy : DescentAt Y) (hz : DescentAt Z) (hw : DescentAt W) (M : HatCrys W) :
    AssocLaw (pullHat k hw) (pullHat g hz) (pullHat f hy) (pullHat (g ≫ k) hw)
      (pullHat (f ≫ g) hz) (pullHat (f ≫ g ≫ k) hw) (pullHat ((f ≫ g) ≫ k) hw)
      (pullHatComp g k hz hw) (pullHatComp f g hy hz) (pullHatComp f (g ≫ k) hy hw)
      (pullHatComp (f ≫ g) k hz hw) M
      (congrArg (fun a => (pullHat a hw).obj M) (Category.assoc f g k)) :=
  transportAssocEq (back (onCharts W) hw) (TestPull.pull k) (onCharts Z) (back (onCharts Z) hz)
    (TestPull.pull g) (onCharts Y) (back (onCharts Y) hy) (TestPull.pull f) (onCharts X)
    (backUnit (onCharts Z) hz) (backUnit (onCharts Y) hy) M
    (TestPull.pull_comp g k) (TestPull.pull_comp f g)
    (TestPull.pull_comp f (g ≫ k)) (TestPull.pull_comp (f ≫ g) k)
    (congrArg (fun a => (pullHat a hw).obj M) (Category.assoc f g k))

end Coherence

section Pairs
variable {X Y : SmSch} (f : X ⟶ Y)
local notation:max "Ix" X:arg => (Index (etaleRings X) × ℕ+)

/-- Paper: Complete (I.3.4.3.1), p. 97. A map on tests over the given morphism.
The simplex and the two precision maps may vary as well. -/
@[expose] def PairMap (i : Ix Y) (j : Ix X) :=
  (charts Y).op.obj (op i) ⟶
    ((post f).prod (𝟭 Shape)).op.op.obj ((charts X).op.obj (op j))

variable {i : Ix Y} {j : Ix X} (p : PairMap f i j)

/-- Substitution on the two chart rings, retaining the actual change of indices. -/
@[expose] def pairSubstitution :
    (modRings (etaleRings Y)).obj (op i) ⟶ (modRings (etaleRings X)).obj (op j) :=
  substAlong (rings Y) (charts Y) (charts_rings Y)
    (charts X ⋙ ((post f).prod (𝟭 Shape)).op) (charts_rings X) (i := op i) (j := op j) p

open ModuleCat

/-- Evaluation on a fixed whole chart. -/
@[expose] def evalHat (Y : SmSch) (i : Ix Y) :
    HatCrys Y ⥤ ModuleCat.{0} ((modRings (etaleRings Y)).obj (op i)) :=
  ev (modRings (etaleRings Y)) (op i)

/-- The natural base change isomorphism for every arrow over the scheme map. -/
def onPairTests : onCharts Y ⋙ evalHat Y i ⋙ extendScalars (pairSubstitution f p).hom ≅
    (TestPull.pull f ⋙ onCharts X) ⋙ evalHat X j :=
  twoStage (rings Y) (charts Y) ((post f).prod (𝟭 Shape)).op (charts X)
    (i := op i) (j := op j) p (charts_rings Y) (charts_rings X)

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. The pullback on completed
crystals agrees on each pair with the specified scalar extension. -/
def onPair (hy : DescentAt Y) :
    evalHat Y i ⋙ extendScalars (pairSubstitution f p).hom ≅ pullHat f hy ⋙ evalHat X j :=
  transportPair (back (onCharts Y) hy) (TestPull.pull f) (onCharts X) (onCharts Y)
    (backCounit (onCharts Y) hy) (evalHat Y i ⋙ extendScalars (pairSubstitution f p).hom)
    (evalHat X j) (onPairTests f p)

end Pairs

section Joint
variable {X Y : SmSch} (f : X ⟶ Y)
local notation:max "All" X:arg => ObjectProperty.FullSubcategory (finiteCartesian (rings X))

@[expose] def jointOver : JointChart f ⥤ AffineOver Y :=
  inducedFunctor (Sum.elim (chartsAlong (𝟙 Y)).obj (chartsAlong f).obj)

/-- Both families, including the arrows over the target alone, as tests. -/
@[expose] def jointTests : Index (jointRings f) × ℕ+ ⥤ (Test Y × Shape)ᵒᵖ :=
  let m : ∀ i, Spec ((jointRings f).obj i).obj ⟶ Y.obj :=
    fun i => ((jointOver f).obj i).unop.hom.hom
  have h : ∀ {i j} (g : i ⟶ j), Spec.map ((jointRings f).map g).hom ≫ m i = m j :=
    fun g => congrArg (fun t => t.hom) (CostructuredArrow.w ((jointOver f).map g).unop)
  family (X := Y) (jointRings f) m h

theorem jointTests_rings : (jointTests f).op ⋙ rings Y = modRings (jointRings f) :=
  family_rings (X := Y) (jointRings f) (fun i => ((jointOver f).obj i).unop.hom.hom)
    (fun g => congrArg (fun t => t.hom) (CostructuredArrow.w ((jointOver f).map g).unop))

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. Restrict a system on
all tests to the very same joint family as for completed cohomology. -/
@[expose] def onJoint : All Y ⥤ Sys (jointRings f) :=
  along (rings Y) (jointTests f) (jointTests_rings f)

instance onJointBraided : (onJoint f).Braided := by
  unfold onJoint
  exact alongBraided _ _ _

/-- The actual coefficient functor on both families at once. -/
@[expose] def pullJoint (hy : DescentAt Y) : HatCrys Y ⥤ Sys (jointRings f) :=
  (back (onCharts Y) hy) ⋙ onJoint f

instance pullJointBraided (hy : DescentAt Y) : (pullJoint f hy).Braided :=
  backCompBraided (onCharts Y) hy (onJoint f)

/-- On the unit, extension and restriction to both families gives the
unit whose restrictions define the span on completed cohomology. -/
def pullJointUnit (hy : DescentAt Y) :
    (pullJoint f hy).obj (𝟙_ (HatCrys Y)) ≅ jointUnit f :=
  (Functor.Monoidal.εIso (pullJoint f hy)).symm

/-- The comparison intertwines all transitions on representatives in the
two families, including arrows between different families. -/
@[expose] def JointUnitLaw {U : Sys (jointRings f)} (e : U ≅ jointUnit f) : Prop :=
  ∀ {i j : Index (jointRings f)} {s t : ℕ+} (g : j ⟶ i) (v : t ⟶ s) (x : i.ring),
    e.hom.hom.app (op (j,t)) (U.obj.map (CategoryTheory.Prod.mkHom g v).op
      (e.inv.hom.app (op (i,s)) (modRes i s x))) =
        modRes j t ((Index.ringMap g).hom x)

private theorem jointUnitLaw {U : Sys (jointRings f)} (e : U ≅ jointUnit f) :
    JointUnitLaw f e := by
  intro i j s t g v x
  let a := CategoryTheory.Prod.mkHom g v
  have hx : e.hom.hom.app (op (i,s)) (e.inv.hom.app (op (i,s)) (modRes i s x)) =
      modRes i s x :=
    congrArg (fun z => z.hom.app (op (i,s)) (modRes i s x)) e.inv_hom_id
  exact (PresheafOfModules.naturality_apply e.hom.hom a.op _).trans
    ((congrArg ((jointUnit f).obj.map a.op) hx).trans (jointUnit_map f g v x))

/-- On the unit this is exactly the substitution of the joint site. -/
theorem pullJointUnit_map (hy : DescentAt Y) : JointUnitLaw f (pullJointUnit f hy) :=
  jointUnitLaw f _

end Joint

namespace TestPull

section
variable {I J₁ K : Type*} [Category.{0} I] [Category.{0} J₁] [Category.{0} K]
  (R : Iᵒᵖ ⥤ CommRingCat.{0}) (v : J₁ ⥤ I) {A : J₁ᵒᵖ ⥤ CommRingCat.{0}}
  (w : K ⥤ J₁) {B : Kᵒᵖ ⥤ CommRingCat.{0}}

/-- Composing restrictions also composes the diagram identifications. -/
theorem along_comp (ha : v.op ⋙ R = A) (hb : w.op ⋙ A = B)
    (hc : (w ⋙ v).op ⋙ R = B) :
    along R v ha ⋙ along A w hb = along R (w ⋙ v) hc := by
  subst A B
  rfl

theorem branchRings (ha : v.op ⋙ R = A) (hc : (w ⋙ v).op ⋙ R = B) :
    w.op ⋙ A = B := by
  subst A
  exact hc

theorem restrict_along (h : w.op ⋙ (v.op ⋙ R) = B) :
    restrict v R ⋙ along (v.op ⋙ R) w h = along R (w ⋙ v) h := by
  subst B
  rfl

end

section
variable {C K : Type} [SmallCategory C] [SmallCategory K]
  (v : K ⥤ C) (R : C ⥤ smoothRings.FullSubcategory)

/-- The two quotient orders stay fixed when including one family. -/
@[expose] def includeFamily : Index (v ⋙ R) × ℕ+ ⥤ Index R × ℕ+ where
  obj i := (⟨⟨(labelReindex v R).obj i.1.chart.label, i.1.chart.r⟩, i.1.a⟩, i.2)
  map g := (⟨⟨(labelReindex v R).map g.1.chart.arrow, g.1.chart.precision⟩, g.1.θ⟩, g.2)
  map_id _ := CategoryTheory.Prod.hom_ext
    (Index.Hom.ext (Masullo.Complete.Crystals.Chart.Hom.ext ((labelReindex v R).map_id _))
      rfl) rfl
  map_comp _ _ := CategoryTheory.Prod.hom_ext
    (Index.Hom.ext (Masullo.Complete.Crystals.Chart.Hom.ext ((labelReindex v R).map_comp _ _))
      rfl) rfl
end
end TestPull

section Branches
variable {X Y : SmSch} (f : X ⟶ Y)
local notation:max "Ix" X:arg => (Index (etaleRings X) × ℕ+)

/-- The target inclusion of whole-chart indices. -/
@[expose] def targetIndex : Ix Y ⥤ Index (jointRings f) × ℕ+ :=
  includeFamily (targetCharts f) (jointRings f)

/-- The source inclusion of whole-chart indices. -/
@[expose] def sourceIndex : Ix X ⥤ Index (jointRings f) × ℕ+ :=
  includeFamily (sourceCharts f) (jointRings f)

theorem targetIndex_rings : (targetIndex f).op ⋙ modRings (jointRings f) = modRings (etaleRings Y) :=
  branchRings (rings Y) (jointTests f) (targetIndex f) (jointTests_rings f) (charts_rings Y)

theorem sourceIndex_rings : (sourceIndex f).op ⋙ modRings (jointRings f) = modRings (etaleRings X) :=
  branchRings (rings Y) (jointTests f) (sourceIndex f) (jointTests_rings f) (charts_rings X)

/-- Restriction from the joint diagram to the target. -/
@[expose] def toTarget : Sys (jointRings f) ⥤ HatCrys Y :=
  along (modRings (jointRings f)) (targetIndex f) (targetIndex_rings f)

/-- Restriction from the joint diagram to the source. -/
@[expose] def toSource : Sys (jointRings f) ⥤ HatCrys X :=
  along (modRings (jointRings f)) (sourceIndex f) (sourceIndex_rings f)

theorem onJoint_target : onJoint f ⋙ toTarget f = onCharts Y :=
  along_comp (rings Y) (jointTests f) (targetIndex f) (jointTests_rings f)
    (targetIndex_rings f) (charts_rings Y)

theorem onJoint_source : onJoint f ⋙ toSource f = TestPull.pull f ⋙ onCharts X :=
  (along_comp (rings Y) (jointTests f) (sourceIndex f) (jointTests_rings f)
    (sourceIndex_rings f) (charts_rings X)).trans
      (restrict_along (rings Y) ((post f).prod (𝟭 Shape)).op (charts X) (charts_rings X)).symm

/-- The restriction of the joint crystal on the target is the given crystal. -/
def pullJoint_target (hy : DescentAt Y) : pullJoint f hy ⋙ toTarget f ≅ 𝟭 (HatCrys Y) :=
  Functor.associator (back (onCharts Y) hy) (onJoint f) (toTarget f) ≪≫
    Functor.isoWhiskerLeft (back (onCharts Y) hy) (eqToIso (onJoint_target f)) ≪≫
    backCounit (onCharts Y) hy

/-- Restriction on the source gives the specified pullback. -/
def pullJoint_source (hy : DescentAt Y) : pullJoint f hy ⋙ toSource f ≅ pullHat f hy :=
  Functor.associator (back (onCharts Y) hy) (onJoint f) (toSource f) ≪≫
    Functor.isoWhiskerLeft (back (onCharts Y) hy) (eqToIso (onJoint_source f))


private theorem substAlong_map {C K I L : Type*} [Category.{0} C] [Category.{0} K]
    [Category.{0} I] [Category.{0} L] (R : Cᵒᵖ ⥤ CommRingCat.{0})
    (v : K ⥤ C) {V : Kᵒᵖ ⥤ CommRingCat.{0}} (hv : v.op ⋙ R = V)
    (a : I ⥤ K) (b : L ⥤ K)
    {A : Iᵒᵖ ⥤ CommRingCat.{0}} {B : Lᵒᵖ ⥤ CommRingCat.{0}}
    (ha : a.op ⋙ V = A) (hb : b.op ⋙ V = B)
    (ea : (a ⋙ v).op ⋙ R = A) (eb : (b ⋙ v).op ⋙ R = B)
    {i : Iᵒᵖ} {j : Lᵒᵖ} (g : a.op.obj i ⟶ b.op.obj j) :
    substAlong R (a ⋙ v) ea (b ⋙ v) eb (i := i) (j := j) (v.op.map g) =
      substAlong V a ha b hb (i := i) (j := j) g := by
  subst A B V
  rfl

/-- The compatible test map of a cross arrow of the joint diagram. -/
@[expose] def jointPair {i : Ix Y} {j : Ix X}
    (g : (sourceIndex f).obj j ⟶ (targetIndex f).obj i) : PairMap f i j :=
  (jointTests f).op.map g.op

/-- The ring map in the scalar extension formula on a pair is the
transition of the joint unit, after the two diagram identifications. -/
theorem pairSubstitution_joint {i : Ix Y} {j : Ix X}
    (g : (sourceIndex f).obj j ⟶ (targetIndex f).obj i) :
    pairSubstitution f (jointPair f (i := i) (j := j) g) =
      substAlong (modRings (jointRings f)) (targetIndex f) (targetIndex_rings f)
        (sourceIndex f) (sourceIndex_rings f) (i := op i) (j := op j) g.op :=
  substAlong_map (rings Y) (jointTests f) (jointTests_rings f) (targetIndex f) (sourceIndex f)
    (targetIndex_rings f) (sourceIndex_rings f) (charts_rings Y) (charts_rings X)
    (i := op i) (j := op j) g.op

end Branches

end Masullo.Complete.Crystals
