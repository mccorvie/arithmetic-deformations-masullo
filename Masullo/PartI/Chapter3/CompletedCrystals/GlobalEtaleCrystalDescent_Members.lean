module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Refinement
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Restriction

/-! # Global crystals and their restrictions on the given schemes -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent
open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
open TestPull Presented ListDescent
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)
open CategoryTheory.Limits
namespace Geometric

local notation "Idx" Y:arg => (Test Y × Shape)ᵒᵖᵒᵖ

variable {Y : SmSch} (F : Family Y)

private def readAt {K L : Type*} [Category.{0} K] [Category.{0} L]
    {A : Kᵒᵖ ⥤ CommRingCat.{0}} {D : Basis A} (d : Datum D) (v : L ⥤ K)
    (h : ∀ i, D.accepts (v.op.obj i) (𝟙 _))
    {B : Lᵒᵖ ⥤ CommRingCat.{0}} (w : v.op ⋙ A = B) : Cart B :=
  Eq.ndrec (motive := fun R => Cart R) (d.localSystem v.op h) w

private theorem readAt_iso {K L : Type*} [Category.{0} K] [Category.{0} L]
    {A : Kᵒᵖ ⥤ CommRingCat.{0}} {D : Basis A} {d : Datum D} {X : Cart A}
    (s : d.Solution X) (v : L ⥤ K) (h : ∀ i, D.accepts (v.op.obj i) (𝟙 _))
    {B : Lᵒᵖ ⥤ CommRingCat.{0}} (w : v.op ⋙ A = B) :
    Nonempty ((along A v w).obj X ≅ readAt d v h w) := by
  subst B
  exact s.restrict v h

private theorem rings_eq {W : SmSch} (f : W ⟶ Y) :
    ((post f).prod (𝟭 Shape)).op.op ⋙ rings Y = rings W := rfl

private theorem pull_eq {W : SmSch} (f : W ⟶ Y) :
    TestPull.pull f = along (rings Y) ((post f).prod (𝟭 Shape)).op (rings_eq f) := rfl

private theorem accepted (a : F.I) (i : Idx (F.U a)) :
    F.basis.accepts ((((post (F.f a)).prod (𝟭 Shape)).op.op).obj i) (𝟙 _) :=
  Or.inl ⟨a,i.unop.unop.1.into,rfl⟩

/-- The local coefficient system read on all tests of a cover member. -/
def Family.localTests (d : Datum F.basis) (a : F.I) : Cart (rings (F.U a)) :=
  readAt d ((post (F.f a)).prod (𝟭 Shape)).op (accepted F a) (rings_eq (F.f a))

/-- Read the local completed crystal before taking any invariants. -/
def Family.localObject (d : Datum F.basis) (a : F.I) : HatCrys (F.U a) :=
  (onCharts _).obj (F.localTests d a)

variable {F} {d : Datum F.basis} {X : Cart (rings Y)}

theorem Family.recoverTests (s : d.Solution X) (a : F.I) :
    Nonempty ((TestPull.pull (F.f a)).obj X ≅ F.localTests d a) :=
  by
    rw [pull_eq]
    exact readAt_iso s _ (accepted F a) (rings_eq (F.f a))

private def cancel {A B C E : Type*} [Category* A] [Category* B] [Category* C] [Category* E]
    (u : A ⥤ B) (v : B ⥤ A) (p : A ⥤ C) (q : C ⥤ E) (e : u ⋙ v ≅ 𝟭 _) (X : A) :
    (TestPull.transport v p q).obj (u.obj X) ≅ q.obj (p.obj X) :=
  q.mapIso (p.mapIso (e.app X))

/-- On restrictions of test systems, geometric pullback is postcomposition of tests. -/
def pullOfTests {W : SmSch} (f : W ⟶ Y) (X : Cart (rings Y)) :
    (GlobalPull.pullHat f).obj ((onCharts Y).obj X) ≅
      (onCharts W).obj ((TestPull.pull f).obj X) :=
  cancel (onCharts Y) (back (onCharts Y) (descentAt Y)) (TestPull.pull f) (onCharts W)
    (backUnit (onCharts Y) (descentAt Y)) X

/-- Recovery uses the already constructed geometric pullback functor. -/
def Family.recover (s : d.Solution X) (a : F.I) :
    (GlobalPull.pullHat (F.f a)).obj ((onCharts Y).obj X) ≅ F.localObject d a :=
  pullOfTests (F.f a) X ≪≫ (onCharts (F.U a)).mapIso (Family.recoverTests (F := F) s a).some

variable (F)

/-- Paper: Complete Theorem I.3.4.2.1, p. 93. Geometric cover gluing
in terms of local coefficient systems with compatible coactions on the
lifted affine refinements. The comparison recovers the given objects on
the original schemes, with no affine or finiteness hypothesis on the family. -/
theorem Family.glue (d : Datum F.basis) (M : ∀ a, HatCrys (F.U a))
    (e : ∀ a, F.localObject d a ≅ M a) :
    ∃ X : Cart (rings Y), Nonempty (d.Solution X) ∧
      ∀ a, Nonempty ((GlobalPull.pullHat (F.f a)).obj ((onCharts Y).obj X) ≅ M a) := by
  obtain ⟨X,⟨s⟩⟩ := d.effective
  exact ⟨X,⟨s⟩,fun a => ⟨Family.recover (F := F) s a ≪≫ e a⟩⟩

end Geometric
end Masullo.Complete.Crystals.EtaleDescent
