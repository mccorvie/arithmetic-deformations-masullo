module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Rows

/-! # Ordinary geometric descent data for the completed crystals -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.GlobalBasis
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Site (Frame finiteCartesian)
open Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open ListDescent TestPull Presented
open Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open EtaleDescent EtaleDescent.Rows
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "K" => (SimplexCategory × J)
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

variable {Y : SmSch} {F : Geometric.Family Y} {U V W : Test Y}
attribute [local instance] chartsEquiv testsEquiv

section
variable (F : Geometric.Family Y)

theorem smoothOver {Z : Scheme.{0}} {X : SmSch} (p : Z ⟶ X.obj) [Etale p] :
    Descent.smoothSchemes Z := by
  have : Smooth (specZIsTerminal.from X.obj) := X.property
  change Smooth _
  rw [specZIsTerminal.hom_ext (specZIsTerminal.from Z) (p ≫ specZIsTerminal.from X.obj)]
  infer_instance

/-- The actual fibre product of two members of the given étale cover. -/
@[expose] def double (i j : F.I) : SmSch :=
  letI := F.etale j
  ⟨pullback (F.f i).hom (F.f j).hom,
    smoothOver (X := F.U i) (pullback.fst (F.f i).hom (F.f j).hom)⟩

@[expose] def first (i j : F.I) : double F i j ⟶ F.U i :=
  ObjectProperty.homMk (pullback.fst _ _)

@[expose] def second (i j : F.I) : double F i j ⟶ F.U j :=
  ObjectProperty.homMk (pullback.snd _ _)

/-- A point of the covering sieve with its chosen factorization. -/
structure Leg (U : Test Y) where
  i : F.I
  v : Spec U.pres.ring.obj ⟶ (F.U i).obj
  w : v ≫ (F.f i).hom = U.into

end
namespace Leg
variable (a b : Leg F U)

@[expose] def test : Test (F.U a.i) := ⟨U.pres,a.v⟩

@[expose] def res (f : U ⟶ V) : Leg F V :=
  ⟨a.i,Spec.map f.val.base.hom ≫ a.v,by rw [Category.assoc,a.w,f.over]⟩

@[expose] def arrow (f : U ⟶ V) : a.test ⟶ (a.res f).test := ⟨f.val,rfl⟩

@[expose] def pair : Test (double F a.i b.i) :=
  ⟨U.pres,pullback.lift a.v b.v (a.w.trans b.w.symm)⟩

theorem fst : (a.pair b).into ≫ (first F a.i b.i).hom = a.v := pullback.lift_fst _ _ _
theorem snd : (a.pair b).into ≫ (second F a.i b.i).hom = b.v := pullback.lift_snd _ _ _

@[expose] def pairArrow (f : U ⟶ V) : a.pair b ⟶ (a.res f).pair (b.res f) :=
  ⟨f.val,by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (Spec.map f.val.base.hom ≫ ·)
        (a.fst b)).trans ((a.res f).fst (b.res f)).symm)
    · exact (Category.assoc _ _ _).trans ((congrArg (Spec.map f.val.base.hom ≫ ·)
        (a.snd b)).trans ((a.res f).snd (b.res f)).symm)⟩

variable (M : (i : F.I) → HatCrys (F.U i))

@[expose] def value : Cart (levelsAt U) := (row a.test).obj ((allTests _).obj (M a.i))

@[expose] def move (f : U ⟶ V) : Move (applyTest f) (a.value M) ((a.res f).value M) :=
  transition ((allTests _).obj (M a.i)) (a.arrow f)

theorem enough (F : Geometric.Family Y) (U : Test Y) (x : Spec U.pres.ring.obj) :
    ∃ (V : Test Y) (f : U ⟶ V), Nonempty (Leg F V) ∧ f.val.base.hom.hom.Etale ∧
      x ∈ Set.range (Spec.map f.val.base.hom) := by
  obtain ⟨b,hb⟩ := Geometric.branch_at F U.into x
  let R : Sm := ⟨_,FramedEtale.Patch.smooth b.p U.pres.ring.property b.et⟩
  let p : U.pres.ring ⟶ R := ObjectProperty.homMk b.p
  obtain ⟨L,h,_⟩ := receive U.pres U.pres R p p
  let V : Test Y := ⟨⟨R,L⟩,Spec.map b.p ≫ U.into⟩
  exact ⟨V,⟨⟨p,h⟩,rfl⟩,⟨⟨b.a,b.toMember,b.over.symm⟩⟩,b.et,hb⟩

end Leg

end Masullo.Complete.Crystals.GlobalBasis
