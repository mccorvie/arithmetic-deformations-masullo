module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Members
public import Masullo.PartI.Chapter3.CompletedCrystals.FramedCrystalMonoidal

/-! # Descent of local framed descriptions and inherited parameters -/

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

open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open Masullo.ADII.Site (Frame)

local notation "aff" R:arg => smoothSpec.obj (op R)

/-- A family of framed affine charts covering a smooth target. -/
structure FramedFamily (Y : SmSch) where
  I : Type*
  frame (i : I) : Frame
  f (i : I) : aff (frame i).R ⟶ Y
  etale (i : I) : Etale (f i).hom
  covers (y : Y.obj) : ∃ i, y ∈ Set.range (f i).hom

namespace FramedFamily
variable {Y : SmSch} (F : FramedFamily Y)

@[expose] def family : Family Y :=
  ⟨F.I,fun a => aff (F.frame a).R,F.f,F.etale,F.covers⟩

/-- The connection on each member, read from the covering coefficients. -/
def localConnection (d : Datum F.family.basis) (a : F.I) : (F.frame a).Connection :=
  (hatCrysFramedEquiv (F.frame a)).functor.obj (F.family.localObject d a)

private theorem read_family (G : Family Y) (d : Datum G.basis)
    {C : G.I → Type*} [cat : ∀ i, Category* (C i)]
    (H : ∀ i, HatCrys (G.U i) ⥤ C i) (M : ∀ i, C i)
    (e : ∀ i, (H i).obj (G.localObject d i) ≅ M i) :
    ∃ N : HatCrys Y, ∀ i, Nonempty ((H i).obj ((GlobalPull.pullHat (G.f i)).obj N) ≅ M i) := by
  obtain ⟨X,⟨s⟩⟩ := d.effective
  exact ⟨(onCharts Y).obj X,fun i => ⟨(H i).mapIso (Family.recover (F := G) s i) ≪≫ e i⟩⟩

/-- Paper: Complete Theorem I.3.4.2.1, p. 93. Framed local descriptions
glue when equipped with compatible coefficients on the lifted affine
refinements. Recovery takes place in the category of connections. -/
theorem glue (d : Datum F.family.basis) (M : ∀ a, (F.frame a).Connection)
    (e : ∀ a, F.localConnection d a ≅ M a) :
    ∃ N : HatCrys Y, ∀ a, Nonempty ((hatCrysFramedEquiv (F.frame a)).functor.obj
      ((GlobalPull.pullHat (F.family.f a)).obj N) ≅ M a) :=
  read_family F.family d (C := fun a => (F.frame a).Connection)
    (cat := fun i => inferInstanceAs (Category (F.frame i).Connection))
    (fun a => (hatCrysFramedEquiv (F.frame a)).functor) M e

end FramedFamily

section
variable (F : Frame) {B : Sm} (f : F.R ⟶ B)

/-- Restriction written in the framed categories at the two ends. -/
@[expose] def restrictFrame (hf : f.hom.hom.Etale) :
    F.Connection ⥤ (inherited F f hf).Connection :=
  (hatCrysFramedEquiv F).inverse ⋙ GlobalPull.pullHat (smoothSpec.map f.op) ⋙
    (hatCrysFramedEquiv (inherited F f hf)).functor

/-- Evaluate the geometric restriction with the inherited parameters. -/
def inheritedComparison (hf : f.hom.hom.Etale) :
    (hatCrysFramedEquiv F).functor ⋙ restrictFrame F f hf ≅
      GlobalPull.pullHat (smoothSpec.map f.op) ⋙
        (hatCrysFramedEquiv (inherited F f hf)).functor :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (hatCrysFramedEquiv F).unitIso.symm _ ≪≫ Functor.leftUnitor _

/-- On any receiving list containing the images of the source generators
the comparison uses the inherited coordinates on that very list. -/
def inheritedOnList (hf : f.hom.hom.Etale)
    {V : generatingSets F.R.obj} (hV : HasCoords F V) {W : generatingSets B.obj}
    (h : ∀ x ∈ V.val, f.hom x ∈ W.val) :
    (hatCrysFramedEquiv F).functor ⋙ restrictFrame F f hf ≅
      GlobalPull.pullHat (smoothSpec.map f.op) ⋙ evalList B W ⋙
        (framedListEquiv (inherited F f hf) W (inherited_coords F f hf hV h)).functor :=
  inheritedComparison F f hf ≪≫ Functor.isoWhiskerLeft (GlobalPull.pullHat (smoothSpec.map f.op))
    (hatCrysFramedEquiv_on (inherited F f hf) W (inherited_coords F f hf hV h))

end

end Geometric
end Masullo.Complete.Crystals.EtaleDescent
