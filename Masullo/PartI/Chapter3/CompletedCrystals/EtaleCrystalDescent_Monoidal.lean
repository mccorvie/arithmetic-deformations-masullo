module
public import Masullo.PartI.Chapter3.CompletedCrystals.CompletedCrystalPullback_Tests

/-! # The identity and composition transformations on the all-test category -/

public section
noncomputable section
namespace Masullo.Complete.Crystals
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "Δ" => SimplexCategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => Δ × J × J
open TestPull MonoidalCategory

open Functor.LaxMonoidal

namespace TestPull
section
variable {I J₁ K : Type*} [Category.{0} I] [Category.{0} J₁] [Category.{0} K]
  (R : Iᵒᵖ ⥤ CommRingCat.{0})
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

private theorem idMono :
    (eqToHom (show restrict (𝟭 I) R = 𝟭 (Cart R) from rfl)).IsMonoidal := by
  constructor
  · exact Category.comp_id (𝟙 (𝟙_ (Cart R)))
  · intro M N
    change 𝟙 (M ⊗ N) ≫ 𝟙 _ = (𝟙 M ⊗ₘ 𝟙 N) ≫ 𝟙 _
    rw [tensorHom_id, id_whiskerRight]

private theorem compMono (v : J₁ ⥤ I) (w : K ⥤ J₁) :
    (eqToHom (show restrict v R ⋙ restrict w (v.op ⋙ R) = restrict (w ⋙ v) R from rfl)).IsMonoidal := by
  let S := (w ⋙ v).op ⋙ R
  let F := restrict (w ⋙ v) R
  constructor
  · change (𝟙 (𝟙_ (Cart S)) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id, Category.comp_id]
  · intro M N
    change (𝟙 (F.obj M ⊗ F.obj N) ≫ 𝟙 _) ≫ 𝟙 _ =
      (𝟙 (F.obj M) ⊗ₘ 𝟙 (F.obj N)) ≫ 𝟙 _
    rw [tensorHom_id, id_whiskerRight, Category.comp_id (𝟙 _), Category.comp_id]

private theorem alongMono (v : J₁ ⥤ I) (w : K ⥤ J₁) (u : K ⥤ I)
    {A : J₁ᵒᵖ ⥤ CommRingCat.{0}} {B : Kᵒᵖ ⥤ CommRingCat.{0}}
    (e : u = w ⋙ v) (a : v.op ⋙ R = A) (b : w.op ⋙ A = B) (c : u.op ⋙ R = B)
    (h : along R v a ⋙ along A w b = along R u c) :
    (eqToHom h).IsMonoidal := by
  subst u A B
  exact compMono R v w
end

/-- Pulling back along an identity is monoidally the identity. -/
theorem pull_id_monoidal (X : SmSch) : (eqToHom (TestPull.pull_id X)).IsMonoidal :=
  idMono (rings X)

/-- The strict comparison for successive maps of tests preserves the
tensor and unit maps. -/
theorem pull_comp_monoidal {X Y Z : SmSch} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (eqToHom (TestPull.pull_comp f g).symm).IsMonoidal :=
  alongMono (rings Z) ((post g).prod (𝟭 Shape)).op ((post f).prod (𝟭 Shape)).op
    ((post (f ≫ g)).prod (𝟭 Shape)).op (A := rings Y) (B := rings X) rfl rfl rfl rfl
    (TestPull.pull_comp f g).symm

end TestPull

end Masullo.Complete.Crystals
