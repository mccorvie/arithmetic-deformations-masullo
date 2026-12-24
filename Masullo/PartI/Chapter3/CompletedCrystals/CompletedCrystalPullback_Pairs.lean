module

public import Masullo.PartI.Chapter3.CompletedCrystals.CompletedCrystalPullback_Restriction

public section
noncomputable section
namespace Masullo.Complete.Crystals.TestPull
open CategoryTheory Opposite ModuleCat MonoidalCategory Functor.LaxMonoidal
  Masullo.ADII.Site.Lifting
open Masullo.ADII.Site (finiteCartesian)
open scoped TensorProduct
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

section
variable {C D I J : Type*} [Category.{0} C] [Category.{0} D] [Category.{0} I] [Category.{0} J]
  (R : Cᵒᵖ ⥤ CommRingCat.{0}) (u : I ⥤ C)
  {A : Iᵒᵖ ⥤ CommRingCat.{0}}
  (w : D ⥤ C) (v : J ⥤ D) {B : Jᵒᵖ ⥤ CommRingCat.{0}}
  {i : Iᵒᵖ} {j : Jᵒᵖ} (p : u.op.obj i ⟶ w.op.obj (v.op.obj j))

local notation:max "φ" h₁:arg h₂:arg => substAlong R u h₁ (v ⋙ w) h₂ (i := i) (j := j) p
local notation:max "F" h₁:arg => along R u h₁
local notation:max "G" h₂:arg => restrict w R ⋙ along (w.op ⋙ R) v h₂

/-- An arrow into the postcomposed family acts by extension of scalars. -/
def twoStage (ha : u.op ⋙ R = A) (hb : v.op ⋙ (w.op ⋙ R) = B)
    : F ha ⋙ ev A i ⋙ extendScalars (φ ha hb).hom ≅ G hb ⋙ ev B j := by
  subst A B
  exact transition R p

local notation:max "α" h₁:arg h₂:arg => twoStage R u w v (i := i) (j := j) p h₁ h₂

/-- The isomorphism on a pair is the specified substitution on the unit. -/
theorem twoStage_unit (ha : u.op ⋙ R = A) (hb : v.op ⋙ (w.op ⋙ R) = B)
    (x : A.obj i) :
    (α ha hb).hom.app (𝟙_ (Cart R)) (gen (φ ha hb).hom ((ε (F ha)).hom.app i x)) =
      (ε (G hb)).hom.app j (φ ha hb x) := by
  subst A B
  exact transition_gen R p (𝟙_ _) x

/-- The tensor formula is checked on the ordinary tensor generators. -/
theorem twoStage_tensor (ha : u.op ⋙ R = A) (hb : v.op ⋙ (w.op ⋙ R) = B)
    (M N : Cart R) (x : ((F ha).obj M).obj.obj i) (y : ((F ha).obj N).obj.obj i) :
    (α ha hb).hom.app (M ⊗ N) (gen (φ ha hb).hom
      ((μ (F ha) M N).hom.app i (x ⊗ₜ[A.obj i] y))) =
      (μ (G hb) M N).hom.app j
        (((α ha hb).hom.app M (gen (φ ha hb).hom x)) ⊗ₜ[B.obj j] ((α ha hb).hom.app N (gen (φ ha hb).hom y))) := by
  subst A B
  exact (transition_gen R p (M ⊗ N) (x ⊗ₜ[R.obj (u.op.obj i)] y)).trans
    (congrArg₂ (fun a b => a ⊗ₜ[R.obj (w.op.obj (v.op.obj j))] b)
      (transition_gen R p M x).symm (transition_gen R p N y).symm)
end
end Masullo.Complete.Crystals.TestPull
