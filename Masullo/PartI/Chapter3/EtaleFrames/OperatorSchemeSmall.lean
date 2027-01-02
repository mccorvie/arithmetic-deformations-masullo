module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmallCovers_Transport
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorIntersections_Ring

/-!
# A small model of all ordered intersections

Paper: Complete I.3.5.3.1, p. 102. Transport each label with its
atlas. The ordinal need not change when the atlas is replaced by a
representative.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple.Factor

open CategoryTheory
open scoped CategoryTheory.Prod
attribute [local instance] Atlas.essentiallySmall

section

private def moveIso {A B : Atlas} (i : A ≅ B) (n : SimplexCategory) (x : Label (B, n)) :
    (⟨(A, n), pull (i.hom ×ₘ 𝟙 n) x⟩ : Factor) ≅ ⟨(B, n), x⟩ where
  hom := arrow (i.hom ×ₘ 𝟙 n) x
  inv := ⟨i.inv ×ₘ 𝟙 n, by
    rw [← pull_comp, show (i.inv ×ₘ 𝟙 n) ≫ (i.hom ×ₘ 𝟙 n) = 𝟙 (B, n) from
      Prod.ext i.inv_hom_id (Category.id_comp _)]
    exact pull_id x⟩
  hom_inv_id := Change.ext (Prod.ext i.hom_inv_id (Category.id_comp _))
  inv_hom_id := Change.ext (Prod.ext i.inv_hom_id (Category.id_comp _))

private theorem smallSkeleton : Small.{0} (Skeleton Factor) := by
  let T := Σ i : SmallModel Atlas, Σ n : SimplexCategory, Label (Atlas.models.obj i, n)
  let v : T → Factor := fun a => ⟨(Atlas.models.obj a.1, a.2.1), a.2.2⟩
  apply small_of_surjective.{0} (f := fun a => toSkeleton (v a))
  intro y
  let X := (fromSkeleton Factor).obj y
  let e := equivSmallModel.{0} Atlas
  let i := (e.unitIso.app X.index.1).symm
  let n := X.index.2
  exact ⟨⟨e.functor.obj X.index.1, n, pull (i.hom ×ₘ 𝟙 n) X.label⟩,
    toSkeleton_eq_iff.mpr ⟨moveIso i n X.label⟩⟩

private theorem smallHom (X Y : Factor) : Small.{0} (X ⟶ Y) := by
  have := Atlas.small_hom X.index.1 Y.index.1
  apply small_of_injective.{0} (f := fun f : X ⟶ Y => (f.move.1, f.move.2))
  exact fun _ _ h => Change.ext h

end

/-- All framed Čech factors, with their marked morphisms, have a common small model. -/
theorem essentiallySmall : EssentiallySmall.{0} Factor :=
  (essentiallySmall_iff Factor).mpr ⟨smallSkeleton, ⟨smallHom⟩⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple.Factor
