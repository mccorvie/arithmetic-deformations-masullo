module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmallCovers_Isomorphism

/-!
# Smallness of the atlas category

Paper: Complete I.3.5.3.1, pp. 102–103. Represent the isomorphism classes by a subtype of the small type of codes. Combining this with smallness of the refinement sets gives a small model.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Atlas

open CategoryTheory Masullo.Foundations.ChartSite
open scoped Classical


/-- Codes which actually come from the specified finite principal covers. -/
@[expose] def Valid (t : Code) : Prop := ∃ X : Atlas, Nonempty (Record X t)

theorem skeleton_small : Small.{0} (Skeleton Atlas) := by
  let f : Subtype Valid → Atlas := fun t => t.property.choose
  apply small_of_surjective.{0} (f := fun t => toSkeleton (f t))
  intro y
  let X := (fromSkeleton Atlas).obj y
  obtain ⟨t,⟨a⟩⟩ := has_record X
  let v : Subtype Valid := ⟨t, X, ⟨a⟩⟩
  obtain ⟨b⟩ := v.property.choose_spec
  exact ⟨v, toSkeleton_eq_iff.mpr ⟨Record.iso b a⟩⟩

theorem essentiallySmall : EssentiallySmall.{0} Atlas :=
  (essentiallySmall_iff Atlas).mpr ⟨skeleton_small, ⟨small_hom⟩⟩

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Atlas
