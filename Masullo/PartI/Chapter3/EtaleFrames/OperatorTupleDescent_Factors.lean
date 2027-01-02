module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCoverRestriction_Test
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFactorDescent_Criterion

/-!
# Changing the factors in a product presentation

Paper: Complete I.3.5.3.1, pp. 102–103. A family of isomorphisms at the individual projections preserves the product cone.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod


namespace Principal
namespace Tuple

open CategoryTheory Limits

/-- Transport the projections of a chosen product one factor at a time. -/
def replaceProjections {ι : Type} {D : Type*} [Category* D] [HasProducts.{0} D]
    (X Y : ι → D) (e : ∀ i, X i ≅ Y i) :
    IsLimit (Fan.mk (∏ᶜ X) (fun i => Pi.π X i ≫ (e i).hom)) := by
  refine Fan.IsLimit.mk _ (fun s => Pi.lift fun i => s.proj i ≫ (e i).inv) ?_ ?_
  · intro s i
    change Pi.lift _ ≫ Pi.π X i ≫ (e i).hom = _
    rw [← Category.assoc, Pi.lift_comp_π, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro s m hm
    refine Pi.hom_ext (f := X) m (Pi.lift fun i => s.proj i ≫ (e i).inv) ?_
    intro i
    change m ≫ Pi.π X i = Pi.lift _ ≫ Pi.π X i
    rw [Pi.lift_comp_π, Iso.eq_comp_inv, Category.assoc]
    exact hm i

end Tuple

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
