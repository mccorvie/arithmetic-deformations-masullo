module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLabelledProducts_Whisker

/-!
# Collection of a diagram of product complexes

Paper: Complete I.3.5.3.1, pp. 102–103. The maps from the actual complexes to
the chosen degreewise products commute with all differentials.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard

namespace Labelled

variable {C : Type} [SmallCategory C] (P : Cᵒᵖ ⥤ Type)
  {D : Type*} [Category* D]

variable [Abelian D] [HasProducts.{0} D]
theorem additive : (push P (D := D)).Additive := by
  have := limits P (D := D)
  exact preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance

attribute [local instance] additive
namespace Presentation

variable {P} {T : P.Elementsᵒᵖ ⥤ CochainComplex D ℤ} {B : C ⥤ CochainComplex D ℤ}
  (a : Presentation P T B)

/-- Degreewise comparison with the product of the factors in the same degree. -/
@[expose] def term (n : ℤ) : (collectQ.obj B).X n ≅ (push P).obj ((collectQ.obj T).X n) :=
  (a.map (HomologicalComplex.eval D (.up ℤ) n)).iso

theorem term_proj (n : ℤ) (i : C) (x : P.obj (op i)) :
    (a.term n).hom.app i ≫ proj P ((collectQ.obj T).X n) i x = (a.π i x).f n :=
  (a.map (HomologicalComplex.eval D (.up ℤ) n)).atIndex_proj i x

theorem term_comm (n m : ℤ) :
    (a.term n).hom ≫ (push P).map ((collectQ.obj T).d n m) =
      (collectQ.obj B).d n m ≫ (a.term m).hom := by
  apply NatTrans.ext
  funext i
  change (a.term n).hom.app i ≫ component P ((collectQ.obj T).d n m) i =
    (B.obj i).d n m ≫ (a.term m).hom.app i
  apply Labelled.ext P ((collectQ.obj T).X m)
  intro x
  let d := (collectQ.obj T).d n m
  let p := proj P ((collectQ.obj T).X m) i x
  let q := proj P ((collectQ.obj T).X n) i x
  let u := (a.term n).hom.app i
  let v := (a.term m).hom.app i
  let r := d.app (node P i x)
  let l := (B.obj i).d n m
  exact (Category.assoc u (component P d i) p).trans
    ((congrArg (u ≫ ·) (component_proj P d i x)).trans
      ((Category.assoc u q r).symm.trans
        ((congrArg (· ≫ r) (a.term_proj n i x)).trans
          (((a.π i x).comm n m).trans
            ((congrArg (l ≫ ·) (a.term_proj m i x).symm).trans
              (Category.assoc l v p).symm)))))

/-- Collect first or take degreewise products first. -/
def collect : collectQ.obj B ≅ ((push P).mapHomologicalComplex (.up ℤ)).obj (collectQ.obj T) :=
  HomologicalComplex.Hom.isoOfComponents a.term (fun n m _ => a.term_comm n m)

end Presentation

end Labelled

end Masullo.Complete.EInfinity.CechLimit
