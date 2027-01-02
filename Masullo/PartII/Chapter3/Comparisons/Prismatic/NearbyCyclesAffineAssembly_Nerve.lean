module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly_Formal
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly

/-! Complete II.3.8.4.1, p. 211. Maps of site nerves as maps of marked charts. -/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Coherent NearbyLaurent

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val} {X : PadicFormalTarget P}
    {R S : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    {D : RelativeCech p R} {E : RelativeCech p S} {x : target P R ⟶ X} {y : target P S ⟶ X}
    {g : affineModel y ⟶ affineModel x}
    (α : siteNerve x D ⟶ siteNerve y E ⋙ (siteMap g.down.left).op)

private def arrow (i : SimplexCategory) : testOf P (D.point i) ⟶ testOf P (E.point i) :=
  (toUnder P (target P R)).map (α.app i)

private theorem arrow_point (i : SimplexCategory) :
    (points P (target P R)).map (arrow α i) (pointOf P (D.point i)) =
      (pointMap g.down.left).app (testOf P (E.point i)) (pointOf P (E.point i)) :=
  (ULift.down (α.app i).unop.unop).map_val

/-- Every site lift respects the marking pulled back along the formal arrow. -/
def siteLift : chart D ⟶ chart E ⋙ pullTests g.down.left where
  app i := ⟨CommAlgCat.ofHom
      ({ toRingHom := ringChange α i, commutes' := fun t => ringChange_base α i (ULift.up t) } :
        D.rings.obj i →ₐ[P.obj.carrier] E.rings.obj i), fun z => (arrow α i).right.hom.isDeltaMap.map_delta z, by
    intro r z hz
    have h := BoundedPoints.markHom_map P (arrow α i) (pointOf P (D.point i)) r z
      (BoundedPoints.markHom_pointOf P (D.point i) hz)
    rw [arrow_point] at h
    exact h⟩
  naturality i j θ := Subtype.ext (CommAlgCat.hom_ext
    (AlgHom.ext fun z => ringChange_natural α θ z))

theorem siteLift_apply (i : SimplexCategory) (z : D.rings.obj i) :
    ((siteLift α).app i).val.hom z = ringChange α i z := by rfl

end Masullo.Foundations.PrismaticSite.NearbyAssembly
