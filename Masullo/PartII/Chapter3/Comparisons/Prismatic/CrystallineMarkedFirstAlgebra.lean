module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedAlgebraArrows

/-!
# Scalar extension and the first printed algebra equivalence
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CanonicalComparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.SmallModel
open Masullo.ADIV.Interpolation.HodgeTateSpectral
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open Prismatic Prismatic.CrystallineFlatAlgebra CrystallineCoefficientAlgebras
open CrystallineTower.Marked MarkedDescent MarkedDescent.StringMaps
open SSet SSet.HomotopyCategory
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.SectionLimit
open CrystallineEvaluationAlgebra CrystallineScalarAlgebra
open CrystallineTower.CechClosureAbelian CrystallineTower.Finite
open Masullo.PartII.Chapter2
attribute [local instance] HasDerivedCategory.standard uliftCategory diagram_injectives smoothJoint
attribute [local instance] instCocontinuous_of_bs_3_12

section
private theorem scalar_square {C D : Type*} [Category* C] [Category* D]
    (L : C ⥤ D) {X Y Z B W : C} {T P Q : D}
    (i : X ≅ Y) (k : X ≅ Z) (a : B ≅ Z) (s : B ≅ W) (j : W ≅ Y)
    (t : L.obj Y ≅ T) (c : L.obj W ≅ Q) (g : L.obj B ≅ P)
    (p : L.obj Z ≅ P) (u : T ⟶ P) (m : T ≅ Q)
    (hi : i.hom = k.hom ≫ a.inv ≫ s.hom ≫ j.hom)
    (hc : L.map j.hom ≫ t.hom ≫ m.hom = c.hom)
    (hp : p = L.mapIso a.symm ≪≫ g)
    (hu : u ≫ (g.symm ≪≫ L.mapIso s ≪≫ c).hom = m.hom) :
    u = (t.symm ≪≫ L.mapIso i.symm ≪≫ L.mapIso k).hom ≫ p.hom := by
  apply (cancel_mono (g.symm ≪≫ L.mapIso s ≪≫ c).hom).mp
  rw [hu, hp]
  apply (cancel_epi (L.mapIso i ≪≫ t).hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [Iso.hom_inv_id_assoc, ← L.map_comp_assoc, Iso.hom_inv_id, L.map_id, Category.id_comp,
    Iso.hom_inv_id_assoc, hi, L.map_comp, L.map_comp, L.map_comp, Category.assoc,
    Category.assoc, Category.assoc, hc]
end

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{0}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f] {N : AllOrders.Normalized G}
  {p : Nat.Primes} [Fact p.val.Prime] {J : JointCompletion N}
  (k : AllOrders.Choice) (M : MarkedFamily p J.normalization (J.structureMap f))

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "S" => B ⧸ Ideal.map (toCompletedBase (JointCompletion.prism J) p)
  (GlobalPrism.I (JointCompletion.prism J))
local notation "π" => crystallineProjection p (JointCompletion.normalization J)
local notation "F" => algebraToDerived (CommRingCat.of B) ⋙ raise B
local notation "U" => algebraToDerived (CommRingCat.of S)
local notation "κ" => KpAlgebraUnderlying f N k p J
local notation "α" => adamsAlphaB f N k p J
local notation "f̂" => JointCompletion.structureMap J f
local notation "η" => globalProjectionComparison p (JointCompletion.normalization J) f̂
  (Iso.refl (RGammaDelta (completedBP p (JointCompletion.normalization J))
    (adamsOver p (JointCompletion.normalization J) f̂)))
local notation "cmp" => toDelta (crystallineBP p (JointCompletion.normalization J))
  (MarkedFamily.twistedTarget f̂ p (JointCompletion.normalization J))

/-- The source of the first algebra arrow is obtained by extending the
integral algebra over the projection of prisms. Keep the scalar comparison
on the limits of the two diagrams of discrete algebras. -/
@[expose] def extendedUnderlying :
    (raise S).obj ((U).obj (.mk (markedAlgebra M))) ≅ (ext π).obj (KpB f N k p J) :=
  (markedTensor M).symm ≪≫ (ext π).mapIso ((F).mapIso (integralComparison k M)).symm ≪≫
    (ext π).mapIso (κ)

/-- Paper: Complete II.3.8.2.1, p. 208. The first algebra equivalence,
with its scalar extension, induces precisely the global primewise projection. -/
theorem firstAlgebra_underlying :
    (raise S).map ((U).map (firstAlgebra M).hom) ≫ (middleUnderlying cmp).hom =
      (extendedUnderlying k M).hom ≫ (globalPrimewiseProjection p f N k J).hom := by
  let K := M.fibreResolution
  refine scalar_square (ext π) ((F).mapIso (integralComparison k M)) (κ) (α)
    (markedSourceComparison M) (integralRow M) (markedTensor M) (Fibre.sectionsIso M K)
    (η) (globalPrimewiseProjection p f N k J) _ (markedUnderlying M K)
    (integralComparison_underlying k M) (marked_scalar M K) (first_factor p f N k J) ?_
  erw [Category.assoc]
  exact firstAlgebra_sections M K

end Masullo.ADIV.PrimeComparison.CanonicalComparison
