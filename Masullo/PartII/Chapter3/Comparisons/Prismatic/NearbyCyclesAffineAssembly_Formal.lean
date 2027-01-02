module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalChart
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Points

/-!
# Pullback of markings along maps of formal targets

Complete, Theorem II.3.8.4.1, p. 211. A point of the completed affine on a
bounded test is determined by its compatible residues. Postcomposition at
each precision therefore restricts the marking without any algebraization.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits TauCeti AlgebraicGeometry
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation.NearbyCycles.Descent

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    {R S T : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    {A : CommAlgCat.{u} P.obj.carrier}

/-- Pull the residue marking back by postcomposing its compatible system of points.
The prism, its structure over the base, and its delta ring stay unchanged. -/
@[expose] def pullMark (g : target P S ⟶ target P R) (Z : RelativeMark p S A) :
    RelativeMark p R A :=
  let x := (pointMap g).app (testOf P Z) (pointOf P Z)
  { Z with
    mark := BoundedPoints.markHom P R x
    over_base := (BoundedPoints.markOf P x).over_base }

private theorem original (Z : RelativeMark p S A) :
    BoundedPoints.markHom P S (pointOf P Z) = Z.mark := by
  apply RingHom.ext
  intro s
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (Z.mark s)
  exact (BoundedPoints.markHom_pointOf P Z hy.symm).trans hy

theorem pullMark_point (g : target P S ⟶ target P R) (Z : RelativeMark p S A) :
    pointOf P (pullMark g Z) = (pointMap g).app (testOf P Z) (pointOf P Z) :=
  BoundedPoints.mark_point_ext P (original (P := P) (pullMark g Z))

private theorem mark_ext (Z : RelativeMark p T A)
    {a b : R →+* (A ⧸ P.obj.prism.ideal.map (algebraMap P.obj.carrier A))}
    {ha : ∀ t, a (algebraMap _ R (Ideal.Quotient.mk P.obj.prism.ideal t)) =
      Ideal.Quotient.mk _ (algebraMap P.obj.carrier A t)}
    {hb : ∀ t, b (algebraMap _ R (Ideal.Quotient.mk P.obj.prism.ideal t)) =
      Ideal.Quotient.mk _ (algebraMap P.obj.carrier A t)} (h : a = b) :
    ({ Z with mark := a, over_base := ha } : RelativeMark p R A) =
      { Z with mark := b, over_base := hb } := by
  subst b
  rfl

theorem pullMark_id (Z : RelativeMark p S A) : pullMark (P := P) (𝟙 (target P S)) Z = Z := by
  refine mark_ext (P := P) (R := S) Z (a := (pullMark (𝟙 (target P S)) Z).mark)
    (b := Z.mark) (ha := (pullMark (𝟙 (target P S)) Z).over_base) (hb := Z.over_base) ?_
  change BoundedPoints.markHom P S ((pointMap (𝟙 (target P S))).app _ (pointOf P Z)) = _
  rw [pointMap_id]
  exact original (P := P) Z

theorem pullMark_comp (g : target P T ⟶ target P S) (f : target P S ⟶ target P R)
    (Z : RelativeMark p T A) : pullMark (g ≫ f) Z = pullMark f (pullMark g Z) := by
  have h : (pullMark (g ≫ f) Z).mark = (pullMark f (pullMark g Z)).mark := by
    change BoundedPoints.markHom P R ((pointMap (g ≫ f)).app _ (pointOf P Z)) =
      BoundedPoints.markHom P R ((pointMap f).app _ (pointOf P (pullMark g Z)))
    rw [pullMark_point, pointMap_comp]
    rfl
  exact mark_ext (P := P) (R := R) Z (ha := (pullMark (g ≫ f) Z).over_base)
    (hb := (pullMark f (pullMark g Z)).over_base) h

/-- On a map from an algebra homomorphism the new marking is precomposition. -/
theorem pullMark_algebra (f : R ⟶ S) (g : target P S ⟶ target P R)
    (hg : ∀ n, g.app n ≫ toSpec P R n =
      toSpec P S n ≫ Spec.map (CommRingCat.ofHom f.hom.toRingHom))
    (Z : RelativeMark p S A) : (pullMark g Z).mark = Z.mark.comp f.hom.toRingHom := by
  let x := pointOf P Z
  let y := (pointMap g).app _ x
  have h (n : ℕ) : residue P R y n = (residue P S x n).comp f.hom.toRingHom := by
    refine congrArg CommRingCat.Hom.hom (Spec.map_injective ?_)
    refine (residue_spec P R y n).trans ?_
    refine (assoc (x.app n) (g.app n) _).trans ?_
    rw [hg, ← assoc, ← residue_spec]
    exact (Spec.map_comp (CommRingCat.ofHom f.hom.toRingHom)
      (CommRingCat.ofHom (residue P S x n))).symm
  refine RingHom.ext fun r => BoundedPoints.red_ext (testOf P Z) fun n => ?_
  exact (BoundedPoints.red_markHom y n r).trans ((RingHom.congr_fun (h n) r).trans
    ((BoundedPoints.red_markHom x n (f.hom r)).symm.trans
      (congrArg (BoundedPoints.red (testOf P Z) n) (RingHom.congr_fun (original (P := P) Z) _))))

section

variable (g : target P S ⟶ target P R) {U V : Coherent.Test p S}

/-- Every map of tests preserves the restricted residue marking. -/
theorem pullMark_compatible (u : U ⟶ V) (r : R) (a : U.ring)
    (ha : (pullMark g U.point).mark r = Ideal.Quotient.mk _ a) :
    (pullMark g V.point).mark r = Ideal.Quotient.mk _ (u.val.hom a) := by
  let k : testOf P U.point ⟶ testOf P V.point :=
    homOf P U.point u.val.hom.toRingHom u.val.hom.commutes u.property.1
  have hk : (points P (target P S)).map k (pointOf P U.point) = pointOf P V.point :=
    BoundedPoints.homOf_point P _ _ _ _ _ fun s y hy =>
      BoundedPoints.markHom_pointOf P V.point (u.property.2 s y hy)
  have e : (points P (target P R)).map k ((pointMap g).app _ (pointOf P U.point)) =
      (pointMap g).app _ (pointOf P V.point) :=
    (congrArg (fun t => t (pointOf P U.point)) ((pointMap g).naturality k).symm).trans
      (congrArg ((pointMap g).app _) hk)
  exact (congrArg (fun t => BoundedPoints.markHom P R t r) e.symm).trans
    (BoundedPoints.markHom_map P k _ r a ha)

/-- Restriction on all bounded marked tests. -/
@[expose] def pullTests : Coherent.Test p S ⥤ Coherent.Test p R where
  obj U := ⟨U.ring, pullMark g U.point⟩
  map u := ⟨u.val, u.property.1, pullMark_compatible g u⟩

/-- Restriction on perfect tests, retaining the same underlying map of prisms. -/
@[expose] def pullPerfect :
    (Reflection.tests p S).FullSubcategory ⥤ (Reflection.tests p R).FullSubcategory where
  obj U := ⟨(pullTests g).obj U.obj, U.property⟩
  map u := ObjectProperty.homMk ((pullTests g).map u.hom)

end

end Masullo.Foundations.PrismaticSite.NearbyAssembly
