module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Send

/-! # Refining the test lists on intersections and inverse images -/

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

namespace Rows
open scoped CategoryTheory.Prod
variable {Y : SmSch} {X Z : Cart (rings Y)} {U V W : Test Y}
local notation "HomAt" U:arg => (Functor.obj (row U) X ⟶ Functor.obj (row U) Z)

theorem lift_base {r : U.pres.ring.obj} {f : U ⟶ V} (hf : IsPrincipal r f)
    {B : Sm} (p : U.pres.ring ⟶ B) (hp : IsUnit (p.hom r)) :
    ∃ q : V.pres.ring ⟶ B, f.val.base ≫ q = p := by
  let := f.val.base.hom.hom.toAlgebra
  have : IsLocalization.Away r V.pres.ring.obj := hf
  let q : V.pres.ring.obj →+* B.obj := IsLocalization.Away.lift (g := p.hom.hom) r hp
  exact ⟨ObjectProperty.homMk (CommRingCat.ofHom q), ObjectProperty.hom_ext _
    (CommRingCat.hom_ext (IsLocalization.Away.lift_comp (g := p.hom.hom)
      (S := V.pres.ring.obj) r hp))⟩

theorem lift_over {f : U ⟶ V} {B : Sm} (p : U.pres.ring ⟶ B)
    {q : V.pres.ring ⟶ B} (h : f.val.base ≫ q = p) :
    Spec.map q.hom ≫ V.into = Spec.map p.hom ≫ U.into := by
  subst p
  change _ = Spec.map (f.val.base.hom ≫ q.hom) ≫ U.into
  rw [Spec.map_comp,Category.assoc,f.over]

/-- A presentation of the intersection of two principal opens with
maps from both receiving lists. -/
theorem double_open {r t : U.pres.ring.obj} {f : U ⟶ V} {g : U ⟶ W}
    (hf : IsPrincipal r f) (hg : IsPrincipal t g) :
    ∃ (T : Test Y) (p : V ⟶ T) (q : W ⟶ T),
      f ≫ p = g ≫ q ∧ IsPrincipal (r*t) (f ≫ p) := by
  let k := loc U (r*t)
  have hu : IsUnit (k.hom r * k.hom t) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (r*t)) (r*t)
  obtain ⟨p,hp⟩ := lift_base hf k (isUnit_of_mul_isUnit_left hu)
  obtain ⟨q,hq⟩ := lift_base hg k (isUnit_of_mul_isUnit_right hu)
  obtain ⟨B,hB,hC⟩ := receive V.pres W.pres _ p q
  let T : Test Y := ⟨⟨away U (r*t),B⟩,Spec.map k.hom ≫ U.into⟩
  refine ⟨T,⟨⟨p,hB⟩,lift_over k hp⟩,⟨⟨q,hC⟩,lift_over k hq⟩,
    Test.Hom.ext (Presented.Hom.ext (hp.trans hq.symm)),?_⟩
  change @IsLocalization.Away U.pres.ring.obj _ (r*t) (Localization.Away (r*t)) _
    (f.val.base ≫ p).hom.hom.toAlgebra
  rw [hp]
  exact Patch.loc _

/-- Pull back a principal localization and enlarge the receiving
generators so the square commutes in the category of tests. -/
theorem inverse_image {r : U.pres.ring.obj} {f : U ⟶ V}
    (hf : IsPrincipal r f) (g : U ⟶ W) :
    ∃ (T : Test Y) (p : V ⟶ T) (q : W ⟶ T),
      f ≫ p = g ≫ q ∧ IsPrincipal (g.val.base.hom r) q := by
  let t := g.val.base.hom r
  let q := loc W t
  have hu : IsUnit ((g.val.base ≫ q).hom r) :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t
  obtain ⟨p,hp⟩ := lift_base hf _ hu
  obtain ⟨B,hB,hC⟩ := receive V.pres W.pres _ p q
  let T : Test Y := ⟨⟨away W t,B⟩,Spec.map q.hom ≫ W.into⟩
  refine ⟨T,⟨⟨p,hB⟩,(lift_over _ hp).trans (lift_over _ (f := g) (q := q) rfl).symm⟩,
    ⟨⟨q,hC⟩,rfl⟩,Test.Hom.ext (Presented.Hom.ext hp),?_⟩
  exact Patch.loc t

/-- A criterion for extending a compatible partial family of maps on
tests. Local representability means the family is defined over a
principal cover, while uniqueness and stability are required only on
tests admitting a map. -/
structure Family (X Z : Cart (rings Y)) where
  accepts (U : Test Y) : ((row U).obj X ⟶ (row U).obj Z) → Prop
  unique {U : Test Y} (l m : ((row U).obj X ⟶ (row U).obj Z)) : accepts U l → accepts U m → l = m
  post {U V : Test Y} (f : U ⟶ V) (l : ((row U).obj X ⟶ (row U).obj Z)) : accepts U l → accepts V (send f l)
  cover (U : Test Y) : ∃ s : Finset U.pres.ring.obj, Ideal.span (s : Set U.pres.ring.obj) = ⊤ ∧
    ∀ r : s, ∃ (V : Test Y) (f : U ⟶ V) (l : ((row V).obj X ⟶ (row V).obj Z)), IsPrincipal r.val f ∧ accepts V l

end Rows
end Masullo.Complete.Crystals.EtaleDescent
