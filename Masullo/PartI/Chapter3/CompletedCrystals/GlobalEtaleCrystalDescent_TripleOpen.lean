module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_InverseImage

/-! # Common refinements of three presentations -/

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
variable {Y : SmSch} {U V W : Test Y} {A B : Cart (levelsAt U)}

variable {r t : U.pres.ring.obj} {f : U ⟶ V} {g : U ⟶ W}

/-- A principal open is an epimorphism in ring order. -/
theorem principal_ext (hf : IsPrincipal r f) (p q : V ⟶ W) (h : f ≫ p = f ≫ q) :
    p = q := by
  let := f.val.base.hom.hom.toAlgebra
  have : IsLocalization.Away r V.pres.ring.obj := hf
  refine Test.Hom.ext (Presented.Hom.ext (ObjectProperty.hom_ext _
    (CommRingCat.hom_ext ?_)))
  apply IsLocalization.ringHom_ext (Submonoid.powers r)
  exact congrArg (fun a => a.val.base.hom.hom) h

theorem principal_unit (hf : IsPrincipal r f) (h : t ∣ r) : IsUnit (f.val.base.hom t) := by
  let := f.val.base.hom.hom.toAlgebra
  have : IsLocalization.Away r V.pres.ring.obj := hf
  exact isUnit_of_dvd_unit (map_dvd f.val.base.hom.hom h)
    (IsLocalization.Away.algebraMap_isUnit (S := V.pres.ring.obj) r)

private theorem principal_one (B : CommRingCat.{0}) :
    letI := (𝟙 B : B ⟶ B).hom.toAlgebra
    IsLocalization.Away (1 : B) B := by
  let := (𝟙 B : B ⟶ B).hom.toAlgebra
  exact IsLocalization.away_of_isUnit_of_bijective (R := B) B isUnit_one Function.bijective_id

/-- Adjoin the images of another list without changing the receiving
ring. This gives an additional principal test, cut out by one. -/
theorem receive_more (hf : IsPrincipal r f) (g : U ⟶ W) (h : IsUnit (g.val.base.hom r)) :
    ∃ (T : Test Y) (p : V ⟶ T) (q : W ⟶ T), f ≫ p = g ≫ q ∧
      IsPrincipal 1 q ∧ ∀ t, IsPrincipal t g → IsPrincipal t (g ≫ q) := by
  obtain ⟨a,ha⟩ := lift_base hf g.val.base h
  obtain ⟨B,h₁,h₂⟩ := receive V.pres W.pres W.pres.ring a (𝟙 _)
  let T : Test Y := ⟨⟨W.pres.ring,B⟩,W.into⟩
  let p : V ⟶ T := ⟨⟨a,h₁⟩,(lift_over _ ha).trans g.over⟩
  let q : W ⟶ T := ⟨⟨𝟙 _,h₂⟩,by
    change Spec.map (𝟙 W.pres.ring.obj) ≫ _ = _
    rw [Spec.map_id,Category.id_comp]⟩
  exact ⟨T,p,q,Test.Hom.ext (Presented.Hom.ext (ha.trans (Category.comp_id _).symm)),
    principal_one W.pres.ring.obj,fun _ ht => ht⟩

/-- Three selected presentations of the pairwise intersections admit a
common receiving presentation of the triple intersection. -/
theorem triple_open {a b c : U.pres.ring.obj} {S : Test Y} {l : U ⟶ S}
    (hf : IsPrincipal (a*b) f) (hg : IsPrincipal (a*c) g) (hl : IsPrincipal (b*c) l) :
    ∃ (T : Test Y) (u : U ⟶ T) (_ : IsPrincipal (a*(b*c)) u) (p : V ⟶ T)
      (q : W ⟶ T) (w : S ⟶ T), f ≫ p = u ∧ g ≫ q = u ∧ l ≫ w = u := by
  let v := loc U a
  obtain ⟨G,k,_⟩ := receive U.pres U.pres (away U a) v v
  let R : Test Y := ⟨⟨away U a,G⟩,Spec.map v.hom ≫ U.into⟩
  let z : U ⟶ R := ⟨⟨v,k⟩,rfl⟩
  have hz : IsPrincipal a z := Patch.loc _
  obtain ⟨Q,x,y,hxy,h⟩ := double_open hz hl
  obtain ⟨Q',p,e,he,_,h'⟩ := receive_more hf (z ≫ x)
    (principal_unit h ⟨c,(mul_assoc a b c).symm⟩)
  have h₁ := h' _ h
  obtain ⟨T,q,d,hd,_,h₂⟩ := receive_more hg ((z ≫ x) ≫ e)
    (principal_unit h₁ ⟨b,by rw [mul_assoc,mul_comm c]⟩)
  refine ⟨T,_,h₂ _ h₁,p ≫ d,q,y ≫ e ≫ d,?_,hd,?_⟩
  · rw [← Category.assoc,he]
  · rw [hxy,Category.assoc,Category.assoc]

end Rows
end Masullo.Complete.Crystals.EtaleDescent
