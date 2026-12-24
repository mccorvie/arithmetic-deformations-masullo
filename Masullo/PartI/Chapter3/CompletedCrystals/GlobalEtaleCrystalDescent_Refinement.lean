module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Cover
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Stages

/-! # The covering rings of a geometric étale family -/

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
open CategoryTheory.Limits
namespace Geometric

local notation "Idx" Y:arg => (Test Y × Shape)ᵒᵖᵒᵖ

variable {Y : SmSch} (F : Family Y)
local notation "nerve" U:arg => levelThickening (Presented.ring (Test.pres U)) (Presented.list (Test.pres U))

/-- The reduction from the actual finite quotient, with its two orders. -/
@[expose] def reduction (i : Idx Y) :
    (rings Y).obj i ⟶ i.unop.unop.1.pres.ring.obj :=
  CommRingCat.ofHom ((nerve i.unop.unop.1).aug (op (op i.unop.unop.2)))

/-- An affine test covered by a single given member may use the identity
cover. In general take a refinement of a finite product of lifted affine
étale branches mapping to members of the family. -/
@[expose] def Split (i : Idx Y) {S : CommRingCat.{0}} (p : (rings Y).obj i ⟶ S) : Prop :=
  let U := i.unop.unop.1
  (∃ (a : F.I) (g : Spec U.pres.ring.obj ⟶ (F.U a).obj), U.into = g ≫ (F.f a).hom) ∨
  ∃ (ι : Type) (_ : Finite ι) (b : ι → Lift F U.into (reduction i)),
    (∀ x, ∃ j, x ∈ Set.range (Spec.map (b j).q)) ∧
    ∃ u : CommRingCat.of (∀ j, (b j).C) ⟶ S,
      CommRingCat.ofHom (RingHom.pi fun j => (b j).q.hom) ≫ u = p

theorem lifted_cover (i : Idx Y) :
    ∃ (S : CommRingCat.{0}) (p : (rings Y).obj i ⟶ S), p.hom.FaithfullyFlat ∧ Split F i p := by
  let U := i.unop.unop.1
  let k := op (op i.unop.unop.2)
  obtain ⟨s,b,h⟩ := finite_lifts F U.into (reduction i) ((nerve U).onto k) ((nerve U).nil k)
  exact ⟨_,CommRingCat.ofHom (RingHom.pi fun j => (b j).q.hom),
    product_ff (fun j => (b j).C) (fun j => (b j).q) (fun j => (b j).etale) h,
    Or.inr ⟨s,inferInstance,b,h,𝟙 _,Category.comp_id _⟩⟩

@[expose] def Family.basis : Basis (rings Y) where
  accepts i {_} p := Split F i p
  post p q h := by
    rcases h with h|⟨ι,hi,b,h,u,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨ι,hi,b,h,u ≫ q,(Category.assoc _ _ _).symm⟩
  covers := lifted_cover F

/-- The indices of the restriction to one member, in the target diagram. -/
@[expose] def Family.index (a : F.I) : Idx (F.U a) ⥤ Idx Y :=
  ((post (F.f a)).prod (𝟭 Shape)).op.op

/-- No change of the coefficient ring is necessary on the tests of a member. -/
@[expose] def Family.member (a : F.I) (i : Idx (F.U a)) :
    Stage F.basis ((F.index a).obj i) :=
  ⟨_,𝟙 _,RingHom.FaithfullyFlat.of_bijective Function.bijective_id,
    Or.inl ⟨a,i.unop.unop.1.into,rfl⟩⟩

@[expose] def Family.onMember (a : F.I) {i j : Idx (F.U a)} (g : i ⟶ j) :
    Arrow (F.member a i) (F.member a j) ((F.index a).map g) :=
  ⟨(rings Y).map ((F.index a).map g),by
    change 𝟙 _ ≫ (rings Y).map ((F.index a).map g) = (rings Y).map ((F.index a).map g) ≫ 𝟙 _
    rw [Category.id_comp,Category.comp_id]⟩

end Geometric
end Masullo.Complete.Crystals.EtaleDescent
