module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Pullback

/-! # Common refinements of testwise faithfully flat covers -/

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

open ModuleCat
variable {K : Type*} [Category.{0} K] {A : Kᵒᵖ ⥤ CommRingCat.{0}}

/-- The accepted ring maps admit local factorizations through the family.
The choices of covering ring need not be functorial in the test. -/
structure Basis (A : Kᵒᵖ ⥤ CommRingCat.{0}) where
  accepts (i : Kᵒᵖ) {S : CommRingCat.{0}} (p : A.obj i ⟶ S) : Prop
  post {i : Kᵒᵖ} {S T : CommRingCat.{0}} (p : A.obj i ⟶ S) (q : S ⟶ T) :
    accepts i p → accepts i (p ≫ q)
  covers (i : Kᵒᵖ) : ∃ (S : CommRingCat.{0}) (p : A.obj i ⟶ S),
    p.hom.FaithfullyFlat ∧ accepts i p

/-- A covering ring of one of the finite stages. -/
structure Stage (D : Basis A) (i : Kᵒᵖ) where
  S : CommRingCat.{0}
  p : A.obj i ⟶ S
  flat : p.hom.FaithfullyFlat
  accepted : D.accepts i p

variable {D : Basis A} {i j k : Kᵒᵖ} {P : Stage D i} {Q : Stage D j} {T : Stage D k}

def Basis.pick (D : Basis A) (i : Kᵒᵖ) : Stage D i :=
  let e := (D.covers i).choose_spec
  ⟨_,e.choose,e.choose_spec.1,e.choose_spec.2⟩

structure Arrow (P : Stage D i) (Q : Stage D j) (g : i ⟶ j) where
  u : P.S ⟶ Q.S
  square : P.p ≫ u = A.map g ≫ Q.p

namespace Arrow
variable {g : i ⟶ j} {h : j ⟶ k}

@[expose] def refl (P : Stage D i) : Arrow P P (𝟙 i) :=
  ⟨𝟙 _,by rw [A.map_id,Category.id_comp,Category.comp_id]⟩

@[expose] def comp (a : Arrow P Q g) (b : Arrow Q T h) {v : i ⟶ k} (e : g ≫ h = v) :
    Arrow P T v :=
  ⟨a.u ≫ b.u,by rw [← Category.assoc,a.square,Category.assoc,b.square,← Category.assoc,
    ← A.map_comp,e]⟩

private theorem extend {R S T : CommRingCat.{0}} (p : R ⟶ S) (q : R ⟶ T)
    (h : p.hom.FaithfullyFlat) :
    ∃ (B : CommRingCat.{0}) (a : S ⟶ B) (b : T ⟶ B), b.hom.FaithfullyFlat ∧ p ≫ a = q ≫ b := by
  let W : MorphismProperty CommRingCat.{0} :=
    RingHom.toMorphismProperty fun f => f.FaithfullyFlat
  have : W.IsStableUnderCobaseChange := by
    unfold W
    rw [RingHom.isStableUnderCobaseChange_toMorphismProperty_iff]
    exact RingHom.FaithfullyFlat.isStableUnderBaseChange
  exact ⟨_,pushout.inl p q,pushout.inr p q,MorphismProperty.of_isPushout
    (P := W) (IsPushout.of_hasPushout p q).flip h,pushout.condition⟩

/-- Compare any two choices by base changing the first covering ring to
the second, even along a nonflat arrow of tests. -/
theorem joint (P : Stage D i) (Q : Stage D j) (g : i ⟶ j) :
    ∃ T : Stage D j, Nonempty (Arrow P T g) ∧ Nonempty (Arrow Q T (𝟙 j)) := by
  obtain ⟨B,a,b,h,e⟩ := extend P.p (A.map g ≫ Q.p) P.flat
  let T : Stage D j := ⟨B,Q.p ≫ b,
    RingHom.FaithfullyFlat.stableUnderComposition _ _ Q.flat h,D.post Q.p b Q.accepted⟩
  exact ⟨T,⟨⟨a,e.trans (Category.assoc _ _ _)⟩⟩,⟨⟨b,by rw [A.map_id,Category.id_comp]⟩⟩⟩

end Arrow

/-- Descent in coaction notation on the lifted affine refinements.
The last condition is agreement of invariant sections on a common
refinement for different choices of a map of covers. -/
structure Datum (D : Basis A) where
  M {i : Kᵒᵖ} (P : Stage D i) : ModuleCat.{0} P.S
  fp {i : Kᵒᵖ} (P : Stage D i) : Step.FP (M P)
  overlap {i : Kᵒᵖ} (P : Stage D i) : Coaction P.p.hom (M P)
  send {i j : Kᵒᵖ} {P : Stage D i} {Q : Stage D j} {g : i ⟶ j} (a : Arrow P Q g) : M P → M Q
  base {i j : Kᵒᵖ} {P : Stage D i} {Q : Stage D j} {g : i ⟶ j} (a : Arrow P Q g) :
    Base a.u.hom (send a)
  unit {i : Kᵒᵖ} (P : Stage D i) (x) : send (Arrow.refl P) x = x
  comp {i j k : Kᵒᵖ} {P : Stage D i} {Q : Stage D j} {T : Stage D k} {g : i ⟶ j} {h : j ⟶ k}
    (a : Arrow P Q g) (b : Arrow Q T h) {v : i ⟶ k} (e : g ≫ h = v) (x) :
    send b (send a x) = send (a.comp b e) x
  along {i j : Kᵒᵖ} {P : Stage D i} {Q : Stage D j} {g : i ⟶ j} (a : Arrow P Q g) (x) :
    (overlap P).Fixed x → (overlap Q).Fixed (send a x)
  agree {i j : Kᵒᵖ} {P : Stage D i} {Q : Stage D j} {g : i ⟶ j} (a b : Arrow P Q g) (x) :
    (overlap P).Fixed x → send a x = send b x

end Geometric
end Masullo.Complete.Crystals.EtaleDescent
