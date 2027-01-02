module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmallSections_Forms
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmallSections_Rings

/-!
# Restriction and comparison of ordinary forms on generators
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SmallSections

open CategoryTheory Limits Opposite AlgebraicGeometry
open AmbientForms KaehlerDifferential
open KaehlerDifferential (deRhamComplex)

universe u

open Stacks.AlgebraicGeometry AffineOpenDeRham
open AlgebraicGeometry.DeRhamKatzOdaCech

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (q : X ⟶ Spec A)
  {W V : X.Opens}

local notation "E(" U ")" => (le_top : U ≤ (⊤ : X.Opens))
local notation "φ(" U ")" => Scheme.Hom.appLE q ⊤ U E(U)
local notation "d(" U ")" => CommRingCat.KaehlerDifferential.d (f := φ(U))

/-- A regular function times a wedge of differentials in geometric sections. -/
@[expose] def word (hW : IsAffineOpen W) {k : ℕ} (m : Γ(X, W)) (w : Fin k → Γ(X, W)) :
    (openComplex q W).X k :=
  ((formsIso q hW).hom.f k).hom
    (m • exteriorPower.ιMulti Γ(X, W) k (fun j ↦ d(W) (w j)))

theorem open_restrict (e : V ≤ W) {k : ℕ} (x : (openComplex q W).X k) :
    ((presheaf (coeff q)).obj (q.deRhamComplex.X k)).map (homOfLE e).op x =
      (Scheme.Hom.relativeDifferentialForms q (k : ℤ)).presheaf.map (homOfLE e).op x := rfl

/-- Restriction sends a generator to the corresponding generator. -/
theorem word_restrict (hW : IsAffineOpen W) (hV : IsAffineOpen V) (e : V ≤ W)
    {k : ℕ} (m : Γ(X, W)) (w : Fin k → Γ(X, W)) :
    ((presheaf (coeff q)).obj (q.deRhamComplex.X k)).map (homOfLE e).op (word q hW m w) =
      word q hV (X.presheaf.map (homOfLE e).op m)
        (fun i ↦ X.presheaf.map (homOfLE e).op (w i)) := by
  rw [open_restrict]
  unfold word
  erw [term_apply q hW k, term_apply q hV k]
  erw [formsSectionsIso_inv_restrict hW hV (isAffineOpen_top _) E(W) E(V)]
  unfold formsRestriction
  rw [formsMap_smul, formsMap_ιMulti_d]

/-- Comparison on the two presentations of the coordinate and coefficient rings. -/
@[expose] def coordinateIso {B : CommRingCat.{u}} (b : A ⟶ B) (i : B ≅ Γ(X, W))
    (h : b ≫ i.hom = (Scheme.ΓSpecIso A).inv ≫ φ(W)) :
    AffineDifferentialsIso.ringDeRhamComplex b ≅ ringComplex q W :=
  letI := b.hom.toAlgebra
  letI := φ(W).hom.toAlgebra
  @asIso _ _ _ _ _ (pull_isIso (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv
    i.commRingCatIsoToRingEquiv (congrArg CommRingCat.Hom.hom h))

/-- The comparison with geometric sections for a chosen presentation. -/
@[expose] def presentationIso (hW : IsAffineOpen W) {B : CommRingCat.{u}} (b : A ⟶ B)
    (i : B ≅ Γ(X, W))
    (h : b ≫ i.hom = (Scheme.ΓSpecIso A).inv ≫ φ(W)) :
    AffineDifferentialsIso.ringDeRhamComplex b ≅ openComplex q W :=
  coordinateIso q b i h ≪≫ formsIso q hW

theorem presentation_word (hW : IsAffineOpen W) {B : CommRingCat.{u}} (b : A ⟶ B)
    (i : B ≅ Γ(X, W)) (h : b ≫ i.hom = (Scheme.ΓSpecIso A).inv ≫ φ(W))
    {k : ℕ} (m : B) (w : Fin k → B) :
    (presentationIso q hW b i h).hom.f k
      (m • exteriorPower.ιMulti B k (fun j ↦ CommRingCat.KaehlerDifferential.d (f := b) (w j))) =
    word q hW (i.hom m) (fun j ↦ i.hom (w j)) := by
  let := b.hom.toAlgebra
  let := φ(W).hom.toAlgebra
  have H : (coordinateIso q b i h).hom.f k
      (m • exteriorPower.ιMulti B k (fun j ↦ CommRingCat.KaehlerDifferential.d (f := b) (w j))) =
      i.hom m • exteriorPower.ιMulti Γ(X, W) k (fun j ↦ d(W) (i.hom (w j))) :=
    pull_apply (R := A) (S := Γ(Spec A, ⊤))
    (B := B) (C := Γ(X, W)) (Scheme.ΓSpecIso A).inv.hom i.hom.hom
    (congrArg CommRingCat.Hom.hom h) m w
  rw [presentationIso, Iso.trans_hom, HomologicalComplex.comp_f]
  erw [ConcreteCategory.comp_apply, H]
  rfl

end Masullo.PartII.Chapter3.EtaleMixed.SmallSections
