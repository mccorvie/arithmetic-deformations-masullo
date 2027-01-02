module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmallSections_Words
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmallSections_Functions

/-!
# Naturality on affine charts of a scheme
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

local notation "DR" => AffineDifferentialsIso.ringDeRhamComplex
local notation "D(" t ")" => CommRingCat.KaehlerDifferential.d (f := t)

/-- Geometric interpretation of a single ring presentation. -/
@[expose] def chartIso (hW : IsAffineOpen W) {B : CommRingCat.{u}} (b : A ⟶ B)
    (v : Spec B ⟶ X) [IsOpenImmersion v] (hv : Set.range v = W)
    (h : v ≫ q = Spec.map b) : DR b ≅ openComplex q W :=
  presentationIso q hW b (functionsIso v hv).symm (functions_base v hv q b h)

section

private theorem word_map (hW : IsAffineOpen W) {B C : CommRingCat.{u}}
    (v : Spec B ⟶ X) [IsOpenImmersion v] (hv : Set.range v = W)
    (w : Spec C ⟶ X) [IsOpenImmersion w] (hw : Set.range w = V)
    (hV : IsAffineOpen V) (e : V ≤ W)
    (t : B ⟶ C) (ht : Spec.map t ≫ v = w) (k : ℕ) (m : B) (a : Fin k → B) :
    ((presheaf (coeff q)).obj (q.deRhamComplex.X k)).map (homOfLE e).op
        (word q hW ((functionsIso v hv).inv m) (fun j ↦ (functionsIso v hv).inv (a j))) =
      word q hV ((functionsIso w hw).inv (t m)) (fun j ↦ (functionsIso w hw).inv (t (a j))) := by
  have ht0 (x : B) : X.presheaf.map (homOfLE e).op ((functionsIso v hv).inv x) =
      (functionsIso w hw).inv (t x) :=
    ConcreteCategory.congr_hom (functions_restrict v hv w hw t ht e) x
  rw [word_restrict q hW hV e]
  simp only [ht0]
  rfl

private theorem gen_square {D : Type u} [CommRing D]
    {L M N P : ModuleCat.{u} D} (f : L ⟶ M) (g : N ⟶ P) (i : L ⟶ N) (j : M ⟶ P)
    (x : L) (y : M) (a : N) (z : P)
    (hf : f x = y) (hi : i x = a) (hj : j y = z) (hg : g a = z) :
    (f ≫ j) x = (i ≫ g) x := by
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hi, hf, hj, hg]

end

/-- Naturality for a chart map specified on wedges of differentials. -/
theorem chart_natural (hW : IsAffineOpen W) {B C : CommRingCat.{u}} (b : A ⟶ B) (c : A ⟶ C)
    (v : Spec B ⟶ X) [IsOpenImmersion v] (hv : Set.range v = W)
    (w : Spec C ⟶ X) [IsOpenImmersion w] (hw : Set.range w = V)
    (hV : IsAffineOpen V) (e : V ≤ W)
    (h : v ≫ q = Spec.map b) (g : w ≫ q = Spec.map c)
    (t : B ⟶ C) (ht : Spec.map t ≫ v = w) (k : ℕ)
    (p : (DR b).X k ⟶ (DR c).X k)
    (hp : ∀ m : B, ∀ a : Fin k → B,
      p (m • exteriorPower.ιMulti B k (fun j ↦ D(b) (a j))) =
        t m • exteriorPower.ιMulti C k (fun j ↦ D(c) (t (a j)))) :
    p ≫ (chartIso q hV c w hw g).hom.f k =
      (chartIso q hW b v hv h).hom.f k ≫
        ((presheaf (coeff q)).obj (q.deRhamComplex.X k)).map (homOfLE e).op := by
  let := b.hom.toAlgebra
  refine deRham_ext (R := A) (B := B) ?_
  intro m a
  exact gen_square p _ _ _ _ _ _ _ (hp m a)
    (presentation_word q hW b _ (functions_base v hv q b h) m a)
    (presentation_word q hV c _ (functions_base w hw q c g) (t m) (fun l ↦ t (a l)))
    (word_map q hW v hv w hw hV e t ht k m a)

end Masullo.PartII.Chapter3.EtaleMixed.SmallSections
