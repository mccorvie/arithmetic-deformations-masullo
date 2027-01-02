module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly_Lift

/-! Complete II.3.8.4.1, p. 211. Evaluation on the target perfect terms after formal restriction. -/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Coherent FixedNatural FixedRecovery FiniteFixed
attribute [local instance] HasDerivedCategory.standard

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    {R S T : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    {D : RelativeCech p R} {E : RelativeCech p S} {F : RelativeCech p T}
    (g : target P S ⟶ target P R)
    (a : chart D ⟶ chart E ⋙ pullTests g)

local notation "red" => FiniteFixed.derivedReduction

section

variable {e : P.obj.carrier}

/-- Restrict a marked family by evaluation on the target perfect tests.
Only the target presentation enters the definition. -/
def formalMarked (E : RelativeCech p S) (he : P.obj.prism.ideal = Ideal.span {e})
    (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ) :
    (red (p.val ^ r)).obj (ResidueFibre.fixed p R e) ⟶
    (red (p.val ^ r)).obj (ResidueFibre.fixed p S e) :=
  evaluate P.obj.prism (model p R e) (simplices he E ⋙ (pullPerfect g).op.op) he hp.bijective r ≫
    (FixedNatural.comparison P.obj.prism he E hp.bijective r).inv

theorem formalMarked_natural (he : P.obj.prism.ideal = Ideal.span {e})
    (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ) :
    formalMarked g E he hp r ≫ (FixedNatural.comparison P.obj.prism he E hp.bijective r).hom =
      (FixedNatural.comparison P.obj.prism he D hp.bijective r).hom ≫
        (red (p.val ^ r)).map (formalDiagram g a he) := by
  unfold formalMarked
  erw [assoc, Iso.inv_hom_id, comp_id]
  exact evaluate_eq P.obj.prism _ _ he D hp.bijective r (formalTestLift g he a)

section
variable {C : Type*} [Category* C] {U V W X Y Z : C}

private theorem cancelSquare {x : U ⟶ V} {y : W ⟶ X} {z : Y ⟶ Z}
    {a : U ⟶ W} {b : V ⟶ X} (i : Y ≅ W) (j : Z ≅ X)
    (h : x ≫ b = a ≫ y) (k : z ≫ j.hom = i.hom ≫ y) :
    x ≫ b ≫ j.inv = (a ≫ i.inv) ≫ z := by
  rw [← assoc, h, assoc, assoc, ← cancel_mono j.hom]
  simp only [assoc, Iso.inv_hom_id, comp_id, k, Iso.inv_hom_id_assoc]

private theorem exchange {x : U ⟶ V} {y : W ⟶ X} {z : Y ⟶ Z}
    (i : W ≅ U) (j : X ≅ V) {a : W ⟶ Y} {b : X ⟶ Z}
    (h : y ≫ j.hom = i.hom ≫ x) (k : y ≫ b = a ≫ z) :
    x ≫ j.inv ≫ b = (i.inv ≫ a) ≫ z := by
  rw [← cancel_epi i.hom, ← assoc, ← h, assoc, Iso.hom_inv_id_assoc, ← assoc,
    Iso.hom_inv_id_assoc, k]

end

theorem formalToMarked (he : P.obj.prism.ideal = Ideal.span {e})
    (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (L : RelativeLaurent D e) (K : RelativeLaurent E e) (r : ℕ) :
    (red (p.val ^ r)).map (formalIntegral g a L K) ≫ (red (p.val ^ r)).map (toMarked he K) =
      (red (p.val ^ r)).map (toMarked he L) ≫ formalMarked g E he hp r := by
  have t := congrArg (red (p.val ^ r)).map (formalDirect_square g a he L K)
  simp only [Functor.map_comp] at t
  simp only [toMarked, Functor.map_comp]
  exact cancelSquare (FixedNatural.comparison P.obj.prism he D hp.bijective r)
    (FixedNatural.comparison P.obj.prism he E hp.bijective r) t
    (formalMarked_natural g a he hp r)

theorem formalMarked_one (he : P.obj.prism.ideal = Ideal.span {e})
    (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (L : RelativeLaurent D e) (K : RelativeLaurent E e)
    (W : Model p R e) (Z : Model p S e) (r : ℕ) :
    (red (p.val ^ r)).map (markedOne W) ≫ formalMarked g E he hp r =
      (red (p.val ^ r)).map (markedOne Z) := by
  let b := formalLift g D E
  have h : fixedOne L.frob ≫ formalIntegral g b L K = fixedOne K.frob :=
    fixedOne_natural _ _ _ (formalLaurent_comm g b L K)
  rw [← toMarked_one he L W, Functor.map_comp, assoc, ← formalToMarked g b he hp L K,
    ← assoc, ← Functor.map_comp, h, ← Functor.map_comp, toMarked_one]

variable [Algebra.Smooth (P.obj.carrier ⧸ P.obj.prism.ideal) R]

/-- The algebraic affine comparison also commutes with restriction of markings
along an arbitrary formal map and every lift of the restricted chart. -/
theorem formalAffine [Algebra.Smooth (P.obj.carrier ⧸ P.obj.prism.ideal) S]
    (he : P.obj.prism.ideal = Ideal.span {e}) (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (L : RelativeLaurent D e) (K : RelativeLaurent E e) (r : ℕ) :
    formalMarked g E he hp r ≫ (affine P.obj.prism he P.property hp.bijective K r).hom =
      (affine P.obj.prism he P.property hp.bijective L r).hom ≫
        valueMap _ _ _ (formalLaurent_comm g a L K) (p.val ^ r) := by
  have := toMarked_iso P.obj.prism he P.property hp.bijective L r
  have := toMarked_iso P.obj.prism he P.property hp.bijective K r
  exact exchange (asIso ((red (p.val ^ r)).map (toMarked he L)))
    (asIso ((red (p.val ^ r)).map (toMarked he K))) (formalToMarked g a he hp L K r)
    (value_natural _ _ _ (formalLaurent_comm g a L K) _)

end

end Masullo.Foundations.PrismaticSite.NearbyAssembly
