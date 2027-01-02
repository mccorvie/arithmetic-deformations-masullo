module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AdamsPullback
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.TestRestriction

/-!
# Comparison of the rings of test labels

Paper: Complete, Theorem II.3.7.1.2, pp. 202–204. When a pointed test is
pushed forward, its two incarnations as a labelled test are related
by a map of δ-rings and the original étale label.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimewiseComparisonUncompleted.AdamsPullback

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite
open Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.Prismatic
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X Y : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : Normalization G) (p : Nat.Primes) [Fact p.val.Prime]
local notation "P₀" => completedBP p N
local notation "B" => CompletedBase G p
local notation "R(" F ")" => deltaRings P₀ (adamsOver p N F)
local notation "TC" => total B
local notation "I(" F ")" => (Site P₀ (adamsOver p N F))ᵒᵖ
local notation "e(" F ")" => CategoryTheory.Equivalence.functor (Exists.choose (fixedTests_equiv F N p))
local notation "ρ(" F ")" => Exists.choose (Exists.choose_spec (fixedTests_equiv F N p))
local notation "D(" F ")" => FixedSpaceTest.rings F N p
variable (v : adamsOver p N g ⟶ adamsOver p N f)
local notation "a" => CategoryTheory.Functor.op (onPoints (pointMap v))

/-- The two choices of labels for a geometric test are canonically
isomorphic on coefficient rings. -/
@[expose] def ringIso : ((a) ⋙ e(f) ⋙ D(f)) ≅ (e(g) ⋙ D(g)) :=
  (Functor.isoWhiskerLeft (a) ρ(f)).symm ≪≫ ρ(g)

theorem ringIso_fac (T : I(g)) :
    ρ(f).hom.app ((a).obj T) ≫ (ringIso f g N p v).hom.app T = ρ(g).hom.app T := by
  exact Iso.hom_inv_id_app_assoc ρ(f) _ _

theorem ringIso_delta (T : I(g)) (z : (e(f).obj ((a).obj T)).ring) :
    ((ringIso f g N p v).hom.app T).hom ((e(f).obj ((a).obj T)).delta.delta z) =
      (e(g).obj T).delta.delta (((ringIso f g N p v).hom.app T).hom z) := by
  let m := ρ(f).hom.app ((a).obj T)
  let i := ρ(f).inv.app ((a).obj T)
  let n := ρ(g).hom.app T
  let k := (ringIso f g N p v).hom.app T
  have hi : m.hom (i.hom z) = z :=
    congrArg (fun u => CommAlgCat.Hom.hom u z) (Iso.inv_hom_id_app ρ(f) ((a).obj T))
  have h (t : (R(g)).obj T) : k.hom (m.hom t) = n.hom t :=
    congrArg (fun u => CommAlgCat.Hom.hom u t) (ringIso_fac f g N p v T)
  rw [← hi]
  refine (congrArg k.hom ((fixedTests_equiv f N p).choose_spec.choose_spec.1
    ((a).obj T) (i.hom z)).symm).trans ?_
  exact (h _).trans (((fixedTests_equiv g N p).choose_spec.choose_spec.1 T (i.hom z)).trans
    (congrArg (e(g).obj T).delta.delta (h _).symm))

private theorem quotient_square {R₀ R₁ R₂ : Type u} [CommRing R₀] [CommRing R₁] [CommRing R₂]
    {I₀ : Ideal R₀} {I₁ : Ideal R₁} {I₂ : Ideal R₂}
    {m : R₀ →+* R₁} {k : R₁ →+* R₂} {n : R₀ →+* R₂}
    (hm : I₀ ≤ Ideal.comap m I₁) (hk : I₁ ≤ Ideal.comap k I₂)
    (hn : I₀ ≤ Ideal.comap n I₂) (h : ∀ z, k (m z) = n z) :
    Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ k hk)) ≫
        Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ m hm)) =
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ n hn)) := by
  have he : (Ideal.quotientMap _ k hk).comp (Ideal.quotientMap _ m hm) =
      Ideal.quotientMap _ n hn :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun x =>
      congrArg (Ideal.Quotient.mk I₂) (h x))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, he]

private theorem point_square {U V W X Y : Scheme.{u}}
    (π : Y ⟶ X) (u : U ⟶ V) (m : V ⟶ W) (n : U ⟶ W) (y : W ⟶ Y) (x : W ⟶ X)
    (g : U ⟶ Y) (f : V ⟶ X) (hu : u ≫ m = n) (hy : x = y ≫ π)
    (hg : n ≫ y = g) (hf : m ≫ x = f) :
    g ≫ π = u ≫ f := by
  rw [← hf, ← hg, ← Category.assoc u, hu, hy, Category.assoc]

variable (π : Y ⟶ X)
local notation "d(" h ")" => map π g f N p h
local notation "j(" h ")" => CategoryTheory.Functor.op (onPoints (pointMap d(h)))
local notation "b(" h ")" => ringIso f g N p d(h)

/-- At every precision the ring comparison carries the residue point
of the pushed test to the point of the original test followed by π. -/
theorem ringIso_point (h : π ≫ f = g) (T : I(g)) (n : ℕ) :
    (e(g).obj T).point n ≫ π =
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ ((b(h)).hom.app T).hom.toRingHom
        (residueIdeal_le_comap p ((b(h)).hom.app T) n))) ≫ (e(f).obj ((j(h)).obj T)).point n := by
  obtain ⟨hx, qx⟩ := (fixedTests_equiv f N p).choose_spec.choose_spec.2 ((j(h)).obj T) n
  obtain ⟨hy, qy⟩ := (fixedTests_equiv g N p).choose_spec.choose_spec.2 T n
  let W := (toUnder P₀ (adamsOver p N g)).obj T
  let y := (ULift.down T.unop.unop).2
  refine point_square π _ _ _ _ _ _ _ ?_ (map_point π g f N p h W y n) qy qx
  exact quotient_square hx (residueIdeal_le_comap p ((b(h)).hom.app T) n) hy fun z =>
    congrArg (fun t => CommAlgCat.Hom.hom t z) (ringIso_fac f g N p d(h) T)

end Masullo.ADIV.PrimewiseComparisonUncompleted.AdamsPullback
