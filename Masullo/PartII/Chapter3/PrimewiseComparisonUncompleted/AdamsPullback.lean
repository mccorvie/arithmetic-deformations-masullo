module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TestCategoryBridge

/-!
# Morphisms of the formal Adams pullbacks

Paper: Complete, Theorem II.3.7.1.2, pp. 202–204. Describe the actual
morphism over the completed prism and its action on labelled points.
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

section Completion

variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p)
  {X Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal)))
  (f : X ⟶ Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal))) (v : Y ⟶ X)

/-- Apply base change along each reduction of the residue base. -/
@[expose] def formalMap (h : v ≫ f = g) :
    PadicFormalTarget.ofScheme P g ⟶ PadicFormalTarget.ofScheme P f where
  app n := pullback.lift (pullback.fst g (baseMap P n) ≫ v) (pullback.snd _ _)
    (by erw [Category.assoc, h, pullback.condition]; rfl)
  «over» n := pullback.lift_snd _ _ _
  naturality n := by
    apply pullback.hom_ext
    · erw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        Category.assoc, pullback.lift_fst, pullback.lift_fst]
    · erw [Category.assoc, pullback.lift_snd, pullback.lift_snd,
        Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd]
      rfl

theorem formalMap_fst (h : v ≫ f = g) (n : ℕ) :
    (formalMap P g f v h).app n ≫ pullback.fst f (baseMap P n) =
      pullback.fst g (baseMap P n) ≫ v :=
  pullback.lift_fst _ _ _

end Completion

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : Normalization G) (p : Nat.Primes) [Fact p.val.Prime]

local notation "P₀" => completedBP p N
local notation "r" => Spec.map (CommRingCat.ofHom (completedResidue G p))

/-- The underlying map over the completed residue base. -/
@[expose] def baseChange (h : π ≫ f = g) : pullback g r ⟶ pullback f r :=
  pullback.lift (pullback.fst g r ≫ π) (pullback.snd _ _)
    (by erw [Category.assoc, h, pullback.condition])

/-- Paper: Complete, Theorem II.3.7.1.2, pp. 202–204. The morphism of
formal Adams pullbacks induced by a morphism over the residue scheme. -/
@[expose] def map (h : π ≫ f = g) :
    adamsOver p N g ⟶ adamsOver p N f :=
  formalMap P₀ (pullback.snd g r) (pullback.snd f r) (baseChange π g f p h)
    (pullback.lift_snd _ _ _)

private theorem paste_square {D U V Z W E L : Scheme.{u}}
    (a : D ⟶ U) (b : U ⟶ V) (c : V ⟶ Z) (d : Z ⟶ W)
    (e : U ⟶ E) (f : E ⟶ Z) (g : E ⟶ L) (j : L ⟶ W)
    (hb : b ≫ c = e ≫ f) (hf : f ≫ d = g ≫ j) :
    (a ≫ b) ≫ c ≫ d = (a ≫ e ≫ g) ≫ j := by
  rw [Category.assoc, ← Category.assoc b, hb, Category.assoc e, hf, Category.assoc,
    Category.assoc]

/-- The labelled point of a pushed test is the old point followed by the label. -/
theorem map_point (h : π ≫ f = g) (T : Under P₀)
    (x : testPoint P₀ (adamsOver p N g) T) (n : ℕ) :
    (testPointToResidue f N p T ((pointMap (map π g f N p h)).app T x)).app n =
      (testPointToResidue g N p T x).app n ≫ π :=
  paste_square (x.app n) ((map π g f N p h).app n) (pullback.fst (pullback.snd f r) (baseMap P₀ n))
    (pullback.fst f r) (pullback.fst (pullback.snd g r) (baseMap P₀ n))
    (baseChange π g f p h) (pullback.fst g r) π
    (formalMap_fst P₀ _ _ (baseChange π g f p h) (pullback.lift_snd _ _ _) n)
    (pullback.lift_fst _ _ _)

end Masullo.ADIV.PrimewiseComparisonUncompleted.AdamsPullback
