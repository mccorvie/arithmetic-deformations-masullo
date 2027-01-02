module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteSmoothNaturality_JointNatural
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteNaturality
import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.TestComparison

/-!
# Evaluation of prismatic cohomology on all smooth tests

Paper: Complete Theorem II.3.7.1.4, pp. 205–206. Prismatic cochains of the Adams pullback `X_p^(1)` are
evaluated on the completed envelopes of all smooth tests `(U → X, V)`. We prove that the evaluation is
natural for an arbitrary map `g : Y ⟶ X` of `A₀`-schemes, where the smooth tests of `Y` are composed
with `g`. Restricted to the affine étale charts of `X` it is the map `alphaB` of the primewise
comparison, by the actual morphisms of tests `chartTests`.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory Opposite TauCeti
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements PrimeComparison PrimeComparison.Prismatic PrimewiseComparisonUncompleted
open PrimewiseComparisonUncompleted.AdamsPullback
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Push

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f' : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  (N : AllOrders.Normalized G) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)
  (g : Y ⟶ X)

local notation "N₁" => JointCompletion.normalization J
local notation "P₀" => completedBP p N₁
local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "f₁" => JointCompletion.structureMap J f
local notation "g₁" => JointCompletion.structureMap J f'
local notation "Δ(" F ")" => adamsOver p N₁ F
local notation "D(" F ")" => FixedSpaceTest.rings F N₁ p
local notation "L(" F ")" => FixedSpaceTest.toPrismTest F N₁ p
local notation "E(" F ")" => PrismTest.rings F N₁ p
local notation "e(" F ")" => CategoryTheory.Equivalence.functor (Exists.choose (fixedTests_equiv F N₁ p))
local notation "ρ(" F ")" => Exists.choose (Exists.choose_spec (fixedTests_equiv F N₁ p))
local notation "TC" => total B

private theorem push_over (w : g ≫ f = f') : g ≫ f₁ = g₁ :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) w)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The map of formal schemes `Y_p^(1) ⟶ X_p^(1)` over the
completed prism attached to a map `g : Y ⟶ X` over `A₀`. -/
@[expose] def pushMap (w : g ≫ f = f') : Δ(g₁) ⟶ Δ(f₁) :=
  AdamsPullback.map g g₁ f₁ N₁ p ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) w))

local notation "d(" h ")" => pushMap N p J g h
local notation "j(" h ")" => CategoryTheory.Functor.op (onPoints (pointMap d(h)))
local notation "b(" h ")" => ringIso f₁ g₁ N₁ p d(h)
local notation "v₀(" h ")" => (j(h) ⋙ e(f₁) ⋙ L(f₁))
local notation "v₁(" h ")" => (e(g₁) ⋙ L(g₁) ⋙ pushTests N p J g h)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Restriction of prismatic cochains of `X` to the prisms
with a point of `Y`, composed with `g`. -/
@[expose] def pullTests (w : g ≫ f = f') : replacement (E(f₁)) ⟶ replacement (E(g₁)) where
  app _ := CommAlgCat.ofHom
    { toFun := fun x s => x (s ⋙ pushTests N p J g w)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  naturality _ _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

private def push_label (w : g ≫ f = f') : v₀(w) ⟶ v₁(w) where
  app T :=
    { space := 𝟙 _
      ring := (b(w)).hom.app T
      delta := ringIso_delta f₁ g₁ N₁ p d(w) T
      point := fun n => by
        have h := ringIso_point f₁ g₁ N₁ p g (push_over N J g w) T n
        refine (Category.comp_id _).trans ?_
        refine (congrArg (_ ≫ ·) (Category.id_comp g)).trans (h.trans ?_)
        exact congrArg (_ ≫ ·) (Category.comp_id _).symm }
  naturality T U t := by
    apply PrismTest.Hom.ext
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (b(w)).hom.naturality t

private theorem push_square (w : g ≫ f = f') :
    (TC).map (readTests f N p J ≫ restriction f₁ g₁ N₁ p d(w) ≫ (replacementMapIso ρ(g₁)).hom) =
      (TC).map (pullTests N p J g w ≫ readLabels f' N p J) := by
  exact TestNaturality.total_eq (E(f₁)) (push_label N p J g w) _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)

private theorem cancel_factor {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {S T U V : C} (x : S ⟶ T) (y : T ⟶ U) (i : U ≅ V) (z : S ⟶ V)
    (h : F.map (x ≫ y ≫ i.hom) = F.map z) :
    F.map x ≫ F.map y = F.map z ≫ F.map i.inv := by
  rw [← h, ← F.map_comp, ← F.map_comp, Category.assoc, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

private theorem push_read (w : g ≫ f = f') :
    (TC).map (readTests f N p J) ≫ (TC).map (restriction f₁ g₁ N₁ p d(w)) =
      (TC).map (pullTests N p J g w) ≫ (TC).map (readTests f' N p J) := by
  refine (cancel_factor TC _ _ (replacementMapIso ρ(g₁)) _ (push_square N p J g w)).trans ?_
  erw [Functor.map_comp, Category.assoc, ← Functor.map_comp]
  rfl

private theorem push_inverse (w : g ≫ f = f') :
    (formerSectionsToTotal f₁ N₁ p).inv ≫ deltaPullback P₀ d(w) =
      (TC).map (pullTests N p J g w) ≫ (formerSectionsToTotal g₁ N₁ p).inv := by
  erw [read_delta f, read_delta f', Category.assoc, ← restriction_delta,
    ← Category.assoc, push_read, Category.assoc]
  rfl

private theorem transpose_square {C : Type*} [Category* C] {S T U V : C}
    (i : S ≅ T) (w : U ≅ V) (x : T ⟶ V) (y : S ⟶ U)
    (h : i.inv ≫ y = x ≫ w.inv) : i.hom ≫ x = y ≫ w.hom := by
  apply (cancel_epi i.inv).mp
  rw [Iso.inv_hom_id_assoc, ← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. For an arbitrary map `g : Y ⟶ X` over `A₀`, pullback
of prismatic cohomology along `Y_p^(1) ⟶ X_p^(1)` is computed on all prismatic tests by composition of
their points with `g`. -/
theorem formerSections_push (w : g ≫ f = f') :
    (formerSectionsToTotal f₁ N₁ p).hom ≫ (TC).map (pullTests N p J g w) =
      deltaPullback P₀ d(w) ≫ (formerSectionsToTotal g₁ N₁ p).hom :=
  transpose_square _ _ _ _ (push_inverse N p J g w)

end Push

end Masullo.ADIV.CompletedEtaleComparison
