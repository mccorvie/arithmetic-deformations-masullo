module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.TestLabels
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.TestNaturality

/-!
# Natural comparison of geometric and labelled test cochains

Paper: Complete, Theorem II.3.7.1.2, pp. 202–204. An étale map
changes both the formal scheme and the labels of the tests. The two
maps on cochains are homotopic after comparing the last coefficient.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted.AdamsPullback
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.Prismatic

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "N₁" => JointCompletion.normalization J
local notation "P₀" => completedBP p N₁
local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "f₁" => JointCompletion.structureMap J f
local notation "g₁" => JointCompletion.structureMap J (π ≫ f)
local notation "Δ(" F ")" => adamsOver p N₁ F
local notation "I(" F ")" => (Site P₀ Δ(F))ᵒᵖ
local notation "D(" F ")" => FixedSpaceTest.rings F N₁ p
local notation "L(" F ")" => FixedSpaceTest.toPrismTest F N₁ p
local notation "E(" F ")" => PrismTest.rings F N₁ p
local notation "e(" F ")" => CategoryTheory.Equivalence.functor (Exists.choose (fixedTests_equiv F N₁ p))
local notation "ρ(" F ")" => Exists.choose (Exists.choose_spec (fixedTests_equiv F N₁ p))
local notation "TC" => total B

theorem over_structure : π ≫ f₁ = g₁ :=
  (Category.assoc _ _ _).symm

/-- The geometric map on Adams pullbacks over the completed prism. -/
@[expose] def overMap : Δ(g₁) ⟶ Δ(f₁) :=
  AdamsPullback.map π g₁ f₁ N₁ p (over_structure π f N J)

local notation "d" => overMap π f N p J
local notation "j" => CategoryTheory.Functor.op (onPoints (pointMap d))
local notation "b" => ringIso f₁ g₁ N₁ p d
local notation "v₀" => (j ⋙ e(f₁) ⋙ L(f₁))
local notation "v₁" => (e(g₁) ⋙ L(g₁) ⋙ includeTests π f N p J)

/-- The natural transformation changes the label via π and uses the
coefficient comparison between the two chosen test equivalences. -/
@[expose] def changeLabel : v₀ ⟶ v₁ where
  app T :=
    { space := MorphismProperty.Over.homMk π (by
        change π ≫ 𝟙 X = 𝟙 Y ≫ π
        rw [Category.comp_id, Category.id_comp])
      ring := (b).hom.app T
      delta := ringIso_delta f₁ g₁ N₁ p d T
      point := ringIso_point f₁ g₁ N₁ p π (over_structure π f N J) T }
  naturality T U t := by
    apply PrismTest.Hom.ext
    · apply MorphismProperty.Over.Hom.ext
      exact (Category.comp_id π).trans (Category.id_comp π).symm
    · exact (b).hom.naturality t

/-- Raw evaluation on the pointed tests using the chosen equivalence. -/
@[expose] def readLabels :
    replacement (E(f₁)) ⟶ replacement (e(f₁) ⋙ D(f₁)) :=
  evaluateStrings (E(f₁)) (L(f₁)) ≫ pullReplacement (D(f₁)) (e(f₁))

/-- Evaluation with coefficients transported back to the original rings. -/
@[expose] def readTests :
    replacement (E(f₁)) ⟶ replacement (deltaRings P₀ Δ(f₁)) :=
  readLabels f N p J ≫ (replacementMapIso ρ(f₁)).inv

/-- The test homotopy identifies the two maps of derived complexes. -/
theorem read_square :
    (TC).map (readTests f N p J ≫ restriction f₁ g₁ N₁ p d ≫
      (replacementMapIso ρ(g₁)).hom) =
    (TC).map (restrictTests π f N p J ≫ readLabels (π ≫ f) N p J) := by
  exact TestNaturality.total_eq (E(f₁)) (changeLabel π f N p J) _ _
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

private theorem cancel_factor {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {S T U V : C} (x : S ⟶ T) (y : T ⟶ U) (i : U ≅ V) (z : S ⟶ V)
    (h : F.map (x ≫ y ≫ i.hom) = F.map z) :
    F.map x ≫ F.map y = F.map z ≫ F.map i.inv := by
  rw [← h, ← F.map_comp, ← F.map_comp, Category.assoc, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

theorem read_natural :
    (TC).map (readTests f N p J) ≫ (TC).map (restriction f₁ g₁ N₁ p d) =
      (TC).map (restrictTests π f N p J) ≫ (TC).map (readTests (π ≫ f) N p J) := by
  refine (cancel_factor TC _ _ (replacementMapIso ρ(g₁)) _ (read_square π f N p J)).trans ?_
  erw [Functor.map_comp, Category.assoc, ← Functor.map_comp]
  rfl

theorem read_delta :
    (formerSectionsToTotal f₁ N₁ p).inv =
      (TC).map (readTests f N p J) ≫ (toDelta f₁ N₁ p).hom := by
  erw [formerSectionsToTotal_inv, readTests, readLabels, Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc]
  rfl

theorem inverse_natural :
    (formerSectionsToTotal f₁ N₁ p).inv ≫ deltaPullback P₀ d =
      (TC).map (restrictTests π f N p J) ≫ (formerSectionsToTotal g₁ N₁ p).inv := by
  erw [read_delta f, read_delta (π ≫ f), Category.assoc, ← restriction_delta,
    ← Category.assoc, read_natural, Category.assoc]
  rfl

private theorem transpose_square {C : Type*} [Category* C] {S T U V : C}
    (i : S ≅ T) (w : U ≅ V) (x : T ⟶ V) (y : S ⟶ U)
    (h : i.inv ≫ y = x ≫ w.inv) : i.hom ≫ x = y ≫ w.hom := by
  apply (cancel_epi i.inv).mp
  rw [Iso.inv_hom_id_assoc, ← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Paper: Complete, Theorem II.3.7.1.2, pp. 202–204. Restriction of
the flat-site totalization by the geometric map on Adams pullbacks
agrees with restriction to the tests labelled over Y. -/
theorem formerSections_natural :
    (formerSectionsToTotal f₁ N₁ p).hom ≫ (TC).map (restrictTests π f N p J) =
      deltaPullback P₀ d ≫ (formerSectionsToTotal g₁ N₁ p).hom := by
  exact transpose_square _ _ _ _ (inverse_natural π f N p J)

end Masullo.ADIV.PrimewiseComparisonUncompleted.AdamsPullback
