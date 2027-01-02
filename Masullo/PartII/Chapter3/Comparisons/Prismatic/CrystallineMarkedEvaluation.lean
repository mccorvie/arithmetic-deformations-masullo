module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedEvaluation_Roots

/-!
# The marked source map and restriction to the Adams tests

Paper: Complete Theorem II.3.8.2.1, pp. 208–209. Both candidate maps
factor through the same change of coefficients on strings of chart-simplex
pairs. Their equality is equivalent to the comparison on the fixed cover.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory AlgebraicGeometry Opposite DerivedCategory HomologicalComplex
open Masullo.Foundations.PrismaticSite Masullo.Roos
open Masullo.ADIV.Interpolation.HodgeTateSpectral
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open Prismatic CrystallineTower.Finite CrystallineTower.Marked
attribute [local instance] HasDerivedCategory.standard diagram_injectives

universe u
local notation "emb" => ComplexShape.embeddingUpNat

section
variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]
  {V W : I × SimplexCategory ⥤ ModuleCat.{u} R}

/-- Identify the fixed coface limit with Roos cochains via the indicated
product resolution and the cobar model of the same derived row. -/
@[expose] def cofaceRoosIso (J : InjectiveResolution V) :
    chartLimit (largeDiagram (simplexComplex.obj V)) ≅ Q.obj
      ((((ModuleCat.uliftFunctor.{u+1,u} R).mapHomologicalComplex (.up ℕ)).obj
        (complexFunctor.obj V)).extend emb) :=
  (sourceProductIso J).symm ≪≫ raisedRoosIso V

/-- Change the resolution at both ends of a diagram map. -/
theorem cofaceRoosIso_natural (J : InjectiveResolution V) (K : InjectiveResolution W)
    (a : V ⟶ W) :
    chartLimitMap (largeMap (simplexComplex.map a)) ≫ (cofaceRoosIso K).hom =
      (cofaceRoosIso J).hom ≫ Q.map (extendMap
        (((ModuleCat.uliftFunctor.{u+1,u} R).mapHomologicalComplex (.up ℕ)).map
          (complexFunctor.map a)) emb) := by
  have s := CommSq.mk (sourceProductIso_natural J K a)
  exact (s.vert_inv.vert_comp (CommSq.mk (raisedRoosIso_natural a))).w

private theorem product_fac {C : Type*} [Category* C] {X Y Z T V W : C}
    (a : X ⟶ Y) (b : X ⟶ Z) (i : Y ≅ T) (j : Y ≅ V) (k : Z ≅ W)
    (f : Z ⟶ T) (g : W ⟶ V) (h : a ≫ i.hom = b ≫ f)
    (l : f ≫ (i.symm ≪≫ j).hom = k.hom ≫ g) :
    a ≫ j.hom = b ≫ k.hom ≫ g := by
  rw [← l, ← Category.assoc, ← h, Category.assoc, Iso.trans_hom, Iso.symm_hom,
    Iso.hom_inv_id_assoc]

end

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G} (M : MarkedFamily p N f)

local notation "B" => CompletedBase G p
local notation "𝐏" => completedBP p N
local notation "Y₀" => adamsOver p N f
local notation "D₀" => Functor.uncurry.obj (resolution (sourceReference p N f)) ⋙ forgetMod B
local notation "D₁" => MarkedFamily.algebras M ⋙ forgetMod B
local notation "coeff" => deltaRings 𝐏 Y₀ ⋙ forgetMod B
local notation "c₀" => Functor.whiskerRight (Iso.hom (openTestsIso f p N)) (forgetMod B)
local notation "c₁" => Functor.whiskerRight (Iso.hom (MarkedFamily.adamsTestsIso M)) (forgetMod B)

/-- The natural transformation on pointed tests has precisely the specified
module evaluation as its coefficient map. -/
theorem openEvaluation_modules :
    c₀ ≫ sourceModuleEvaluation M = Functor.whiskerRight (openEvaluation M) (coeff) ≫ c₁ := by
  have h := congrArg ((Functor.whiskeringRight _ _ _).obj (forgetMod B)).map
    (openEvaluation_rings M).symm
  erw [Functor.map_comp, Functor.map_comp] at h
  exact h

variable (f p N) in
/-- Evaluation on the pushed forward Čech–Alexander tests. -/
@[expose] def unmarkedRestriction :
    RGammaDelta 𝐏 Y₀ ⟶ Q.obj
      ((((ModuleCat.uliftFunctor.{u+1,u} B).mapHomologicalComplex (.up ℕ)).obj
        (complexFunctor.obj (D₀))).extend emb) :=
  (roosToDelta 𝐏 Y₀).inv ≫ Q.map
    (extendMap (restrictStrings (coeff) (openTests f p N) (c₀)) emb)

/-- Restriction to the marked tests and the specified coefficient identification
on the last vertex of every string. -/
@[expose] def markedRestriction :
    RGammaDelta 𝐏 Y₀ ⟶ Q.obj
      ((((ModuleCat.uliftFunctor.{u+1,u} B).mapHomologicalComplex (.up ℕ)).obj
        (complexFunctor.obj (D₁))).extend emb) :=
  (roosToDelta 𝐏 Y₀).inv ≫ Q.map
    (extendMap (restrictStrings (coeff) M.adamsTests (c₁)) emb)

/-- Evaluation on the small Roos complexes for both diagrams of pairs. -/
@[expose] def evaluationOnStrings := Q.map (extendMap
  (((ModuleCat.uliftFunctor.{u+1,u} B).mapHomologicalComplex (.up ℕ)).map
    (complexFunctor.map (sourceModuleEvaluation M))) emb)

/-- Restricting on all chart-simplex strings and then evaluating is the same
derived map as restricting to the marked family itself. -/
theorem unmarkedRestriction_evaluation :
    unmarkedRestriction f p N ≫ evaluationOnStrings M = markedRestriction M := by
  obtain ⟨h⟩ := restrictStrings_homotopy (coeff) (openTests f p N) (c₀)
    (openEvaluation M) (c₁) (sourceModuleEvaluation M) (openEvaluation_modules M)
  erw [unmarkedRestriction, markedRestriction, evaluationOnStrings, Category.assoc,
    ← Q.map_comp, ← extendMap_comp, Q_map_eq_of_homotopy _ (h.extend emb)]
  rfl

/-- The comparison map itself, in the raised Roos model. The unmarked
resolution is arbitrary. -/
theorem markedSourceComparison_roos (J : InjectiveResolution (D₀)) :
    (markedSourceComparison M).hom ≫ (raisedRoosIso (D₁)).hom =
      (unmarkedSourceIso p N f).hom ≫ (cofaceRoosIso J).hom ≫ evaluationOnStrings M := by
  let K := InjectiveResolution.of (D₁)
  exact product_fac _ _ (sourceProductIso K) (raisedRoosIso (D₁)) (cofaceRoosIso J)
    _ (evaluationOnStrings M) (markedSourceComparison_fac M K)
    (cofaceRoosIso_natural J K (sourceModuleEvaluation M))

section
private theorem cancel_evaluation {C : Type*} [Category* C] {X Y Z : C}
    (i : X ≅ Y) (j : X ≅ Z) (a : Y ⟶ Z) (h : j.hom = i.hom ≫ a)
    (b : X ⟶ Y) (c : X ⟶ Z) (k : b ≫ a = c) :
    j.hom = c ↔ i.hom = b := by
  have ha : a = i.inv ≫ j.hom := by rw [h, Iso.inv_hom_id_assoc]
  rw [← k, h, ha, cancel_mono]
end

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Equality of the specified
marked maps is equivalent to the single unmarked comparison, independent of
both the marked family and the resolution used to compute the product. -/
theorem markedSourceComparison_restriction_iff (J : InjectiveResolution (D₀)) :
    (markedSourceComparison M).hom ≫ (raisedRoosIso (D₁)).hom = markedRestriction M ↔
      (unmarkedSourceIso p N f).hom ≫ (cofaceRoosIso J).hom = unmarkedRestriction f p N :=
  cancel_evaluation (unmarkedSourceIso p N f ≪≫ cofaceRoosIso J)
    (markedSourceComparison M ≪≫ raisedRoosIso (D₁)) (evaluationOnStrings M)
    ((markedSourceComparison_roos M J).trans (Category.assoc _ _ _).symm)
    _ _ (unmarkedRestriction_evaluation M)

section
private theorem post_iff {C : Type*} [Category* C] {X Y Z T : C}
    (a : X ⟶ Y) (b : X ⟶ Z) (c : Z ⟶ Y) (d : Y ⟶ T) (e : Z ⟶ T)
    (m : Mono d) (h : c ≫ d = e) :
    a = b ≫ c ↔ a ≫ d = b ≫ e := by
  rw [← h, ← Category.assoc, cancel_mono]
end

/-- Test the remaining fixed-cover identity on strings of selected arrows.
The right hand side first forgets all the roots, then evaluates the section
on the resulting string of endpoints. -/
theorem markedSourceComparison_selected_iff (J : InjectiveResolution (D₀)) :
    (markedSourceComparison M).hom ≫ (raisedRoosIso (D₁)).hom = markedRestriction M ↔
      ((unmarkedSourceIso p N f).hom ≫ (cofaceRoosIso J).hom) ≫
          Q.map (extendMap (selectedCochains f p N) emb) =
        (roosToDelta 𝐏 Y₀).inv ≫ Q.map (extendMap (endpointCochains f p N) emb) :=
  (markedSourceComparison_restriction_iff M J).trans
    (post_iff _ (roosToDelta 𝐏 Y₀).inv _ _ _ (selectedCochains_mono f p N)
      (selectedCochains_fac f p N))

end Masullo.ADIV.PrimeComparison.MarkedDescent
