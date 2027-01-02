module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower_Precision
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory

/-!
# Derived limit over the precisions

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `P` be a diagram of `V`-modules over a system `F` of diagrams at all precisions. Suppose that
on every object of the index category `P` is the inverse limit of the values of `Fₙ₊₁`, with
surjective changes of precision. Then `coherentLimitIso` identifies the derived sections of `P` with
the derived limit of the coherent sections of `F`. It is determined by the maps `P → Fₙ₊₁`, and its
projections are the maps `largeProjection`, for all resolutions.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent

open CategoryTheory CategoryTheory.Limits DerivedCategory Marked Opposite
attribute [local instance] HasDerivedCategory.standard

universe u

variable {V : Type u} [CommRing V] {I : Ideal V} {C : Type u} [SmallCategory C]
  (F : PrecisionData I C)

local notation:max "U" r:arg => ModuleCat.restrictScalars r
local notation:max "red" m:arg => Ideal.Quotient.mk (I ^ m)

section Cone

variable {P : C ⥤ ModuleCat.{u} V}

/-- Compatible reductions of `P` at all positive precisions, as a map from a constant tower. -/
@[expose] def precisionCone (b : ∀ n : ℕ, P ⟶ F.diagram (n+1) ⋙ U (red (n+1)))
    (hb : ∀ n, b (n+1) ≫ Functor.whiskerRight (F.reduction (Nat.le_succ (n+1))) (U (red (n+1+1))) =
      b n) : (Functor.const ℕᵒᵖ).obj P ⟶ F.positiveTower :=
  NatTrans.ofOpSequence b fun n => (Category.id_comp _).trans (hb n).symm

/-- The levels of the map are the given reductions. -/
theorem precisionCone_app (b : ∀ n : ℕ, P ⟶ F.diagram (n+1) ⋙ U (red (n+1)))
    (hb : ∀ n, b (n+1) ≫ Functor.whiskerRight (F.reduction (Nat.le_succ (n+1))) (U (red (n+1+1))) =
      b n) (n : ℕ) : (precisionCone F b hb).app (op n) = b n := rfl

variable (a : (Functor.const ℕᵒᵖ).obj P ⟶ F.positiveTower)

/-- The reduction from `P` to the precision `n+1`. -/
@[expose] def coneLeg (n : ℕ) : P ⟶ F.diagram (n+1) ⋙ U (red (n+1)) := a.app (op n)

/-- If `P` is the inverse limit on every object and the changes of precision are surjective, then
`P` is the kernel of the surjective difference map of the tower. -/
theorem precision_shortExact
    (onto : ∀ n i, Function.Surjective ((F.reduction (Nat.le_succ (n+1))).app i))
    (separated : ∀ i (x : P.obj i), (∀ n, (coneLeg F a n).app i x = 0) → x = 0)
    (glue : ∀ i (y : ∀ n : ℕ, (F.diagram (n+1)).obj i),
      (∀ n, (F.reduction (Nat.le_succ (n+1))).app i (y (n+1)) = y n) →
        ∃ x : P.obj i, ∀ n, (coneLeg F a n).app i x = y n) :
    (ShortComplex.mk _ _ (constant_zero a)).ShortExact :=
  (tower_shortExact (Y := fun n => F.positiveTower.obj (op n))
    (fun n => F.positiveTower.map (stepDown n)) (fun n => a.app (op n))
    (fun n => (a.naturality (stepDown n)).symm.trans (Category.id_comp _))
    onto separated glue).choose_spec

end Cone

section Limit

variable {P : C ⥤ ModuleCat.{u} V} (a : (Functor.const ℕᵒᵖ).obj P ⟶ F.positiveTower)

/-- The coherent sections as an object of the bounded below derived category of towers. -/
@[expose] def coherentPlus {T : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} V} (J : InjectiveResolution T) :
    DerivedCategory.Plus (ℕᵒᵖ ⥤ ModuleCat.{u+1} V) :=
  towerValuePlus (largeLimit C V) J

/-- The underlying object is `coherentSections`. -/
theorem coherentPlus_eq {T : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} V} (J : InjectiveResolution T) :
    Plus.ι.obj (coherentPlus J) = coherentSections J := rfl

/-- The derived limit over the precisions of the coherent sections. -/
@[expose] def coherentLimit {T : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} V} (J : InjectiveResolution T) :
    DerivedCategory (ModuleCat.{u+1} V) :=
  Plus.ι.obj ((towerLimit (ModuleCat.{u+1} V)).obj (coherentPlus J))

/-- The projection of the derived limit to the derived sections at precision `n+1`, for any
resolution over `V/Iⁿ⁺¹`. -/
@[expose] def coherentLimitLeg (J : InjectiveResolution F.positiveTower) (n : ℕ)
    (H : InjectiveResolution (F.diagram (n+1))) :
    coherentLimit J ⟶ (U (red (n+1))).mapDerivedCategory.obj (largeSections H) :=
  towerLimitLeg (op n) (coherentPlus J) ≫ (coherentLevelIso F J n H).hom

/-- The derived sections of `P` are the derived limit of the coherent sections of its reductions. -/
def coherentLimitIso (hS : (ShortComplex.mk _ _ (constant_zero a)).ShortExact)
    (K : InjectiveResolution P) (J : InjectiveResolution F.positiveTower) :
    largeSections K ≅ coherentLimit J :=
  (largeLimitIso K).symm ≪≫ derivedLimitComparison (largeLimit C V) a hS K J

private theorem paste_leg {D : Type*} [Category* D] {x y l m v w : D} (i : y ≅ x) {e : y ⟶ l}
    {g : l ⟶ m} {j : m ⟶ v} {k : v ⟶ w} {r : y ⟶ v} {t : x ⟶ w} (h : e ≫ g ≫ j = r)
    (h' : r ≫ k = i.hom ≫ t) : (i.inv ≫ e) ≫ g ≫ j ≫ k = t := by
  rw [← h] at h'
  simp only [Category.assoc] at h' ⊢
  rw [h', i.inv_hom_id_assoc]

/-- The projections of the comparison are the maps induced by the reductions `P → Fₙ₊₁`. -/
theorem coherentLimitIso_leg (hS : (ShortComplex.mk _ _ (constant_zero a)).ShortExact)
    (K : InjectiveResolution P) (J : InjectiveResolution F.positiveTower) (n : ℕ)
    (H : InjectiveResolution (F.diagram (n+1))) :
    (coherentLimitIso F a hS K J).hom ≫ coherentLimitLeg F J n H =
      largeProjection (red (n+1)) (coneLeg F a n) K H := by
  let L : InjectiveResolution (F.diagram (n+1) ⋙ U (red (n+1))) := InjectiveResolution.of _
  have e := congrArg (towerLimitLeg (op n) (coherentPlus J) ≫ ·) (coherentLevelIso_eq F J n H L)
  refine (congrArg ((coherentLimitIso F a hS K J).hom ≫ ·) e).trans ?_
  exact paste_leg (largeLimitIso K)
    (derivedLimitComparison_level (largeLimit C V) a hS K J n L)
    (restrictedLevelIso_projection (red (n+1)) (coneLeg F a n) K L H)

private theorem paste_natural {D : Type*} [Category* D] {x x' y y' l l' : D} (i : y ≅ x)
    (i' : y' ≅ x') {e : y ⟶ l} {e' : y' ⟶ l'} {m : l ⟶ l'} {g : y ⟶ y'} {t : x ⟶ x'}
    (h : e ≫ m = g ≫ e') (h' : g ≫ i'.hom = i.hom ≫ t) :
    (i.inv ≫ e) ≫ m = t ≫ i'.inv ≫ e' := by
  rw [Category.assoc, h, Iso.inv_comp_eq, ← Category.assoc, ← h', Category.assoc,
    i'.hom_inv_id_assoc]

variable {F} in
/-- The map of derived limits induced by a map of towers. -/
@[expose] def coherentLimitMap {T T' : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} V} (t : T ⟶ T')
    (J : InjectiveResolution T) (J' : InjectiveResolution T') :
    coherentLimit J ⟶ coherentLimit J' :=
  Plus.ι.map ((towerLimit (ModuleCat.{u+1} V)).map (towerValuePlusMap (largeLimit C V) t J J'))

/-- The comparison is natural for maps of `P` and of the tower, and for all maps of
resolutions of `P`. -/
theorem coherentLimitIso_natural {F' : PrecisionData I C} {P' : C ⥤ ModuleCat.{u} V}
    (a' : (Functor.const ℕᵒᵖ).obj P' ⟶ F'.positiveTower)
    (hS : (ShortComplex.mk _ _ (constant_zero a)).ShortExact)
    (hS' : (ShortComplex.mk _ _ (constant_zero a')).ShortExact)
    (g : P ⟶ P') (t : F.positiveTower ⟶ F'.positiveTower)
    (h : a ≫ t = (Functor.const ℕᵒᵖ).map g ≫ a') {K : InjectiveResolution P}
    {K' : InjectiveResolution P'} (x : InjectiveResolution.Hom K K' g)
    (J : InjectiveResolution F.positiveTower) (J' : InjectiveResolution F'.positiveTower) :
    (coherentLimitIso F a hS K J).hom ≫ coherentLimitMap t J J' =
      largeMap x ≫ (coherentLimitIso F' a' hS' K' J').hom :=
  paste_natural (largeLimitIso K) (largeLimitIso K')
    (derivedLimitComparison_natural (largeLimit C V) a a' hS hS' g t h K J K' J')
    (largeLimitIso_natural x)

/-- The comparison factors through the derived comparison of the entire cone. -/
theorem coherentLimitIso_def (hS : (ShortComplex.mk _ _ (constant_zero a)).ShortExact)
    (K : InjectiveResolution P) (J : InjectiveResolution F.positiveTower) :
    coherentLimitIso F a hS K J =
      (largeLimitIso K).symm ≪≫ derivedLimitComparison (largeLimit C V) a hS K J := by rfl

end Limit

end Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
