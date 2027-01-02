module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricTranspose_Adjunction
import Mathlib.CategoryTheory.Adjunction.Additive
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution

/-!
# The two-variable transpose for coherent limits

Complete II.3.8.2.1, p. 208. Localize after forming the category of towers of
diagrams. In particular a single homotopy must work in both variables.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric

open CategoryTheory CategoryTheory.Limits DerivedCategory Opposite Coherent Evaluation Marked
attribute [local instance] HasDerivedCategory.standard largeModules_limits

universe u

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "single" => CochainComplex.singleFunctor _ (0 : ℤ)
variable {C : Type u} [SmallCategory C] {V : Type u} [CommRing V]

local notation "L" => largeLimit C V
local notation "lw" => Functor.obj (Functor.whiskeringRight ℕᵒᵖ _ _) (L)
local notation "li" => (lim : (ℕᵒᵖ ⥤ ModuleCat V) ⥤ _)
local notation "U" => towerLift C V

section Functors
variable (C V)

/-- The constant diagram, constant also in the precision direction. -/
@[expose] def doubleConstant : (ModuleCat.{u+1} V) ⥤ ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u+1} V :=
  Functor.const C ⋙ Functor.const ℕᵒᵖ
local notation "D" => doubleConstant C V

instance doubleConstant_additive : (D).Additive where
  map_add := rfl

instance doubleConstant_limits : PreservesFiniteLimits (D) where
  preservesFiniteLimits _ _ _ := by unfold doubleConstant; infer_instance

instance doubleConstant_colimits : PreservesFiniteColimits (D) where
  preservesFiniteColimits _ _ _ := by unfold doubleConstant; infer_instance

/-- First take sections at all precisions, then the limit of the tower. -/
@[expose] def doubleLimit : (ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u+1} V) ⥤ ModuleCat.{u+1} V :=
  (Functor.whiskeringRight ℕᵒᵖ _ _).obj lim ⋙ lim
local notation "R" => doubleLimit C V

/-- Both diagram variables are included in this adjunction. -/
@[expose] def doubleAdj : (D) ⊣ (R) :=
  (constLimAdj (C := ModuleCat.{u+1} V) (J := ℕᵒᵖ)).comp
    (Adjunction.whiskerRight ℕᵒᵖ (constLimAdj (C := ModuleCat.{u+1} V) (J := C)))

instance doubleLimit_additive : (R).Additive :=
  (doubleAdj C V).right_adjoint_additive

/-- The change of universe commutes with the inner limit at once on the tower. -/
@[expose] def modelExchange : (U) ⋙ (R) ≅ (lw) ⋙ (li) :=
  Functor.isoWhiskerRight (towerLimitLift C V) (li)

end Functors
local notation "D" => doubleConstant C V
local notation "R" => doubleLimit C V

variable {T T₂ : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} V} (I : InjectiveResolution T) (J : InjectiveResolution T₂)
  {Z : DerivedCategory (ModuleCat.{u+1} V)}

/-- The lifted resolution, with its terms still in the double diagram category. -/
@[expose] def liftedComplex : CochainComplex (ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u+1} V) ℤ :=
  (mc (U)).obj I.cochainComplex


/-- The canonical identification with the lifted diagram concentrated in degree zero. -/
@[expose] def liftedUnit : Q.obj ((mc (U)).obj ((single).obj T)) ≅ Q.obj (liftedComplex I) :=
  let e := asIso (Q.map ((mc (U)).map I.ι'))
  e

/-- The strict tower of large limits computes the derived limit. -/
@[expose] def strictIso : Q.obj ((mc (li)).obj (towerComplex (L) I)) ≅ coherentLimit I :=
  have (q : ℤ) : Injective ((towerPlus (L) I).obj.X q) := towerComplex_injective (L) I q
  towerLimitIso (towerPlus (L) I)

/-- Calculate the coherent limit on the lifted resolution. -/
@[expose] def modelIso : Q.obj ((mc (R)).obj (liftedComplex I)) ≅ coherentLimit I :=
  Q.mapIso ((NatIso.mapHomologicalComplex (modelExchange C V) (.up ℤ)).app I.cochainComplex) ≪≫
    strictIso I

/-- Paper: Complete II.3.8.2.1, p. 208. Transpose into the whole lifted diagram. -/
@[expose] def transpose (g : Z ⟶ coherentLimit I) :
    (D).mapDerivedCategory.obj Z ⟶ Q.obj ((mc (U)).obj ((single).obj T)) :=
  adjointMap (doubleAdj C V) (Y := liftedComplex I) (g ≫ (modelIso I).inv) ≫ (liftedUnit I).inv

/-- A single equality in the derived category of towers of diagrams detects equality. -/
theorem transpose_injective : Function.Injective (transpose I (Z := Z)) := by
  have h (q : ℤ) : Injective ((liftedComplex I).X q) :=
    (U).injective_obj (I.cochainComplex.X q)
  have k (q : ℤ) : Injective (((mc (R)).obj (liftedComplex I)).X q) :=
    (doubleAdj C V).map_injective _ (h q)
  have : (liftedComplex I).IsStrictlyGE 0 := by unfold liftedComplex; infer_instance
  have := CochainComplex.isKInjective_of_injective (liftedComplex I) 0
  have := CochainComplex.isKInjective_of_injective ((mc (R)).obj (liftedComplex I)) 0
  intro g f e
  apply (cancel_mono (modelIso I).inv).mp
  apply adjointMap_injective (doubleAdj C V) (Y := liftedComplex I)
  exact (cancel_mono (liftedUnit I).inv).mp e

theorem transpose_pre {Z₀ : DerivedCategory (ModuleCat.{u+1} V)} (g : Z₀ ⟶ Z) (f : Z ⟶ coherentLimit I) :
    transpose I (g ≫ f) = (D).mapDerivedCategory.map g ≫ transpose I f := by
  unfold transpose adjointMap
  simp only [Functor.map_comp, Category.assoc]

/-- Formula on a strict cone, with the inverse resolution unit displayed. -/
theorem transpose_strict {X : CochainComplex (ModuleCat.{u+1} V) ℤ} (g : X ⟶ (mc (R)).obj (liftedComplex I)) :
    transpose I (Q.map g ≫ (modelIso I).hom) =
      (D).mapDerivedCategoryFactors.hom.app X ≫
        Q.map ((mc (D)).map g ≫ (NatTrans.mapHomologicalComplex
          (doubleAdj C V).counit (.up ℤ)).app (liftedComplex I)) ≫ (liftedUnit I).inv := by
  unfold transpose
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, adjointMap_strict, Category.assoc]


section Maps

private theorem inverseSquare {B : Type*} [Category* B] {w x y z : B}
    (a : w ≅ x) (b : y ≅ z) (m : x ⟶ z) (n : w ⟶ y)
    (h : a.hom ≫ m = n ≫ b.hom) : m ≫ b.inv = a.inv ≫ n := by
  rw [← cancel_epi a.hom, a.hom_inv_id_assoc, ← Category.assoc, h, Category.assoc,
    b.hom_inv_id, Category.comp_id]

variable (t : T ⟶ T₂)

theorem strictIso_natural :
    Q.map ((mc (li)).map ((mc (lw)).map (extension t I J).hom')) ≫ (strictIso J).hom =
      (strictIso I).hom ≫ coherentLimitMap t I J := by
  let x : towerPlus (L) I ⟶ towerPlus (L) J :=
    ObjectProperty.homMk ((mc (lw)).map (extension t I J).hom')
  have hx : Plus.Q.map x = towerValuePlusMap (L) t I J :=
    Plus.ι.map_injective (towerValuePlusMap_eq (L) t I J).symm
  have (q : ℤ) : Injective ((towerPlus (L) I).obj.X q) := towerComplex_injective (L) I q
  have (q : ℤ) : Injective ((towerPlus (L) J).obj.X q) := towerComplex_injective (L) J q
  unfold coherentLimitMap
  rw [← hx]
  exact towerLimitIso_naturality x

theorem modelIso_natural :
    coherentLimitMap t I J ≫ (modelIso J).inv =
      (modelIso I).inv ≫ Q.map ((mc (R)).map ((mc (U)).map (extension t I J).hom')) := by
  refine inverseSquare (modelIso I) (modelIso J) _ _ ?_
  have h := (NatIso.mapHomologicalComplex (modelExchange C V) (.up ℤ)).hom.naturality
    (extension t I J).hom'
  let e := (NatIso.mapHomologicalComplex (modelExchange C V) (.up ℤ)).hom
  let x := (extension t I J).hom'
  have r : Q.map (e.app I.cochainComplex) ≫ Q.map ((mc (li)).map ((mc (lw)).map x)) =
      Q.map ((mc (R)).map ((mc (U)).map x)) ≫ Q.map (e.app J.cochainComplex) :=
    (Q.map_comp _ _).symm.trans ((congrArg (fun z => Q.map z) h.symm).trans (Q.map_comp _ _))
  exact (Category.assoc (Q.map (e.app I.cochainComplex)) (strictIso I).hom _).trans
    ((congrArg (Q.map (e.app I.cochainComplex) ≫ ·) (strictIso_natural I J t).symm).trans
      ((reassoc_of% r) _))

theorem liftedUnit_natural :
    Q.map ((mc (U)).map (extension t I J).hom') ≫ (liftedUnit J).inv =
      (liftedUnit I).inv ≫ Q.map ((mc (U)).map ((single).map t)) := by
  refine inverseSquare (liftedUnit I) (liftedUnit J) _ _ ?_
  change Q.map ((mc (U)).map I.ι') ≫ _ = _ ≫ Q.map ((mc (U)).map J.ι')
  rw [← Q.map_comp, ← Q.map_comp, ← (mc (U)).map_comp, ← (mc (U)).map_comp,
    (extension t I J).ι'_comp_hom']

/-- Naturality in a map of whole towers, for arbitrary choices of resolutions. -/
theorem transpose_map (g : Z ⟶ coherentLimit I) :
    transpose J (g ≫ coherentLimitMap t I J) =
      transpose I g ≫ Q.map ((mc (U)).map ((single).map t)) := by
  unfold transpose
  let k : liftedComplex I ⟶ liftedComplex J := (mc (U)).map (extension t I J).hom'
  have a : coherentLimitMap t I J ≫ (modelIso J).inv =
      (modelIso I).inv ≫ Q.map ((mc (R)).map k) := modelIso_natural I J t
  have b : Q.map k ≫ (liftedUnit J).inv =
      (liftedUnit I).inv ≫ Q.map ((mc (U)).map ((single).map t)) := liftedUnit_natural I J t
  rw [Category.assoc, a, ← Category.assoc, adjointMap_post, Category.assoc, b, Category.assoc]

end Maps

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
