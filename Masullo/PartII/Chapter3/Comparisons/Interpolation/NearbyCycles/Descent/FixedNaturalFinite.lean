module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalScalar
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed

/-! Complete II.3.8.4.1, p. 211. The actual affine complexes and their scalar transitions. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


variable {K L : CochainComplex AddCommGrpCat.{u} ℤ} (φ : K ⟶ K) (ψ : L ⟶ L)
    {m n a b : ℕ}
local notation "red" => FiniteFixed.derivedReduction

/-- Both scalars act on the original two-term resolution inside the fibre. -/
@[expose] def finiteCoefficient (h : m * b = a * n) :
    finiteFixedPoints K φ m ⟶ finiteFixedPoints K φ n :=
  fibreMap _ _ _ ((coefficientMap h).naturality φ)

private theorem cone_congr {A : CochainComplex AddCommGrpCat.{u} ℤ}
    {x y z w : A ⟶ A} {s t : A ⟶ A} (e : s ≫ y = x ≫ t) (d : s ≫ w = z ≫ t)
    (hx : x = z) (hy : y = w) :
    mappingCone.map s t x y e = mappingCone.map s t z w d := by
  subst z w
  rfl

theorem fibre_coefficients (h : m * b = a * n) :
    finiteCoefficient φ h ≫ (fibreIso φ n).hom =
      (fibreIso φ m).hom ≫ (coefficientMap h).app (mappingCocone (𝟙 _ - φ)) := by
  have e : (m • 𝟙 K) ≫ (b • 𝟙 K) = (a • 𝟙 K) ≫ (n • 𝟙 K) := by
    rw [Preadditive.nsmul_comp, id_comp, ← mul_smul, h,
      Preadditive.nsmul_comp, id_comp, mul_smul]
  refine (fibreIso_naturality φ φ m n _ _ e (by simp) (by simp)).trans ?_
  apply congrArg ((fibreIso φ m).hom ≫ ·)
  dsimp only [coefficientMap]
  apply cone_congr
  · exact fibreMap_nsmul φ a
  · exact fibreMap_nsmul φ b

theorem finite_step (p r : ℕ) :
    finiteCoefficient φ (adjacent_powers p r) = (powers φ p).projection r := by
  apply (cancel_mono (fibreIso φ (p ^ r)).hom).mp
  refine (fibre_coefficients φ _).trans (Eq.trans ?_
    (fixedTriangle_projection φ (p ^ 1) (p ^ r) (p ^ (r+1)) (by rw [pow_one, pow_succ'])).symm)
  apply congrArg ((fibreIso φ _).hom ≫ ·)
  dsimp only [coefficientMap, coefficientTriangle, Pretriangulated.Triangle.mk_mor₂]
  apply cone_congr
  · rw [pow_one]
  · exact one_smul _ _

/-- The scalar cone on integral fixed points identifies with the lifted
finite fixed points, with the order of the two cones exchanged. -/
@[expose] def finiteIso (m : ℕ) :
    (red m).obj (FiniteFixed.lift.{u}.obj (mappingCocone (𝟙 _ - φ))) ≅
      FiniteFixed.lift.{u}.obj (finiteFixedPoints K φ m) :=
  scalarIso AddCommGrpCat.uliftFunctor.{u+1,u} _ m ≪≫
    FiniteFixed.lift.mapIso (fibreIso φ m).symm

private theorem paste {C : Type*} [Category* C] {A B X Y Z W : C}
    {f : A ⟶ B} {g : X ⟶ Y} {k : Z ⟶ W} {x : A ⟶ X} {y : B ⟶ Y}
    (i : Z ≅ X) (j : W ≅ Y) (h : f ≫ y = x ≫ g) (e : k ≫ j.hom = i.hom ≫ g) :
    f ≫ y ≫ j.inv = (x ≫ i.inv) ≫ k := by
  rw [← assoc, h, assoc, assoc, ← cancel_mono j.hom]
  simp only [assoc, Iso.inv_hom_id, comp_id, e, Iso.inv_hom_id_assoc]

theorem finite_coefficients (h : m * b = a * n) :
    (derivedCoefficientMap h).app (FiniteFixed.lift.{u}.obj (mappingCocone (𝟙 _ - φ))) ≫
      (finiteIso φ n).hom =
    (finiteIso φ m).hom ≫ FiniteFixed.lift.map (finiteCoefficient φ h) := by
  have t := congrArg FiniteFixed.lift.{u}.map (fibre_coefficients φ h)
  erw [Functor.map_comp, Functor.map_comp] at t
  exact paste (FiniteFixed.lift.mapIso (fibreIso φ m)) (FiniteFixed.lift.mapIso (fibreIso φ n))
    (scalar_coefficients AddCommGrpCat.uliftFunctor.{u+1,u} _ h) t

theorem finite_natural (f : K ⟶ L) (hf : φ ≫ f = f ≫ ψ) (m : ℕ) :
    (red m).map (FiniteFixed.lift.map (fibreMap _ _ _ hf)) ≫ (finiteIso ψ m).hom =
      (finiteIso φ m).hom ≫ FiniteFixed.lift.map (fixedMap φ ψ m f hf) := by
  have t := congrArg FiniteFixed.lift.{u}.map (fixedMap_naturality φ ψ m f hf)
  erw [Functor.map_comp, Functor.map_comp] at t
  exact paste (FiniteFixed.lift.mapIso (fibreIso φ m)) (FiniteFixed.lift.mapIso (fibreIso ψ m))
    (scalar_map AddCommGrpCat.uliftFunctor.{u+1,u} _ m) t

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
