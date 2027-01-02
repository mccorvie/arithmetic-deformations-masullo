module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalCone

/-! Complete II.3.8.4.1, p. 211. Moving additive functors through both scalar and complex maps. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (G : C ⥤ D) [G.Additive] {m n a b : ℕ} {K L : CochainComplex C ℤ}
local notation "H" => G.mapHomologicalComplex (ComplexShape.up ℤ)

private theorem throughCone (s : K ⟶ K) (t : L ⟶ L) (x y : K ⟶ L)
    (w : s ≫ y = x ≫ t) (v : (H).map s ≫ (H).map y = (H).map x ≫ (H).map t) :
    mappingCone.map _ _ _ _ v ≫ (mappingCone.mapHomologicalComplexIso t G).inv =
      (mappingCone.mapHomologicalComplexIso s G).inv ≫ (H).map (mappingCone.map s t x y w) := by
  ext i
  dsimp [mappingCone.mapHomologicalComplexIso]
  rw [mappingCone.mapHomologicalComplexXIso_eq t G i (i + 1) rfl,
    mappingCone.mapHomologicalComplexXIso_eq s G i (i + 1) rfl,
    mappingCone.ext_from_iff _ (i + 1) i rfl]
  constructor <;> simp [mappingCone.map] <;> rw [← G.map_comp, ← G.map_comp] <;> congr 1 <;> simp

private theorem number (K : CochainComplex C ℤ) (m : ℕ) :
    m • 𝟙 ((H).obj K) = (H).map (m • 𝟙 K) := by
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]

private def scalarChange {A : CochainComplex D ℤ} {s : A ⟶ A} (hs : m • 𝟙 A = s) :
    (FiniteFixed.reduction m).obj A ≅ mappingCone s :=
  eqToIso (congrArg (fun f : A ⟶ A ↦ mappingCone f) hs)

private theorem scalarChange_naturality {A : CochainComplex D ℤ} {s t x y : A ⟶ A}
    (h : m * b = a * n) (hs : m • 𝟙 A = s) (ht : n • 𝟙 A = t)
    (hx : a • 𝟙 A = x) (hy : b • 𝟙 A = y) (w : s ≫ y = x ≫ t) :
    (coefficientMap h).app A ≫ (scalarChange ht).hom =
      (scalarChange hs).hom ≫ mappingCone.map s t x y w := by
  subst s t x y
  exact (comp_id ((coefficientMap h).app A)).trans (id_comp _).symm

private def move (K : CochainComplex C ℤ) (m : ℕ) :
    (FiniteFixed.reduction m).obj ((H).obj K) ≅ (H).obj ((FiniteFixed.reduction m).obj K) :=
  scalarChange (number G K m) ≪≫ (mappingCone.mapHomologicalComplexIso (m • 𝟙 K) G).symm

private theorem move_coefficients (K : CochainComplex C ℤ) (h : m * b = a * n) :
    (coefficientMap h).app ((H).obj K) ≫ (move G K n).hom =
      (move G K m).hom ≫ (H).map ((coefficientMap h).app K) := by
  have w : (m • 𝟙 K) ≫ (b • 𝟙 K) = (a • 𝟙 K) ≫ (n • 𝟙 K) := by
    rw [Preadditive.nsmul_comp, id_comp, ← mul_smul, h,
      Preadditive.nsmul_comp, id_comp, mul_smul]
  have v := congrArg (H).map w
  rw [Functor.map_comp, Functor.map_comp] at v
  rw [move, move, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
    ← assoc, scalarChange_naturality h (number G K m) (number G K n)
      (number G K a) (number G K b) v, assoc, throughCone G _ _ _ _ w v, assoc]
  rfl

private theorem scalar_natural {A B : CochainComplex D ℤ} (f : A ⟶ B)
    {s : A ⟶ A} {t : B ⟶ B} (hs : m • 𝟙 A = s) (ht : m • 𝟙 B = t)
    (w : s ≫ f = f ≫ t) :
    (FiniteFixed.reduction m).map f ≫ (scalarChange ht).hom =
      (scalarChange hs).hom ≫ mappingCone.map s t f f w := by
  subst s t
  exact (comp_id ((FiniteFixed.reduction m).map f)).trans (id_comp _).symm

private theorem move_map (f : K ⟶ L) (m : ℕ) :
    (FiniteFixed.reduction m).map ((H).map f) ≫ (move G L m).hom =
      (move G K m).hom ≫ (H).map ((FiniteFixed.reduction m).map f) := by
  have w : (m • 𝟙 K) ≫ f = f ≫ (m • 𝟙 L) := by simp
  have v := congrArg (H).map w
  rw [Functor.map_comp, Functor.map_comp] at v
  rw [move, move, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
    ← assoc, scalar_natural _ (number G K m) (number G L m) v, assoc,
    throughCone G _ _ _ _ w v, assoc]
  rfl

/-- Reduce after lifting the complex, or lift the scalar cone. -/
def scalarIso (K : CochainComplex C ℤ) (m : ℕ) :
    (FiniteFixed.derivedReduction m).obj (Q.obj ((H).obj K)) ≅
      Q.obj ((H).obj ((FiniteFixed.reduction m).obj K)) :=
  (derivedReductionIso m).app _ ≪≫ Q.mapIso (move G K m)

theorem scalar_coefficients (K : CochainComplex C ℤ) (h : m * b = a * n) :
    (derivedCoefficientMap h).app (Q.obj ((H).obj K)) ≫ (scalarIso G K n).hom =
      (scalarIso G K m).hom ≫ Q.map ((H).map ((coefficientMap h).app K)) := by
  rw [scalarIso, scalarIso, Iso.trans_hom, Iso.trans_hom, ← assoc, derivedCoefficientMap_app,
    assoc, assoc, Functor.mapIso_hom, Functor.mapIso_hom, ← Q.map_comp, ← Q.map_comp,
    move_coefficients]

theorem scalar_map (f : K ⟶ L) (m : ℕ) :
    (FiniteFixed.derivedReduction m).map (Q.map ((H).map f)) ≫ (scalarIso G L m).hom =
      (scalarIso G K m).hom ≫ Q.map ((H).map ((FiniteFixed.reduction m).map f)) := by
  have h := (derivedReductionIso m).hom.naturality ((H).map f)
  dsimp only [Functor.comp_map] at h
  erw [scalarIso, scalarIso, Iso.trans_hom, Iso.trans_hom, ← assoc, h,
    assoc, assoc, Functor.mapIso_hom, Functor.mapIso_hom, ← Q.map_comp, ← Q.map_comp, move_map]
  rfl
end

/-- Compute the scalar comparison against any cone isomorphism with
the two standard projections. -/
theorem scalarIso_eq {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (G : C ⥤ D) [G.Additive] (K : CochainComplex C ℤ) (m : ℕ)
    (i : (G.mapHomologicalComplex (.up ℤ)).obj (mappingCone (m • 𝟙 K)) ≅
      mappingCone (m • 𝟙 ((G.mapHomologicalComplex (.up ℤ)).obj K)))
    (h₁ : ∀ n, i.hom.f n ≫ (mappingCone.fst (m • 𝟙 _)).val.v n (n + 1) rfl =
      G.map ((mappingCone.fst (m • 𝟙 K)).val.v n (n + 1) rfl))
    (h₂ : ∀ n, i.hom.f n ≫ (mappingCone.snd (m • 𝟙 _)).v n n (add_zero n) =
      G.map ((mappingCone.snd (m • 𝟙 K)).v n n (add_zero n))) :
    (scalarIso G K m).hom = (derivedReductionIso m).hom.app _ ≫ Q.map i.inv := by
  have aux {s : (G.mapHomologicalComplex (.up ℤ)).obj K ⟶
      (G.mapHomologicalComplex (.up ℤ)).obj K}
      (hs : m • 𝟙 _ = s) :
      (scalarChange hs).inv = mappingCone.map s (m • 𝟙 _) (𝟙 _) (𝟙 _)
        (by rw [← hs, comp_id, id_comp]) := by
    subst s
    exact (mappingCone.map_id _).symm
  have e : (move G K m).inv = i.hom := by
    dsimp only [move, Iso.trans_inv, Iso.symm_inv]
    rw [aux]
    ext n
    apply (mappingCone.ext_to_iff _ n (n+1) rfl _ _).mpr
    rw [h₁, h₂]
    simp [mappingCone.mapHomologicalComplexIso,
      mappingCone.mapHomologicalComplexXIso_eq _ G n (n+1) rfl, mappingCone.map]
  have w : (move G K m).hom = i.inv := by
    rw [← cancel_epi (move G K m).inv, Iso.inv_hom_id, e, Iso.hom_inv_id]
  exact congrArg (_ ≫ ·) (congrArg Q.map w)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
