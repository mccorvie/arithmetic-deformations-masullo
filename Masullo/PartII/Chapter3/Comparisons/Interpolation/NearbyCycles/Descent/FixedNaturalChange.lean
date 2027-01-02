module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalMaps
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalLift

/-! Complete II.3.8.4.1, p. 211. Squares for changes of simplices and of strict lifts. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


open FixedRecovery Generic AlgebraicTopology LiftConstants
attribute [local instance] AffineCris.cochainSigns ResidueFibre.enough

section
variable {K L U : CochainComplex AddCommGrpCat.{u+1} ℕ}
    {a : K ⟶ K} {b : L ⟶ L} {c : U ⟶ U}

theorem induced_comp {x : K ⟶ L} {y : L ⟶ U} {z : K ⟶ U}
    (hx : a ≫ x = x ≫ b) (hy : b ≫ y = y ≫ c) (hz : a ≫ z = z ≫ c) (h : x ≫ y = z) :
    induced hx ≫ induced hy = induced hz := by
  subst z
  unfold induced
  erw [← Q.map_comp, ← fibreMap_comp]
  simp only [← extendMap_comp]
  rfl
end

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}

local notation "J" => testTopology p R
local notation "M" => FixedRecovery.coefficients p R e

local notation "G" => ResidueFibre.sections p R
local notation "φ" => operator p R e
local notation "Δ" => ResidueFibre.sheafSequence p R e

local notation "𝒫" => ObjectProperty.FullSubcategory (Reflection.tests p R)
variable (W Z : Model p R e)
    (S : SimplexCategory ⥤ (Reflection.tests p R).FullSubcategoryᵒᵖᵒᵖ)

local notation "A" => CategoryTheory.Functor.map (CategoryTheory.Functor.mapHomologicalComplex
  G (ComplexShape.up ℕ)) W.v.hom
local notation "A₂" => CategoryTheory.Functor.map (CategoryTheory.Functor.mapHomologicalComplex
  G (ComplexShape.up ℕ)) Z.v.hom

section
variable (x : W.I.cocomplex ⟶ Z.I.cocomplex)
local notation "Y" => CategoryTheory.Functor.map (CategoryTheory.Functor.mapHomologicalComplex
  G (ComplexShape.up ℕ)) x

private theorem realization_natural (hx : W.I.ι ≫ x = Z.I.ι)
    (h : W.v.hom ≫ x = x ≫ Z.v.hom) (k : (A) ≫ (Y) = (Y) ≫ (A₂)) :
    (realization W).inv ≫ induced k = (realization Z).inv := by
  rw [Iso.inv_comp_eq]
  rw [Iso.eq_comp_inv]
  unfold realization
  refine compute_natural G W.v (Δ).f Z.v x (Δ).zero ?_ hx h ?_

/-- Both integral legs commute with a refinement of the resolution. -/
theorem refine_square (hx : W.I.ι ≫ x = Z.I.ι)
    (h : W.v.hom ≫ x = x ≫ Z.v.hom) :
    ∃ y, left W S ≫ y = left Z S ∧ right W S ≫ y = right Z S := by
  let t := ((sheafToPresheaf J _).mapHomologicalComplex _).map x
  let u := restrictMap S t
  have h₁ : (A) ≫ (Y) = (Y) ≫ (A₂) := by rw [← Functor.map_comp, h, Functor.map_comp]
  have ht : restrictMap S (lifted J M W.I W.v.hom) ≫ u =
      u ≫ restrictMap S (lifted J M Z.I Z.v.hom) := by
    have z := congrArg (fun b ↦ restrictMap S (((sheafToPresheaf J _).mapHomologicalComplex _).map b)) h
    exact z
  have h₂ : ((totalCochains AddCommGrpCat.{u+1}).map (restrictMap S (lifted J M W.I W.v.hom))) ≫ (totalCochains _).map u = (totalCochains _).map u ≫
      (totalCochains _).map (restrictMap S (lifted J M Z.I Z.v.hom)) := by
    erw [← Functor.map_comp, ht, Functor.map_comp]
    rfl
  refine ⟨induced h₂, induced_comp _ _ _ ?_, ?_⟩
  · have h₀ : FixedRecovery.unit J M W.I ≫ t = FixedRecovery.unit J M Z.I := by
      apply from_single_hom_ext
      erw [comp_f, unit_zero, unit_zero, assoc]
      exact congrArg (fun f ↦ (sheafificationAdjunction J _).unit.app M ≫ (f.f 0).hom) hx
    have a := edge_square J M W.I Z.I (S := S) (T := S) (𝟙 _) u fun i ↦ by
      erw [NatTrans.id_app, id_comp, ← h₀]
      rfl
    rw [CategoryTheory.Functor.map_id, id_comp] at a
    exact a.symm
  · have hr := totalAugmentation_naturality (families S W.I.cocomplex)
      (families S Z.I.cocomplex) (Y) u (by
        apply NatTrans.ext
        funext a
        apply HomologicalComplex.hom_ext
        intro n
        exact (limMap_π (x.f n).hom (S.obj a)).symm)
    unfold right
    erw [assoc, induced_square (family_comm W S) h₁ h₂ (family_comm Z S) hr, ← assoc,
      realization_natural W Z x hx h h₁]
    rfl
end

section
variable {S} {U : SimplexCategory ⥤ (Reflection.tests p R).FullSubcategoryᵒᵖᵒᵖ} (f : S ⟶ U)

theorem restriction_comm :
    ((alternatingCofaceMapComplex AddCommGrpCat.{u+1}).map (CategoryTheory.Functor.whiskerLeft S φ)) ≫ (alternatingCofaceMapComplex _).map (Functor.whiskerRight f M) =
      (alternatingCofaceMapComplex _).map (Functor.whiskerRight f M) ≫
        (alternatingCofaceMapComplex _).map (Functor.whiskerLeft U φ) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (NatTrans.ext (funext fun i ↦ ((operator p R e).naturality (f.app i)).symm))

/-- The integral action of a change of perfected simplices on the completed fibre. -/
@[expose] def restrict (e : T) := induced (restriction_comm (e := e) f)

/-- The left leg is natural, while the right leg always restricts the same families. -/
theorem change_square :
    ∃ y, left W S ≫ y = restrict f e ≫ left W U ∧ right W S ≫ y = right W U := by
  let t := Functor.whiskerRight f (underlying J M W.I).asFunctor
  have h : restrictMap S (lifted J M W.I W.v.hom) ≫ t =
      t ≫ restrictMap U (lifted J M W.I W.v.hom) :=
    NatTrans.ext (funext fun i ↦
      ((complexOfFunctorsToFunctorToComplex.map (lifted J M W.I W.v.hom)).naturality (f.app i)).symm)
  have k : ((totalCochains AddCommGrpCat.{u+1}).map (restrictMap S (lifted J M W.I W.v.hom))) ≫ (totalCochains _).map t =
      (totalCochains _).map t ≫ (totalCochains _).map (restrictMap U (lifted J M W.I W.v.hom)) := by
    rw [← Functor.map_comp, h, Functor.map_comp]
  refine ⟨induced k, induced_square _ _ _ _ ?_, ?_⟩
  · exact (edge_square J M W.I W.I (Functor.whiskerRight f M) t
      (fun i ↦ ((FixedRecovery.unit J M W.I).f 0).naturality (f.app i))).symm
  · unfold right
    rw [assoc]
    congr 1
    apply induced_comp
    have hr := totalAugmentation_naturality (families S W.I.cocomplex)
      (families U W.I.cocomplex) (𝟙 _) t (by
        erw [CategoryTheory.Functor.map_id, id_comp]
        apply NatTrans.ext
        funext a
        apply HomologicalComplex.hom_ext
        intro n
        exact limit.w (W.I.cocomplex.X n).obj (f.app a))
    exact hr.trans (id_comp _)
end

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
