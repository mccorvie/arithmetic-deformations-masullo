module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalEdge
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalCone
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltMarkedAcyclic

/-! Complete II.3.8.4.1, p. 211. The two specified maps to total cochains. -/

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
variable {K L U V : CochainComplex AddCommGrpCat.{u+1} ℕ}
    {a : K ⟶ K} {b : L ⟶ L} {c : U ⟶ U} {d : V ⟶ V}
local notation "E" => ComplexShape.embeddingUpNat

/-- A strict square induces an integral derived map of fibres. -/
@[expose] def induced {x : K ⟶ L} (h : a ≫ x = x ≫ b) :
    FixedRecovery.fixed a ⟶ FixedRecovery.fixed b :=
  Q.map (fibreMap (extendMap a E) (extendMap b E) (extendMap x E) (by
    rw [← extendMap_comp, h, extendMap_comp]))

theorem induced_square {x : K ⟶ L} {y : K ⟶ U} {z : L ⟶ V} {t : U ⟶ V}
    (hx : a ≫ x = x ≫ b) (hy : a ≫ y = y ≫ c)
    (hz : b ≫ z = z ≫ d) (ht : c ≫ t = t ≫ d) (h : x ≫ z = y ≫ t) :
    induced hx ≫ induced hz = induced hy ≫ induced ht := by
  unfold induced
  erw [← Q.map_comp, ← Q.map_comp, ← fibreMap_comp, ← fibreMap_comp]
  simp only [← extendMap_comp, h]
  rfl

theorem induced_iso {x : K ⟶ L} (h : a ≫ x = x ≫ b) (hx : QuasiIso x) :
    IsIso (induced h) :=
  (isIso_Q_map_iff_quasiIso _ _).mpr
    (BaseOpen.quasiIso_cocone _ _ (extendMap x E) (sub_comm _ _ _ (by
      rw [← extendMap_comp, h, extendMap_comp])) ((quasiIso_extendMap_iff x E).mpr hx))

theorem induced_mod {x : K ⟶ L} (h : a ≫ x = x ≫ b) (m : ℕ)
    (hx : QuasiIso ((ArcResolution.modCoefficients m).map x)) :
    IsIso ((FiniteFixed.derivedReduction m).map (induced h)) := by
  have he : extendMap a E ≫ extendMap x E = extendMap x E ≫ extendMap b E := by
    rw [← extendMap_comp, h, extendMap_comp]
  refine (isIso_derivedReduction_map_iff _ _).mpr ((quasiIso_fixedMap_iff _ _ _ he m).mp ?_)
  let r := FiniteFixed.reduction (C := AddCommGrpCat.{u+1}) m
  have hr : r.map (extendMap a E) ≫ r.map (extendMap x E) =
      r.map (extendMap x E) ≫ r.map (extendMap b E) := by
    rw [← r.map_comp, he, r.map_comp]
  exact BaseOpen.quasiIso_cocone _ _ _ (sub_comm _ _ _ hr) hx
end

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}

/-- The completed Frobenius as a presheaf map. -/
@[expose] def operator (p : Nat.Primes) [Fact p.val.Prime] [DeltaRing p.val T]
    (R : CommAlgCat.{u} (T ⧸ H)) (e : T) :
    FixedRecovery.coefficients p R e ⟶ FixedRecovery.coefficients p R e :=
  Functor.whiskerRight (testAction p R e) (groups p.val)

local notation "J" => testTopology p R
local notation "M" => FixedRecovery.coefficients p R e

local notation "G" => ResidueFibre.sections p R
local notation "φ" => operator p R e
local notation "Δ" => ResidueFibre.sheafSequence p R e


/-- The two choices in the integral construction. -/
structure Model (p : Nat.Primes) [Fact p.val.Prime] [DeltaRing p.val T]
    (R : CommAlgCat.{u} (T ⧸ H)) (e : T) where
  I : InjectiveResolution ((presheafToSheaf (testTopology p R) _).obj
    (FixedRecovery.coefficients p R e))
  v : InjectiveResolution.Hom I I ((presheafToSheaf (testTopology p R) _).map
    (operator p R e))

variable (W : Model p R e)
local notation "A" => CategoryTheory.Functor.map (CategoryTheory.Functor.mapHomologicalComplex
  G (ComplexShape.up ℕ)) W.v.hom
local notation "𝒫" => ObjectProperty.FullSubcategory (Reflection.tests p R)

/-- The actual resolution model for derived sections of the sheaf fibre. -/
@[expose] def realization :
    FixedRecovery.fixed (A) ≅ ResidueFibre.fixed p R e :=
  compute G W.v (d := (Δ).g) (Δ).f (Δ).zero (by
    change (presheafToSheaf J AddCommGrpCat.{u+1}).map (𝟙 M - φ) = 𝟙 _ - (presheafToSheaf J AddCommGrpCat.{u+1}).map φ
    erw [Functor.map_sub, CategoryTheory.Functor.map_id])

variable (S : SimplexCategory ⥤ (Reflection.tests p R).FullSubcategoryᵒᵖᵒᵖ)
theorem edge_comm : ((alternatingCofaceMapComplex AddCommGrpCat.{u+1}).map (CategoryTheory.Functor.whiskerLeft S φ)) ≫ edge J M W.I S = edge J M W.I S ≫ ((totalCochains AddCommGrpCat.{u+1}).map (restrictMap S (lifted J M W.I W.v.hom))) := by
  refine edge_square J M W.I W.I (S := S) (T := S) (Functor.whiskerLeft S φ)
    (restrictMap S (lifted J M W.I W.v.hom)) ?_
  intro a
  have h := congrArg (fun f ↦ f.f 0) (unit_natural J M W.I φ W.v)
  erw [comp_f, comp_f, single₀_map_f_zero] at h
  exact NatTrans.congr_app h (S.obj a)

/-- The map from the Laurent fibre before reduction. -/
@[expose] def left : FixedRecovery.fixed ((alternatingCofaceMapComplex AddCommGrpCat.{u+1}).map (CategoryTheory.Functor.whiskerLeft S φ)) ⟶ FixedRecovery.fixed ((totalCochains AddCommGrpCat.{u+1}).map (restrictMap S (lifted J M W.I W.v.hom))) :=
  induced (edge_comm W S)

/-- Compatible families restrict along any diagram of perfect marked tests. -/
@[expose] def families (K : CochainComplex (Sheaf J AddCommGrpCat.{u+1}) ℕ) :
    (Functor.const SimplexCategory).obj (((G).mapHomologicalComplex (.up ℕ)).obj K) ⟶
      S ⋙ (((sheafToPresheaf J AddCommGrpCat.{u+1}).mapHomologicalComplex _).obj K).asFunctor where
  app a :=
    { f := fun i ↦ limit.π (K.X i).obj (S.obj a)
      comm' := fun _ _ _ ↦ (limMap_π (K.d _ _).hom _).symm }
  naturality a b θ := by
    erw [Functor.const_obj_map, Category.id_comp]
    apply HomologicalComplex.hom_ext
    intro i
    exact (limit.w (K.X i).obj (S.map θ)).symm

theorem family_comm :
    (A) ≫ totalAugmentation (families S W.I.cocomplex) =
      totalAugmentation (families S W.I.cocomplex) ≫ ((totalCochains AddCommGrpCat.{u+1}).map (restrictMap S (lifted J M W.I W.v.hom))) := by
  symm
  refine totalAugmentation_naturality _ _ _ _ ?_
  apply NatTrans.ext
  funext a
  apply HomologicalComplex.hom_ext
  intro n
  exact (limMap_π (W.v.hom.f n).hom (S.obj a)).symm

/-- The map from marked sections to the same integral total fibre. -/
@[expose] def right : ResidueFibre.fixed p R e ⟶ FixedRecovery.fixed ((totalCochains AddCommGrpCat.{u+1}).map (restrictMap S (lifted J M W.I W.v.hom))) :=
  (realization W).inv ≫ induced (family_comm W S)

theorem right_iso (he : H = Ideal.span {e}) (D : RelativeCech p R) :
    IsIso (right W (simplices he D)) :=
  by
    have := induced_iso (family_comm W (simplices he D)) (descent he D W.I.cocomplex)
    unfold right
    exact IsIso.comp_isIso' (realization W).isIso_inv this

section
variable (P : Prism p.val T) {B₀ : CommAlgCat.{u} (T ⧸ P.ideal)}
    (W₀ : Model p B₀ e)

/-- Evaluation works on every diagram, including one restricted from another base. -/
theorem left_iso (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (U : SimplexCategory ⥤ (Reflection.tests p B₀).FullSubcategoryᵒᵖᵒᵖ) :
    IsIso ((FiniteFixed.derivedReduction p.val).map (left W₀ U)) :=
  induced_mod (edge_comm W₀ U) _ (edge_mod _ _ _ _ _ p.property.ne_zero fun a ↦
    FixedResidue.site _ W₀.I U a (reduce_groups p B₀ e) (TiltSpread.ordinary P he hp)
      (TiltCochain.marked_acyclic P he hp (U.obj a)))
end

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
