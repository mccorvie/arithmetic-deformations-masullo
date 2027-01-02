module

public import StacksFrontier.AlgebraicGeometry.Variety.Curve.AffineOrProjective
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricFieldChange.NoetherNormalization
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkEquivalence.FieldFiber

/-!
# A finite function on a punctured curve

Nonempty proper opens in an integral curve are affine. Apply relative
Noether normalization over the unique point of the ground field.
-/

public section
noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Masullo.PlaneMap

local notation "pt(" k ")" => Spec (CommRingCat.of k)
local notation "line(" k ")" => 𝔸(ULift (Fin 1); pt(k))

variable {k : Type u} [Field k] {U X : Scheme.{u}}

/-- A nonempty open in the curve is again a curve. -/
theorem open_curve (p : X ⟶ pt(k)) [IsCurve k p] (j : U ⟶ X)
    [IsOpenImmersion j] [Nonempty U] : IsCurve k (j ≫ p) := by
  have : IsIntegral X := IsCurve.toIsVariety.toIsIntegral (k := k) (f := p)
  have : IsIntegral U := isIntegral_of_isOpenImmersion j
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := ⟨⟩
  apply (isCurve_iff k _).mpr
  refine ⟨IsVariety.mk, ?_⟩
  rw [← IsCurve.topologicalKrullDim_eq_one p,
    topologicalKrullDim_eq_of_isOpen k X p (Set.range j) j.isOpenEmbedding.isOpen_range
      (Set.range_nonempty _)]
  exact IsHomeomorph.topologicalKrullDim_eq _
    j.isOpenEmbedding.toIsEmbedding.toHomeomorph.isHomeomorph

/-- A proper nonempty open subset of a curve is affine. -/
theorem affine_curve (p : X ⟶ pt(k)) [IsCurve k p] (j : U ⟶ X)
    [IsOpenImmersion j] [Nonempty U] (hj : ¬ Function.Surjective j) : IsAffine U := by
  have := open_curve p j
  refine (isAffine_or_isProjectiveMorphism k (j ≫ p)).resolve_right ?_
  intro hp
  have : IsProper (j ≫ p) := isProper_of_isProjectiveMorphism _ hp
  have : IsProper j := IsProper.of_comp j p
  have : IsIntegral X := IsCurve.toIsVariety.toIsIntegral (k := k) (f := p)
  have h := j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  apply hj
  intro x
  change x ∈ Set.range j
  rw [← j.isClosedMap.isClosed_range.closure_eq]
  exact h x

private theorem fibre_iso (g : U ⟶ pt(k)) (s : pt(k)) : IsIso (g.fiberι s) := by
  have := isIso_fromSpecResidueField_of_field k s
  exact inferInstanceAs (IsIso (pullback.fst g (pt(k).fromSpecResidueField s)))

/-- Obtain the finite morphism over the field in the standard affine coordinates. -/
theorem normalize (g : U ⟶ pt(k)) [IsCurve k g] [IsAffine U] :
    ∃ a : U ⟶ line(k), a ≫ line(k) ↘ pt(k) = g ∧ IsFinite a := by
  let s : pt(k) := IsLocalRing.closedPoint k
  have := fibre_iso g s
  have := fibre_iso (line(k) ↘ pt(k)) s
  have hd : topologicalKrullDim (g.fiber s) = (1 : ℕ) := by
    rw [Nat.cast_one, ← IsCurve.topologicalKrullDim_eq_one g]
    exact IsHomeomorph.topologicalKrullDim_eq _
      (Scheme.homeoOfIso (asIso (g.fiberι s))).isHomeomorph
  obtain ⟨a, e, b, hb, -, _⟩ := exists_factorization_finite_fiber g s 1 hd
  refine ⟨a, e, ?_⟩
  have he : a = inv (g.fiberι s) ≫ b ≫ (line(k) ↘ pt(k)).fiberι s := by
    rw [hb, IsIso.inv_hom_id_assoc]
  rw [he]
  infer_instance

/-- A finite morphism out of a curve cannot be constant. -/
theorem nonconstant (g : U ⟶ pt(k)) [IsCurve k g] {Y : Scheme.{u}} (a : U ⟶ Y)
    [IsFinite a] : ¬ ∃ y : Y, ∀ x : U, a.base x = y := by
  rintro ⟨y, hy⟩
  have hu : a ⁻¹' {y} = Set.univ := Set.eq_univ_of_forall hy
  have : DiscreteTopology U :=
    isDiscrete_univ_iff.mp (hu ▸ a.isDiscrete_preimage_singleton y)
  have hd := topologicalKrullDim_zero_of_discreteTopology U
  rw [IsCurve.topologicalKrullDim_eq_one g] at hd
  exact absurd hd (by decide)

end Masullo.PlaneMap
