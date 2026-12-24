module

public import Masullo.PartI.Chapter3.EtaleFrames.ShuffleOperadAdapter
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective

/-!
# The projective complexes of the Barratt–Eccles operad

For Complete I.1.6.4.3, p. 46. We use the right module convention, hence
the opposite of the group algebra. The homological grading is nonnegative,
or equivalently the corresponding cohomological grading is nonpositive.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory BarrattEccles Equiv HomologicalComplex MulOpposite

variable (R : CommRingCat.{0}) (r n : ℕ)
local notation "Γ" => (MonoidAlgebra R (Perm (Fin r)))ᵐᵒᵖ
local notation "C" => DGOperad.obj (EInfinity.BE R) r

/-- Right module structure in dg operad notation. -/
scoped instance BE_rightModule : Module Γ ((C).X n) := rightModule R r n

/-- The right regular action gives precisely the action of the dg operad. -/
theorem BE_groupRing_action (g : Perm (Fin r)) (x : (C).X n) :
    op (MonoidAlgebra.of R _ g) • x = ((BE R).action g).f n x := by
  rw [BE_action]
  exact groupRing_act R g x

/-- The orbit representatives are nondegenerate words starting at the identity. -/
theorem BE_free : Module.Free Γ ((C).X n) :=
  Module.Free.of_basis (groupRingBasis R r n)

/-- Degreewise projectivity over the right group ring, including arity zero. -/
theorem BE_projective : Module.Projective Γ ((C).X n) :=
  Module.Projective.of_basis (groupRingBasis R r n)

section

/-- Lift a complex along a compatible action on all its terms. -/
@[expose] def BE_groupComplex.overRing {S : Type} [Ring S] (X : ChainComplex (ModuleCat.{0} R) ℕ)
    [∀ i, Module S (X.X i)]
    (h : ∀ i j (a : S) (x : X.X i), X.d i j (a • x) = a • X.d i j x) :
    ChainComplex (ModuleCat.{0} S) ℕ where
  X i := ModuleCat.of S (X.X i)
  d i j := ModuleCat.ofHom {
    toFun := X.d i j
    map_add' := map_add _
    map_smul' := h i j }
  shape i j e := by
    ext v
    exact ConcreteCategory.congr_hom (X.shape i j e) v
  d_comp_d' i j k _ _ := by
    ext v
    exact ConcreteCategory.congr_hom (X.d_comp_d i j k) v

end

/-- The entire arity complex with the symmetric group retained in the coefficients. -/
@[expose] def BE_groupComplex : ChainComplex (ModuleCat.{0} Γ) ℕ :=
  BE_groupComplex.overRing R (S := Γ) (C) (fun _ j a v ↦ d_groupRing R a.unop v j)

/-- Paper: HinichRect Definition 2.4.3, p. 9. In cochain conventions each
arity is bounded above by zero, projective in every degree and K-projective. -/
theorem BE_sigmaCofibrant :
    let K : CochainComplex (ModuleCat.{0} Γ) ℤ := (BE_groupComplex R r).extend ComplexShape.embeddingDownNat
    K.IsStrictlyLE 0 ∧ (∀ i, Projective (K.X i)) ∧ K.IsKProjective := by
  have (i : ℕ) : Projective ((BE_groupComplex R r).X i) :=
    ModuleCat.projective_of_free (groupRingBasis R r i)
  exact ⟨inferInstance, fun i ↦ inferInstance, inferInstance⟩

end Masullo.Complete.EInfinity
