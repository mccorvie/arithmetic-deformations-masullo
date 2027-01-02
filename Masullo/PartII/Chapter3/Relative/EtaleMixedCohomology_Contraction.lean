module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCohomology_Lift
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Ideal.Operations

/-!
# Lifting contractions at odd degrees
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.Cohomology

open CategoryTheory Limits DerivedCategory PerfectTower
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 2000] HasDerivedCategory.standard

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

local notation "U(" σ ")" => ModuleCat.restrictScalars σ
local notation "E(" σ ")" => ModuleCat.extendScalars σ
local notation "adj(" σ ")" => ModuleCat.extendRestrictScalarsAdj σ
local notation "res(" σ ")" => Functor.mapDerivedCategory (ModuleCat.restrictScalars σ)
local notation "rc(" σ ")" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars σ) (ComplexShape.up ℤ)
local notation "ec(" σ ")" => Functor.mapHomologicalComplex (ModuleCat.extendScalars σ) (ComplexShape.up ℤ)
local notation "H(" R "," i ")" => DerivedCategory.homologyFunctor (ModuleCat R) i
local notation "fac(" σ ")" => Functor.mapDerivedCategoryFactors (ModuleCat.restrictScalars σ)

-- The reduction and splitting argument follows the private calculation in GaussManin.
section Reduction

variable (I : Ideal R)

private theorem lift_reduced_map {M L : ModuleCat.{u} R} [Projective M]
    (w : (E(Ideal.Quotient.mk I)).obj M ⟶ (E(Ideal.Quotient.mk I)).obj L) : ∃ t : M ⟶ L, (E(Ideal.Quotient.mk I)).map t = w := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{u} (Ideal.Quotient.mk I)
  have : Epi (adj.unit.app L) := unit_epi I L
  let t := Projective.factorThru (adj.homEquiv _ _ w) (adj.unit.app L)
  refine ⟨t, (adj.homEquiv _ _).injective ?_⟩
  rw [adj.homEquiv_unit]
  exact (adj.unit.naturality t).symm.trans (Projective.factorThru_comp _ _)

private theorem iso_of_reduced_id (hI : I ≤ Ring.jacobson R)
    {M : ModuleCat.{u} R} [Module.Finite R M] (t : M ⟶ M) (ht : (E(Ideal.Quotient.mk I)).map t = 𝟙 _) :
    IsIso t := by
  apply (ConcreteCategory.isIso_iff_bijective t).mpr
  apply OrzechProperty.bijective_of_surjective_endomorphism t.hom
  apply LinearMap.surjective_of_surjective_comp_mkQ _ I hI
  intro z
  obtain ⟨x, rfl⟩ := (I • (⊤ : Submodule R M)).mkQ_surjective z
  refine ⟨x, ?_⟩
  let e := TensorProduct.quotTensorEquivQuotSMul M I
  have h := congrArg (fun b : (E(Ideal.Quotient.mk I)).obj M ⟶ (E(Ideal.Quotient.mk I)).obj M =>
    e (b ((ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)).unit.app M x))) ht
  exact (TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I (t x)).symm.trans
    (h.trans (TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x))

end Reduction

section Splittings

variable (P : CochainComplex (ModuleCat.{u} R) ℤ)

-- Projectivity splits cycles modulo boundaries. Together with the given partial
-- inverse of the outgoing differential this splits the incoming differential.
private theorem split_step (i j : ℤ) (hij : i + 1 = j)
    [Projective (P.X j)] [Projective (P.homology j)]
    (t : P.X (j+1) ⟶ P.X j) (ht : P.d j (j+1) ≫ t ≫ P.d j (j+1) = P.d j (j+1)) :
    ∃ b : P.X j ⟶ P.X i, P.d i j ≫ b ≫ P.d i j = P.d i j ∧
      (IsZero (P.homology j) → P.d j (j+1) ≫ t + b ≫ P.d i j = 𝟙 _) := by
  let p := 𝟙 (P.X j) - P.d j (j+1) ≫ t
  have hp : p ≫ P.d j (j+1) = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, ht, sub_self]
  let r := P.liftCycles' p (j+1) rfl hp
  let s := Projective.factorThru (𝟙 _) (P.homologyπ j)
  let w := r - r ≫ P.homologyπ j ≫ s
  have hw : w ≫ P.homologyπ j = 0 := by
    simp only [w, s, Preadditive.sub_comp, Category.assoc, Projective.factorThru_comp,
      Category.comp_id, sub_self]
  let S := ShortComplex.mk (P.toCycles i j) (P.homologyπ j) (P.toCycles_comp_homologyπ i j)
  have hS : S.Exact :=
    S.exact_of_g_is_cokernel (P.homologyIsCokernel i j
      (ComplexShape.prev_eq' (c := ComplexShape.up ℤ) hij))
  let b := hS.liftFromProjective w hw
  have hb : b ≫ P.d i j = w ≫ P.iCycles j := by
    rw [← P.toCycles_i i j, ← Category.assoc, show b ≫ P.toCycles i j = w from
      hS.liftFromProjective_comp w hw]
  have hr : P.d i j ≫ r = P.toCycles i j := by
    apply (cancel_mono (P.iCycles j)).mp
    simp only [r, P.toCycles_i, Category.assoc, P.liftCycles_i, p, Preadditive.comp_sub,
      Category.comp_id, P.d_comp_d_assoc, zero_comp, sub_zero]
  refine ⟨b, ?_, fun h => ?_⟩
  · rw [hb, ← Category.assoc]
    simp only [w, Preadditive.comp_sub, hr, ← Category.assoc, P.toCycles_comp_homologyπ,
      zero_comp, sub_zero, P.toCycles_i]
  · rw [hb, show w = r by simp only [w,
        h.eq_of_tgt (P.homologyπ j) 0, zero_comp, comp_zero, sub_zero]]
    simp only [r, HomologicalComplex.liftCycles', P.liftCycles_i, p, add_sub_cancel]

private theorem split_differentials (m : ℤ) [P.IsStrictlyLE m]
    [∀ j, Projective (P.X j)] [∀ j, Projective (P.homology j)] (i : ℤ) :
    ∃ t : P.X (i+1) ⟶ P.X i, P.d i (i+1) ≫ t ≫ P.d i (i+1) = P.d i (i+1) := by
  suffices h : ∀ n : ℕ, ∀ j : ℤ, m - n ≤ j →
      ∃ t : P.X (j+1) ⟶ P.X j, P.d j (j+1) ≫ t ≫ P.d j (j+1) = P.d j (j+1) from
    h (m-i).toNat i (by omega)
  intro n
  induction n with
  | zero =>
    intro j hj
    exact ⟨0, (P.isZero_of_isStrictlyLE m (j+1) (by omega)).eq_of_tgt _ _⟩
  | succ n ih =>
    intro j hj
    obtain ⟨t, ht⟩ := ih (j+1) (by omega)
    obtain ⟨b, hb, -⟩ := split_step P j (j+1) rfl t ht
    exact ⟨b, hb⟩

-- The induced surjection on the image of d is injective by finiteness.
private theorem inverse_preserves_cycles {L M T : ModuleCat.{u} R} [Module.Finite R M]
    (d : M ⟶ T) (t : T ⟶ M) (e : M ⟶ M) [IsIso e] (he : e ≫ d = d ≫ t ≫ d)
    (k : L ⟶ M) (hk : k ≫ d = 0) : k ≫ inv e ≫ d = 0 := by
  let p := d.hom.rangeRestrict
  let a := p.comp (t.hom.comp (LinearMap.range d.hom).subtype)
  have ha (x : M) : a (p x) = p (e x) :=
    Subtype.ext (congrArg (fun g : M ⟶ T => g x) he.symm)
  have hs : Function.Surjective a := by
    intro z
    obtain ⟨x, rfl⟩ := LinearMap.surjective_rangeRestrict d.hom z
    refine ⟨p (inv e x), (ha _).trans ?_⟩
    exact congrArg p (congrArg (fun g : M ⟶ M => g x) (IsIso.inv_hom_id e))
  have : Module.Finite R (LinearMap.range d.hom) :=
    Module.Finite.of_surjective p (LinearMap.surjective_rangeRestrict d.hom)
  have hi := OrzechProperty.injective_of_surjective_endomorphism a hs
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h : p (inv e (k x)) = 0 := by
    apply hi
    rw [ha, map_zero]
    have h' : e (inv e (k x)) = k x :=
      congrArg (fun g : M ⟶ M => g (k x)) (IsIso.inv_hom_id e)
    rw [h']
    exact Subtype.ext (congrArg (fun g : L ⟶ T => g x) hk)
  exact congrArg Subtype.val h

-- Lift the two homotopy components at an odd degree. Their sum with the
-- differentials reduces to the identity, so Nakayama makes it invertible.
private theorem odd_contraction {L M T : ModuleCat.{u} R}
    [Module.Finite R M] [Projective M] [Projective T] (I : Ideal R)
    (hI : I ≤ Ring.jacobson R) (d : L ⟶ M) (g' : M ⟶ T) (h : d ≫ g' = 0)
    (t : (ModuleCat.extendScalars (Ideal.Quotient.mk I)).obj T ⟶
      (ModuleCat.extendScalars (Ideal.Quotient.mk I)).obj M)
    (b : (ModuleCat.extendScalars (Ideal.Quotient.mk I)).obj M ⟶
      (ModuleCat.extendScalars (Ideal.Quotient.mk I)).obj L)
    (he : (ModuleCat.extendScalars (Ideal.Quotient.mk I)).map g' ≫ t +
      b ≫ (ModuleCat.extendScalars (Ideal.Quotient.mk I)).map d = 𝟙 _) :
    (∃ v : M ⟶ L, d ≫ v ≫ d = d) ∧ (∃ v : T ⟶ M, g' ≫ v ≫ g' = g') := by
  obtain ⟨u, rfl⟩ := lift_reduced_map I t
  obtain ⟨v, rfl⟩ := lift_reduced_map I b
  let : (E(Ideal.Quotient.mk I)).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)).isLeftAdjoint
  let : (E(Ideal.Quotient.mk I)).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _
      (by change PreservesFiniteColimits _; infer_instance)
  let e := g' ≫ u + v ≫ d
  have : IsIso e := iso_of_reduced_id I hI e (by
    let F := ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk I)
    exact (F.map_add (f := g' ≫ u) (g := v ≫ d)).trans
      ((congrArg₂ (· + ·) (F.map_comp g' u) (F.map_comp v d)).trans he))
  have he' : e ≫ g' = g' ≫ u ≫ g' := by
    simp only [e, Preadditive.add_comp, Category.assoc, h, comp_zero, add_zero]
  have hd := inverse_preserves_cycles g' u e he' d h
  refine ⟨⟨inv e ≫ v, ?_⟩, ⟨u ≫ inv e, ?_⟩⟩
  · have hh : d ≫ inv e ≫ (g' ≫ u + v ≫ d) = d := by
      exact (congrArg (d ≫ ·) (IsIso.inv_hom_id e)).trans (Category.comp_id d)
    rw [Preadditive.comp_add, Preadditive.comp_add, ← Category.assoc (inv e) g',
      ← Category.assoc d, hd, zero_comp, zero_add] at hh
    rwa [Category.assoc]
  · have hh : (g' ≫ u + v ≫ d) ≫ inv e ≫ g' = g' := IsIso.hom_inv_id_assoc e g'
    rw [Preadditive.add_comp, Category.assoc, Category.assoc v, hd, comp_zero, add_zero] at hh
    rwa [Category.assoc]

end Splittings

variable (I : Ideal R)

/-- Paper: Complete Corollary II.3.5.2.4, p. 191. Projective reduced cohomology
in even degrees gives a partial inverse to every differential. -/
theorem split_of_even (P : CochainComplex (ModuleCat.{u} R) ℤ) (m : ℤ)
    [P.IsStrictlyLE m] [∀ j, Module.Finite R (P.X j)] [∀ j, Module.Projective R (P.X j)]
    (hI : I ≤ Ring.jacobson R) :
    let F := ModuleCat.extendScalars.{u} (Ideal.Quotient.mk I)
    let B := (F.mapHomologicalComplex (.up ℤ)).obj P
    (∀ j, Projective (B.homology j)) → (∀ j, Odd j → IsZero (B.homology j)) →
    ∀ j, ∃ v : P.X (j+1) ⟶ P.X j, P.d j (j+1) ≫ v ≫ P.d j (j+1) = P.d j (j+1) := by
  intro F B hH hZ j
  have : ∀ i, Projective (B.X i) := fun i =>
    (ModuleCat.extendRestrictScalarsAdj (Ideal.Quotient.mk I)).map_projective _ (inferInstanceAs
      (Projective (P.X i)))
  have : CochainComplex.IsStrictlyLE B m :=
    (CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi =>
      F.map_isZero (P.isZero_of_isStrictlyLE m i hi)
  have pair (i k : ℤ) (hik : i + 1 = k) (hk : Odd k) :
      (∃ v : P.X k ⟶ P.X i, P.d i k ≫ v ≫ P.d i k = P.d i k) ∧
      ∃ v : P.X (k+1) ⟶ P.X k, P.d k (k+1) ≫ v ≫ P.d k (k+1) = P.d k (k+1) := by
    obtain ⟨t, ht⟩ := split_differentials B m k
    obtain ⟨b, -, hb⟩ := split_step B i k hik t ht
    exact odd_contraction I hI (P.d i k) (P.d k (k+1)) (P.d_comp_d _ _ _)
      t b (hb (hZ k hk))
  by_cases hj : Odd j
  · exact (pair (j-1) j (sub_add_cancel _ _) hj).2
  · obtain ⟨k, hk⟩ := Int.not_odd_iff_even.mp hj
    exact (pair j (j+1) rfl ⟨k, by omega⟩).1

end Masullo.PartII.Chapter3.EtaleMixed.Cohomology
