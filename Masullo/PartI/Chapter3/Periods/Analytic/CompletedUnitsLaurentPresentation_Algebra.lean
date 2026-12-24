module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerExtension
public import Masullo.Foundations.PrismaticSite.QCrystallinePresentation
import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation_Algebra_Imports

/-!
# Presenting a completed chart by all the chosen units

Paper: Complete I.3.5.3.1, p. 102 and BS Theorem 17.2, pp. 117–118.
The ordinary presentation uses the integral generators, allowing repetitions after
completion. The Laurent presentation uses the actual completed units. We compare
the augmentations by substitution of the integral variables in the Laurent list.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory MvPolynomial EnlargedKummer TauCeti TauCeti.QCrys
open scoped TensorProduct Simplicial

variable {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p)
  {R : smoothZ.FullSubcategory} (F : VerySmallFrame R.obj)

local notation "S" => b.V ⊗[ℤ] R.obj
local notation "M" => AdicCompletion (Ideal.span {(p.val : S)}) S
local notation "I(" A ")" => Ideal.span {(p.val : A)}

/-- The finite polynomial surjection before completion uses every generator
of the integral frame, including the ones outside the étale coordinates. -/
@[expose] def framePolynomial : QPresentation b R where
  n := F.units.card
  π := aeval fun i => (1 : b.V) ⊗ₜ[ℤ] (F.units.equivFin.symm i).val.val
  onto := by
    rw [← AlgHom.range_eq_top, aeval_range]
    apply top_unique
    refine (F.scalar_generate b.V).ge.trans (Algebra.adjoin_mono ?_)
    rintro _ ⟨_, ⟨u,hu,rfl⟩,rfl⟩
    exact ⟨F.units.equivFin ⟨u,hu⟩, by simp only [Equiv.symm_apply_apply]⟩

theorem framePolynomial_coord (i : Fin F.units.card) :
    (framePolynomial b F).coord b R i = integralInput b R (F.units.equivFin.symm i).val.val := by
  unfold QPresentation.coord framePolynomial
  rw [aeval_X]
  rfl

variable (s t : Set.Ici (F.completedUnits b))

/-- Where each ordinary generator occurs in the enlarged set. -/
def integralSlot (i : Fin F.units.card) : Fin s.val.card :=
  s.val.equivFin ⟨_, s.property (VerySmallFrame.unitImage_mem (integralInput b R)
    (F.units.equivFin.symm i).property)⟩

theorem integralSlot_val (i : Fin F.units.card) :
    (s.val.equivFin.symm (integralSlot b F s i)).val.val = (framePolynomial b F).coord b R i := by
  rw [integralSlot, Equiv.symm_apply_apply, framePolynomial_coord]
  rfl

theorem integralSlot_mono (h : s ≤ t) (i : Fin F.units.card) :
    slots (s := s.val) (t := t.val) h (integralSlot b F s i) = integralSlot b F t i := by
  apply t.val.equivFin.symm.injective
  apply Subtype.ext
  apply Units.ext
  rw [slots_val, integralSlot_val, integralSlot_val]

/-- Any completed unit admits an ordinary representative at every positive
precision. Its image in the completion is itself invertible. -/
theorem unitApproximation (u : Mˣ) (n : ℕ) :
    ∃ x : S, IsUnit (algebraMap S M x) ∧ u.val - algebraMap S M x ∈ I(M) ^ (n+1) := by
  have : IsAdicComplete I(M) M := KummerTorus.complete p.val S
  obtain ⟨x,hx⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton (p.val : S)) (n+1) u.val
  rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast] at hx
  refine ⟨x, ?_, hx⟩
  have := isLocalHom_of_le_jacobson (IsAdicComplete.le_jacobson I(M))
  apply IsUnit.of_map (Ideal.Quotient.mk I(M))
  rw [← Ideal.Quotient.eq.mpr (Ideal.pow_le_self (Nat.succ_ne_zero n) hx)]
  exact u.isUnit.map _

/-- Paper: BS Theorem 17.2, p. 118. A unit presentation is a finite Laurent
list containing a polynomial presentation of the ordinary algebra after completion.
The slot map may identify labels if completion kills components. -/
structure LaurentQPresentation (b : QBase p) (R : smoothZ.FullSubcategory) where
  n : ℕ
  unit : Fin n → ((qTarget b).obj R)ˣ
  ordinary : QPresentation b R
  index : Fin ordinary.n → Fin n
  refine_coord : ∀ i, (unit (index i)).val = ordinary.coord b R i

/-- The generating list with its canonical refinement of the integral presentation. -/
@[expose] def completedPresentation (s : Set.Ici (F.completedUnits b)) : LaurentQPresentation b R where
  n := s.val.card
  unit i := (s.val.equivFin.symm i).val
  ordinary := framePolynomial b F
  index := integralSlot b F s
  refine_coord := integralSlot_val b F s

namespace LaurentQPresentation

variable (L : LaurentQPresentation b R)
local notation "P" => MvPolynomial (Fin L.n ⊕ Fin L.n) b.P.obj.carrier
local notation "J" => Ideal.span {(p.val : P), C (qInteger b.q p.val)}
local notation "H" => AdicCompletion J P

/-- Polynomial coordinates in pairs, the negative copy representing inverse variables. -/
@[expose] def eval : P →+* M :=
  eval₂Hom ((algebraMap b.V M).comp b.reduce)
    (Sum.elim (fun j => (L.unit j).val) (fun j => ((L.unit j)⁻¹).val))

theorem eval_pos (i : Fin L.n) : L.eval b (X (.inl i)) = (L.unit i).val :=
  eval₂Hom_X' _ _ _

theorem eval_neg (i : Fin L.n) : L.eval b (X (.inr i)) = ((L.unit i)⁻¹).val :=
  eval₂Hom_X' _ _ _

theorem eval_C (z : b.P.obj.carrier) :
    L.eval b (C z) = algebraMap b.V M (b.reduce z) :=
  eval₂Hom_C _ _ _

theorem eval_ideal : (J).map (L.eval b) = I(M) := by
  rw [Ideal.map_span, Set.image_pair, map_natCast, eval_C, QBase.reduce_d, map_natCast,
    Set.insert_eq_of_mem (Set.mem_singleton _)]

/-- Substitution on the degree-zero polynomial block, over the actual q-base. -/
@[expose] def substitution :
    MvPolynomial (Fin (⦋0⦌.len + 1) × Fin L.ordinary.n) b.P.obj.carrier →ₐ[b.P.obj.carrier] P :=
  rename fun i => Sum.inl (L.index i.2)

/-- The square of augmentations commutes already on ordinary polynomials.
The upper right ring allows completed coordinates. -/
theorem substitution_comm :
    (L.eval b).comp (L.substitution b).toRingHom =
      (algebraMap S M).comp (L.ordinary.diagonal b R ⦋0⦌).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro z
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, substitution,
      rename_C, eval_C, QPresentation.diagonal_C]
    rfl
  · intro i
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, substitution,
      rename_X, eval_pos, QPresentation.diagonal_X, refine_coord]
    rfl

theorem eval_mod_surjective : Function.Surjective (Ideal.Quotient.mk I(M) ∘ L.eval b) := by
  intro y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x,hx⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton (p.val : S)) 1 z
  rw [pow_one, Ideal.map_span, Set.image_singleton, map_natCast] at hx
  obtain ⟨w,rfl⟩ := L.ordinary.diagonal_onto b R ⦋0⦌ x
  refine ⟨L.substitution b w, ?_⟩
  exact (congrArg (Ideal.Quotient.mk I(M)) (DFunLike.congr_fun (L.substitution_comm b) w)).trans
    (Ideal.Quotient.eq.mpr hx).symm

/-- The completed augmentation from the polynomial ring with inverse variables. -/
def augmentation : H →+* M :=
  letI : IsAdicComplete I(M) M := KummerTorus.complete p.val S
  (AdicCompletion.ofAlgEquiv I(M)).symm.toRingHom.comp
    (AdicCompletion.mapₐ (L.eval b).toIntAlgHom
      (I := J) (I' := I(M)) (Ideal.map_le_iff_le_comap.mp (L.eval_ideal b).le)).toRingHom

theorem augmentation_of (z : P) :
    L.augmentation b (algebraMap P H z) = L.eval b z := by
  have : IsAdicComplete I(M) M := KummerTorus.complete p.val S
  exact (congrArg (AdicCompletion.ofAlgEquiv I(M)).symm
    (AdicCompletion.mapₐ_of (L.eval b).toIntAlgHom (I := J) (I' := I(M))
      (Ideal.map_le_iff_le_comap.mp (L.eval_ideal b).le) z)).trans
    (AdicCompletion.ofAlgEquiv_symm_of _ _)

theorem augmentation_onto : Function.Surjective (L.augmentation b) := by
  have : IsAdicComplete I(M) M := KummerTorus.complete p.val S
  exact (AdicCompletion.ofAlgEquiv I(M)).symm.surjective.comp
    (AdicCompletion.mapₐ_surjective (L.eval b).toIntAlgHom
      (I := J) (I' := I(M)) (Ideal.map_le_iff_le_comap.mp (L.eval_ideal b).le)
      (L.eval_mod_surjective b) (L.eval_ideal b).ge)

/-- The inverse relations really occur in the completed kernel. -/
theorem inverse_relation (i : Fin L.n) :
    algebraMap P H (X (.inl i) * X (.inr i) - 1) ∈ RingHom.ker (L.augmentation b) := by
  rw [RingHom.mem_ker, augmentation_of, map_sub, map_mul, eval_pos, eval_neg,
    map_one, sub_eq_zero]
  exact Units.mul_inv _

/-- The quotient by all completed equations recovers precisely the completed model. -/
def quotientEquiv : (H ⧸ RingHom.ker (L.augmentation b)) ≃+* M :=
  RingHom.quotientKerEquivOfSurjective (L.augmentation_onto b)

theorem quotientEquiv_X (i : Fin L.n) :
    L.quotientEquiv b (Ideal.Quotient.mk _ (algebraMap P H (X (.inl i)))) = (L.unit i).val := by
  exact (L.augmentation_of b _).trans (L.eval_pos b i)

end LaurentQPresentation

end Masullo.Foundations.PrismaticSite.AOmega
