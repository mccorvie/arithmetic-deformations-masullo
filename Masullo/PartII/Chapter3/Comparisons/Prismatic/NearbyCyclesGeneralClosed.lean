module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralReduction

/-!
# Cohomology of the fixed fibre on a soluble Laurent ring

Complete II.3.8.4.1, p. 211. Over a p-regular ring with Frobenius lift
and exact closed-fibre Artin–Schreier sequence, compare the finite
fixed fibre via completion with the derived reduction of the locally
constant integers.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.ClosedFibre

open CategoryTheory Category Limits Opposite CochainComplex HomologicalComplex
open Masullo.ADIV.PrimeComparison Masullo.ADIV.Interpolation.NearbyCycles.Descent
open NearbyRoof LiftConstants

universe u
variable (p : Nat.Primes) [Fact p.val.Prime] (R : CommRingCat.{u})

local notation "S" => CochainComplex.singleFunctor AddCommGrpCat 0

/-- Additive groups with universe lifted to that of the site. -/
@[expose] def additive : CommRingCat.{u} ⥤ AddCommGrpCat.{u+1} :=
  Coherent.upper ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

/-- The reduction of the uncompleted coefficients. -/
@[expose] def modMap : additive.obj R ⟶ (residueGroups p).obj R :=
  AddCommGrpCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp
    ((Ideal.Quotient.mk (Ideal.span {(p.val : R)})).comp ULift.ringEquiv.toRingHom)).toAddMonoidHom

private theorem present (h : IsLeftRegular (p.val : R)) : Presents p.val (modMap p R) := by
  have hz : (p.val • 𝟙 _) ≫ modMap p R = 0 := by
    apply ConcreteCategory.hom_ext
    intro x
    refine ULift.ext (Ideal.Quotient.eq_zero_iff_mem.mpr ?_)
    exact Ideal.mem_span_singleton.mpr ⟨x.down, nsmul_eq_mul _ _⟩
  refine ⟨hz, ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).mpr ?_)
    ((AddCommGrpCat.mono_iff_injective _).mpr ?_)
    ((AddCommGrpCat.epi_iff_surjective _).mpr ?_)⟩
  · intro x hx
    have he : x.down ∈ Ideal.span {(p.val : R)} :=
      Ideal.Quotient.eq_zero_iff_mem.mp (congrArg ULift.down hx)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp he
    exact ⟨ULift.up y, ULift.ext ((nsmul_eq_mul _ _).trans hy.symm)⟩
  · intro x y hxy
    have he : p.val • x.down = p.val • y.down := congrArg ULift.down hxy
    rw [nsmul_eq_mul, nsmul_eq_mul] at he
    exact ULift.ext (h he)
  · intro x
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective x.down
    exact ⟨ULift.up y, ULift.ext hy⟩

/-- Natural comparison with p-adically completed coefficients. -/
@[expose] def complete : additive.{u} ⟶ groups p.val :=
  Functor.whiskerRight (LiftConstants.unit p.val) additive

theorem complete_quasi (h : IsLeftRegular (p.val : R)) (r : ℕ) :
    QuasiIso (reduceMap (p.val ^ r) ((S).map ((complete p).app R))) := by
  have e : (complete p).app R ≫ (project p).app R = modMap p R ≫ 𝟙 _ :=
    ConcreteCategory.hom_ext _ _ (fun x => ULift.ext (first_unit p.val R x.down))
  have he : (S).map ((complete p).app R) ≫ (S).map ((project p).app R) =
      (S).map (modMap p R) ≫ 𝟙 _ := by
    rw [← Functor.map_comp, e, Category.comp_id, Category.comp_id]
  exact FiniteFixed.quasiIso_reduction_pow _ p.val
    ((ResidueFibre.reduction_iff _ _ _ _ he ((present p R h).map (S))
      ((present_groups p R h).map (S))).mpr inferInstance) r

variable (φ : R ⟶ R)

/-- Fixed fibre with coefficients in the original ring. -/
@[expose] def raw (m : ℕ) :=
  finiteFibre m (𝟙 _ - (S).map (additive.map φ))

/-- Fixed fibre with coefficients in the completion. -/
@[expose] def completed (m : ℕ) :=
  finiteFibre m (𝟙 _ - (S).map ((groups p.val).map φ))

theorem complete_square :
    (𝟙 _ - (S).map (additive.map φ)) ≫ (S).map ((complete p).app R) =
    (S).map ((complete p).app R) ≫ (𝟙 _ - (S).map ((groups p.val).map φ)) := by
  rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
    ← Functor.map_comp, ← Functor.map_comp, NatTrans.naturality]

/-- Completion induces the canonical map on finite fibres. -/
@[expose] def toComplete (m : ℕ) : raw R φ m ⟶ completed p R φ m :=
  fibreSquare m _ _ (complete_square p R φ)

theorem toComplete_quasi (h : IsLeftRegular (p.val : R)) (r : ℕ) :
    QuasiIso (toComplete p R φ (p.val ^ r)) :=
  quasiIso_fibreSquare_of_reduce _ _ _ _ (complete_quasi p R h r) (complete_quasi p R h r)

theorem fixed (hφ : ∀ x, Sharp.modMap p.val φ.hom x = x ^ p.val) :
    (lift p.val).app R ≫ (𝟙 _ - (groups p.val).map φ) = 0 := by
  rw [Preadditive.comp_sub, Category.comp_id, lift_fixed p.val R φ hφ, sub_self]

theorem fixed_single (hφ : ∀ x, Sharp.modMap p.val φ.hom x = x ^ p.val) :
    (S).map ((lift p.val).app R) ≫ (𝟙 _ - (S).map ((groups p.val).map φ)) = 0 := by
  rw [Preadditive.comp_sub, Category.comp_id, ← Functor.map_comp, lift_fixed p.val R φ hφ, sub_self]

/-- Derived reduction of the locally constant integers on the closed fibre. -/
@[expose] def functions (m : ℕ) :=
  mappingCone (m • 𝟙 ((S).obj ((Sharp.modFunctor p.val ⋙
    Sharp.functions (ULift.{u+1} (ZMod 0))).obj R)))

/-- Evaluate closed-fibre locally constant integers and take the fixed section. -/
@[expose] def fromFunctions (hφ : ∀ x, Sharp.modMap p.val φ.hom x = x ^ p.val) (m : ℕ) :
    functions p R m ⟶ completed p R φ m :=
  finiteSection m _ _ (fixed_single p R φ hφ)

/-- The comparison is an equivalence at every finite level once the
Artin–Schreier sequence on the closed fibre is exact. -/
theorem fromFunctions_quasi (hφ : ∀ x, Sharp.modMap p.val φ.hom x = x ^ p.val)
    (hr : IsLeftRegular (p.val : R)) (he : (residueSequence p R).ShortExact) (r : ℕ) :
    QuasiIso (fromFunctions p R φ hφ (p.val ^ r)) := by
  let w : ShortComplex.mk _ _ (fixed p R φ hφ) ⟶ residueSequence p R := {
    τ₁ := (reduceNat p).app R
    τ₂ := (project p).app R
    τ₃ := (project p).app R
    comm₁₂ := NatTrans.congr_app (reduce_square p).symm R
    comm₂₃ := (project_difference p R φ hφ).symm }
  have hw : ExactReduction p.val w :=
    ⟨present_constants p R, present_groups p R hr, present_groups p R hr, he⟩
  exact finiteSection_quasi _ _ _ hw r (fixed_single p R φ hφ)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.ClosedFibre
