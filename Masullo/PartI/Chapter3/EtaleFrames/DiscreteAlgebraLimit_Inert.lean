module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Equivalence
public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Sections
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Nerve
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.EssImage

/-!
# Limits of commutative algebras are detected on underlying objects

Let `p` be a symmetric monoidal quasicategory. A coherent cone in its commutative algebras, that is
in the inert-preserving sections of `p`, is a limit cone as soon as the underlying cone in the fibre
over the singleton is one. The tensor product is not assumed to preserve any limit: the active
operations of the cone are part of its data, and only the inert projections are compared.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet TauCeti CAlgEndpoint

section FullSubcategory

universe u

variable {K X : SSet.{u}}

/-- A full subcategory detects limit cones. -/
theorem isLimitCone_of_full {P : X _⦋0⦌ → Prop} {c : join Δ[0] K ⟶ X.fullEnhancedSubcategory P}
    (hc : IsLimitCone (c ≫ (X.fullEnhancedSubcategory P).ι)) : IsLimitCone c := by
  rw [isLimitCone_iff] at hc ⊢
  intro n τ hτ
  obtain ⟨σ, hσ⟩ := hc n (τ ≫ (X.fullEnhancedSubcategory P).ι) (by rw [← hτ, Category.assoc])
  have hr : Subcomplex.range σ ≤ X.fullEnhancedSubcategory P := by
    refine (range_le_fullEnhancedSubcategory_iff _ _).2 fun v ↦ ?_
    obtain ⟨w, rfl⟩ := vertex_mem n v
    rw [← NatTrans.comp_app_apply, hσ]
    exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (τ.app _ w).property
  exact ⟨Subcomplex.lift σ hr, by
    rw [← cancel_mono (X.fullEnhancedSubcategory P).ι, Category.assoc, Subcomplex.lift_ι, hσ]⟩

end FullSubcategory

section Detection

variable {K X : SSet.{1}} (p : X ⟶ nerve FinPointed.{1})

/-- Evaluation of a commutative algebra at an arity is evaluation of the underlying section. -/
theorem atArity_eq_evalSection (n : FinPointed.{1}) :
    atArity p n = (inertSections p).ι ≫ evalSection p n.vertex := by
  rw [← cancel_mono (fiber p n.vertex).ι, atArity_ι, Category.assoc, comp_evalSection_ι]
  rfl

variable {p}

/-- A pointwise limit cone of commutative algebras is a limit cone. -/
theorem isLimitCone_of_atArity [CoCartesianFibration p] {c : join Δ[0] K ⟶ inertSections p}
    (hc : ∀ n, IsLimitCone (c ≫ atArity p n)) : IsLimitCone c := by
  apply isLimitCone_of_full
  change IsLimitCone (c ≫ (inertSections p).ι)
  refine isLimit_of_pointwise _ fun s ↦ ?_
  obtain ⟨n, rfl⟩ : ∃ n : FinPointed.{1}, n.vertex = s := nerveEquiv.symm.surjective s
  have h := hc n
  rw [atArity_eq_evalSection, isLimitCone_iff_exists (q := (join.inr _ _ ≫ c ≫
    (inertSections p).ι) ≫ evalSection p n.vertex) (by simp only [Category.assoc])] at h
  obtain ⟨d, hd, hd'⟩ := h
  exact ⟨d, hd, by rw [hd', Equiv.apply_symm_apply, Category.assoc]⟩

/-- The value at an inert projection of the family of all commutative algebras. -/
theorem related_projection [InnerFibration p]
    {n : FinPointed.{1}} (i : Fin n.len)
    (T : CoCartesianTransport p (nerve.edgeMk (FinPointed.ρ i))) :
    Related (atArity p n ≫ T.functor) (atArity p (FinPointed.mk 1)) := by
  have : Quasicategory (fiber p (FinPointed.mk 1).vertex : SSet) := inferInstance
  exact related_of_edge _ (operation_inert p (FinPointed.ρ i) T
    ((FinPointed.inert_iff _).mpr (FinPointed.isInert_ρ i)))

/-- **Limits of commutative algebras are detected on underlying objects.** Let `p` be a symmetric
monoidal quasicategory and let `c` be a coherent cone in its commutative algebras. If the underlying
cone in the fibre over the singleton is a limit cone, then `c` is a limit cone. -/
theorem isLimitCone_of_singleton [SSet.SymmetricMonoidal p] {c : join Δ[0] K ⟶ inertSections p}
    (hc : IsLimitCone (c ≫ atArity p (FinPointed.mk 1))) : IsLimitCone c := by
  have : Quasicategory (fiber p (FinPointed.mk 1).vertex : SSet) := inferInstance
  refine isLimitCone_of_atArity fun n ↦ ?_
  obtain ⟨T, hT⟩ := (isSegal_iff p).mp (SSet.SymmetricMonoidal.isSegal (p := p)) n
  rw [← isLimitCone_comp_iff_of_isCategoricalEquivalence hT]
  refine isLimitCone_of_pi fun i ↦ ?_
  have h : ((c ≫ atArity p n) ≫ CoCartesianTransport.piFunctor T) ≫ Limits.Pi.π _ i =
      c ≫ atArity p n ≫ (T i).functor := by
    rw [Category.assoc, Category.assoc]
    exact congrArg (fun g ↦ c ≫ atArity p n ≫ g) (CoCartesianTransport.piFunctor_π T i)
  exact (congrArg IsLimitCone h).mpr (((related_projection i (T i)).pre c).isLimitCone_iff.2 hc)

end Detection

end Masullo.Complete.EInfinity.SectionLimit
