module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Inert
public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Cones
public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Descent
public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Discrete
public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveTotalLocalization
import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Constant
import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Creation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Nerve
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.EssImage

/-!
# Coherent limits of commutative algebras in the localized category of complexes

Paper: Complete I.1.6.4.3, p. 46 and I.1.6.3.1, p. 43. The commutative algebras are the vertices of
`TotalLoc.derivedAlgebras R`. The forgetful functor creates limits: a diagram of algebras has a limit
as soon as the diagram of underlying objects has one, this limit is preserved, and a coherent cone of
algebras is a limit cone once the cone of underlying objects is one. The tensor product is not
assumed to preserve limits. Two cases are made explicit: cones of strict algebras, whose underlying
cone is the given cone of complexes, and constant cosimplicial algebras.
-/

public section

open CategoryTheory Opposite Simplicial

namespace Masullo.Complete.EInfinity.TotalLoc

open SSet TauCeti CAlgEndpoint SectionLimit

variable (R : Type) [CommRing R]

/-- The underlying object of an algebra, in the fibre over the singleton. -/
@[expose] noncomputable def underlying :
    (derivedAlgebras R).obj ⟶ fiber (derivedArity R) (FinPointed.mk 1).vertex :=
  CAlgEndpoint.forget R (endpoint R).1 (endpoint R).2

variable {R} {K : SSet.{1}}

/-- Paper: Complete I.1.6.4.3, p. 46. A coherent cone of commutative algebras whose underlying cone
is a limit cone is itself a limit cone. -/
theorem isLimitCone_of_underlying {c : join Δ[0] K ⟶ (derivedAlgebras R).obj}
    (hc : IsLimitCone (c ≫ underlying R)) : IsLimitCone c := by
  have := derivedArity_symmetricMonoidal R (endpoint R).1 (endpoint R).2
  exact isLimitCone_of_singleton (p := derivedArity R) hc

/-- Paper: Complete I.1.6.4.3, p. 46. The same statement for vertices of the slice over a diagram of
algebras: a cone is terminal once its image under the forgetful functor is terminal. In contrast to
`forget_detects_limit`, no preserved limit is assumed. -/
theorem isLimit_of_underlying (q : K ⟶ (derivedAlgebras R).obj) (d : (slice q) _⦋0⦌)
    (hd : slice.IsLimit (q ≫ underlying R)
      ((slice.map (𝟙 K) (underlying R) (Category.id_comp _)).app _ d)) :
    slice.IsLimit q d := by
  rw [← isLimitCone_objEquiv] at hd ⊢
  refine isLimitCone_of_underlying ?_
  refine (congrArg IsLimitCone ?_).mp hd
  rw [slice.objEquiv_map_app_coe]
  simp

/-- Paper: Complete I.1.6.4.3, p. 46. **Limits of commutative algebras are created on underlying
objects.** If the underlying diagram of a diagram of algebras has a limit, the diagram of algebras has
a limit, and forgetting the multiplication sends it to a limit. -/
theorem exists_isLimit_of_underlying (q : K ⟶ (derivedAlgebras R).obj)
    {e : (slice (q ≫ underlying R)) _⦋0⦌} (he : slice.IsLimit (q ≫ underlying R) e) :
    ∃ d : (slice q) _⦋0⦌, slice.IsLimit q d ∧ slice.IsLimit (q ≫ underlying R)
      ((slice.map (𝟙 K) (underlying R) (Category.id_comp _)).app _ d) := by
  have := derivedArity_symmetricMonoidal R (endpoint R).1 (endpoint R).2
  obtain ⟨c, hc, hl, hn⟩ := exists_isLimitCone_of_singleton (p := derivedArity R) q
    ((isLimitCone_objEquiv e).2 he) (slice.objEquiv e).property
  let d : (slice q) _⦋0⦌ := slice.objEquiv.symm ⟨c, hc⟩
  have hd : (slice.objEquiv d).val = c := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  refine ⟨d, (isLimitCone_objEquiv d).1 (by rwa [hd]), (isLimitCone_objEquiv _).1 ?_⟩
  refine (congrArg IsLimitCone ?_).mpr (hn (FinPointed.mk 1))
  rw [slice.objEquiv_map_app_coe, hd, join.map_id, Category.id_comp]
  rfl

/-- Paper: Complete I.1.6.4.3, p. 46. Over a diagram of algebras whose underlying diagram has a
limit, the terminal cones of algebras are exactly those with terminal underlying cone. -/
theorem isLimit_iff_underlying (q : K ⟶ (derivedAlgebras R).obj)
    {e : (slice (q ≫ underlying R)) _⦋0⦌} (he : slice.IsLimit (q ≫ underlying R) e)
    (d : (slice q) _⦋0⦌) :
    slice.IsLimit q d ↔ slice.IsLimit (q ≫ underlying R)
      ((slice.map (𝟙 K) (underlying R) (Category.id_comp _)).app _ d) := by
  refine ⟨fun hd ↦ ?_, isLimit_of_underlying q d⟩
  obtain ⟨c, hc, hc'⟩ := exists_isLimit_of_underlying q he
  have := (derivedAlgebras R).property
  exact isLimit_map_of_isLimit (underlying R) hc hc' hd

/-- Paper: Complete I.1.6.4.3, p. 46. Let `k` be a coherent cone of strict algebras. If the cone of
its underlying complexes, with the given cone maps, is a limit cone, then any realization of strict
algebras over the singleton diagram sends `k` to a limit cone of commutative algebras, and forgetting
the multiplication gives a limit cone again. -/
theorem isLimitCone_lift {R : CommRingCat.{0}} (L : CAlgEndpoint.Lift R)
    {k : join Δ[0] K ⟶ nerve (BEAlgebra R)} (hk : IsLimitCone (k ≫ beUnderlying R)) :
    IsLimitCone (k ≫ L.functor) ∧
      IsLimitCone (k ≫ L.functor ≫ CAlgEndpoint.forget R L.operators L.localizes) := by
  have := derivedArity_symmetricMonoidal R L.operators L.localizes
  have : Quasicategory (fiber (derivedArity R) (FinPointed.mk 1).vertex : SSet) := inferInstance
  have h := (((related_of_edge L.comparison L.equiv).pre k).isLimitCone_iff).2 hk
  exact ⟨isLimitCone_of_singleton (p := derivedArity R) h, h⟩

section Constant

attribute [local instance] uliftCategory

/-- A flat commutative algebra, as an object of the quasicategory of commutative algebras. -/
@[expose] noncomputable def ofFlat {R : CommRingCat.{0}} (A : (flatAlgebras R).FullSubcategory) :
    (derivedAlgebras R).obj _⦋0⦌ :=
  (flatToCAlg R (endpoint R).1 (endpoint R).2).app _
    (nerveEquiv.symm A : (nerve (flatAlgebras R).FullSubcategory) _⦋0⦌)

/-- Paper: Complete I.1.6.4.3, p. 46. The constant cosimplicial algebra at a flat algebra `A` has
the constant cone at `A` as its limit in the quasicategory of commutative algebras. The underlying
constant cone is a limit cone too. -/
theorem isLimitCone_const_cosimplicial {R : CommRingCat.{0}}
    (A : (flatAlgebras R).FullSubcategory) :
    join.inr Δ[0] _ ≫ SSet.const (ofFlat A) =
        cosimplicialCAlg ((Functor.const SimplexCategory).obj A.obj) (fun _ ↦ A.property)
          (endpoint R).1 (endpoint R).2 ∧
      IsLimitCone (SSet.const (ofFlat A) :
        join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ (derivedAlgebras R).obj) ∧
      IsLimitCone ((SSet.const (ofFlat A) :
        join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ (derivedAlgebras R).obj) ≫
          underlying R) := by
  have ht : Limits.IsTerminal (ULift.up.{1} (⦋0⦌ : SimplexCategory)) :=
    Limits.IsTerminal.ofUniqueHom (fun X ↦ SimplexCategory.isTerminalZero.from X.down)
      fun X m ↦ SimplexCategory.isTerminalZero.hom_ext _ _
  have := derivedArity_symmetricMonoidal R (endpoint R).1 (endpoint R).2
  have : Quasicategory (fiber (derivedArity R) (FinPointed.mk 1).vertex : SSet) := inferInstance
  have := (derivedAlgebras R).property
  refine ⟨?_, isLimitCone_const_of_isTerminal.{1, 0} ht _, ?_⟩
  · rw [comp_const]
    exact (const_comp _ _).symm
  · rw [const_comp]
    exact isLimitCone_const_of_isTerminal.{1, 0} ht _

end Constant

end Masullo.Complete.EInfinity.TotalLoc
