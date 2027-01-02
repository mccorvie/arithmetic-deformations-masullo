module

public import Masullo.Foundations.PrismaticSite.EtaleDirectImage
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomologyFactorsh

/-!
# A local criterion for maps of derived sheaves

Used for Complete, Theorem II.3.8.4.1, pp. 211–212. Let `L` be exact sheafification on a small site.
A map `f` of complexes of presheaves becomes an isomorphism after `L` exactly when its maps on the
cohomology presheaves are locally bijective, and this may be tested on any family of charts
which covers every chart. No boundedness is assumed and no morphism is replaced by an abstract
isomorphism of its source and target.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyCriterion

open CategoryTheory CategoryTheory.Limits Opposite
attribute [local instance] HasDerivedCategory.standard

universe v

section Derived

variable {B D : Type*} [Category* B] [Category* D] [Abelian B] [Abelian D]
  (L : B ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- The image of a map under an exact functor is invertible exactly when the functor inverts
all its maps on cohomology. -/
theorem exact_map_isIso_iff {K K' : DerivedCategory B} (f : K ⟶ K') :
    IsIso (L.mapDerivedCategory.map f) ↔
      ∀ n : ℤ, IsIso (L.map ((DerivedCategory.homologyFunctor B n).map f)) := by
  rw [DerivedCategory.isIso_iff]
  refine forall_congr' fun n => ?_
  exact NatIso.isIso_map_iff (L.mapDerivedCategoryHomologyIso n) f

end Derived

section Sheaves

variable {C : Type v} [SmallCategory C] (J : GrothendieckTopology C)

/-- A family of charts is dense if every chart is covered by members of the family. -/
@[expose] def IsDense (S : C → Prop) : Prop :=
  ∀ U : C, ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f → ∃ (W : C) (a : V ⟶ W) (b : W ⟶ U),
    S W ∧ a ≫ b = f

/-- Classes of the source vanishing in the target vanish after a cover, and classes of the
target lift after a cover. Both are tested only on the charts in `S`. -/
structure LocallyBijectiveOn (S : C → Prop) {F G : Cᵒᵖ ⥤ AddCommGrpCat.{v}} (φ : F ⟶ G) : Prop where
  injective (U : C) (hU : S U) (x : F.obj (op U)) (hx : φ.app (op U) x = 0) :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f → F.map f.op x = 0
  surjective (U : C) (hU : S U) (y : G.obj (op U)) :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f → ∃ x : F.obj (op V), φ.app (op V) x = G.map f.op y

variable {J}

/-- A map of presheaves is invertible after sheafification exactly when it is locally bijective
on a dense family. -/
theorem sheafify_isIso_iff {S : C → Prop} (hS : IsDense J S) {F G : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    (φ : F ⟶ G) : IsIso ((presheafToSheaf J AddCommGrpCat.{v}).map φ) ↔
      LocallyBijectiveOn J S φ := by
  rw [← J.W_iff, J.W_iff_isLocallyBijective]
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨fun U _ x hx => ⟨_, Presheaf.equalizerSieve_mem J φ x 0 (hx.trans (map_zero _).symm),
      fun V f hf => ?_⟩, fun U _ y => ⟨_, Presheaf.imageSieve_mem J φ y, fun V f hf => hf⟩⟩
    exact (show F.map f.op x = F.map f.op 0 from hf).trans (map_zero _)
  · intro h
    have key (U : C) (T : Sieve U) (hT : ∀ (W : C) (b : W ⟶ U), S W → T.pullback b ∈ J W) :
        T ∈ J U := by
      obtain ⟨R, hR, hf⟩ := hS U
      refine J.transitive hR T fun V f hVf => ?_
      obtain ⟨W, a, b, hW, rfl⟩ := hf f hVf
      rw [Sieve.pullback_comp]
      exact J.pullback_stable a (hT W b hW)
    constructor
    · refine ⟨fun {X} x y hxy => key _ _ fun W b hW => ?_⟩
      obtain ⟨R, hR, hf⟩ := h.injective W hW (F.map b.op (x - y)) (by
        have e := ConcreteCategory.congr_hom (φ.naturality b.op) (x - y)
        refine e.trans ?_
        change G.map b.op (φ.app X (x - y)) = 0
        rw [map_sub, hxy, sub_self, map_zero])
      refine J.superset_covering (fun V f hVf => ?_) hR
      have e := hf f hVf
      change F.map (f ≫ b).op x = F.map (f ≫ b).op y
      rw [← sub_eq_zero, ← map_sub, op_comp, F.map_comp]
      exact e
    · refine ⟨fun {U} y => key _ _ fun W b hW => ?_⟩
      obtain ⟨R, hR, hf⟩ := h.surjective W hW (G.map b.op y)
      refine J.superset_covering (fun V f hVf => ?_) hR
      obtain ⟨x, hx⟩ := hf f hVf
      refine ⟨x, hx.trans ?_⟩
      rw [op_comp, G.map_comp]
      rfl

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The local criterion for derived sheaves. A map of
complexes of presheaves is invertible after sheafification exactly when it is locally bijective
on cohomology over a dense family of charts. -/
theorem derived_sheafify_isIso_iff {S : C → Prop} (hS : IsDense J S)
    {K K' : DerivedCategory (Cᵒᵖ ⥤ AddCommGrpCat.{v})} (f : K ⟶ K') :
    IsIso ((presheafToSheaf J AddCommGrpCat.{v}).mapDerivedCategory.map f) ↔
      ∀ n : ℤ, LocallyBijectiveOn J S ((DerivedCategory.homologyFunctor _ n).map f) := by
  rw [exact_map_isIso_iff]
  exact forall_congr' fun n => sheafify_isIso_iff hS _

/-- The cohomology presheaf of a complex of presheaves has the cohomology of the values. -/
@[expose] def homologyValue (n : ℤ) (U : C) :
    DerivedCategory.homologyFunctor (Cᵒᵖ ⥤ AddCommGrpCat.{v}) n ⋙ (evaluation _ _).obj (op U) ≅
      ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U)).mapDerivedCategory ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{v} n :=
  (((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U)).mapDerivedCategoryHomologyIso n).symm

/-- If the values of `f` are invertible on a dense family, so is its sheafification. The converse
fails in general, which is why the criterion above is stated with covers. -/
theorem derived_sheafify_isIso_of_values {S : C → Prop} (hS : IsDense J S)
    {K K' : DerivedCategory (Cᵒᵖ ⥤ AddCommGrpCat.{v})} (f : K ⟶ K')
    (h : ∀ U, S U → IsIso (((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U)).mapDerivedCategory.map f)) :
    IsIso ((presheafToSheaf J AddCommGrpCat.{v}).mapDerivedCategory.map f) := by
  rw [derived_sheafify_isIso_iff hS]
  intro n
  have hb (U : C) (hU : S U) :
      Function.Bijective (((DerivedCategory.homologyFunctor _ n).map f).app (op U)) := by
    have := h U hU
    have : IsIso (((DerivedCategory.homologyFunctor _ n).map f).app (op U)) :=
      (NatIso.isIso_map_iff (homologyValue n U) f).mpr
        (inferInstanceAs (IsIso ((DerivedCategory.homologyFunctor _ n).map _)))
    exact ConcreteCategory.bijective_of_isIso _
  refine ⟨fun U hU x hx => ⟨⊤, J.top_mem U, fun V f _ => ?_⟩,
    fun U hU y => ⟨⊤, J.top_mem U, fun V g _ => ?_⟩⟩
  · rw [(hb U hU).injective (hx.trans (map_zero _).symm), map_zero]
  · obtain ⟨x, hx⟩ := (hb U hU).surjective y
    exact ⟨_, (ConcreteCategory.congr_hom
      (((DerivedCategory.homologyFunctor _ n).map f).naturality g.op) x).trans
        (congrArg _ hx)⟩

theorem isDense_all : IsDense J fun _ => True :=
  fun U => ⟨⊤, J.top_mem U, fun V f _ => ⟨V, 𝟙 V, f, trivial, Category.id_comp f⟩⟩

end Sheaves

end Masullo.Foundations.PrismaticSite.NearbyCriterion
