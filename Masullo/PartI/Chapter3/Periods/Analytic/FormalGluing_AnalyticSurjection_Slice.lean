module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Boundary
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Finite
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_ProSections_Free
import StacksFrontier.Topology.Sheaves.Cohomology.CechDerived.DerivedDeltaFunctor

/-!
# First cohomology over an object and first cohomology of the slice

Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS Lemma 5.5. The cohomology over an object `V` of a
site is used in two forms: the right derived functors of the sections over `V` (`objectCohomology`),
and the groups `H^n` of the restriction of a sheaf to the slice over `V`.

* `section_lifts`: let `0 ⟶ F ⟶ I ⟶ Q ⟶ 0` be exact with an endomorphism `φ`. If `φ` is zero on the
  first derived functor at `F`, then `φ(x)` lifts to `I(V)` for every `x` in `Q(V)`.
* `slice_map_eq_zero`: if an endomorphism of `F` is zero on `objectCohomology J V 1`, it is zero on the
  first cohomology of the restriction of `F` to the slice over `V`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticSurjection
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open KummerCircle Masullo.Foundations.PrismaticSite.AOmega
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))

section Derived
variable {C : Type 2} [Category.{1} C] [Abelian C] [EnoughInjectives C]
  (G : C ⥤ AddCommGrpCat.{1}) [G.Additive] [PreservesFiniteLimits G]

/-- If an endomorphism of a short exact sequence is zero on the first derived functor at the first
term, it takes the sections of the third term to sections which lift to the middle term. -/
theorem section_lifts {S : ShortComplex C} (hS : S.ShortExact) (φ : S ⟶ S)
    (h : (G.rightDerived 1).map φ.τ₁ = 0) (x : G.obj S.X₃) :
    ∃ y : G.obj S.X₂, G.map S.g y = G.map φ.τ₃ x := by
  let T := Stacks.Cohomology.CechDelta.rightDerivedDeltaFunctor G
  have hn : (G.rightDerived 0).map φ.τ₃ ≫ T.δ hS 0 =
    T.δ hS 0 ≫ (G.rightDerived 1).map φ.τ₁ := T.δ_naturality hS hS φ 0
  have hz : (G.rightDerived 0).map φ.τ₃ ≫ T.δ hS 0 = 0 :=
    hn.trans ((congrArg (T.δ hS 0 ≫ ·) h).trans comp_zero)
  let u := G.rightDerivedZeroIsoSelf
  have hd : T.δ hS 0 ((G.rightDerived 0).map φ.τ₃ (u.inv.app S.X₃ x)) = 0 :=
    ConcreteCategory.congr_hom hz _
  obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp (T.exact_δ₁ hS 0) _ hd
  have hy : (G.rightDerived 0).map S.g y = (G.rightDerived 0).map φ.τ₃ (u.inv.app S.X₃ x) := hy
  refine ⟨u.hom.app S.X₂ y, ?_⟩
  have h₁ := ConcreteCategory.congr_hom (u.hom.naturality S.g) y
  have h₂ := ConcreteCategory.congr_hom (u.inv.naturality φ.τ₃) x
  have h₃ := ConcreteCategory.congr_hom (u.inv_hom_id_app S.X₃) (G.map φ.τ₃ x)
  refine h₁.symm.trans ((congrArg (u.hom.app S.X₃) (hy.trans h₂.symm)).trans h₃)

end Derived

section Slice
variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}

/-- An endomorphism of the first term of an exact sequence extends to the sequence if the middle term
is injective. -/
private theorem exists_extension {S : ShortComplex (Sheaf J Ab₁)} (hS : S.ShortExact)
    (hi : Injective S.X₂) (φ : S.X₁ ⟶ S.X₁) : ∃ ψ : S ⟶ S, ψ.τ₁ = φ := by
  have hm : Mono S.f := hS.mono_f
  have he : Epi S.g := hS.epi_g
  let a : S.X₂ ⟶ S.X₂ := Injective.factorThru (φ ≫ S.f) S.f
  have ha : S.f ≫ a = φ ≫ S.f := Injective.comp_factorThru _ _
  have hw : S.f ≫ a ≫ S.g = 0 := by
    rw [← Category.assoc, ha, Category.assoc, S.zero, comp_zero]
  exact ⟨⟨φ, a, hS.exact.desc (a ≫ S.g) hw, ha.symm, (hS.exact.g_desc _ hw).symm⟩, rfl⟩

/-- The map induced on a boundary by an endomorphism of the exact sequence. -/
private theorem map_boundary {S : ShortComplex (Sheaf J Ab₁)} (hS : S.ShortExact) (φ : S ⟶ S)
    (q : (constantSheaf J Ab₁).obj ℤ₁ ⟶ S.X₃) :
    Sheaf.H.map.{2} φ.τ₁ 1 (boundary hS q) = boundary hS (q ≫ φ.τ₃) := by
  have h := hS.extClass_naturality hS φ
  rw [boundary_def, boundary_def]
  refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
  refine (congrArg (fun k ↦ Ext.comp (Ext.mk₀ q) k (zero_add 1)) h).trans ?_
  exact Ext.mk₀_comp_mk₀_assoc _ _ _

variable (J) in
/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; BMS Lemma 5.5. **From the derived functors of
sections to the slice.** If an endomorphism `φ` of an abelian sheaf is zero on the first derived
functor of the sections over `V`, it is zero on the first cohomology of the slice over `V`. -/
theorem slice_map_eq_zero (V : C) {F : Sheaf J Ab₁} (φ : F ⟶ F)
    (h : (objectCohomology J V 1).map φ = 0)
    (z : Sheaf.H.{2} ((siteRestrict (J.over V) J (Over.forget V)).obj F) 1) :
    Sheaf.H.map.{2} ((siteRestrict (J.over V) J (Over.forget V)).map φ) 1 z = 0 := by
  let R := siteRestrict (J.over V) J (Over.forget V)
  have hR : R.PreservesInjectiveObjects := toSlice_injective J V
  obtain ⟨ψ, rfl⟩ := exists_extension (embedding_exact F) (embedding_injective F) φ
  have hS := embedding_exact F
  have hi := embedding_injective F
  have hT := hS.map_of_exact R
  have hj : Injective ((embedding F).map R).X₂ := hR.injective_obj hi
  obtain ⟨q, rfl⟩ := boundary_surjective hT hj z
  refine (map_boundary hT (R.mapShortComplex.map ψ) q).trans ?_
  refine (boundary_eq_zero hT Over.mkIdTerminal _).mpr ?_
  have := sheaf_enoughInjectives J
  obtain ⟨y, hy⟩ := section_lifts (sheafToPresheaf J Ab₁ ⋙ (evaluation _ _).obj (op V)) hS ψ h
    (valueAt q (Over.mk (𝟙 V)))
  exact ⟨y, hy.trans (valueAt_comp q (R.map ψ.τ₃) (Over.mk (𝟙 V))).symm⟩

end Slice
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticSurjection
