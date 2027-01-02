module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Boundary
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_ProSections_Free
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Finite
import StacksFrontier.Topology.Sheaves.Cohomology.CechDerived.DerivedDeltaFunctor

/-!
# Vanishing over an object and vanishing on the slice

Paper: Complete Theorem I.3.5.3.1–3, pp. 102–104; Sch1 Theorem 9.3. The cohomology over an object `V` of a
site is used in two forms: the right derived functors of the sections over `V` (`objectCohomology`), and
the groups `H^n` of the restriction of a sheaf to the slice over `V`.

* `slice_subsingleton`: if the derived functors of the sections over `V` vanish at `M` in all positive
  degrees, so do the groups `H^n` of the restriction of `M` to the slice over `V`.
* `first_subsingleton`: let `0 ⟶ L ⟶ M ⟶ N ⟶ 0` be exact. If `H^n(N)` and `H^(n + 1)(M)` vanish, then
  `H^(n + 1)(L)` vanishes.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticHigherVanishing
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

/-- If the first derived functor vanishes at the first term, sections of the third term lift. -/
private theorem lifts_of_zero {S : ShortComplex C} (hS : S.ShortExact)
    (h : IsZero ((G.rightDerived 1).obj S.X₁)) (x : G.obj S.X₃) : ∃ y : G.obj S.X₂, G.map S.g y = x := by
  let T := Stacks.Cohomology.CechDelta.rightDerivedDeltaFunctor G
  let u := G.rightDerivedZeroIsoSelf
  have hz : T.δ hS 0 = 0 := h.eq_of_tgt _ _
  have hd : T.δ hS 0 (u.inv.app S.X₃ x) = 0 := ConcreteCategory.congr_hom hz _
  obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp (T.exact_δ₁ hS 0) _ hd
  have hy : (G.rightDerived 0).map S.g y = u.inv.app S.X₃ x := hy
  refine ⟨u.hom.app S.X₂ y, ?_⟩
  have h₁ := ConcreteCategory.congr_hom (u.hom.naturality S.g) y
  have h₂ := ConcreteCategory.congr_hom (u.inv_hom_id_app S.X₃) x
  exact h₁.symm.trans ((congrArg (u.hom.app S.X₃) hy).trans h₂)

/-- Dimension shift for the derived functors. -/
private theorem third_zero {S : ShortComplex C} (hS : S.ShortExact) (hi : Injective S.X₂)
    (h : ∀ i, 0 < i → IsZero ((G.rightDerived i).obj S.X₁)) (i : ℕ) (hi' : 0 < i) :
    IsZero ((G.rightDerived i).obj S.X₃) := by
  let T := Stacks.Cohomology.CechDelta.rightDerivedDeltaFunctor G
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi'.ne'
  refine (T.exact_δ₁ hS (k + 1)).isZero_of_both_zeros ?_ ?_
  · exact (Functor.isZero_rightDerived_obj_injective_succ G k S.X₂).eq_of_src _ _
  · exact (h (k + 1 + 1) (Nat.succ_pos _)).eq_of_tgt _ _

end Derived

section Slice
variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}

variable (J) in
/-- Paper: Complete Theorem I.3.5.3.1–2, pp. 102–103; Sch1 Theorem 9.3. **From the derived functors of
sections to the slice, in all positive degrees.** If the derived functors of the sections over `V` vanish at
an abelian sheaf `M` in all positive degrees, the cohomology of the restriction of `M` to the slice over `V`
vanishes in all positive degrees. -/
theorem slice_subsingleton (V : C) (n : ℕ) (hn : 0 < n) (M : Sheaf J Ab₁)
    (h : ∀ i, 0 < i → IsZero ((objectCohomology J V i).obj M)) :
    Subsingleton (Sheaf.H.{2} ((siteRestrict (J.over V) J (Over.forget V)).obj M) n) := by
  let R := siteRestrict (J.over V) J (Over.forget V)
  have hR : R.PreservesInjectiveObjects := toSlice_injective J V
  have := sheaf_enoughInjectives J
  let G := sheafToPresheaf J Ab₁ ⋙ (evaluation Cᵒᵖ Ab₁).obj (op V)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction n generalizing M with
  | zero =>
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have hS := embedding_exact M
    have hT := hS.map_of_exact R
    have hj : Injective ((embedding M).map R).X₂ := hR.injective_obj (embedding_injective M)
    obtain ⟨q, rfl⟩ := boundary_surjective hT hj x
    refine (boundary_eq_zero hT Over.mkIdTerminal _).mpr ?_
    exact lifts_of_zero G hS (h 1 one_pos) (valueAt q (Over.mk (𝟙 V)))
  | succ n ih =>
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have hS := embedding_exact M
    have hT := hS.map_of_exact R
    have hj : Injective ((embedding M).map R).X₂ := hR.injective_obj (embedding_injective M)
    have hq := ih (embedding M).X₃ (third_zero G hS (embedding_injective M) h) (Nat.succ_pos n)
    have hx : Ext.comp x (Ext.mk₀ ((embedding M).map R).f) (add_zero _) = 0 :=
      Ext.eq_zero_of_injective _
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ hT x hx rfl
    have hy₀ : y = 0 := hq.elim _ _
    rw [hy₀, Ext.zero_comp] at hy
    exact hy.symm

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The long exact sequence.** Let
`0 ⟶ L ⟶ M ⟶ N ⟶ 0` be an exact sequence of abelian sheaves. If `H^n(N)` and `H^(n + 1)(M)` vanish, so
does `H^(n + 1)(L)`. -/
theorem first_subsingleton {S : ShortComplex (Sheaf J Ab₁)} (hS : S.ShortExact) (n : ℕ)
    (h₃ : Subsingleton (Sheaf.H.{2} S.X₃ n)) (h₂ : Subsingleton (Sheaf.H.{2} S.X₂ (n + 1))) :
    Subsingleton (Sheaf.H.{2} S.X₁ (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hx : Ext.comp x (Ext.mk₀ S.f) (add_zero _) = 0 := h₂.elim _ _
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ hS x hx rfl
  have hy₀ : y = 0 := h₃.elim _ _
  rw [← hy, hy₀, Ext.zero_comp]

end Slice
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticHigherVanishing
