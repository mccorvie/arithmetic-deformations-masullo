module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Compare
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences

/-!
# Connecting maps and restriction along a functor of sites

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. A short exact sequence of coefficient groups gives a
short exact sequence of constant sheaves on every site, and connecting maps on cohomology. We prove that these
connecting maps commute with the restriction `restrictH` along a continuous and cocontinuous functor, and with the
comparison map `bridgeMap` between two sites which are joined in a third.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticPrimePowers
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.Cohomology.ExtComparison
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
universe w u v₁ v₂ u₁ u₂

local notation "Ab₁" => (AddCommGrpCat : Type 2)

section Abstract
variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasExt.{w} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{w} B]
  (R : A ⥤ B) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

/-- The map on extension classes given by an exact functor and maps on both sides commutes with connecting maps, for a
morphism from the image of one short exact sequence to another. -/
theorem along_extClass {X : A} {Y : B} (s : Y ⟶ R.obj X) {S : ShortComplex A} {T : ShortComplex B}
    (hS : S.ShortExact) (hT : T.ShortExact) (φ : S.map R ⟶ T) (n : ℕ) (x : Ext.{w} X S.X₃ n) :
    along.{w} R s φ.τ₁ (n + 1) (x.comp hS.extClass rfl) =
      (along.{w} R s φ.τ₃ n x).comp hT.extClass rfl := by
  change (extMapAlong.{w, w} R s S.X₁ (n + 1) _).comp (Ext.mk₀ φ.τ₁) (add_zero (n + 1)) =
    ((extMapAlong.{w, w} R s S.X₃ n x).comp (Ext.mk₀ φ.τ₃) (add_zero n)).comp hT.extClass rfl
  have h := (hS.map_of_exact R).extClass_naturality hT φ
  rw [extMapAlong_comp_extClass, Ext.comp_assoc_of_third_deg_zero, h, Ext.comp_assoc_of_second_deg_zero]

end Abstract

section Constant
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)

/-- A short exact sequence of coefficient groups gives a short exact sequence of constant sheaves. -/
theorem constant_shortExact {S : ShortComplex Ab₁} (h : S.ShortExact) :
    (S.map (constantSheaf J AddCommGrpCat.{1})).ShortExact :=
  have : PreservesFiniteLimits (constantSheaf J AddCommGrpCat.{1}) := by
    unfold constantSheaf
    infer_instance
  h.map_of_exact (constantSheaf J AddCommGrpCat.{1})

variable [HasExt.{w} (Sheaf J AddCommGrpCat.{1})]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The connecting map on the cohomology of constant sheaves for a short exact
sequence of coefficient groups. -/
@[expose] def constantDelta {S : ShortComplex Ab₁} (h : S.ShortExact) (n : ℕ) :
    Sheaf.H.{w} ((constantSheaf J AddCommGrpCat.{1}).obj S.X₃) n →+
      Sheaf.H.{w} ((constantSheaf J AddCommGrpCat.{1}).obj S.X₁) (n + 1) :=
  Sheaf.H.δ.{w} (constant_shortExact J h) n (n + 1) rfl

end Constant

section Restriction
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] (J : GrothendieckTopology C)
  (K : GrothendieckTopology D) (G : C ⥤ D) [G.IsContinuous J K] [G.IsCocontinuous J K]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{1})] [HasExt.{w} (Sheaf K AddCommGrpCat.{1})]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction along a functor of sites commutes with the connecting maps of
a short exact sequence of coefficient groups. -/
theorem restrictH_delta {S : ShortComplex Ab₁} (h : S.ShortExact) (n : ℕ)
    (x : Sheaf.H.{w} ((constantSheaf K AddCommGrpCat.{1}).obj S.X₃) n) :
    restrictH.{w} J K G (n + 1) S.X₁ (constantDelta.{w} K h n x) =
      constantDelta.{w} J h n (restrictH.{w} J K G n S.X₃ x) := by
  let φ : (S.map (constantSheaf K AddCommGrpCat.{1})).map (siteRestrict J K G) ⟶
      S.map (constantSheaf J AddCommGrpCat.{1}) :=
    { τ₁ := (constantRestrict J K G).inv.app S.X₁
      τ₂ := (constantRestrict J K G).inv.app S.X₂
      τ₃ := (constantRestrict J K G).inv.app S.X₃
      comm₁₂ := ((constantRestrict J K G).inv.naturality S.f).symm
      comm₂₃ := ((constantRestrict J K G).inv.naturality S.g).symm }
  exact along_extClass (siteRestrict J K G) _ (constant_shortExact K h) (constant_shortExact J h) φ n x

end Restriction

section Joined
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] {S : Type u} [Category.{0} S]
  {a : C ⥤ S} {b : D ⥤ S} {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasFiniteLimits D] [PreservesFiniteLimits b] {t : D}
attribute [local instance] Bridge.inFirst_cocontinuous Bridge.inSecond_cocontinuous
  Bridge.inFirst_continuous Bridge.inSecond_continuous HasExt.standard

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The comparison map between two sites joined in a third commutes with the
connecting maps of a short exact sequence of coefficient groups. -/
theorem bridgeMap_delta (h : Bridge.LiftsLocally J K a b) (ht : IsTerminal t) (hb : IsTerminal (b.obj t))
    {T : ShortComplex Ab₁} (hT : T.ShortExact) (n : ℕ)
    (x : Sheaf.H.{2} ((constantSheaf K AddCommGrpCat.{1}).obj T.X₃) n) :
    bridgeMap h ht hb (n + 1) T.X₁ (constantDelta.{2} K hT n x) =
      constantDelta.{2} J hT n (bridgeMap h ht hb n T.X₃ x) := by
  obtain ⟨y, rfl⟩ := (second_bijective h ht hb n T.X₃).2 x
  rw [← restrictH_delta, bridgeMap_restrict, bridgeMap_restrict, restrictH_delta]

end Joined

end Masullo.Complete.BettiLattices.FormalGluing.AnalyticPrimePowers
