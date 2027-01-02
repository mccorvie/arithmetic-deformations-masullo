module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_ProSections_Pull

/-!
# Dimension shifting along a sequence of stages

Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Lemma 3.16, p. 27. Let `U` be an object with
compatible morphisms to the images of a decreasing sequence of objects. Suppose that sections over
`U` of an inverse image are the filtered colimit of the sections over the sequence, and that the
inverse image of an injective sheaf has no higher cohomology over `U`. Then the cohomology of `U`
with coefficients in an inverse image is the filtered colimit of the cohomology of the sequence.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.ConstantSheaf Stacks.Cohomology.ExtComparison
open Masullo.Complete.BettiLattices.ProperBeta
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard
attribute [local instance] inverseLimits inverseColimits inverseAdditive post_continuous

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] (J : GrothendieckTopology C)
  (K : GrothendieckTopology D) (ν : C ⥤ D) [ν.IsContinuous J K] [PreservesFiniteLimits ν]
  [HasFiniteLimits C]

/-- The transition between two stages of a sequence. -/
@[expose] def step (T : ℕᵒᵖ ⥤ C) {m m' : ℕ} (h : m ≤ m') : T.obj (op m') ⟶ T.obj (op m) :=
  T.map (homOfLE h).op

theorem step_comp (T : ℕᵒᵖ ⥤ C) {m m' m'' : ℕ} (h : m ≤ m') (h' : m' ≤ m'') :
    step T h' ≫ step T h = step T (h.trans h') :=
  (T.map_comp _ _).symm

theorem freeMap_comp {V V' V'' : C} (f : V' ⟶ V) (g : V'' ⟶ V') :
    freeMap J g ≫ freeMap J f = freeMap J (g ≫ f) := by
  refine free_hom_ext J V'' ((freeSection_freeMap_comp J g (freeMap J f)).trans
    (Eq.trans ?_ (freeSection_freeMap J (g ≫ f)).symm))
  rw [freeSection_freeMap, op_comp, Functor.map_comp, Category.assoc]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Lemma 3.16, p. 27. Data expressing that `U` is
the limit of the images of a sequence of objects for the purpose of computing cohomology: every
section over `U` of an inverse image comes from a stage, a section at a stage which vanishes over
`U` vanishes at a later stage, and inverse images of injective sheaves are acyclic over `U`. -/
structure IsStageLimit (T : ℕᵒᵖ ⥤ C) {U : D} (u : ∀ m, U ⟶ ν.obj (T.obj (op m))) : Prop where
  comp {m m' : ℕ} (h : m ≤ m') : u m' ≫ ν.map (step T h) = u m
  lift (F : Sheaf J Ab₁) (s : ℤ₁ ⟶ ((ν.sheafPullback Ab₁ J K).obj F).obj.obj (op U)) :
    ∃ (m : ℕ) (t : ℤ₁ ⟶ F.obj.obj (op (T.obj (op m)))),
      (t ≫ unitAt J K ν F _) ≫ ((ν.sheafPullback Ab₁ J K).obj F).obj.map (u m).op = s
  vanish (F : Sheaf J Ab₁) (m : ℕ) (t : ℤ₁ ⟶ F.obj.obj (op (T.obj (op m)))) :
    (t ≫ unitAt J K ν F _) ≫ ((ν.sheafPullback Ab₁ J K).obj F).obj.map (u m).op = 0 →
      ∃ (m' : ℕ) (h : m ≤ m'), t ≫ F.obj.map (step T h).op = 0
  acyclic (F : Sheaf J Ab₁) : Injective F → ∀ n : ℕ,
    Subsingleton (Ext.{2} (freeOn K U) ((ν.sheafPullback Ab₁ J K).obj F) (n + 1))

variable {J K ν} {T : ℕᵒᵖ ⥤ C} {U : D} {u : ∀ m, U ⟶ ν.obj (T.obj (op m))}

local notation "P" => ν.sheafPullback Ab₁ J K

private theorem zero_step (hu : IsStageLimit J K ν T u) (F : Sheaf J Ab₁) :
    (∀ y : Ext.{2} (freeOn K U) ((P).obj F) 0, ∃ (m : ℕ) (x : Ext.{2} (freeOn J _) F 0),
      pullExt J K ν (u m) F 0 x = y) ∧
    ∀ (m : ℕ) (x : Ext.{2} (freeOn J (T.obj (op m))) F 0), pullExt J K ν (u m) F 0 x = 0 →
      ∃ (m' : ℕ) (h : m ≤ m'), (Ext.mk₀ (freeMap J (step T h))).comp x (zero_add 0) = 0 := by
  constructor
  · intro y
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    obtain ⟨m, t, ht⟩ := hu.lift F (freeSection K U ≫ g.hom.app (op U))
    refine ⟨m, Ext.mk₀ (ofSection J _ t), (extMapAlong_mk₀ P _ _).trans (congrArg Ext.mk₀ ?_)⟩
    refine free_hom_ext K U ((freeSection_pullFree_map J K ν (u m) _).trans (Eq.trans ?_ ht))
    exact congrArg (fun k ↦ (k ≫ _) ≫ _) (freeSection_ofSection J _ t)
  · intro m x hx
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    have h₀ : pullFree J K ν (u m) ≫ (P).map f = 0 := by
      apply (Ext.mk₀_bijective _ _).1
      exact (extMapAlong_mk₀ P (pullFree J K ν (u m)) f).symm.trans
        (hx.trans (Ext.mk₀_zero _ _).symm)
    obtain ⟨m', h, e⟩ := hu.vanish F m (freeSection J _ ≫ f.hom.app _) (by
      refine (freeSection_pullFree_map J K ν (u m) f).symm.trans ?_
      rw [h₀]
      exact comp_zero)
    refine ⟨m', h, ?_⟩
    rw [Ext.mk₀_comp_mk₀]
    have h₁ : freeMap J (step T h) ≫ f = 0 := by
      refine free_hom_ext J _ ((freeSection_freeMap_comp J _ f).trans (e.trans ?_))
      exact comp_zero.symm
    rw [h₁, Ext.mk₀_zero]

private theorem all_steps (hu : IsStageLimit J K ν T u) (n : ℕ) : ∀ F : Sheaf J Ab₁,
    (∀ y : Ext.{2} (freeOn K U) ((P).obj F) n, ∃ (m : ℕ) (x : Ext.{2} (freeOn J _) F n),
      pullExt J K ν (u m) F n x = y) ∧
    ∀ (m : ℕ) (x : Ext.{2} (freeOn J (T.obj (op m))) F n), pullExt J K ν (u m) F n x = 0 →
      ∃ (m' : ℕ) (h : m ≤ m'), (Ext.mk₀ (freeMap J (step T h))).comp x (zero_add n) = 0 := by
  have := sheaves_enoughInjectives J
  induction n with
  | zero => exact zero_step hu
  | succ n ih =>
    intro F
    let I : InjectivePresentation F := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have hP : (S.map P).ShortExact := hS.map_of_exact P
    have hi : Injective S.X₂ := I.injective
    have hv := hu.acyclic S.X₂ hi n
    constructor
    · intro y
      obtain ⟨y₀, rfl⟩ := Ext.covariant_sequence_exact₁ _ hP y (hv.elim _ _) rfl
      obtain ⟨m, x₀, rfl⟩ := (ih S.X₃).1 y₀
      exact ⟨m, x₀.comp hS.extClass rfl, extMapAlong_comp_extClass P _ hS x₀⟩
    · intro m x hx
      obtain ⟨x₀, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x (Ext.eq_zero_of_injective _) rfl
      have h₀ : (pullExt J K ν (u m) S.X₃ n x₀).comp hP.extClass rfl = 0 :=
        (extMapAlong_comp_extClass P _ hS x₀).symm.trans hx
      obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃ _ hP _ rfl h₀
      obtain ⟨m₁, w, rfl⟩ := (ih S.X₂).1 z
      let m₂ := max m m₁
      let a := (Ext.mk₀ (freeMap J (step T (le_max_left m m₁)))).comp x₀ (zero_add n)
      let b := (Ext.mk₀ (freeMap J (step T (le_max_right m m₁)))).comp w (zero_add n)
      have ha : pullExt J K ν (u m₂) S.X₃ n a = pullExt J K ν (u m) S.X₃ n x₀ :=
        pullExt_freeMap J K ν _ _ _ (hu.comp _) _ n x₀
      have hb : pullExt J K ν (u m₂) S.X₂ n b = pullExt J K ν (u m₁) S.X₂ n w :=
        pullExt_freeMap J K ν _ _ _ (hu.comp _) _ n w
      have hb' : pullExt J K ν (u m₂) S.X₃ n (b.comp (Ext.mk₀ S.g) (add_zero n)) =
          pullExt J K ν (u m) S.X₃ n x₀ :=
        (extMapAlong_comp_mk₀ P _ S.g b).trans
          ((congrArg (fun k ↦ Ext.comp k (Ext.mk₀ ((P).map S.g)) (add_zero n)) hb).trans hz)
      obtain ⟨m₃, h₃, e⟩ := (ih S.X₃).2 m₂ (a - b.comp (Ext.mk₀ S.g) (add_zero n))
        ((map_sub _ _ _).trans (sub_eq_zero.mpr (ha.trans hb'.symm)))
      refine ⟨m₃, (le_max_left m m₁).trans h₃, ?_⟩
      have e₁ : (Ext.mk₀ (freeMap J (step T h₃))).comp a (zero_add n) =
          ((Ext.mk₀ (freeMap J (step T h₃))).comp b (zero_add n)).comp (Ext.mk₀ S.g)
            (add_zero n) := by
        rw [Ext.comp_assoc_of_third_deg_zero]
        exact sub_eq_zero.mp
          ((((Ext.mk₀ (freeMap J (step T h₃))).precomp _ (zero_add n)).map_sub _ _).symm.trans e)
      have e₂ : (Ext.mk₀ (freeMap J (step T ((le_max_left m m₁).trans h₃)))).comp x₀
          (zero_add n) = (Ext.mk₀ (freeMap J (step T h₃))).comp a (zero_add n) := by
        rw [Ext.mk₀_comp_mk₀_assoc, freeMap_comp, step_comp]
      refine (Ext.comp_assoc _ _ _ (zero_add n) rfl (by lia)).symm.trans ?_
      rw [e₂, e₁, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Lemma 3.16, p. 27. Every cohomology class of
the limit with coefficients in an inverse image comes from a stage. -/
theorem IsStageLimit.pullExt_surjective (hu : IsStageLimit J K ν T u) (F : Sheaf J Ab₁) (n : ℕ)
    (y : Ext.{2} (freeOn K U) ((ν.sheafPullback Ab₁ J K).obj F) n) :
    ∃ (m : ℕ) (x : Ext.{2} (freeOn J (T.obj (op m))) F n), pullExt J K ν (u m) F n x = y :=
  (all_steps hu n F).1 y

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Lemma 3.16, p. 27. A class at a stage which
vanishes on the limit vanishes at a later stage. -/
theorem IsStageLimit.pullExt_eq_zero (hu : IsStageLimit J K ν T u) (F : Sheaf J Ab₁) (n m : ℕ)
    (x : Ext.{2} (freeOn J (T.obj (op m))) F n) (hx : pullExt J K ν (u m) F n x = 0) :
    ∃ (m' : ℕ) (h : m ≤ m'), (Ext.mk₀ (freeMap J (step T h))).comp x (zero_add n) = 0 :=
  (all_steps hu n F).2 m x hx

section Constant
variable (A : Ab₁) (n : ℕ)

private theorem stage_bijective (V : C) : Function.Bijective
    (onSlice J V ((constantRestrict (J.over V) J (Over.forget V)).inv.app A) n) :=
  @onSlice_bijective _ _ J V _ _ _
    ((constantRestrict (J.over V) J (Over.forget V)).app A).isIso_inv n

private theorem limit_bijective (U : D) (t : IsTerminal (ν.obj (⊤_ C))) : Function.Bijective
    (onSlice K U ((toSlice K U).map ((constantIso J K ν terminalIsTerminal t).hom.app A) ≫
      (constantRestrict (K.over U) K (Over.forget U)).inv.app A) n) :=
  @onSlice_bijective _ _ K U _ _ _
    (((toSlice K U).mapIso ((constantIso J K ν terminalIsTerminal t).app A)) ≪≫
      ((constantRestrict (K.over U) K (Over.forget U)).app A).symm).isIso_hom n

private theorem terminal_image : Nonempty (IsTerminal (ν.obj (⊤_ C))) :=
  ⟨terminalIsTerminal.isTerminalObj ν _⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The pullback to the limit does not change if a class
is first restricted to a later stage. -/
theorem pullOver_restrictOver {V V' : C} {U : D} (f : V' ⟶ V) (u' : U ⟶ ν.obj V')
    (u : U ⟶ ν.obj V) (h : u' ≫ ν.map f = u)
    (x : Sheaf.H.{2} ((constantSheaf (J.over V) Ab₁).obj A) n) :
    pullOver J K ν u' n A (restrictOver.{2} J f n A x) = pullOver J K ν u n A x := by
  obtain ⟨t⟩ := terminal_image (ν := ν)
  obtain ⟨y, rfl⟩ := (stage_bijective A n V).2 x
  refine (congrArg _ (restrictOver_onSlice J f A n y)).trans ?_
  refine (pullOver_onSlice J K ν u' t A n _).trans (Eq.trans ?_
    (pullOver_onSlice J K ν u t A n y).symm)
  exact congrArg _ (pullExt_freeMap J K ν f u' u h _ n y)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Lemma 3.16, p. 27. In every degree a class of
the constant sheaf on the limit is the pullback of a class at a stage. -/
theorem IsStageLimit.pullOver_surjective (hu : IsStageLimit J K ν T u)
    (y : Sheaf.H.{2} ((constantSheaf (K.over U) Ab₁).obj A) n) :
    ∃ (m : ℕ) (x : Sheaf.H.{2} ((constantSheaf (J.over (T.obj (op m))) Ab₁).obj A) n),
      pullOver J K ν (u m) n A x = y := by
  obtain ⟨t⟩ := terminal_image (ν := ν)
  obtain ⟨z, rfl⟩ := (limit_bijective (J := J) (K := K) A n U t).2 y
  obtain ⟨m, x, rfl⟩ := hu.pullExt_surjective _ n z
  exact ⟨m, _, pullOver_onSlice J K ν (u m) t A n x⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Lemma 3.16, p. 27. In every degree a class of
the constant sheaf at a stage whose pullback to the limit vanishes is zero at a later stage. -/
theorem IsStageLimit.pullOver_eq_zero (hu : IsStageLimit J K ν T u) (m : ℕ)
    (x : Sheaf.H.{2} ((constantSheaf (J.over (T.obj (op m))) Ab₁).obj A) n)
    (hx : pullOver J K ν (u m) n A x = 0) :
    ∃ (m' : ℕ) (h : m ≤ m'), restrictOver.{2} J (step T h) n A x = 0 := by
  obtain ⟨t⟩ := terminal_image (ν := ν)
  obtain ⟨y, rfl⟩ := (stage_bijective A n (T.obj (op m))).2 x
  have h₀ := (pullOver_onSlice J K ν (u m) t A n y).symm.trans hx
  have h₁ := (limit_bijective (J := J) (K := K) A n U t).1 (h₀.trans (map_zero _).symm)
  obtain ⟨m', h, e⟩ := hu.pullExt_eq_zero _ n m y h₁
  exact ⟨m', h, (restrictOver_onSlice J (step T h) A n y).trans
    ((congrArg _ e).trans (map_zero _))⟩

end Constant
end Masullo.Complete.BettiLattices.FormalGluing.KummerCircle
