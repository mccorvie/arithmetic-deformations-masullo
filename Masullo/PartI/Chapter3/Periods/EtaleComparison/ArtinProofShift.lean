module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofLocal
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Tracking a restriction of object cohomology through a connecting map

Consider two families of charts indexed by a site, with a map from the
second family to the first. An obstruction on the base controls the
restriction to the second family if every lift from an injective sheaf
on the base gives a lift on the total space. In positive degrees this
just says vanishing of the obstruction implies vanishing on the total
space. Degree zero allows induction starting with actual sections.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite Stacks.Cohomology.FreeYonedaUnivLE
open scoped ZeroObject

local notation "Ab₁" => (AddCommGrpCat : Type 2)
attribute [local instance] HasExt.standard

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [HasSheafify J Ab₁] [HasSheafify K Ab₁]
  {G H : C ⥤ D} [G.IsContinuous J K] [H.IsContinuous J K] (η : H ⟶ G)
local notation "R" => G.sheafPushforwardContinuous Ab₁ J K
local notation "T" => H.sheafPushforwardContinuous Ab₁ J K
local notation "α" => Functor.sheafPushforwardContinuousNatTrans η Ab₁ J K

section
variable {J} {U : C} {A : Sheaf K Ab₁} {n : ℕ}

/-- Test the restriction after any further change of base chart.
The maps from injectives allow the same predicate to cover degree zero. -/
@[expose] def Controls (a : Ext.{2} ((freeYoneda.{1} K).obj (G.obj U)) A n)
    (b : Ext.{2} ((freeYoneda.{1} J).obj U) ((T).obj A) n) : Prop :=
  ∀ {V : C} (j : V ⟶ U) {I : Sheaf K Ab₁} [Injective I] (e : I ⟶ A),
    (∃ c : Ext.{2} ((freeYoneda.{1} J).obj V) ((T).obj I) n, c.comp (Ext.mk₀ ((T).map e)) (add_zero n) =
      (Ext.mk₀ ((freeYoneda.{1} J).map j)).comp b (zero_add n)) →
    ∃ d : Ext.{2} ((freeYoneda.{1} K).obj (H.obj V)) I n, d.comp (Ext.mk₀ e) (add_zero n) =
      (Ext.mk₀ ((freeYoneda.{1} K).map (H.map j ≫ η.app U))).comp a (zero_add n)

theorem Controls.vanish {a : Ext.{2} ((freeYoneda.{1} K).obj (G.obj U)) A (n+1)}
    {b : Ext.{2} ((freeYoneda.{1} J).obj U) ((T).obj A) (n+1)} (h : Controls η a b)
    {V : C} (j : V ⟶ U) (hj : (Ext.mk₀ ((freeYoneda.{1} J).map j)).comp b (zero_add (n+1)) = 0) :
    (Ext.mk₀ ((freeYoneda.{1} K).map (H.map j ≫ η.app U))).comp a (zero_add (n+1)) = 0 := by
  obtain ⟨d, hd⟩ := h j (0 : (0 : Sheaf K Ab₁) ⟶ A)
    ⟨0, (Ext.zero_comp _ _ _ _ _).trans hj.symm⟩
  rw [Ext.eq_zero_of_injective d, Ext.zero_comp] at hd
  exact hd.symm

end

section
variable {U : C} {A : Sheaf K Ab₁}

/-- The degree-zero test follows by naturality of evaluation at the
universal section of the free sheaf. -/
theorem controls_zero (a : Ext.{2} ((freeYoneda.{1} K).obj (G.obj U)) A 0) :
    ∃ b : Ext.{2} ((freeYoneda.{1} J).obj U) ((R).obj A) 0,
      Controls η a (b.comp (Ext.mk₀ ((α).app A)) (add_zero 0)) := by
  obtain ⟨x, rfl⟩ := (Ext.mk₀_bijective.{2} _ _).surjective a
  let u := sectionsEquiv.{1} (G.obj U) A x
  let y := (sectionsEquiv.{1} U ((R).obj A)).symm u
  refine ⟨Ext.mk₀ y, ?_⟩
  intro V j I _ e hc
  obtain ⟨c, hc⟩ := hc
  obtain ⟨z, rfl⟩ := (Ext.mk₀_bijective.{2} _ _).surjective c
  rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀] at hc
  have hz := congrArg (sectionsEquiv.{1} V ((T).obj A))
    ((Ext.mk₀_bijective.{2} _ _).injective hc)
  rw [sectionsEquiv_naturality_left, sectionsEquiv_naturality, sectionsEquiv_naturality] at hz
  let t := sectionsEquiv.{1} V ((T).obj I) z
  let r := (sectionsEquiv.{1} (H.obj V) I).symm t
  refine ⟨Ext.mk₀ r, ?_⟩
  rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  apply congrArg Ext.mk₀
  apply (sectionsEquiv.{1} (H.obj V) A).injective
  rw [sectionsEquiv_naturality_left, sectionsEquiv_naturality, op_comp, A.obj.map_comp,
    ConcreteCategory.comp_apply]
  unfold r
  erw [Equiv.apply_symm_apply]
  unfold y at hz
  erw [Equiv.apply_symm_apply] at hz
  exact hz

end

section
variable {U : C} {S : ShortComplex (Sheaf K Ab₁)}
  [(H.sheafPushforwardContinuous Ab₁ J K).PreservesZeroMorphisms]
  [PreservesFiniteLimits (H.sheafPushforwardContinuous Ab₁ J K)]
  [(H.sheafPushforwardContinuous Ab₁ J K).PreservesInjectiveObjects]

/-- The exact sequence cut out by the image in the second direct image. -/
theorem push_short (h : S.ShortExact) :
    (ShortComplex.mk _ _ (cokernel.condition ((T).map S.f))).ShortExact := by
  have := h.mono_f
  exact { exact := ShortComplex.exact_cokernel _ }

/-- Descent of an obstruction across one step of an injective resolution. -/
theorem controls_shift (h : S.ShortExact) [Injective S.X₂] {n : ℕ}
    {x : Ext.{2} ((freeYoneda.{1} K).obj (G.obj U)) S.X₃ n}
    {c : Ext.{2} ((freeYoneda.{1} J).obj U) (cokernel ((T).map S.f)) n}
    (e : Controls η x (c.comp
      (Ext.mk₀ (cokernel.desc ((T).map S.f) ((T).map S.g) (S.map (T)).zero)) (add_zero n))) :
    Controls η (x.comp h.extClass rfl) (c.comp (push_short J (H := H) h).extClass rfl) := by
  intro V j I hI g hb
  obtain ⟨d, hd⟩ := hb
  have := (T).injective_obj_of_injective hI
  rw [Ext.eq_zero_of_injective d, Ext.zero_comp, ← Ext.comp_assoc _ _ _ (zero_add n) rfl
    (by rw [zero_add])] at hd
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ (push_short J (H := H) h) _ rfl hd.symm
  let m := cokernel.desc ((T).map S.f) ((T).map S.g) (S.map (T)).zero
  obtain ⟨z, hz⟩ := e j S.g ⟨y, by
    change y.comp (Ext.mk₀ ((T).map S.g)) _ =
      (Ext.mk₀ _).comp (c.comp (Ext.mk₀ m) _) _
    rw [← Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by rw [zero_add, add_zero]),
      ← hy, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    unfold m
    rw [cokernel.π_desc]⟩
  refine ⟨0, ?_⟩
  rw [Ext.zero_comp, ← Ext.comp_assoc _ _ _ (zero_add n) rfl (by rw [zero_add]), ← hz,
    Ext.comp_assoc_of_second_deg_zero, h.comp_extClass, Ext.comp_zero]

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
