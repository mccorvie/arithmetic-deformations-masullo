module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofShift
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# A relative cohomological dimension one criterion

It suffices to kill degree one locally on the base by the given
change of family. We need local vanishing in degrees above one only
on the original family. Its higher direct image bounds do not have
to be checked again for the new family.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite Stacks.Cohomology.FreeYonedaUnivLE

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
variable {U : C} {A : Sheaf K Ab₁}

/-- The family has cohomological dimension at most one through the
given bound, expressed by local vanishing on the base. -/
@[expose] def AboveOne (G : C ⥤ D) (A : Sheaf K Ab₁) (n : ℕ) : Prop :=
  ∀ q : ℕ, q + 2 ≤ n → ∀ (U : C)
    (x : Ext.{2} ((freeYoneda.{1} K).obj (G.obj U)) A (q+2)), killingSieve G x ∈ J U

/-- The map of families kills first cohomology locally on the base. -/
@[expose] def KillsFirst (A : Sheaf K Ab₁) : Prop :=
  ∀ (U : C) (x : Ext.{2} ((freeYoneda.{1} K).obj (G.obj U)) A 1),
    killingSieve H ((Ext.mk₀ ((freeYoneda.{1} K).map (η.app U))).comp x (zero_add 1)) ∈ J U

theorem Effaces.first {n : ℕ} (e : Effaces J G A (n+1)) : KillsFirst J η A := by
  intro U x
  refine J.superset_covering ?_ (e 0 (Nat.zero_lt_succ _) U x)
  intro V f hf
  change (Ext.mk₀ _).comp ((Ext.mk₀ _).comp x _) _ = 0
  rw [Ext.mk₀_comp_mk₀_assoc, ← Functor.map_comp, η.naturality, Functor.map_comp,
    ← Ext.mk₀_comp_mk₀_assoc]
  change (Ext.mk₀ _).comp x _ = 0 at hf
  rw [hf, Ext.comp_zero]

theorem AboveOne.shift {S : ShortComplex (Sheaf K Ab₁)}
    (h : S.ShortExact) [Injective S.X₂] {n : ℕ} (e : AboveOne J G S.X₁ (n+1)) :
    Effaces J G S.X₃ n := by
  intro i hi U x
  refine J.superset_covering ?_ (e i (Nat.succ_le_succ hi) U (x.comp h.extClass rfl))
  intro V f hf
  change (Ext.mk₀ _).comp (x.comp h.extClass rfl) (zero_add (i+2)) = 0 at hf
  rw [← Ext.comp_assoc _ _ _ (zero_add (i+1)) rfl (by rw [zero_add])] at hf
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ h _ rfl hf
  rw [Ext.eq_zero_of_injective y, Ext.zero_comp] at hy
  exact hy.symm
end

section
variable [J.HasSheafCompose (forget Ab₁)]

private theorem factor_of_local {A B E : Sheaf J Ab₁} (g : E ⟶ B) (u : A ⟶ B)
    (h : ∀ (U : C) (s : A.obj.obj (op U)),
      Presheaf.imageSieve g.hom (u.hom.app _ s) ∈ J U)
    {I : Sheaf J Ab₁} (m : I ⟶ B) [Mono m] (p : E ⟶ I) (e : p ≫ m = g) :
    ∃ v : A ⟶ I, v ≫ m = u := by
  have hs : Presieve.IsSeparated J ((cokernel m).obj ⋙ forget Ab₁) := by
    apply Presieve.IsSheaf.isSeparated
    rw [← isSheaf_iff_isSheaf_of_type]
    exact ((sheafCompose J (forget Ab₁)).obj (cokernel m)).property
  have he : u ≫ cokernel.π m = 0 := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    obtain ⟨U⟩ := U
    apply ConcreteCategory.hom_ext
    intro s
    change (cokernel.π m).hom.app _ (u.hom.app _ s) = 0
    apply (hs _ (h U s)).ext
    rintro V f ⟨t, ht⟩
    change (cokernel m).obj.map f.op ((cokernel.π m).hom.app _ (u.hom.app _ s)) =
      (cokernel m).obj.map f.op 0
    rw [map_zero, ← ConcreteCategory.comp_apply, ← (cokernel.π m).hom.naturality,
      ConcreteCategory.comp_apply, ← ht, ← ConcreteCategory.comp_apply]
    have hz : g ≫ cokernel.π m = 0 := by
      rw [← e, Category.assoc, cokernel.condition, comp_zero]
    exact ConcreteCategory.congr_hom
      (congrArg (fun q : E ⟶ cokernel m => q.hom.app (op V)) hz) t
  exact ⟨_, (ShortComplex.exact_cokernel m).lift_f u he⟩

variable {S : ShortComplex (Sheaf K Ab₁)}

private theorem local_lifts (h : S.ShortExact) (e : KillsFirst J η S.X₁) (U : C)
    (s : ((R).obj S.X₃).obj.obj (op U)) :
    Presheaf.imageSieve ((T).map S.g).hom (((α).app S.X₃).hom.app _ s) ∈ J U := by
  let x := (sectionsEquiv.{1} (G.obj U) S.X₃).symm s
  refine J.superset_covering ?_ (e U ((Ext.mk₀ x).comp h.extClass rfl))
  intro V f hf
  change (Ext.mk₀ _).comp ((Ext.mk₀ _).comp ((Ext.mk₀ x).comp h.extClass rfl) _) _ = 0 at hf
  rw [Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc] at hf
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ h _ rfl hf
  obtain ⟨v, rfl⟩ := (Ext.mk₀_bijective.{2} _ _).surjective y
  rw [Ext.mk₀_comp_mk₀] at hy
  have hv := (Ext.mk₀_bijective.{2} _ _).injective hy
  refine ⟨sectionsEquiv.{1} (H.obj V) S.X₂ v, ?_⟩
  change S.g.hom.app _ (sectionsEquiv.{1} (H.obj V) S.X₂ v) =
    S.X₃.obj.map (H.map f).op (S.X₃.obj.map (η.app U).op s)
  rw [← sectionsEquiv_naturality, hv, Category.assoc, sectionsEquiv_naturality_left,
    sectionsEquiv_naturality_left]
  unfold x
  erw [Equiv.apply_symm_apply]

variable [(H.sheafPushforwardContinuous Ab₁ J K).PreservesZeroMorphisms]
  [PreservesFiniteLimits (H.sheafPushforwardContinuous Ab₁ J K)]

/-- The degree-one condition is precisely what is needed to factor
the map on sections through the image of the preceding differential. -/
theorem KillsFirst.factor (h : S.ShortExact) (e : KillsFirst J η S.X₁) :
    ∃ v : (R).obj S.X₃ ⟶ cokernel ((T).map S.f),
      v ≫ cokernel.desc ((T).map S.f) ((T).map S.g) (S.map (T)).zero = (α).app S.X₃ ∧
      (α).app S.X₂ ≫ cokernel.π ((T).map S.f) = (R).map S.g ≫ v := by
  let m := cokernel.desc ((T).map S.f) ((T).map S.g) (S.map (T)).zero
  have : Mono m := (h.exact.map_of_mono_of_preservesKernel (T) h.mono_f
    inferInstance).mono_cokernelDesc
  obtain ⟨v, hv⟩ := factor_of_local J ((T).map S.g) ((α).app S.X₃)
    (local_lifts J η h e) m (cokernel.π _) (cokernel.π_desc _ _ _)
  refine ⟨v, hv, (cancel_mono m).mp ?_⟩
  rw [Category.assoc, Category.assoc, hv, (α).naturality]
  unfold m
  rw [cokernel.π_desc]
end

section
variable [J.HasSheafCompose (forget Ab₁)] [EnoughInjectives (Sheaf K Ab₁)]
  [(H.sheafPushforwardContinuous Ab₁ J K).PreservesZeroMorphisms]
  [PreservesFiniteLimits (H.sheafPushforwardContinuous Ab₁ J K)]
  [(H.sheafPushforwardContinuous Ab₁ J K).PreservesInjectiveObjects]
  [(G.sheafPushforwardContinuous Ab₁ J K).PreservesZeroMorphisms]
  [PreservesFiniteLimits (G.sheafPushforwardContinuous Ab₁ J K)]
  {U : C} {A : Sheaf K Ab₁}

private theorem controls_of_effaces (n : ℕ) (e : Effaces J G A n)
    (a : Ext.{2} ((freeYoneda.{1} K).obj (G.obj U)) A n) :
    ∃ b : Ext.{2} ((freeYoneda.{1} J).obj U) ((R).obj A) n,
      Controls η a (b.comp (Ext.mk₀ ((α).app A)) (add_zero n)) := by
  induction n generalizing A with
  | zero => exact controls_zero J η a
  | succ n ih =>
    let I : InjectivePresentation A := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have h : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have : Injective S.X₂ := I.injective
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ _ h a (Ext.eq_zero_of_injective _) rfl
    obtain ⟨b, hb⟩ := ih (e.shift h) x
    obtain ⟨v, hv, hv₂⟩ := KillsFirst.factor J η h (e.first J η)
    have g : (S.map (R)).ShortExact := {
      exact := h.exact.map_of_mono_of_preservesKernel (R) h.mono_f inferInstance
      mono_f := (R).map_mono S.f
      epi_g := e.epi h }
    let D := ShortComplex.mk _ _ (cokernel.condition ((T).map S.f))
    let φ : S.map (R) ⟶ D := ⟨(α).app _, (α).app _, v, ((α).naturality S.f).symm, hv₂⟩
    have hc : Controls η (x.comp h.extClass rfl)
        ((b.comp (Ext.mk₀ v) (add_zero n)).comp (push_short J (H := H) h).extClass rfl) :=
      controls_shift J η h (x := x) (c := b.comp (Ext.mk₀ v) (add_zero n)) (by
        rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hv]
        exact hb)
    refine ⟨b.comp g.extClass rfl, ?_⟩
    rw [← hx, Ext.comp_assoc_of_third_deg_zero]
    have hn := g.extClass_naturality.{2} (push_short J (H := H) h) φ
    rw [show (α).app A = φ.τ₁ from rfl, hn, ← Ext.comp_assoc_of_second_deg_zero]
    exact @hc

/-- An elementary form of the Leray argument. For a class on the
first family there is a single class on the base, with coefficients
in the direct image from the second family. Any further base chart
killing that obstruction kills the given class on the second family. -/
theorem relative_descent (n : ℕ) (e : AboveOne J G A (n+1)) (h₁ : KillsFirst J η A)
    (a : Ext.{2} ((freeYoneda.{1} K).obj (G.obj U)) A (n+1)) :
    ∃ b : Ext.{2} ((freeYoneda.{1} J).obj U) ((T).obj A) (n+1),
      ∀ {V : C} (j : V ⟶ U), (Ext.mk₀ ((freeYoneda.{1} J).map j)).comp b (zero_add (n+1)) = 0 →
        (Ext.mk₀ ((freeYoneda.{1} K).map (H.map j ≫ η.app U))).comp a (zero_add (n+1)) = 0 := by
  let I : InjectivePresentation A := Classical.arbitrary _
  let S := ShortComplex.mk _ _ (cokernel.condition I.f)
  have h : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
  have : Injective S.X₂ := I.injective
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ _ h a (Ext.eq_zero_of_injective _) rfl
  obtain ⟨b, hb⟩ := controls_of_effaces J η n (e.shift J h) x
  obtain ⟨v, hv, -⟩ := KillsFirst.factor J η h h₁
  have hc : Controls η (x.comp h.extClass rfl)
      ((b.comp (Ext.mk₀ v) (add_zero n)).comp (push_short J (H := H) h).extClass rfl) :=
    controls_shift J η h (x := x) (c := b.comp (Ext.mk₀ v) (add_zero n)) (by
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hv]
      exact hb)
  rw [← hx]
  exact ⟨_, fun j hj => hc.vanish η j hj⟩
end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
