module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofGlue
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianSheaves

/-!
# Effacing first cohomology by finite topological coverings

A boundary presentation makes the class the obstruction to lifting one
section. All local lifts are parametrized on germs by translation by
the finite constant kernel. This construction takes place on the
classical site alone.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite TopologicalSpace EtaleToClassicalSite
open Stacks.Cohomology.FreeYonedaUnivLE
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Loc(" T ")" => localHomeo.Over ⊤ T
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance high] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

variable {T : TopCat.{0}} {U V W : Loc(T)}
local notation "K" => localTopology T
variable {E F : Sheaf (localTopology T) Ab₁}
attribute [local instance] HasExt.standard

section
private theorem mono_sections (g : E ⟶ F) [Mono g] :
    Function.Injective (g.hom.app (op U)) := by
  intro a b h
  obtain ⟨a, rfl⟩ := (sectionsEquiv.{1} U E).surjective a
  obtain ⟨b, rfl⟩ := (sectionsEquiv.{1} U E).surjective b
  rw [← sectionsEquiv_naturality, ← sectionsEquiv_naturality] at h
  exact congrArg _ ((cancel_mono g).mp ((sectionsEquiv.{1} U F).injective h))

private theorem exact_sections {S : ShortComplex (Sheaf K Ab₁)} (h : S.ShortExact)
    (a : S.X₂.obj.obj (op U)) (ha : S.g.hom.app _ a = 0) :
    ∃ b : S.X₁.obj.obj (op U), S.f.hom.app _ b = a := by
  have := h.mono_f
  obtain ⟨u, rfl⟩ := (sectionsEquiv.{1} U S.X₂).surjective a
  rw [← sectionsEquiv_naturality] at ha
  have hu : u ≫ S.g = 0 := (sectionsEquiv.{1} U S.X₃).injective
    (ha.trans (map_zero (sectionsAddEquiv.{1} U S.X₃)).symm)
  refine ⟨sectionsEquiv.{1} U S.X₁ (h.exact.lift u hu), ?_⟩
  rw [← sectionsEquiv_naturality, h.exact.lift_f]
end

section
variable {A : Ab₁}
local notation "C" => Functor.obj (constantSheaf K Ab₁) A
local notation "η" => toSheafify K (Functor.obj (Functor.const (Loc(T))ᵒᵖ) A)

variable (f : (constantSheaf (localTopology T) Ab₁).obj A ⟶ E) [Mono f]
local notation "g" => cokernel.π f

private def translate (t : E.obj.obj (op V)) (a : A) : E.obj.obj (op V) :=
  t + f.hom.app _ ((η).app _ a)

private theorem translate_map (t : E.obj.obj (op V)) (a : A) (j : W ⟶ V) :
    E.obj.map j.op (translate f t a) = translate f (E.obj.map j.op t) a := by
  have he : (C).obj.map j.op ((η).app _ a) = (η).app _ a :=
    (ConcreteCategory.congr_hom ((η).naturality j.op) a).symm
  unfold translate
  rw [map_add, ← ConcreteCategory.comp_apply, ← f.hom.naturality, ConcreteCategory.comp_apply, he]

private theorem translate_lift (t : E.obj.obj (op V)) (a : A) :
    (g).hom.app _ (translate f t a) = (g).hom.app _ t := by
  have h : f.hom.app (op V) ≫ (g).hom.app (op V) = 0 :=
    congrArg (fun u : (C) ⟶ cokernel f => u.hom.app (op V)) (cokernel.condition f)
  unfold translate
  rw [map_add, ← ConcreteCategory.comp_apply, h]
  exact add_zero _

private theorem translate_unique (i : V ⟶ U) (hi : Function.Injective i.left)
    (t : E.obj.obj (op V)) (a b : A) (x : U.left)
    (h : Agree E i i (translate f t a) (translate f t b) x) : a = b := by
  obtain ⟨Z, r, s, e, ⟨z, -⟩, h⟩ := h
  rw [cancel_left hi e, translate_map, translate_map] at h
  exact constant_injective A (U := Z) z (mono_sections f (add_left_cancel h))

private theorem translate_exists (i : V ⟶ U) (j : W ⟶ U)
    (t : E.obj.obj (op V)) (u : E.obj.obj (op W)) (s : (cokernel f).obj.obj (op U))
    (ht : (g).hom.app _ t = (cokernel f).obj.map i.op s)
    (hu : (g).hom.app _ u = (cokernel f).obj.map j.op s)
    (x : U.left) (hx : x ∈ Set.range i.left) (hy : x ∈ Set.range j.left) :
    ∃ b : A, Agree E i j t (translate f u b) x := by
  let r := pullback.fst i j
  let q := pullback.snd i j
  have e : r ≫ i = q ≫ j := pullback.condition
  have h : (g).hom.app _ (E.obj.map r.op t - E.obj.map q.op u) = 0 := by
    rw [map_sub, sub_eq_zero, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      (g).hom.naturality, (g).hom.naturality, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, ht, hu, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← (cokernel f).obj.map_comp, ← (cokernel f).obj.map_comp, ← op_comp, ← op_comp, e]
  let S := ShortComplex.mk _ _ (cokernel.condition f)
  have hs : S.ShortExact := { exact := ShortComplex.exact_cokernel f }
  obtain ⟨b, hb⟩ := exact_sections hs (U := pullback i j) _ h
  change f.hom.app _ b = _ at hb
  obtain ⟨v, hv⟩ := hx
  obtain ⟨w, hw⟩ := hy
  let G := MorphismProperty.Over.forget localHomeo ⊤ T
  have sq := (((IsPullback.of_hasPullback i j).map G).map (Over.forget T)).map (forget TopCat)
  obtain ⟨z, hz, -⟩ := Types.exists_of_isPullback sq v w (hv.trans hw.symm)
  obtain ⟨L, l, ⟨a, ha⟩, y, hy⟩ := Presheaf.imageSieve_mem K (η) b z
  refine ⟨a, L, l ≫ r, l ≫ q, by rw [Category.assoc, Category.assoc, e], ⟨y, ?_⟩, ?_⟩
  · exact (congrArg (r ≫ i).left hy).trans ((congrArg i.left hz).trans hv)
  · rw [translate_map, op_comp, op_comp, E.obj.map_comp, E.obj.map_comp,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    unfold translate
    have h₁ : f.hom.app _ ((η).app (op L) a) = E.obj.map l.op (f.hom.app _ b) := by
      rw [ha]
      exact ConcreteCategory.congr_hom (f.hom.naturality l.op) b
    rw [h₁, hb, map_sub, add_sub_cancel]

/-- An epimorphism with finite constant kernel has the section lifting
property after passage to a surjective finite topological covering. -/
theorem constant_kernel_lift [Finite A] (s : (cokernel f).obj.obj (op U)) :
    ∃ (V : Loc(T)) (p : V ⟶ U), IsCoveringMap p.left ∧ Function.Surjective p.left ∧
      (∀ x, Finite (p.left ⁻¹' {x})) ∧
      ∃ t : E.obj.obj (op V), (g).hom.app _ t = (cokernel f).obj.map p.op s := by
  choose O t ht using open_lift (g) s
  refine finite_lift (g) s O (fun i => translate f (t i)) (fun x => ⟨x, (ht x).1⟩)
    (fun i a => (translate_lift f (t i) a).trans (ht i).2) ?_
  intro i j x hi hj a
  obtain ⟨b, hb⟩ := translate_exists f (inc U (O i)) (inc U (O j)) (translate f (t i) a)
    (t j) s ((translate_lift f _ _).trans (ht i).2) (ht j).2 x ⟨⟨x, hi⟩, rfl⟩ ⟨⟨x, hj⟩, rfl⟩
  exact ⟨b, hb, fun c hc => translate_unique f _ (inc_injective _) _ _ _ _
    (hc.symm.trans hb (inc_injective _))⟩
end

/-- Every degree-one class with finite constant coefficients dies on
a surjective finite covering of the given classical chart. -/
theorem finite_cover_one (A : Ab₁) [Finite A]
    (a : Ext.{2} ((freeYoneda.{1} K).obj U) ((constantSheaf K Ab₁).obj A) 1) :
    ∃ (V : Loc(T)) (p : V ⟶ U), IsCoveringMap p.left ∧ Function.Surjective p.left ∧
      (∀ x, Finite (p.left ⁻¹' {x})) ∧
      (Ext.mk₀ ((freeYoneda.{1} K).map p)).comp a (zero_add 1) = 0 := by
  have : IsGrothendieckAbelian.{1} (Sheaf K Ab₁) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall_of_hasSheafify _ _
  let I : InjectivePresentation ((constantSheaf K Ab₁).obj A) := Classical.arbitrary _
  let S := ShortComplex.mk _ _ (cokernel.condition I.f)
  have h : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
  have : Injective S.X₂ := I.injective
  obtain ⟨u, hu⟩ := Ext.covariant_sequence_exact₁ _ h a (Ext.eq_zero_of_injective _) (n₀ := 0) rfl
  obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective.{2} _ _).surjective u
  obtain ⟨V, p, hp, he, hf, t, ht⟩ :=
    constant_kernel_lift I.f (U := U) (sectionsEquiv.{1} U S.X₃ s)
  refine ⟨V, p, hp, he, hf, ?_⟩
  let r := (sectionsEquiv.{1} V S.X₂).symm t
  have hr : (freeYoneda.{1} K).map p ≫ s = r ≫ S.g := by
    apply (sectionsEquiv.{1} V S.X₃).injective
    rw [sectionsEquiv_naturality_left, sectionsEquiv_naturality]
    exact ht.symm.trans (congrArg (S.g.hom.app (op V))
      ((sectionsEquiv.{1} V S.X₂).apply_symm_apply t).symm)
  rw [← hu, Ext.mk₀_comp_mk₀_assoc, hr, ← Ext.mk₀_comp_mk₀_assoc, h.comp_extClass, Ext.comp_zero]

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
