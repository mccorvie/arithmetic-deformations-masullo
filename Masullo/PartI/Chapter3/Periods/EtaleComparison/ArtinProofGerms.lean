module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofPoint
import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# Local lifts and equality of germs on a classical chart

We use the topology of the total space of each chart. Agreement near
a point can be witnessed by any chart over that point.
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

section

/-- An open part of a classical chart, still viewed over the original base. -/
@[expose] def part (U : Loc(T)) (O : Opens U.left) : Loc(T) :=
  MorphismProperty.Over.mk ⊤ (O.inclusion' ≫ U.hom)
    ((show IsLocalHomeomorph U.hom from U.prop).comp O.isOpenEmbedding.isLocalHomeomorph)

/-- Inclusion of the open part. -/
@[expose] def inc (U : Loc(T)) (O : Opens U.left) : part U O ⟶ U :=
  MorphismProperty.Over.homMk O.inclusion' rfl trivial

theorem inc_injective (O : Opens U.left) : Function.Injective (inc U O).left :=
  O.isOpenEmbedding.injective

/-- Any map with image in an open part factors through the inclusion. -/
theorem fac_inc (k : V ⟶ U) (O : Opens U.left) (h : ∀ x, k.left x ∈ O) :
    ∃ i : V ⟶ part U O, i ≫ inc U O = k := by
  let u : V.left ⟶ (part U O).left := TopCat.ofHom
    ⟨fun x => (⟨k.left x, h x⟩ : O), k.left.hom.continuous.subtype_mk h⟩
  have hu : u ≫ (inc U O).left = k.left := rfl
  have he : u ≫ (part U O).hom = V.hom := by
    rw [← MorphismProperty.Over.w (inc U O), ← Category.assoc, hu, MorphismProperty.Over.w]
  exact ⟨MorphismProperty.Over.homMk u he trivial, MorphismProperty.Over.Hom.ext hu⟩

theorem cancel_left {i : V ⟶ U} (hi : Function.Injective i.left)
    {f g : W ⟶ V} (h : f ≫ i = g ≫ i) : f = g := by
  apply MorphismProperty.Over.Hom.ext
  apply TopCat.ext
  intro w
  apply hi
  exact congrArg (fun a : W ⟶ U => a.left w) h

private theorem local_map (i : V ⟶ U) : IsLocalHomeomorph i.left :=
  show localHomeo i.left from localHomeo.of_postcomp i.left U.hom U.prop
    (by rw [MorphismProperty.Over.w i]; exact V.prop)

/-- Sections of an epimorphic image lift on open subsets of the chart. -/
theorem open_lift (g : E ⟶ F) [Epi g] (s : F.obj.obj (op U)) (x : U.left) :
    ∃ (O : Opens U.left) (t : E.obj.obj (op (part U O))),
      x ∈ O ∧ g.hom.app _ t = F.obj.map (inc U O).op s := by
  have : Sheaf.IsLocallySurjective g := (Sheaf.isLocallySurjective_iff_epi' Ab₁ g).mpr inferInstance
  obtain ⟨V, f, ⟨t, ht⟩, v, rfl⟩ := Presheaf.imageSieve_mem K g.hom s x
  let h := local_map f
  let e := h.localInverseAt v
  let O : Opens U.left := ⟨e.source, e.open_source⟩
  let i : (part U O).left ⟶ V.left :=
    TopCat.ofHom ⟨fun y : O => e y.val, continuousOn_iff_continuous_domRestrict.mp e.continuousOn⟩
  have hi : i ≫ f.left = (inc U O).left :=
    TopCat.ext fun y => h.apply_localInverseAt_of_mem y.property
  let j : part U O ⟶ V := MorphismProperty.Over.homMk i
    (by rw [← MorphismProperty.Over.w f, ← Category.assoc, hi, MorphismProperty.Over.w]) trivial
  have hj : j ≫ f = inc U O := MorphismProperty.Over.Hom.ext hi
  refine ⟨O, E.obj.map j.op t, h.apply_self_mem_localInverseAt_source, ?_⟩
  rw [← hj, op_comp, F.obj.map_comp, ConcreteCategory.comp_apply, ← ht]
  exact ConcreteCategory.congr_hom (g.hom.naturality j.op) t

end

section
variable {Z : Loc(T)} {i : V ⟶ U} {j : W ⟶ U} {k : Z ⟶ U}
  {a : E.obj.obj (op V)} {b : E.obj.obj (op W)} {c : E.obj.obj (op Z)} {x : U.left}

/-- Two sections agree on a common neighbourhood over the point. -/
@[expose] def Agree (E : Sheaf K Ab₁) (i : V ⟶ U) (j : W ⟶ U)
    (a : E.obj.obj (op V)) (b : E.obj.obj (op W)) (x : U.left) : Prop :=
  ∃ (R : Loc(T)) (f : R ⟶ V) (g : R ⟶ W), f ≫ i = g ≫ j ∧
    x ∈ Set.range (f ≫ i).left ∧ E.obj.map f.op a = E.obj.map g.op b

theorem Agree.isOpen : IsOpen {x | Agree E i j a b x} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨R, f, g, e, hx, h⟩
  exact ⟨_, fun _ hy => ⟨R, f, g, e, hy, h⟩, (local_map (f ≫ i)).isOpenMap.isOpen_range, hx⟩

theorem Agree.refl (a : E.obj.obj (op V)) (h : x ∈ Set.range i.left) :
    Agree E i i a a x := ⟨V, 𝟙 _, 𝟙 _, rfl, by rw [Category.id_comp]; exact h, rfl⟩

theorem Agree.symm (h : Agree E i j a b x) : Agree E j i b a x := by
  obtain ⟨R, f, g, e, hx, h⟩ := h
  exact ⟨R, g, f, e.symm, e ▸ hx, h.symm⟩

private theorem lift_pair (i : V ⟶ U) (j : W ⟶ U) (v : V.left) (w : W.left)
    (h : i.left v = j.left w) :
    ∃ z : (pullback i j).left, (pullback.fst i j).left z = v ∧ (pullback.snd i j).left z = w :=
  let G := MorphismProperty.Over.forget localHomeo ⊤ T
  Types.exists_of_isPullback ((((IsPullback.of_hasPullback i j).map G).map
    (Over.forget T)).map (forget TopCat)) v w h

theorem Agree.trans (h : Agree E i j a b x) (h₂ : Agree E j k b c x)
    (hj : Function.Injective j.left) : Agree E i k a c x := by
  obtain ⟨R, f, g, e, ⟨r, hr⟩, h⟩ := h
  obtain ⟨S, p, q, d, ⟨s, hs⟩, h₂⟩ := h₂
  rw [e] at hr
  obtain ⟨z, hz, -⟩ := lift_pair g p r s (hj (hr.trans hs.symm))
  refine ⟨_, pullback.fst g p ≫ f, pullback.snd g p ≫ q, ?_, ⟨z, ?_⟩, ?_⟩
  · rw [Category.assoc, Category.assoc, e, ← d, pullback.condition_assoc]
  · rw [Category.assoc, e]
    exact (congrArg (g ≫ j).left hz).trans hr
  · rw [op_comp, op_comp, E.obj.map_comp, E.obj.map_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, h, ← h₂, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, ← E.obj.map_comp, ← E.obj.map_comp, ← op_comp, ← op_comp,
      pullback.condition]

/-- Agreement at all points detects equality after a common restriction. -/
theorem eq_of_agree (hi : Function.Injective i.left) (hj : Function.Injective j.left)
    (p : Z ⟶ V) (q : Z ⟶ W) (e : p ≫ i = q ≫ j)
    (h : ∀ z : Z.left, Agree E i j a b ((p ≫ i).left z)) :
    E.obj.map p.op a = E.obj.map q.op b := by
  have hs : Presieve.IsSeparated K (E.obj ⋙ forget Ab₁) := by
    apply Presieve.IsSheaf.isSeparated
    rw [← isSheaf_iff_isSheaf_of_type]
    exact ((sheafCompose K (forget Ab₁)).obj E).property
  let S := Presheaf.equalizerSieve («F» := E.obj) (E.obj.map p.op a) (E.obj.map q.op b)
  have hc : S ∈ (K) Z := by
    intro z
    obtain ⟨R, f, g, d, ⟨r, hr⟩, he⟩ := h z
    obtain ⟨w, hw, -⟩ := lift_pair p f z r (hi hr.symm)
    let u := pullback.fst p f
    let v := pullback.snd p f
    have hp : u ≫ p = v ≫ f := pullback.condition
    have hq : u ≫ q = v ≫ g := cancel_left hj (by
      rw [Category.assoc, ← e, ← Category.assoc, hp, Category.assoc, d, Category.assoc])
    refine ⟨_, u, ?_, w, hw⟩
    change E.obj.map u.op _ = E.obj.map u.op _
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← E.obj.map_comp,
      ← E.obj.map_comp, ← op_comp, ← op_comp, hp, hq, op_comp, op_comp, E.obj.map_comp,
      E.obj.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, he]
  exact (hs S hc).ext (fun _ _ hf => hf)

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
