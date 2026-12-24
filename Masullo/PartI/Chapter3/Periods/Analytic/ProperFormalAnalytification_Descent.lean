module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Charts
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.GlueMorphisms
public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Local constructions on affinoid tests

All open maps used below are open immersions of pre-adic spaces. We use the
sheaf gluing theorem to descend maps and the affinoid basis for refinement.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.Analytification

open TauCeti CategoryTheory CategoryTheory.Limits TopologicalSpace
open PreAdicSpace

namespace Local

variable {X Y Z : PreAdicSpace.{0}}

private theorem inc_apply (hX : isAdic X) (U : Opens X)
    (x : X.restrict U.isOpenEmbedding) :
    (X.ofRestrict U.isOpenEmbedding).base x = x.val := by
  have h := AdicSpace.ofRestrict_base_apply ⟨X, hX⟩ U x
  rw [AdicSpace.ofRestrict_hom] at h
  exact h

/-- A complete affinoid neighbourhood inside any prescribed open neighbourhood. -/
theorem near (hX : isAdic X) {U : Set X} (ho : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ (B : Test) (u : B.space.obj ⟶ X),
      IsOpenImmersion u ∧ x ∈ Set.range u.base ∧ Set.range u.base ⊆ U := by
  let O : Opens X := ⟨U, ho⟩
  have hl := isAdic_restrict O.isOpenEmbedding hX
  let a : X.restrict O.isOpenEmbedding := ⟨x, hx⟩
  obtain ⟨V, hv, ha⟩ := hl.isLocallyAffinoid a
  obtain ⟨D, _, _, _, _, _, _, _, S, P, hp, hs, ⟨e⟩⟩ :=
    hl.isSheafy.exists_complete_isSheaf_of_mem_affinoidOpens hv
  have hS := (Huber.isSheafyForEveryPresentation_iff_isRingOfIntegralElements_and_isSheaf
    P).mpr ⟨S.isRingOfIntegralElements, hs⟩
  let B : Test := { R := D, pair := S, sheaf := hS }
  let k : B.space.obj ≅ (X.restrict O.isOpenEmbedding).restrict V.isOpenEmbedding :=
    (ObjectProperty.ι isAdic).mapIso (AdicSpace.ofPairIsoOfPresentation S hS P hp) ≪≫ e.symm
  let i := (X.restrict O.isOpenEmbedding).ofRestrict V.isOpenEmbedding
  let j := X.ofRestrict O.isOpenEmbedding
  refine ⟨B, k.hom ≫ i ≫ j, by dsimp only [i, j]; infer_instance, ?_, ?_⟩
  · let y : (X.restrict O.isOpenEmbedding).restrict V.isOpenEmbedding := ⟨a, ha⟩
    refine ⟨k.inv.base y, ?_⟩
    have hy : k.hom.base (k.inv.base y) = y := by
      rw [← comp_base_apply, k.inv_hom_id, id_base_apply]
    rw [comp_base_apply, hy, comp_base_apply]
    dsimp only [i, j]
    rw [inc_apply hX, inc_apply hl]
  · rintro _ ⟨z, rfl⟩
    rw [comp_base_apply, comp_base_apply]
    dsimp only [j]
    rw [inc_apply hX]
    exact (show _ ∈ O from Subtype.property _)

/-- Refine around a point so that a map factors through a given open immersion. -/
theorem refineAt (hX : isAdic X) (f : X ⟶ Y) (i : Z ⟶ Y) [IsOpenImmersion i]
    {x : X} (hx : f.base x ∈ Set.range i.base) :
    ∃ (B : Test) (u : B.space.obj ⟶ X) (v : B.space.obj ⟶ Z),
      IsOpenImmersion u ∧ x ∈ Set.range u.base ∧ u ≫ f = v ≫ i := by
  obtain ⟨B, u, hu, h, hs⟩ := near hX
    (i.isOpenEmbedding.isOpen_range.preimage f.base.hom.continuous) (x := x) hx
  have h' : Set.range (u ≫ f).base ⊆ Set.range i.base := by
    rintro _ ⟨y, rfl⟩
    exact hs ⟨y, rfl⟩
  exact ⟨B, u, IsOpenImmersion.lift i (u ≫ f) h', hu, h,
    (IsOpenImmersion.lift_fac i _ h').symm⟩

/-- Glue morphisms given on a cover by arbitrary open immersions. -/
theorem glue (hX : isAdic X) {I : Type*} {U : I → PreAdicSpace.{0}}
    (u : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (u i)] (v : ∀ i, U i ⟶ Y)
    (cov : ∀ x : X, ∃ i, x ∈ Set.range (u i).base)
    (compat : ∀ i j (T : PreAdicSpace.{0}), isAdic T →
      ∀ (a : T ⟶ U i) (b : T ⟶ U j), a ≫ u i = b ≫ u j → a ≫ v i = b ≫ v j) :
    ∃ f : X ⟶ Y, ∀ i, u i ≫ f = v i := by
  let O (i : I) : Opens X := ⟨Set.range (u i).base, (u i).isOpenEmbedding.isOpen_range⟩
  let r (i : I) := X.ofRestrict (O i).isOpenEmbedding
  let e (i : I) := IsOpenImmersion.isoRestrictOfRangeEq (u i) (O := O i) rfl
  have hc : ⨆ i, O i = ⊤ :=
    eq_top_iff.mpr fun x _ => Opens.mem_iSup.mpr (cov x)
  let w (i : I) := (e i).inv ≫ v i
  have hw (i j : I) : pullback.fst (r i) (r j) ≫ w i = pullback.snd _ _ ≫ w j := by
    have ht := isAdic_of_isOpenImmersion hX (pullback.fst (r i) (r j) ≫ r i)
    dsimp only [w]
    rw [← Category.assoc, ← Category.assoc]
    apply compat i j _ ht
    rw [Category.assoc, Category.assoc, IsOpenImmersion.isoRestrictOfRangeEq_inv_comp,
      IsOpenImmersion.isoRestrictOfRangeEq_inv_comp]
    exact pullback.condition
  let f := glueMorphisms hX.isSheafy O hc w hw
  refine ⟨f, fun i => ?_⟩
  have hf : r i ≫ f = w i := ofRestrict_glueMorphisms _ _ _ _ _ _
  rw [← cancel_epi (e i).inv, ← Category.assoc, IsOpenImmersion.isoRestrictOfRangeEq_inv_comp]
  exact hf

end Local

open AlgebraicGeometry (Scheme Spec)

/-- A chart over a scheme. The algebraic map is evaluated on affinoid tests,
where restriction along a map is given by pullback on functions. -/
structure Patch (Y : Scheme.{0}) where
  X : PreAdicSpace.{0}
  adic : isAdic X
  alg : ∀ {B : Test}, (B.space.obj ⟶ X) → (Spec (CommRingCat.of B.R) ⟶ Y)
  inj : ∀ {B : Test}, Function.Injective (alg (B := B))
  res : ∀ {B C : Test} (u : C.space.obj ⟶ B.space.obj) (v : B.space.obj ⟶ X),
    alg (u ≫ v) = AlgebraicGeometry.Spec.map (CommRingCat.ofHom (Test.pull (B := C) (C := B)
      (ObjectProperty.homMk u)).toRingHom) ≫ alg v

namespace Patch

variable {Y Z W : Scheme.{0}} {P : Patch Y} {Q : Patch Z} {R : Patch W}
  {X T : PreAdicSpace.{0}}

/-- Local compatibility over a scheme map, tested on a covering by affinoids. -/
@[expose] def Along (P : Patch Y) (Q : Patch Z) (f : Y ⟶ Z) (a : X ⟶ P.X) (b : X ⟶ Q.X) : Prop :=
  ∀ x : X, ∃ (B : Test) (u : B.space.obj ⟶ X), IsOpenImmersion u ∧ x ∈ Set.range u.base ∧
    P.alg (u ≫ a) ≫ f = Q.alg (u ≫ b)

namespace Along

variable {f : Y ⟶ Z} {g : Z ⟶ W} {a : X ⟶ P.X} {b : X ⟶ Q.X} {c : X ⟶ R.X}

theorem of_eq {B : Test} {a : B.space.obj ⟶ P.X} {b : B.space.obj ⟶ Q.X}
    (h : P.alg a ≫ f = Q.alg b) : P.Along Q f a b :=
  fun x => ⟨B, 𝟙 _, inferInstance, ⟨x, rfl⟩, by rw [Category.id_comp, Category.id_comp, h]⟩

theorem pull (h : P.Along Q f a b) (hT : isAdic T) (t : T ⟶ X) :
    P.Along Q f (t ≫ a) (t ≫ b) := by
  intro x
  obtain ⟨B, u, hu, hx, he⟩ := h (t.base x)
  obtain ⟨D, v, w, hv, hy, hw⟩ := Local.refineAt hT t u hx
  refine ⟨D, v, hv, hy, ?_⟩
  rw [← Category.assoc, ← Category.assoc v, hw, Category.assoc, Category.assoc w,
    P.res, Q.res, Category.assoc, he]

theorem refl (hX : isAdic X) (a : X ⟶ P.X) : P.Along P (𝟙 Y) a a := by
  intro x
  obtain ⟨D, u, hu, hx, _⟩ := Local.near hX isOpen_univ (Set.mem_univ x)
  exact ⟨D, u, hu, hx, Category.comp_id _⟩

theorem symm {Q : Patch Y} {b : X ⟶ Q.X} (h : P.Along Q (𝟙 Y) a b) :
    Q.Along P (𝟙 Y) b a := by
  intro x
  obtain ⟨B, u, hu, hx, he⟩ := h x
  exact ⟨B, u, hu, hx, by rw [Category.comp_id] at he; rw [Category.comp_id, he]⟩

theorem trans (h : P.Along Q f a b) (k : Q.Along R g b c) :
    P.Along R (f ≫ g) a c := by
  intro x
  obtain ⟨B, u, hu, ⟨y, rfl⟩, he⟩ := h x
  obtain ⟨D, v, hv, ⟨z, hz⟩, hd⟩ := k.pull B.space.property u y
  refine ⟨D, v ≫ u, inferInstance, ⟨z, by rw [comp_base_apply, hz]⟩, ?_⟩
  rw [Category.assoc, Category.assoc v u c, P.res, Category.assoc, ← Category.assoc _ f,
    he, ← hd, Q.res, Category.assoc]

theorem right {R : Patch Z} {c : X ⟶ R.X} (h : P.Along Q f a b)
    (k : Q.Along R (𝟙 Z) b c) : P.Along R f a c := by
  simpa only [Category.comp_id] using h.trans k

theorem left {Q : Patch Y} {b : X ⟶ Q.X} {f : Y ⟶ W}
    (h : P.Along Q (𝟙 Y) a b) (k : Q.Along R f b c) : P.Along R f a c := by
  simpa only [Category.id_comp] using h.trans k

theorem compare {R : Patch Z} {c : X ⟶ R.X} (h : P.Along Q f a b)
    (k : P.Along R f a c) : Q.Along R (𝟙 Z) b c := by
  intro x
  obtain ⟨B, u, hu, ⟨y, rfl⟩, he⟩ := h x
  obtain ⟨D, v, hv, ⟨z, hz⟩, hd⟩ := k.pull B.space.property u y
  refine ⟨D, v ≫ u, inferInstance, ⟨z, by rw [comp_base_apply, hz]⟩, ?_⟩
  rw [Category.comp_id, Category.assoc, Category.assoc v u c, ← hd, P.res, Q.res,
    Category.assoc, he]

theorem eq (hX : isAdic X) {b : X ⟶ P.X} (h : P.Along P (𝟙 Y) a b) : a = b := by
  apply hom_ext_of_forall_exists_isOpenImmersion hX.isSheafy
  intro x
  obtain ⟨B, u, hu, hx, he⟩ := h x
  rw [Category.comp_id] at he
  exact ⟨_, u, hu, hx, P.inj he⟩

theorem localize (h : ∀ x : X, ∃ (T : PreAdicSpace.{0}) (u : T ⟶ X),
    IsOpenImmersion u ∧ x ∈ Set.range u.base ∧ P.Along Q f (u ≫ a) (u ≫ b)) :
    P.Along Q f a b := by
  intro x
  obtain ⟨T, u, hu, ⟨y, rfl⟩, he⟩ := h x
  obtain ⟨B, v, hv, ⟨z, hz⟩, hh⟩ := he y
  exact ⟨B, v ≫ u, inferInstance, ⟨z, by rw [comp_base_apply, hz]⟩, by
    rw [Category.assoc, Category.assoc v u b, hh]⟩

end Along

end Patch

end Masullo.Foundations.PrismaticSite.Analytification
