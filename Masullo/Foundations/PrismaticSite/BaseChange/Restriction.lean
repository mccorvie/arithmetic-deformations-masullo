module

public import Masullo.Foundations.PrismaticSite.Basic

/-!
# Restricting pointed prismatic tests

The forgetful functor preserves covers. We prove that it also lifts covers
given the refinement step of BS Corollary 3.12, p. 33, and unconditionally
for isomorphisms. Reindexing derived sections is natural in the point functor.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.ChartSite
attribute [local instance] HasDerivedCategory.standard

universe u

variable {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p} (f : P ⟶ Q)

section Reindex

variable {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] (L : C ⥤ D)

/-- Reindex a family of points by changing the underlying tests. -/
@[expose] def reindex (H : D ⥤ Type u) :
    (AsSmall.{u+1} (L ⋙ H).Elements)ᵒᵖ ⥤ (AsSmall.{u+1} H.Elements)ᵒᵖ :=
  let V : (L ⋙ H).Elements ⥤ H.Elements :=
    { obj e := H.elementsMk (L.obj e.obj) e.val
      map g := Functor.Elements.homMk (L.map g.hom) g.map_val
      map_id _ := Functor.Elements.hom_ext (L.map_id _)
      map_comp _ _ := Functor.Elements.hom_ext (L.map_comp _ _) }
  (AsSmall.down ⋙ V ⋙ AsSmall.up).op

/-- Common refinements of two arrows over a fixed test lift up to isomorphism. -/
@[expose] def LiftsPairs {B E : Type*} [Category* B] [Category* E] (V : B ⥤ E) : Prop :=
  ∀ {U W W' : B} (a : W ⟶ U) (b : W' ⟶ U) {T : E}
    (k : T ⟶ V.obj W) (l : T ⟶ V.obj W'), k ≫ V.map a = l ≫ V.map b →
    ∃ (Z : B) (e : V.obj Z ≅ T) (c : Z ⟶ W) (d : Z ⟶ W'), c ≫ a = d ≫ b ∧
      V.map c = e.hom ≫ k ∧ V.map d = e.hom ≫ l

theorem under_liftsPairs {B : Type*} [Category* B] {A A' : B} (α : A ⟶ A') :
    LiftsPairs (Under.map α).op := by
  intro U V W a b T k l h
  have q : a.unop.right ≫ k.unop.right = b.unop.right ≫ l.unop.right :=
    congrArg (fun r => r.unop.right) h
  let Z := Under.mk (V.unop.hom ≫ k.unop.right)
  let c : V.unop ⟶ Z := Under.homMk k.unop.right rfl
  let d : W.unop ⟶ Z := Under.homMk l.unop.right (by
    change W.unop.hom ≫ l.unop.right = V.unop.hom ≫ k.unop.right
    rw [← Under.w a.unop, ← Under.w b.unop, Category.assoc, Category.assoc, q])
  let i : T.unop ≅ (Under.map α).obj Z := Under.isoMk (Iso.refl _) (by
    change T.unop.hom ≫ 𝟙 _ = α ≫ V.unop.hom ≫ k.unop.right
    rw [Category.comp_id, ← Category.assoc]
    exact (Under.w k.unop).symm)
  refine ⟨op Z, i.op, c.op, d.op, ?_, ?_, ?_⟩
  · exact Quiver.Hom.unop_inj (Under.UnderMorphism.ext q)
  · exact Quiver.Hom.unop_inj (Under.UnderMorphism.ext (Category.comp_id _).symm)
  · exact Quiver.Hom.unop_inj (Under.UnderMorphism.ext (Category.comp_id _).symm)

theorem reindex_liftsPairs (H : D ⥤ Type u) (hL : LiftsPairs L.op) :
    LiftsPairs (reindex L H) := by
  intro U V W a b T k l h
  obtain ⟨Z, e, c, d, eq, hc, hd⟩ := hL ((forgetPoint (L ⋙ H)).map a)
    ((forgetPoint (L ⋙ H)).map b) ((forgetPoint H).map k) ((forgetPoint H).map l)
    (congrArg ((forgetPoint H).map ·) h)
  let Z' := op (AsSmall.up.{u,u+1,u+1}.obj ((L ⋙ H).elementsMk Z.unop
    ((L ⋙ H).map c.unop (ULift.down V.unop).val)))
  let c' : Z' ⟶ V := Quiver.Hom.op (ULift.up (Functor.Elements.homMk c.unop rfl))
  let d' : Z' ⟶ W := Quiver.Hom.op (ULift.up (Functor.Elements.homMk d.unop
    (lift_relation _ a b c d eq).symm))
  have he := congrArg Quiver.Hom.unop hc
  let i : ULift.down T.unop ≅ ULift.down ((reindex L H).obj Z').unop :=
    Functor.Elements.isoMk e.unop (by
      change H.map e.hom.unop (ULift.down T.unop).val =
        H.map (L.map c.unop) (ULift.down V.unop).val
      change L.map c.unop = k.unop.down.hom ≫ e.hom.unop at he
      erw [he, H.map_comp_apply, k.unop.down.map_val]
      rfl)
  refine ⟨Z', (AsSmall.up.mapIso i).op, c', d', ?_, ?_, ?_⟩
  · exact Quiver.Hom.unop_inj (ULift.ext (Functor.Elements.hom_ext
      (congrArg Quiver.Hom.unop eq)))
  · exact Quiver.Hom.unop_inj (ULift.ext (Functor.Elements.hom_ext he))
  · exact Quiver.Hom.unop_inj (ULift.ext (Functor.Elements.hom_ext
      (congrArg Quiver.Hom.unop hd)))

end Reindex

section Coverage

variable {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D)

theorem LiftsPairs.pullback (hL : LiftsPairs L) {U V : C} (S : Sieve U) (a : V ⟶ U) :
    (S.pullback a).functorPushforward L = (S.functorPushforward L).pullback (L.map a) := by
  refine le_antisymm (Sieve.functorPushforward_pullback_le _ _ _) ?_
  rintro T k ⟨W, b, l, hb, h⟩
  obtain ⟨Z, e, c, d, eq, hc, _⟩ := hL a b k l h
  refine ⟨Z, c, e.inv, ?_, ?_⟩
  · exact show S (c ≫ a) from eq.symm ▸ S.downward_closed hb d
  · rw [hc, Iso.inv_hom_id_assoc]

/-- Topology transported along a functor lifting pairs of arrows. -/
@[expose] def liftedTopology (hL : LiftsPairs L) (K : GrothendieckTopology D) :
    GrothendieckTopology C where
  sieves U := {S | S.functorPushforward L ∈ K (L.obj U)}
  top_mem' U := K.covering_of_eq_top (Sieve.functorPushforward_top _ _)
  pullback_stable' _ _ S a h := by
    change (S.pullback a).functorPushforward _ ∈ K _
    rw [LiftsPairs.pullback L hL]
    exact K.pullback_stable _ h
  transitive' _ S h R hr := by
    refine K.transitive (S := S.functorPushforward L) h _ ?_
    rintro T k ⟨V, a, l, ha, rfl⟩
    rw [Sieve.pullback_comp, ← LiftsPairs.pullback L hL]
    exact K.pullback_stable l (hr ha)

theorem LiftsPairs.continuous {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (hL : LiftsPairs L) (hp : CoverPreserving J K L) : L.IsContinuous J K := by
  refine Functor.isContinuous_of_coverPreserving ⟨?_⟩ hp
  intro ℱ U S x hx V W T k l a b ha hb h
  obtain ⟨Z, e, c, d, eq, hc, hd⟩ := hL a b k l h
  apply (ℱ.obj.mapIso e.op).toEquiv.injective
  have q := hx c d ha hb eq
  change ℱ.obj.map (L.map c).op _ = ℱ.obj.map (L.map d).op _ at q
  rw [hc, hd, op_comp, op_comp, Functor.map_comp, Functor.map_comp] at q
  exact q

end Coverage

theorem under_preserves : CoverPreserving (testTopology Q) (testTopology P) (Under.map f).op := by
  have h : testTopology Q ≤ liftedTopology (Under.map f).op (under_liftsPairs f)
      (testTopology P) := by
    apply sInf_le
    rintro U S ⟨V, a, ha, hflat⟩
    apply (GrothendieckTopology.mem_sInf _ _).mpr
    intro J hJ
    exact hJ _ _ ⟨_, (Under.map f).op.map a,
      ⟨V, a, 𝟙 _, ha, (Category.id_comp _).symm⟩, hflat⟩
  exact ⟨fun {U S} hs => h U hs⟩

section Refinement

/-- Topology of sieves that cover after every base change to a test over Q. -/
@[expose] def checkedOnTests :
    GrothendieckTopology (Under P)ᵒᵖ where
  sieves U := {S | ∀ (D : (Under Q)ᵒᵖ) (g : (Under.map f).op.obj D ⟶ U),
    (S.pullback g).functorPullback (Under.map f).op ∈ testTopology Q D}
  top_mem' _ _ _ := (testTopology Q).top_mem _
  pullback_stable' U V S a h D g := by
    rw [← Sieve.pullback_comp]
    exact h D (g ≫ a)
  transitive' U S h R hr D g := by
    refine (testTopology Q).transitive (h D g) _ ?_
    intro V k hk
    rw [← Sieve.functorPullback_pullback, ← Sieve.pullback_comp]
    have e := hr (f := (Under.map f).op.map k ≫ g) hk V (𝟙 _)
    rwa [Sieve.pullback_id] at e

/-- Paper: BS Corollary 3.12, p. 33, proof of (c). For the separately
generated topologies in Basic, a faithfully flat refinement of each
cospan suffices. No universal property of the pushout is needed. -/
theorem cocontinuous_of_flat_refinement
    (refineFlat : ∀ {A B C : BP.{u} p} (a : A ⟶ B) (g : A ⟶ C),
      IsFaithfullyFlat a.hom →
      ∃ (D : BP.{u} p) (b : B ⟶ D) (c : C ⟶ D), a ≫ b = g ≫ c ∧ IsFaithfullyFlat c.hom) :
    (Under.map f).op.IsCocontinuous (testTopology Q) (testTopology P) := by
  have le : testTopology P ≤ checkedOnTests f := by
    apply sInf_le
    rintro U S ⟨V, a, ha, hf⟩ D g
    obtain ⟨W, b, c, he, hc⟩ := refineFlat a.unop.right g.unop.right hf
    let T := Under.mk (D.unop.hom ≫ c)
    let d : D.unop ⟶ T := Under.homMk c rfl
    let e : V.unop ⟶ (Under.map f).obj T := Under.homMk b (by
      rw [← Under.w a.unop, Category.assoc, he, ← Category.assoc, Under.w g.unop]
      exact Category.assoc _ _ _)
    have eq : (Under.map f).op.map d.op ≫ g = e.op ≫ a :=
      Quiver.Hom.unop_inj (Under.UnderMorphism.ext he.symm)
    apply (GrothendieckTopology.mem_sInf _ _).mpr
    intro K hK
    refine hK _ _ ⟨op T, d.op, ?_, hc⟩
    exact show S ((Under.map f).op.map d.op ≫ g) from eq.symm ▸ S.downward_closed ha e.op
  constructor
  intro U S h
  have H := le _ h U (𝟙 _)
  rwa [Sieve.pullback_id] at H

/-- Isomorphisms of bounded prisms always satisfy the cover-lifting condition. -/
instance instCocontinuousIso [IsIso f] :
    (Under.map f).op.IsCocontinuous (testTopology Q) (testTopology P) := by
  have e : (Under.map f).op ⊣ (Under.map (inv f)).op :=
    (Under.mapIso (asIso f)).symm.op.toAdjunction
  exact (e.isCocontinuous_iff_coverPreserving _ _).mpr (under_preserves (inv f))

end Refinement

instance instContinuousReindex (H : Under P ⥤ Type u) :
    (reindex (Under.map f) H).IsContinuous (onElements _ (testTopology Q))
      (onElements _ (testTopology P)) := by
  apply LiftsPairs.continuous _ (reindex_liftsPairs _ H (under_liftsPairs f))
  constructor
  intro U S h
  change (S.functorPushforward _).functorPushforward (forgetPoint H) ∈ testTopology P _
  rw [← Sieve.functorPushforward_comp]
  change S.functorPushforward (forgetPoint (Under.map f ⋙ H) ⋙ (Under.map f).op) ∈ _
  rw [Sieve.functorPushforward_comp]
  exact (under_preserves f).cover_preserve h

instance instCocontinuousReindex (H : Under P ⥤ Type u)
    [(Under.map f).op.IsCocontinuous (testTopology Q) (testTopology P)] :
    (reindex (Under.map f) H).IsCocontinuous (onElements _ (testTopology Q))
      (onElements _ (testTopology P)) where
  cover_lift {U S} h := by
    let F := Under.map f ⋙ H
    change (S.functorPullback _).functorPushforward (forgetPoint F) ∈ testTopology Q _
    have hS : (S.functorPushforward (forgetPoint H)).functorPullback (X := (forgetPoint F).obj U) (Under.map f).op ∈
        testTopology Q ((forgetPoint F).obj U) :=
      (Under.map f).op.cover_lift (testTopology Q) (testTopology P) (U := (forgetPoint F).obj U) h
    apply (testTopology Q).superset_covering _ hS
    intro T k hk
    let V := op (AsSmall.up.{u,u+1,u+1}.obj
      (F.elementsMk T.unop (F.map k.unop (ULift.down U.unop).val)))
    let a : V ⟶ U := Quiver.Hom.op (ULift.up (Functor.Elements.homMk k.unop rfl))
    refine ⟨V, a, 𝟙 _, ?_, (Category.id_comp k).symm⟩
    exact recover_sieve H S (f := (reindex (Under.map f) H).map a) hk

section ReindexedSections

open DerivedCategory

variable [(Under.map f).op.IsCocontinuous (testTopology Q) (testTopology P)]
  (R : Type (u+1)) [CommRing R] (H : Under P ⥤ Type u)

/-- Restrict sheaves to the tests carrying a Q-algebra structure. -/
@[expose] def restrictTests :
    Sheaf (onElements H (testTopology P)) (ModuleCat.{u+1} R) ⥤
      Sheaf (onElements (Under.map f ⋙ H) (testTopology Q)) (ModuleCat.{u+1} R) :=
  (reindex (Under.map f) H).sheafPushforwardContinuous _ _ _

instance instRestrictTestsAdditive : (restrictTests f R H).Additive where
  map_add := by intros; rfl

instance instRestrictTestsLimits : PreservesFiniteLimits (restrictTests f R H) := by
  let V := sheafToPresheaf (onElements (Under.map f ⋙ H) (testTopology Q)) (ModuleCat.{u+1} R)
  have : ReflectsFiniteLimits V := reflectsFiniteLimits_of_reflectsIsomorphisms V
  have : PreservesFiniteLimits (restrictTests f R H ⋙ V) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf (onElements H (testTopology P)) _ ⋙
      (Functor.whiskeringLeft _ _ (ModuleCat.{u+1} R)).obj (reindex (Under.map f) H).op))
  exact preservesFiniteLimits_of_reflects_of_preserves _ V

instance instRestrictTestsColimits : PreservesFiniteColimits (restrictTests f R H) := by
  have : (restrictTests f R H).IsLeftAdjoint :=
    ((reindex (Under.map f) H).sheafAdjunctionCocontinuous _ _ _).isLeftAdjoint
  infer_instance

/-- The underlying map on compatible families. -/
@[expose] def preTests :
    globalSections R (onElements H (testTopology P)) ⟶
      restrictTests f R H ⋙ globalSections R (onElements (Under.map f ⋙ H) (testTopology Q)) where
  app M := limit.pre M.obj (reindex (Under.map f) H).op
  naturality M N g := by
    change lim.map g.hom ≫ limit.pre N.obj (reindex (Under.map f) H).op =
      limit.pre M.obj (reindex (Under.map f) H).op ≫ limMap (Functor.whiskerLeft _ g.hom)
    refine limit.hom_ext fun j => ?_
    rw [Category.assoc, Category.assoc, limit.pre_π, limMap_π, limit.pre_π_assoc,
      lim_map, limMap_π, Functor.whiskerLeft_app]

variable (B : Under P ⥤ ModuleCat.{u+1} R)

/-- Sheafification of the coefficients commutes with restriction. -/
@[expose] def testCoefficients :
    (restrictTests f R H).obj (onTests (testTopology P) R B H) ≅
      onTests (testTopology Q) R (Under.map f ⋙ B) (Under.map f ⋙ H) :=
  ((reindex (Under.map f) H).pushforwardContinuousSheafificationCompatibility _ _ _).symm.app
    ((forgetPoint H).leftOp ⋙ B)

theorem testCoefficients_unit :
    toSheafify (onElements (Under.map f ⋙ H) (testTopology Q))
      ((forgetPoint (Under.map f ⋙ H)).leftOp ⋙ Under.map f ⋙ B) ≫
        (testCoefficients f R H B).inv.hom =
      Functor.whiskerLeft (reindex (Under.map f) H).op
        (toSheafify (onElements H (testTopology P)) ((forgetPoint H).leftOp ⋙ B)) :=
  (reindex (Under.map f) H).toSheafify_pullbackSheafificationCompatibility _ _ _ _

/-- Derived restriction before projecting the point. -/
@[expose] def pullTests :
    (derivedGlobalSections R (onElements H (testTopology P))).obj
        (Plus.Q.obj (inDegreeZero (onTests (testTopology P) R B H))) ⟶
      (derivedGlobalSections R (onElements (Under.map f ⋙ H) (testTopology Q))).obj
        (Plus.Q.obj (inDegreeZero (onTests (testTopology Q) R (Under.map f ⋙ B)
          (Under.map f ⋙ H)))) :=
  transferZero _ _ (restrictTests f R H) (preTests f R H) (testCoefficients f R H B).hom

variable {H} {G : Under P ⥤ Type u} (η : H ⟶ G)

/-- Paste the two coefficient triangles after restriction along a functor. -/
theorem pasteCoeff {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (V : C ⥤ D) {A' : C ⥤ E} {M N T : D ⥤ E} (u : V ⋙ M ⟶ A') (v : A' ⟶ V ⋙ N)
    (a : M ⟶ N) (b : N ⟶ T) (c : M ⟶ T)
    (h : u ≫ v = Functor.whiskerLeft V a) (k : a ≫ b = c) :
    u ≫ v ≫ Functor.whiskerLeft V b = Functor.whiskerLeft V c := by
  rw [← Category.assoc, h, ← Functor.whiskerLeft_comp, k]

theorem testCoefficients_natural :
    (restrictTests f R H).map (restrictCoefficients (testTopology P) R η B).hom ≫
      (testCoefficients f R H B).hom =
    (restrictPoints (testTopology Q) R (Functor.whiskerLeft (Under.map f) η)).map
      (testCoefficients f R G B).hom ≫
      (restrictCoefficients (testTopology Q) R (Functor.whiskerLeft (Under.map f) η)
        (Under.map f ⋙ B)).hom := by
  let a := (restrictTests f R H).mapIso (restrictCoefficients (testTopology P) R η B) ≪≫
    testCoefficients f R H B
  let b := (restrictPoints (testTopology Q) R (Functor.whiskerLeft (Under.map f) η)).mapIso
      (testCoefficients f R G B) ≪≫
    restrictCoefficients (testTopology Q) R (Functor.whiskerLeft (Under.map f) η)
      (Under.map f ⋙ B)
  suffices a.symm = b.symm from congrArg Iso.inv this
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply sheafify_hom_ext _ _ _ ((restrictTests f R H).obj ((restrictPoints (testTopology P) R η).obj
    (onTests (testTopology P) R B G))).property
  change _ ≫ (testCoefficients f R H B).inv.hom ≫
      Functor.whiskerLeft (reindex (Under.map f) H).op
        (restrictCoefficients (testTopology P) R η B).inv.hom =
    _ ≫ (restrictCoefficients (testTopology Q) R (Functor.whiskerLeft (Under.map f) η)
      (Under.map f ⋙ B)).inv.hom ≫
        Functor.whiskerLeft (onPoints (Functor.whiskerLeft (Under.map f) η)).op
          (testCoefficients f R G B).inv.hom
  exact (pasteCoeff (reindex (Under.map f) H).op _ _ _ _ _
    (testCoefficients_unit f R H B) (restrictCoefficients_unit (testTopology P) R η B)).trans
      (pasteCoeff (onPoints (Functor.whiskerLeft (Under.map f) η)).op _ _ _ _ _
        (restrictCoefficients_unit (testTopology Q) R (Functor.whiskerLeft (Under.map f) η)
          (Under.map f ⋙ B)) (testCoefficients_unit f R G B)).symm

theorem pullTests_natural :
    pullSections (testTopology P) R η B ≫ pullTests f R H B =
      pullTests f R G B ≫ pullSections (testTopology Q) R
        (Functor.whiskerLeft (Under.map f) η) (Under.map f ⋙ B) := by
  have h : restrictSections (testTopology P) R η ≫
        Functor.whiskerLeft (restrictPoints (testTopology P) R η) (preTests f R H) =
      preTests f R G ≫ Functor.whiskerLeft (restrictTests f R G)
        (restrictSections (testTopology Q) R (Functor.whiskerLeft (Under.map f) η)) := by
    apply NatTrans.ext
    funext M
    exact (limit.pre_pre M.obj (onPoints η).op (reindex (Under.map f) H).op).trans
      (limit.pre_pre M.obj (reindex (Under.map f) G).op
        (onPoints (Functor.whiskerLeft (Under.map f) η)).op).symm
  unfold pullSections pullTests
  erw [← transferZero_comp, ← transferZero_comp, h, testCoefficients_natural]
  rfl

end ReindexedSections

end Masullo.Foundations.PrismaticSite
