module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalSpecializationAOmega_Site

/-!
# Geometric base change of the formal projection

Paper: Complete, Theorem I.3.5.3.1, p. 102. BMS Definition 9.1.
Inverse images of opens and pullback of analytic charts agree on the
generic fibre. The resulting square also commutes on constant pro-objects.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TopologicalSpace
open Analytification AnalyticSite AnalyticEtale ProEtale
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

section

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]

/-- Pull back open sets, retaining the universe lift used for coefficients. -/
@[expose] def opensMap (f : C(S, T)) : FormalOpens T ⥤ FormalOpens S :=
  (formalEquiv T).inverse ⋙ Opens.map (TopCat.ofHom f) ⋙ (formalEquiv S).functor

instance opensMapFlat (f : C(S, T)) : RepresentablyFlat (opensMap f) := by
  have flat (X Y : TopCat.{0}) (g : X ⟶ Y) : RepresentablyFlat (Opens.map g) := inferInstance
  have := flat _ _ (TopCat.ofHom f)
  unfold opensMap
  infer_instance

instance opensMapContinuous (f : C(S, T)) :
    (opensMap f).IsContinuous (liftedTopology T) (liftedTopology S) := by
  have cont (X Y : TopCat.{0}) (g : X ⟶ Y) : (Opens.map g).IsContinuous
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) := inferInstance
  have := cont _ _ (TopCat.ofHom f)
  have := Functor.isContinuous_comp (Opens.map (TopCat.ofHom f)) (formalEquiv S).functor
    (Opens.grothendieckTopology T) (Opens.grothendieckTopology S) (liftedTopology S)
  exact Functor.isContinuous_comp _ _ _ (Opens.grothendieckTopology T) _

end

section

variable {X Y : AdicSpace.{0}} (m : Y ⟶ X)

/-- The affinoid finite étale test survives pullback. For the surjectivity
part we lift along the cartesian square of adic spaces. -/
theorem transition_change (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic)
    {U V : AnalyticEtale X} {a : U ⟶ V} (ha : (ProEtale.analyticData X hX).transition a) :
    (ProEtale.analyticData Y hY).transition ((baseChange m hY).map a) := by
  refine ⟨AffinoidFiniteEtale.baseChange ha.1 (mapSquare m hY a), ?_⟩
  rw [Data.covering_iff]
  intro y
  obtain ⟨x, hx⟩ := ((ProEtale.analyticData X hX).covering_iff a).mp ha.2
    ((proj m hY V).hom.base y)
  obtain ⟨z, hz, _⟩ := exists_pullback_point (mapSquare m hY a)
    ((changeObj m hY V).etale.isLocallyNoetherianAnalytic_source hY) (etale_map hX a) y x hx.symm
  exact ⟨z, hz⟩

section

private theorem changeRelative {C B : Type 1} [Category.{0} C] [Category.{0} B] [HasFiniteLimits C]
    (F : C ⥤ B) [PreservesFiniteLimits F] (P : MorphismProperty C) (Q : MorphismProperty B)
    (h : ∀ {U V : C} {a : U ⟶ V}, P a → Q (F.map a))
    {A B' : Pro C} {a : A ⟶ B'} (ha : Relative P a) :
    Relative Q ((Pro.map F).map a) := by
  obtain ⟨U, V, d, r, s, hd, sq⟩ := (relative_iff P a).mp ha
  let e := Pro.mapConst F
  refine (relative_iff Q _).mpr ⟨F.obj U, F.obj V, F.map d,
    (Pro.map F).map r ≫ e.hom.app U, (Pro.map F).map s ≫ e.hom.app V, h hd, ?_⟩
  exact (sq.map (Pro.map F)).of_iso (Iso.refl _) (e.app U) (Iso.refl _) (e.app V)
    (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
    (e.hom.naturality d) (Category.id_comp _).symm

end

/-- The first relative étale step of an admissible covering tower pulls back. -/
theorem relativeEtale_change (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) {U V : Pro (AnalyticEtale X)} {a : U ⟶ V}
    (ha : Relative (ProEtale.analyticData X hX).etale a) :
    Relative (ProEtale.analyticData Y hY).etale ((Pro.map (baseChange m hY)).map a) := by
  have := finiteLimits hX
  have := baseChange_preservesFiniteLimits m hX hY
  exact changeRelative (baseChange m hY) _ _ (fun _ => etale_map hY _) ha

/-- Each relative finite étale surjection in a covering tower pulls back. -/
theorem relativeTransition_change (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) {U V : Pro (AnalyticEtale X)} {a : U ⟶ V}
    (ha : Relative (ProEtale.analyticData X hX).transition a) :
    Relative (ProEtale.analyticData Y hY).transition ((Pro.map (baseChange m hY)).map a) := by
  have := finiteLimits hX
  have := baseChange_preservesFiniteLimits m hX hY
  exact changeRelative (baseChange m hY) _ _ (transition_change m hX hY) ha

/-- Apply analytic base change to the stages of a pro-étale object. -/
@[expose] def proChange (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) : AnalyticProEtale X hX ⥤ AnalyticProEtale Y hY :=
  (objects (ProEtale.analyticData Y hY)).lift
    ((objects (ProEtale.analyticData X hX)).ι ⋙ Pro.map (baseChange m hY)) (by
      intro V
      obtain ⟨I, _, _, U, h, ⟨e⟩⟩ := V.property
      exact ⟨I, inferInstance, inferInstance, U ⋙ baseChange m hY,
        fun a => transition_change m hX hY (h a),
        ⟨(Pro.map (baseChange m hY)).mapIso e ≪≫ Pro.mapIso _ U⟩⟩)

/-- The constant tower embedding commutes with analytic change of base. -/
def νChange (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic) :
    ν_X X hX ⋙ proChange m hX hY ≅ baseChange m hY ⋙ ν_X Y hY :=
  NatIso.ofComponents (fun U => ObjectProperty.isoMk _ ((Pro.mapConst (baseChange m hY)).app U))
    (by
      intro U V a
      apply InducedCategory.hom_ext
      exact (Pro.mapConst (baseChange m hY)).hom.naturality a)

end

section

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    {X Y : AdicSpace.{0}} (m : Y ⟶ X)

private theorem changeOpen_nonempty (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (s : C(X.obj, T)) (t : C(Y.obj, S)) (f : C(S, T))
    (e : ∀ x, f (t x) = s (m.hom.base x)) (U : Opens T) :
    Nonempty (changeObj m hY (openChart hX s U) ⟶
      openChart hY t ((Opens.map (TopCat.ofHom f)).obj U)) := by
  let V := openChart hX s U
  apply (intoOpen hY t _ _).mpr
  intro y
  change f (t ((changeObj m hY V).π.hom.base y)) ∈ U
  rw [e, ← PreAdicSpace.comp_base_apply, ← ObjectProperty.FullSubcategory.comp_hom,
    (changeSquare m hY V).w, ObjectProperty.FullSubcategory.comp_hom, PreAdicSpace.comp_base_apply]
  exact (intoOpen hX s V U).mp ⟨𝟙 _⟩ _

private theorem openChange_nonempty (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (s : C(X.obj, T)) (t : C(Y.obj, S)) (f : C(S, T))
    (e : ∀ x, f (t x) = s (m.hom.base x)) (U : Opens T) :
    Nonempty (openChart hY t ((Opens.map (TopCat.ofHom f)).obj U) ⟶
      changeObj m hY (openChart hX s U)) := by
  let V := openChart hX s U
  let W := openChart hY t ((Opens.map (TopCat.ofHom f)).obj U)
  let O : Opens X.obj := ⟨s ⁻¹' U, U.isOpen.preimage s.continuous⟩
  have hr : Set.range (W.π ≫ m).hom.base ⊆ O := by
    rintro _ ⟨x, rfl⟩
    rw [ObjectProperty.FullSubcategory.comp_hom, PreAdicSpace.comp_base_apply]
    change s (m.hom.base (W.π.hom.base x)) ∈ U
    rw [← e]
    exact (intoOpen hY t W ((Opens.map (TopCat.ofHom f)).obj U)).mp ⟨𝟙 _⟩ x
  obtain ⟨k, hk⟩ := (AdicSpace.exists_comp_ofRestrict_eq_iff O (W.π ≫ m)).mpr hr
  exact ⟨AnalyticEtale.homMk _ ((changeSquare m hY V).lift_fst W.π k hk.symm)⟩

/-- Restricting to a base open commutes with analytic base change. -/
def openChangeIso (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (s : C(X.obj, T)) (t : C(Y.obj, S)) (f : C(S, T))
    (e : ∀ x, f (t x) = s (m.hom.base x)) (U : Opens T) :
    changeObj m hY (openChart hX s U) ≅
      openChart hY t ((Opens.map (TopCat.ofHom f)).obj U) where
  hom := (changeOpen_nonempty m hX hY s t f e U).some
  inv := (openChange_nonempty m hX hY s t f e U).some
  inv_hom_id := openUnique _ _ _ _
  hom_inv_id := by
    let V := openChart hX s U
    have : Mono V.π :=
      inferInstanceAs (Mono (X.ofRestrict ⟨s ⁻¹' U, U.isOpen.preimage s.continuous⟩))
    apply (toAdic Y).map_injective
    apply (changeSquare m hY V).hom_ext
    · rw [AnalyticEtale.w, AnalyticEtale.w]
    · rw [← cancel_mono V.π, Category.assoc, Category.assoc, ← (changeSquare m hY V).w,
        ← Category.assoc, ← Category.assoc, AnalyticEtale.w, AnalyticEtale.w]

end

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[K])}
  {q : Z ⟶ Spec (CommRingCat.of 𝒪[K])}

  {W : Scheme.{0}} {r : W ⟶ Spec (CommRingCat.of 𝒪[K])}

/-- Inverse image of Zariski opens under a morphism of models. -/
@[expose] def formalOpenMap (f : Y ⟶ Z) (hf : f ≫ q = p) :
    FormalOpens (formalSpace q) ⥤ FormalOpens (formalSpace p) :=
  opensMap (specialMapOf f hf)

instance formalOpenFlat (f : Y ⟶ Z) (hf : f ≫ q = p) :
    RepresentablyFlat (formalOpenMap f hf) :=
  opensMapFlat (specialMapOf f hf)

instance formalOpenContinuous (f : Y ⟶ Z) (hf : f ≫ q = p) :
    (formalOpenMap f hf).IsContinuous (formalZariski q) (formalZariski p) :=
  opensMapContinuous (specialMapOf f hf)

theorem formalOpenMap_id (p : Y ⟶ Spec (CommRingCat.of 𝒪[K])) :
    formalOpenMap (𝟙 Y) (Category.id_comp p) = 𝟭 _ := by
  rfl

theorem formalOpenMap_comp (f : Y ⟶ Z) (hf : f ≫ q = p) (g : Z ⟶ W) (hg : g ≫ r = q) :
    formalOpenMap (f ≫ g) (show (f ≫ g) ≫ r = p by rw [Category.assoc, hg, hf]) =
      formalOpenMap g hg ⋙ formalOpenMap f hf := by
  rfl

variable (D : ModelCover p) (E : ModelCover q) [AlgebraicGeometry.IsSeparated p]
    [AlgebraicGeometry.IsProper q]

/-- The inverse images of formal opens computed in the two generic fibres. -/
def spChange (f : Y ⟶ Z) (hf : f ≫ q = p) :
    sp E ⋙ baseChange (X := E.rigid) (Y := D.rigid) (D.map E .formal f hf) (rigid_analytic D) ≅
      formalOpenMap f hf ⋙ sp D :=
  NatIso.ofComponents (fun U =>
    openChangeIso (X := E.rigid) (Y := D.rigid) (D.map E .formal f hf)
      (rigid_analytic E) (rigid_analytic D)
      (specialization E) (specialization D) (specialMapOf f hf)
      (specialization_natural D E f hf) U.down)
    (fun _ => openUnique (rigid_analytic D) (specialization D) _ _)

/-- The geometric square on pro-étale objects over a morphism of models. -/
def νFormalChange (f : Y ⟶ Z) (hf : f ≫ q = p) :
    ν_formal E ⋙ proChange (X := E.rigid) (Y := D.rigid) (D.map E .formal f hf)
      (rigid_analytic E) (rigid_analytic D) ≅
      formalOpenMap f hf ⋙ ν_formal D :=
  Functor.isoWhiskerLeft (sp E)
    (νChange (X := E.rigid) (Y := D.rigid) (D.map E .formal f hf)
      (rigid_analytic E) (rigid_analytic D)) ≪≫
      Functor.isoWhiskerRight (spChange D E f hf) (ν_X _ (rigid_analytic D))

/-- Continuity of the composite on formal opens follows directly from
the geometric square, without a continuity assumption on pro base change. -/
theorem formalCompositeContinuous (f : Y ⟶ Z) (hf : f ≫ q = p) :
    (ν_formal E ⋙ proChange (X := E.rigid) (Y := D.rigid) (D.map E .formal f hf)
      (rigid_analytic E) (rigid_analytic D)).IsContinuous (formalZariski q)
        (ProEtale.analyticTopology D.rigid (rigid_analytic D)) := by
  have := Functor.isContinuous_comp (formalOpenMap f hf) (ν_formal D)
    (formalZariski q) (formalZariski p) (ProEtale.analyticTopology D.rigid (rigid_analytic D))
  exact Functor.isContinuous_of_iso (νFormalChange D E f hf).symm _ _

end Masullo.Foundations.PrismaticSite.AOmega
