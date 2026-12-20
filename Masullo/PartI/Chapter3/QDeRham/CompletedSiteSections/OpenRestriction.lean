module

public import Masullo.PartI.Chapter3.QDeRham.LabelledSite
import Mathlib.CategoryTheory.Localization.Equivalence

/-! Restriction of the finite coefficient diagram of ADII §8 to an open subscheme. -/

public section
noncomputable section
namespace Masullo.ADII.Site

open CategoryTheory AlgebraicGeometry Opposite Descent Masullo.ADII.Affine Higher Higher.IAlgebra
local notation "SmSch" => smoothSchemes.FullSubcategory

namespace OpenRestriction

section Sections

/-- The affine open and its image give a cartesian square over the open immersion.
Its top isomorphism identifies the two ways of taking the chart. -/
theorem chart_pullback {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    (V : X.affineOpens) :
    IsPullback (f.isoImage V.val).hom V.val.ι (f ''ᵁ V.val).ι f :=
  IsOpenImmersion.isPullback _ _ _ _ (f.isoImage_hom_ι _).symm (by
    rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, f.preimage_image_eq])

/-- The isomorphism on sections of the chart square is pullback along the
open immersion with the domain restricted to the original open. -/
theorem chart_sections {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    (V : X.affineOpens) :
    (f.isoImage V.val).hom.appTop =
      (f ''ᵁ V.val).topIso.hom ≫ (f.appIso V.val).hom ≫ V.val.topIso.inv := by
  have he : (f.isoImage V.val).hom =
      f.resLE (f ''ᵁ V.val) V.val (f.preimage_image_eq V.val).ge := by
    apply (cancel_mono (f ''ᵁ V.val).ι).mp
    rw [(chart_pullback f V).w, Scheme.Hom.resLE_comp_ι]
  rw [he, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, f.appIso_hom']

variable {A B : CommRingCat.{0}}

/-- Transport the actual finite subset along an isomorphism of section rings. -/
@[expose] def generators (e : A ≅ B) (V : generatingSets A) : generatingSets B := by
  let g : A ≃ₐ[ℤ] B := e.commRingCatIsoToRingEquiv.toIntAlgEquiv
  refine ⟨V.val.map e.commRingCatIsoToRingEquiv.toEquiv.toEmbedding, ?_⟩
  change Algebra.adjoin ℤ (_ : Set B) = ⊤
  rw [Finset.coe_map]
  change Algebra.adjoin ℤ (g.toAlgHom '' (V.val : Set A)) = ⊤
  rw [← AlgHom.map_adjoin, show Algebra.adjoin ℤ (V.val : Set A) = ⊤ from V.property,
    Algebra.map_top, AlgHom.range_eq_top]
  exact g.surjective

/-- Membership in the image label set is detected before transport. -/
theorem mem_generators (e : A ≅ B) (V : generatingSets A) (x : A) :
    e.hom x ∈ (generators e V).val ↔ x ∈ V.val :=
  Finset.mem_map' e.commRingCatIsoToRingEquiv.toEquiv.toEmbedding

/-- A label in the image pulls back to an original label. -/
theorem inv_mem_generators (e : A ≅ B) (V : generatingSets A) (x : B) :
    e.inv x ∈ V.val ↔ x ∈ (generators e V).val := by
  rw [← mem_generators e V (e.inv x), Iso.inv_hom_id_apply]

/-- Transporting generators back and forth recovers the same finite subset. -/
theorem generators_cancel (e : A ≅ B) (V : generatingSets B) :
    generators e (generators e.symm V) = V := by
  apply Subtype.ext
  apply Finset.ext
  intro x
  rw [← inv_mem_generators, ← inv_mem_generators e.symm, Iso.symm_inv, Iso.inv_hom_id_apply]

end Sections

section Indices

variable (Y : SmSch) (U : Y.obj.Opens)

/-- The property defining the full subcategory of ambient charts over the open. -/
@[expose] def inside : ObjectProperty (Index Y) := fun i => i.U.val ≤ U

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. Pass to the image affine and transport
its generators by the inverse pullback of sections, keeping all other indices. -/
@[expose] def imageIndex (hu : smoothSchemes U.toScheme) (i : Index ⟨_, hu⟩) : Index Y :=
  ⟨(affineOpensRestrict U i.U).val, generators (U.ι.appIso i.U.val).symm i.V, i.a, i.m, i.n⟩

/-- Naturality of pullback identifies both label conditions, including when
restriction of sections identifies two labels. -/
theorem labels_iff (hu : smoothSchemes U.toScheme) {i j : Index ⟨_, hu⟩}
    (hij : i.U.val ≤ j.U.val) :
    (∀ v ∈ (imageIndex Y U hu j).V.val,
      (Y.obj.presheaf.map (homOfLE (U.ι.image_mono hij)).op) v ∈ (imageIndex Y U hu i).V.val) ↔
    (∀ v ∈ j.V.val, (U.toScheme.presheaf.map (homOfLE hij).op) v ∈ i.V.val) := by
  have hnat (v : Γ(U.toScheme, j.U.val)) :
      Y.obj.presheaf.map (homOfLE (U.ι.image_mono hij)).op ((U.ι.appIso j.U.val).inv v) =
        (U.ι.appIso i.U.val).inv (U.toScheme.presheaf.map (homOfLE hij).op v) := by
    have hn := ConcreteCategory.congr_hom (U.ι.appIso_inv_naturality (homOfLE hij).op) v
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      Subsingleton.elim (U.ι.opensFunctor.op.map (homOfLE hij).op)
        (homOfLE (U.ι.image_mono hij)).op] at hn
    exact hn.symm
  constructor
  · intro h v hv
    have hx := h _ ((mem_generators (U.ι.appIso j.U.val).symm j.V v).mpr hv)
    rw [Iso.symm_hom, hnat] at hx
    exact (mem_generators (U.ι.appIso i.U.val).symm i.V _).mp hx
  · intro h v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    change Y.obj.presheaf.map (homOfLE (U.ι.image_mono hij)).op ((U.ι.appIso j.U.val).inv w) ∈
      (generators (U.ι.appIso i.U.val).symm i.V).val
    rw [hnat]
    exact (mem_generators (U.ι.appIso i.U.val).symm i.V _).mpr (h w hw)

/-- The image of an index map, with the same simplex operator and precisions. -/
@[expose] def imageMap (hu : smoothSchemes U.toScheme) {i j : Index ⟨_, hu⟩} (g : i ⟶ j) :
    imageIndex Y U hu i ⟶ imageIndex Y U hu j :=
  ⟨U.ι.image_mono g.inc, (labels_iff Y U hu g.inc).mpr g.labels, g.θ, g.parameterLE, g.factorialLE⟩

/-- The chart functor from the open to charts of the ambient scheme lying in it. -/
@[expose] def indexFunctor (hu : smoothSchemes U.toScheme) :
    Index ⟨_, hu⟩ ⥤ (inside Y U).FullSubcategory where
  obj i := ⟨imageIndex Y U hu i, (affineOpensRestrict U i.U).property⟩
  map g := ObjectProperty.homMk (imageMap Y U hu g)
  map_id _ := ObjectProperty.hom_ext _ (Index.Hom.ext rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (Index.Hom.ext rfl)

/-- Every map between image charts lifts uniquely by reflection of inclusions
and the equivalence of the label conditions. -/
def indexFullyFaithful (hu : smoothSchemes U.toScheme) :
    (indexFunctor Y U hu).FullyFaithful where
  preimage {i j} g :=
    let inc := (U.ι.image_le_image_iff i.U.val j.U.val).mp g.hom.inc
    ⟨inc, (labels_iff Y U hu inc).mp g.hom.labels, g.hom.θ, g.hom.parameterLE, g.hom.factorialLE⟩
  map_preimage _ := ObjectProperty.hom_ext _ (Index.Hom.ext rfl)
  preimage_map _ := Index.Hom.ext rfl

/-- Every ambient chart in the open is obtained by pulling its affine open
back to the subscheme and transporting its chosen generating set. -/
theorem index_surjective (hu : smoothSchemes U.toScheme) :
    Function.Surjective (indexFunctor Y U hu).obj := by
  rintro ⟨⟨V, S, a, m, n⟩, hV⟩
  obtain ⟨W, hW⟩ := (affineOpensRestrict U).surjective ⟨V, hV⟩
  have he : (affineOpensRestrict U W).val = V := congrArg Subtype.val hW
  subst V
  refine ⟨⟨W, generators (U.ι.appIso W.val) S, a, m, n⟩, ?_⟩
  apply ObjectProperty.FullSubcategory.ext
  exact congrArg (fun Z => Index.mk (affineOpensRestrict U W).val Z a m n)
    (generators_cancel (U.ι.appIso W.val).symm S)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. Indices for the open as a scheme are
equivalent to the full subcategory of indices lying in that open. -/
@[expose] def indexEquivalence (hu : smoothSchemes U.toScheme) :
    Index ⟨_, hu⟩ ≌ (inside Y U).FullSubcategory :=
  letI : (indexFunctor Y U hu).IsEquivalence :=
    ⟨(indexFullyFaithful Y U hu).faithful, (indexFullyFaithful Y U hu).full,
      Functor.essSurj_of_surj (index_surjective Y U hu)⟩
  (indexFunctor Y U hu).asEquivalence

end Indices

section Substitutions

variable {t u w : Stage}

/-- Compose substitutions in the order of the ring maps. -/
@[expose] def compose (f : t.Substitution u) (g : u.Substitution w) : t.Substitution w :=
  ⟨f.base ≫ g.base, fun x hx => g.labels _ (f.labels x hx), f.θ ≫ g.θ,
    g.parameterLE.trans f.parameterLE, g.factorialLE.trans f.factorialLE⟩

/-- The finite maps compose because the second label substitution is natural
in the simplex operator of the first. -/
theorem map_compose (f : t.Substitution u) (g : u.Substitution w) :
    f.map ≫ g.map = (compose f g).map := by
  refine (Stage.exists_map (compose f g)).unique ?_ (Stage.Substitution.map_projection _)
  intro z
  change g.map (f.map (t.projection z)) = _
  rw [Stage.Substitution.map_projection, Stage.Substitution.map_projection]
  have hn := ConcreteCategory.congr_hom ((stageMap g.base u.V w.V g.labels).naturality f.θ)
    ((stageMap f.base t.V u.V f.labels).app t.a z)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hn
  rw [hn]
  change _ = w.projection ((finiteCech (stage w.A w.V)).map (f.θ ≫ g.θ)
    ((stageMap (f.base ≫ g.base) t.V w.V _).app t.a z))
  rw [← stageMap_comp f.base g.base t.V u.V w.V f.labels g.labels, Functor.map_comp,
    NatTrans.comp_app]
  rfl

/-- Inverse substitutions on labels whose simplex maps cancel also cancel
on every finite quotient. -/
theorem map_inverse (f : t.Substitution u) (g : u.Substitution t)
    (hb : f.base ≫ g.base = 𝟙 _) (hθ : f.θ ≫ g.θ = 𝟙 _) :
    f.map ≫ g.map = 𝟙 _ := by
  let idSub : t.Substitution t := ⟨𝟙 _, fun _ hx => hx, 𝟙 _, le_rfl, le_rfl⟩
  have he : compose f g = idSub := Stage.Substitution.ext hb hθ
  rw [map_compose, he]
  refine (Stage.exists_map idSub).unique (Stage.Substitution.map_projection _) ?_
  intro z
  change t.projection z = t.projection
    ((finiteCech (stage t.A t.V)).map (𝟙 t.a) ((stageMap (𝟙 t.A) t.V t.V _).app t.a z))
  rw [stageMap_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
  rfl

end Substitutions

section Diagram

variable (Y : SmSch) (U : Y.obj.Opens)

/-- Pullback of sections on the image chart, as a substitution of stages. -/
@[expose] def pull (hu : smoothSchemes U.toScheme) (i : Index ⟨_, hu⟩) :
    (imageIndex Y U hu i).stage.Substitution i.stage :=
  ⟨ObjectProperty.homMk (U.ι.appIso i.U.val).hom,
    fun x hx => (inv_mem_generators (U.ι.appIso i.U.val).symm i.V x).mpr hx,
    𝟙 _, le_rfl, le_rfl⟩

/-- The inverse of pullback acts by the original transport of generators. -/
@[expose] def push (hu : smoothSchemes U.toScheme) (i : Index ⟨_, hu⟩) :
    i.stage.Substitution (imageIndex Y U hu i).stage :=
  ⟨ObjectProperty.homMk (U.ι.appIso i.U.val).inv,
    fun x hx => (mem_generators (U.ι.appIso i.U.val).symm i.V x).mpr hx,
    𝟙 _, le_rfl, le_rfl⟩

/-- The finite algebra of the image chart identifies with the finite algebra
of the original chart by substitution in the two directions. -/
@[expose] def stageIso (hu : smoothSchemes U.toScheme) (i : Index ⟨_, hu⟩) :
    (imageIndex Y U hu i).stage.algebra ≅ i.stage.algebra where
  hom := (pull Y U hu i).map
  inv := (push Y U hu i).map
  hom_inv_id := map_inverse _ _
    (ObjectProperty.hom_ext _ (U.ι.appIso i.U.val).hom_inv_id) (Category.id_comp _)
  inv_hom_id := map_inverse _ _
    (ObjectProperty.hom_ext _ (U.ι.appIso i.U.val).inv_hom_id) (Category.id_comp _)

/-- The square of substitutions commutes already on the base rings and simplex
operators. Both paths induce the same map of finite algebras. -/
theorem stageIso_naturality (hu : smoothSchemes U.toScheme) {i j : Index ⟨_, hu⟩}
    (g : i ⟶ j) :
    (Index.subst (imageMap Y U hu g)).map ≫ (stageIso Y U hu i).hom =
      (stageIso Y U hu j).hom ≫ (Index.subst g).map := by
  change (Index.subst (imageMap Y U hu g)).map ≫ (pull Y U hu i).map =
    (pull Y U hu j).map ≫ (Index.subst g).map
  rw [map_compose, map_compose]
  apply congrArg Stage.Substitution.map
  apply Stage.Substitution.ext
  · apply ObjectProperty.hom_ext
    have hn := U.ι.appIso_hom_naturality (homOfLE g.inc).op
    rw [Subsingleton.elim (U.ι.opensFunctor.map (homOfLE g.inc).op.unop).op
      (homOfLE (U.ι.image_mono g.inc)).op] at hn
    exact hn
  · exact (Category.comp_id g.θ).trans (Category.id_comp g.θ).symm

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The finite diagram restricted to the open,
reindexed by the chart equivalence, is naturally isomorphic to the finite diagram
of the open as a scheme. This comparison precedes embedding or localization. -/
@[expose] def finiteDiagramIso (hu : smoothSchemes U.toScheme) :
    (indexEquivalence Y U hu).functor.op ⋙ (inside Y U).ι.op ⋙ finiteDiagram Y ≅
      finiteDiagram ⟨_, hu⟩ :=
  NatIso.ofComponents (fun i => stageIso Y U hu i.unop)
    (fun g => stageIso_naturality Y U hu g.unop)

end Diagram

section Localization

variable {C J K : Type*} [Category* C] [Category* J] [Category* K]

/-- Restriction along an equivalence induces an equivalence of localizations
of the entire diagram categories. The comparison with strict reindexing is
part of the assertion. -/
theorem localized_reindex (W : MorphismProperty C) (e : K ≌ J) :
    ∃ L : (diagramEquivalences W J).Localization ≌ (diagramEquivalences W K).Localization,
      Nonempty ((diagramEquivalences W J).Q ⋙ L.functor ≅
        e.congrLeft.inverse ⋙ (diagramEquivalences W K).Q) := by
  let WJ := diagramEquivalences W J
  let WK := diagramEquivalences W K
  let R := e.congrLeft.inverse ⋙ WK.Q
  have h : R.IsLocalization WJ := by
    refine Functor.IsLocalization.of_equivalence_source WK.Q WK R WJ e.congrLeft ?_ ?_ ?_
    · intro D D' g hg
      exact MorphismProperty.le_isoClosure WJ _ (fun j => hg (e.inverse.obj j))
    · intro D D' g hg
      exact WK.Q_inverts _ (fun k => hg (e.functor.obj k))
    · exact (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight e.congrLeft.unitIso.symm WK.Q ≪≫ Functor.leftUnitor _
  exact ⟨Localization.equivalenceFromModel R WJ,
    ⟨Localization.qCompEquivalenceFromModelFunctorIso R WJ⟩⟩

/-- Reindexing commutes with constant diagrams also after localization, naturally
in every morphism of the localized coefficient category. -/
def derivedConstIso (W : MorphismProperty C) (e : K ≌ J)
    (L : (diagramEquivalences W J).Localization ≌ (diagramEquivalences W K).Localization)
    (q : (diagramEquivalences W J).Q ⋙ L.functor ≅
      e.congrLeft.inverse ⋙ (diagramEquivalences W K).Q) :
    derivedConst W J ⋙ L.functor ≅ derivedConst W K := by
  let i : W.Q ⋙ derivedConst W J ≅ Functor.const J ⋙ (diagramEquivalences W J).Q :=
    eqToIso (Localization.Construction.fac _ (const_inverts W J))
  let k : W.Q ⋙ derivedConst W K ≅ Functor.const K ⋙ (diagramEquivalences W K).Q :=
    eqToIso (Localization.Construction.fac _ (const_inverts W K))
  let r : Functor.const J ⋙ e.congrLeft.inverse ≅ (Functor.const K : C ⥤ K ⥤ C) :=
    Iso.refl _
  refine Localization.liftNatIso W.Q W (W.Q ⋙ derivedConst W J ⋙ L.functor)
    (W.Q ⋙ derivedConst W K) _ _ ?_
  exact (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ q ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight r _ ≪≫ k.symm

/-- Transport the representing property using hom-set equivalences for coherent
cones. Naturality in the test object preserves precomposition by any derived map. -/
theorem homotopyLimit_iff_of_localization (W : MorphismProperty C)
    (D : J ⥤ C) (D' : K ⥤ C) (A : C)
    (L : (diagramEquivalences W J).Localization ≌ (diagramEquivalences W K).Localization)
    (r : derivedConst W J ⋙ L.functor ≅ derivedConst W K)
    (d : L.functor.obj ((diagramEquivalences W J).Q.obj D) ≅
      (diagramEquivalences W K).Q.obj D') :
    IsHomotopyLimit W D A ↔ IsHomotopyLimit W D' A := by
  let E (B : C) :
      ((derivedConst W J).obj (W.Q.obj B) ⟶ (diagramEquivalences W J).Q.obj D) ≃
      ((derivedConst W K).obj (W.Q.obj B) ⟶ (diagramEquivalences W K).Q.obj D') :=
    L.fullyFaithfulFunctor.homEquiv.trans (Iso.homCongr (r.app (W.Q.obj B)) d)
  refine (E A).exists_congr (fun c => forall_congr' (fun B => ?_))
  rw [← Function.Bijective.of_comp_iff' (E B).bijective]
  have hn (f : W.Q.obj B ⟶ W.Q.obj A) :
      (derivedConst W K).map f ≫ r.inv.app (W.Q.obj A) =
        r.inv.app (W.Q.obj B) ≫ L.functor.map ((derivedConst W J).map f) :=
    r.inv.naturality f
  simp only [Function.comp_def, E, Equiv.trans_apply, Iso.homCongr_apply,
    Functor.FullyFaithful.homEquiv_apply, Iso.app_inv, Functor.map_comp,
    Category.assoc, reassoc_of% hn]

/-- Equivalent diagram shapes and a natural isomorphism identify homotopy
limit predicates without assuming a strict cone or a choice of limits. -/
theorem homotopyLimit_iff (W : MorphismProperty C) (e : K ≌ J)
    (D : J ⥤ C) (D' : K ⥤ C) (i : e.functor ⋙ D ≅ D') (A : C) :
    IsHomotopyLimit W D A ↔ IsHomotopyLimit W D' A := by
  obtain ⟨L, ⟨q⟩⟩ := localized_reindex W e
  exact homotopyLimit_iff_of_localization W D D' A L (derivedConstIso W e L q)
    (q.app D ≪≫ (diagramEquivalences W K).Q.mapIso i)

end Localization

end OpenRestriction

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The restricted ambient diagram and the
diagram on the open as a scheme have equivalent coherent limit predicates
at the same value of the étale hypersheaf. -/
theorem open_sections_iff {M : DiscreteModel} {T : Totalization M} (G : GlobalModel T)
    (Y : SmSch) (U : Y.obj.Opens) (hu : smoothSchemes U.toScheme) :
    let P : ObjectProperty (Index Y) := fun i => i.U.val ≤ U
    IsHomotopyLimit weakEquivalences (P.ι.op ⋙ finiteDiagram Y ⋙ M.embed)
      (G.value.obj (op ⟨_, hu⟩)) ↔
    IsHomotopyLimit weakEquivalences (finiteDiagram ⟨_, hu⟩ ⋙ M.embed)
      (G.value.obj (op ⟨_, hu⟩)) := by
  intro P
  refine OpenRestriction.homotopyLimit_iff weakEquivalences
    (OpenRestriction.indexEquivalence Y U hu).op _ _ ?_ _
  exact Functor.isoWhiskerRight (OpenRestriction.finiteDiagramIso Y U hu) M.embed

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. Restricting to charts lying in the open
computes its étale value as soon as the algebra comparison holds on that
single open considered as a scheme. -/
theorem open_sections_of_algebra_sections {M : DiscreteModel} {T : Totalization M} (G : GlobalModel T)
    (Y : SmSch) (U : Y.obj.Opens) (hu : smoothSchemes U.toScheme)
    (hU : IsHomotopyLimit weakEquivalences (finiteDiagram ⟨_, hu⟩ ⋙ M.embed)
      (G.value.obj (op ⟨_, hu⟩))) :
    let P : ObjectProperty (Index Y) := fun i => i.U.val ≤ U
    IsHomotopyLimit weakEquivalences (P.ι.op ⋙ finiteDiagram Y ⋙ M.embed)
      (G.value.obj (op ⟨_, hu⟩)) :=
  (open_sections_iff G Y U hu).mpr hU

end Masullo.ADII.Site
