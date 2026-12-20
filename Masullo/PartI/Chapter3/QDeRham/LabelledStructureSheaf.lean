module

public import Masullo.PartI.Chapter3.QDeRham.LabelledSite
import Masullo.PartI.Chapter3.QDeRham.LabelledStructureSheaf_Imports

/-! Basic covers and the structure sheaf of ADII Definition 8.1.2. -/

public section
noncomputable section
namespace Masullo.ADII.Site
open CategoryTheory AlgebraicGeometry Opposite Descent
local notation "SmSch" => smoothSchemes.FullSubcategory
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
variable {Y : SmSch}

/-- Paper: ADII Equation (8.2.2), p. 18. The whole affine thickening as a site object. -/
@[expose] def whole (Y : SmSch) : Index Y ⥤ Object Y where
  obj i := ⟨i, ⊤⟩
  map f := ⟨f, by simp⟩

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. An inclusion of opens on a single thickening
uses the identity on every index. -/
@[expose] def inclusion (i : Index Y) {U V : ((thickening Y).obj i).Opens} (hUV : U ≤ V) :
    (⟨i,U⟩ : Object Y) ⟶ ⟨i,V⟩ := ⟨𝟙 _, by simpa using hUV⟩

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The closed immersion on W is the
restriction of the augmentation immersion to the inverse image of W. -/
@[expose] def Object.closed (X : Object Y) : X.residue.toScheme ⟶ X.W.toScheme :=
  X.index.immersion.resLE X.W X.residue le_rfl

section ResidueHelpers

/-- The closed arrow on W is the restriction of the augmentation immersion over W. -/
private theorem closed_eq_morphismRestrict (X : Object Y) :
    X.closed = X.index.immersion ∣_ X.W :=
  Scheme.Hom.resLE_eq_morphismRestrict _

/-- On a basic inclusion the geometric arrow is the inclusion of open subschemes. -/
private theorem middle_inclusion (i : Index Y) {U V : ((thickening Y).obj i).Opens} (h : U ≤ V) :
    (middle Y).map (inclusion i h) = ((thickening Y).obj i).homOfLE h := by
  have key : ∀ g : (thickening Y).obj i ⟶ (thickening Y).obj i, g = 𝟙 _ →
      ∀ h' : U ≤ g ⁻¹ᵁ V, g.resLE V U h' = ((thickening Y).obj i).homOfLE h := by
    rintro g rfl h'
    exact Scheme.Hom.resLE_id _
  exact key _ ((thickening Y).map_id i) _

/-- The augmentation immersions commute with the ambient maps of an index arrow. -/
private theorem immersion_square {i j : Index Y} (f : i ⟶ j) :
    i.immersion ≫ (thickening Y).map f = Spec.map (Index.subst f).base.hom ≫ j.immersion := by
  rw [Index.immersion_def, Index.immersion_def]
  change Spec.map _ ≫
    Spec.map ((forget₂ (CommAlgCat.{0} Sh) CommRingCat).map (Index.subst f).map) = _
  refine (Spec.map_comp _ _).symm.trans ((congrArg Spec.map ?_).trans (Spec.map_comp _ _))
  ext x
  exact Stage.Substitution.map_augmentation (Index.subst f) x

end ResidueHelpers

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The residue-marking arrow to Y is an
open immersion and the arrow to W is a closed immersion. -/
theorem Object.immersions (X : Object Y) : IsOpenImmersion X.marking ∧ IsClosedImmersion X.closed := by
  have hi : IsClosedImmersion X.index.immersion := by
    rw [Index.immersion_def]
    exact IsClosedImmersion.spec_of_surjective _ X.index.stage.augmentation_surjective
  have hU : IsOpenImmersion X.index.U.property.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec _
  refine ⟨by rw [Object.marking_def]; exact @IsOpenImmersion.comp _ _ _ _ _ inferInstance hU, ?_⟩
  rw [closed_eq_morphismRestrict]
  exact IsZariskiLocalAtTarget.restrict hi X.W

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 55. The induced arrow of residue opens
commutes with the two immersions over Y and over the map of thickenings. -/
theorem Object.residue_square {X Z : Object Y} (f : X ⟶ Z) :
    ∃! g : X.residue.toScheme ⟶ Z.residue.toScheme,
      g ≫ Z.marking = X.marking ∧ g ≫ Z.closed = X.closed ≫ (middle Y).map f := by
  let b := (Index.subst f.index).base.hom
  have hsq := immersion_square f.index
  have hle : X.residue ≤ Spec.map b ⁻¹ᵁ Z.residue := fun x hx => by
    have hx' : (thickening Y).map f.index (X.index.immersion x) ∈ Z.W := f.over hx
    rw [← Scheme.Hom.comp_apply, hsq, Scheme.Hom.comp_apply] at hx'
    exact hx'
  have hmark : (Spec.map b).resLE Z.residue X.residue hle ≫ Z.marking = X.marking := by
    have hb : Spec.map b ≫ Z.index.U.property.fromSpec = X.index.U.property.fromSpec :=
      IsAffineOpen.map_fromSpec _ _ _
    rw [Object.marking_def, Object.marking_def]
    exact (Scheme.Hom.resLE_comp_ι_assoc _ _ _).trans (congrArg (X.residue.ι ≫ ·) hb)
  have hZ : IsOpenImmersion Z.marking := (Object.immersions Z).1
  refine ⟨(Spec.map b).resLE Z.residue X.residue hle, ⟨hmark, ?_⟩, ?_⟩
  · show (Spec.map b).resLE Z.residue X.residue hle ≫ Z.closed =
      X.closed ≫ ((thickening Y).map f.index).resLE Z.W X.W f.over
    have hX : X.closed ≫ X.W.ι = X.residue.ι ≫ X.index.immersion := Scheme.Hom.resLE_comp_ι _ _
    have hZc : Z.closed ≫ Z.W.ι = Z.residue.ι ≫ Z.index.immersion := Scheme.Hom.resLE_comp_ι _ _
    rw [← cancel_mono Z.W.ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι, hZc,
      Scheme.Hom.resLE_comp_ι_assoc, ← Category.assoc X.closed, hX, Category.assoc, hsq]
  · rintro g' ⟨h1, -⟩
    rw [← cancel_mono Z.marking, h1, hmark]

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. On a basic open inclusion the square of
closed immersions is cartesian. -/
theorem restriction_cartesian (i : Index Y) {U V : ((thickening Y).obj i).Opens} (leUV : U ≤ V) :
    let X : Object Y := ⟨i,U⟩
    let Z : Object Y := ⟨i,V⟩
    ∃ g : X.residue.toScheme ⟶ Z.residue.toScheme, g ≫ Z.marking = X.marking ∧
      IsPullback X.closed g ((middle Y).map (inclusion i leUV)) Z.closed := by
  intro X Z
  have hres : i.immersion ⁻¹ᵁ U ≤ i.immersion ⁻¹ᵁ V := fun _ hx => leUV hx
  refine ⟨(Spec i.stage.A.obj).homOfLE hres, ?_, ?_⟩
  · rw [Object.marking_def, Object.marking_def]
    exact Scheme.homOfLE_ι_assoc _ _ _
  · rw [middle_inclusion, closed_eq_morphismRestrict, closed_eq_morphismRestrict]
    show IsPullback (i.immersion ∣_ U) ((Spec i.stage.A.obj).homOfLE hres)
      (((thickening Y).obj i).homOfLE leUV) (i.immersion ∣_ V)
    refine IsPullback.of_bot ?_ ?_ (isPullback_morphismRestrict i.immersion V)
    · rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι]
      exact isPullback_morphismRestrict i.immersion U
    · rw [← cancel_mono V.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
        morphismRestrict_ι, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. A sieve contains a basic cover if its
open inclusions at the fixed index cover W point by point. -/
@[expose] def ContainsCover (X : Object Y) (s : Sieve X) : Prop :=
  ∀ x ∈ X.W, ∃ (V : ((thickening Y).obj X.index).Opens) (hV : V ≤ X.W),
    x ∈ V ∧ s (inclusion X.index hV)

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The topology generated by the basic
Zariski covers on individual thickenings. -/
@[expose] def zariski (Y : SmSch) : GrothendieckTopology (Object Y) :=
  sInf {J | ∀ (X : Object Y) (s : Sieve X), ContainsCover X s → s ∈ J X}

section CoverTopology

/-- The sieves containing a basic cover already form a Grothendieck topology. -/
private def coverTopology (Y : SmSch) : GrothendieckTopology (Object Y) where
  sieves X := {s | ContainsCover X s}
  top_mem' X x hx := ⟨X.W, le_rfl, hx, trivial⟩
  pullback_stable' := by
    intro X X' s f hs x hx
    obtain ⟨V, hV, hxV, hsV⟩ := hs _ (f.over hx)
    let g : (⟨X'.index, X'.W ⊓ (thickening Y).map f.index ⁻¹ᵁ V⟩ : Object Y) ⟶ ⟨X.index, V⟩ :=
      ⟨f.index, inf_le_right⟩
    refine ⟨X'.W ⊓ (thickening Y).map f.index ⁻¹ᵁ V, inf_le_left, ⟨hx, hxV⟩, ?_⟩
    have key : inclusion X'.index (inf_le_left : X'.W ⊓ (thickening Y).map f.index ⁻¹ᵁ V ≤ X'.W) ≫ f =
        g ≫ inclusion X.index hV := by
      apply Object.Hom.ext
      change 𝟙 X'.index ≫ f.index = f.index ≫ 𝟙 X.index
      rw [Category.id_comp, Category.comp_id]
    change s (_ ≫ f)
    rw [key]
    exact s.downward_closed hsV g
  transitive' := by
    intro X s hs R hR x hx
    obtain ⟨V, hV, hxV, hsV⟩ := hs x hx
    obtain ⟨V', hV', hxV', hR'⟩ := hR hsV x hxV
    refine ⟨V', hV'.trans hV, hxV', ?_⟩
    have key : inclusion X.index hV' ≫ inclusion X.index hV = inclusion X.index (hV'.trans hV) := by
      apply Object.Hom.ext
      change 𝟙 X.index ≫ 𝟙 X.index = 𝟙 X.index
      rw [Category.id_comp]
    rw [← key]
    exact hR'

end CoverTopology

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. Inverse images of basic covers cover the
source open. In particular the basic covers already characterize covering sieves. -/
theorem covering_iff (X : Object Y) (s : Sieve X) : s ∈ zariski Y X ↔ ContainsCover X s := by
  constructor
  · intro hs
    exact (GrothendieckTopology.mem_sInf _ s).mp hs (coverTopology Y) (fun _ _ h => h)
  · intro hs
    exact (GrothendieckTopology.mem_sInf _ s).mpr (fun J hJ => hJ X s hs)

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The structure presheaf takes actual
sections of the open scheme and uses geometric pullbacks on arrows. -/
@[expose] def rings (Y : SmSch) : (Object Y)ᵒᵖ ⥤ CommRingCat := (middle Y).op ⋙ Scheme.Γ

section RingsSheaf

private theorem poset_map_map {X : TopCat.{0}} (F : TopCat.Presheaf CommRingCat.{0} X)
    {A B C D : TopologicalSpace.Opens X} (f : B ⟶ A) (g : C ⟶ B) (f' : D ⟶ A) (g' : C ⟶ D)
    (a : F.obj (op A)) : F.map g.op (F.map f.op a) = F.map g'.op (F.map f'.op a) := by
  rw [← CommRingCat.comp_apply, ← F.map_comp, ← CommRingCat.comp_apply, ← F.map_comp]
  rfl

/-- Restricting global sections of open subschemes along an inclusion is the
structure sheaf restriction, up to the canonical identifications. -/
private theorem homOfLE_appTop_apply {T : Scheme.{0}} {V W : T.Opens} (e : V ≤ W)
    (a : Γ(W.toScheme, ⊤)) :
    V.topIso.hom ((T.homOfLE e).appTop a) = T.presheaf.map (homOfLE e).op (W.topIso.hom a) := by
  rw [Scheme.homOfLE_appTop, Scheme.Opens.topIso_hom, Scheme.Opens.topIso_hom]
  exact poset_map_map T.presheaf _ _ _ _ a

/-- Sections over an open subscheme agreeing on a pointwise cover by smaller opens are equal. -/
private theorem sections_ext {T : Scheme.{0}} {W : T.Opens} (a b : Γ(W.toScheme, ⊤))
    (h : ∀ x ∈ W, ∃ (V : T.Opens) (e : V ≤ W), x ∈ V ∧
      (T.homOfLE e).appTop a = (T.homOfLE e).appTop b) : a = b := by
  choose U hU hxU hab using h
  let U' : {x // x ∈ W} → T.Opens := fun x => U x.1 x.2
  have hcover : W ≤ iSup U' := fun x hx => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxU x hx⟩
  have key : W.topIso.hom a = W.topIso.hom b := by
    refine TopCat.Sheaf.eq_of_locally_eq' T.sheaf U' W (fun x => homOfLE (hU x.1 x.2)) hcover _ _
      (fun x => ?_)
    have := congrArg (U x.1 x.2).topIso.hom (hab x.1 x.2)
    rw [homOfLE_appTop_apply, homOfLE_appTop_apply] at this
    exact this
  simpa only [Iso.hom_inv_id_apply] using congrArg W.topIso.inv key

/-- Compatible sections over a pointwise cover of an open subscheme glue. -/
private theorem sections_glue {T : Scheme.{0}} {W : T.Opens} (C : T.Opens → Prop)
    (hC : ∀ V, C V → V ≤ W) (hcov : ∀ x ∈ W, ∃ V, C V ∧ x ∈ V) (sf : ∀ V, C V → Γ(V.toScheme, ⊤))
    (compat : ∀ V₁ V₂ (h₁ : C V₁) (h₂ : C V₂),
      (T.homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁)).appTop (sf V₁ h₁) =
        (T.homOfLE (inf_le_right : V₁ ⊓ V₂ ≤ V₂)).appTop (sf V₂ h₂)) :
    ∃ a : Γ(W.toScheme, ⊤), ∀ V (h : C V), (T.homOfLE (hC V h)).appTop a = sf V h := by
  let U : {V // C V} → T.Opens := fun V => V.1
  have hcover : W ≤ iSup U := fun x hx => by
    obtain ⟨V, hV, hxV⟩ := hcov x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hxV⟩
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' T.sheaf U W
    (fun V => homOfLE (hC V.1 V.2)) hcover (fun V => V.1.topIso.hom (sf V.1 V.2)) (fun V₁ V₂ => by
      have := congrArg (V₁.1 ⊓ V₂.1).topIso.hom (compat V₁.1 V₂.1 V₁.2 V₂.2)
      rw [homOfLE_appTop_apply, homOfLE_appTop_apply] at this
      exact this)
  refine ⟨W.topIso.inv s, fun V h => ?_⟩
  have key : V.topIso.hom ((T.homOfLE (hC V h)).appTop (W.topIso.inv s)) =
      V.topIso.hom (sf V h) := by
    rw [homOfLE_appTop_apply, Iso.inv_hom_id_apply]
    exact hs ⟨V, h⟩
  simpa only [Iso.hom_inv_id_apply] using congrArg V.topIso.inv key

private theorem resLE_of_eq_id {T : Scheme.{0}} (g : T ⟶ T) (hg : g = 𝟙 T) {U V : T.Opens}
    (e : U ≤ V) (h' : U ≤ g ⁻¹ᵁ V) : g.resLE V U h' = T.homOfLE e := by
  subst hg
  exact Scheme.Hom.resLE_id _

/-- The structure presheaf restricts along a basic inclusion by the open-subscheme restriction. -/
private theorem rings_map_inclusion (i : Index Y) {U V : ((thickening Y).obj i).Opens} (hUV : U ≤ V)
    (a : Γ(V.toScheme, ⊤)) :
    (rings Y ⋙ forget CommRingCat).map (inclusion i hUV).op a =
      (((thickening Y).obj i).homOfLE hUV).appTop a := by
  have h := resLE_of_eq_id ((thickening Y).map (𝟙 i)) ((thickening Y).map_id i) hUV
    (inclusion i hUV).over
  exact congrArg (fun k => k.appTop.hom a) h

/-- Separation on a single object, phrased through the site presheaf. -/
private theorem site_ext {X : Object Y} (a b : (rings Y ⋙ forget CommRingCat).obj (op X))
    (h : ∀ y ∈ X.W, ∃ (V : ((thickening Y).obj X.index).Opens) (e : V ≤ X.W), y ∈ V ∧
      (rings Y ⋙ forget CommRingCat).map (inclusion X.index e).op a =
        (rings Y ⋙ forget CommRingCat).map (inclusion X.index e).op b) : a = b := by
  refine sections_ext (T := (thickening Y).obj X.index) (W := X.W) a b (fun y hy => ?_)
  obtain ⟨V, e, hyV, hab⟩ := h y hy
  exact ⟨V, e, hyV, (rings_map_inclusion X.index e a).symm.trans
    (hab.trans (rings_map_inclusion X.index e b))⟩

/-- Gluing on a single object, phrased through the site presheaf. -/
private theorem site_glue {X : Object Y} (C : ((thickening Y).obj X.index).Opens → Prop)
    (hC : ∀ V, C V → V ≤ X.W) (hcov : ∀ y ∈ X.W, ∃ V, C V ∧ y ∈ V)
    (sf : ∀ V, C V → (rings Y ⋙ forget CommRingCat).obj (op ⟨X.index, V⟩))
    (compat : ∀ V₁ V₂ (h₁ : C V₁) (h₂ : C V₂),
      (rings Y ⋙ forget CommRingCat).map (inclusion X.index (inf_le_left : V₁ ⊓ V₂ ≤ V₁)).op
        (sf V₁ h₁) =
      (rings Y ⋙ forget CommRingCat).map (inclusion X.index (inf_le_right : V₁ ⊓ V₂ ≤ V₂)).op
        (sf V₂ h₂)) :
    ∃ a : (rings Y ⋙ forget CommRingCat).obj (op X), ∀ V (h : C V),
      (rings Y ⋙ forget CommRingCat).map (inclusion X.index (hC V h)).op a = sf V h := by
  obtain ⟨a, ha⟩ := sections_glue (T := (thickening Y).obj X.index) (W := X.W) C hC hcov sf
    (fun V₁ V₂ h₁ h₂ =>
      (rings_map_inclusion X.index (U := V₁ ⊓ V₂) (V := V₁) inf_le_left (sf V₁ h₁)).symm.trans
      ((compat V₁ V₂ h₁ h₂).trans
        (rings_map_inclusion X.index (U := V₁ ⊓ V₂) (V := V₂) inf_le_right (sf V₂ h₂))))
  exact ⟨a, fun V h => (rings_map_inclusion X.index (hC V h) a).trans (ha V h)⟩

private theorem rings_map_comp {A B C : Object Y} (f : A ⟶ B) (g : B ⟶ C)
    (z : (rings Y ⋙ forget CommRingCat).obj (op C)) :
    (rings Y ⋙ forget CommRingCat).map (f ≫ g).op z =
      (rings Y ⋙ forget CommRingCat).map f.op ((rings Y ⋙ forget CommRingCat).map g.op z) := by
  rw [op_comp, Functor.map_comp]
  rfl

private theorem inclusion_comp (i : Index Y) {U V W : ((thickening Y).obj i).Opens} (hUV : U ≤ V)
    (hVW : V ≤ W) : inclusion i hUV ≫ inclusion i hVW = inclusion i (hUV.trans hVW) := by
  apply Object.Hom.ext
  change 𝟙 i ≫ 𝟙 i = 𝟙 i
  rw [Category.id_comp]

private theorem family_congr {X : Object Y} {s : Sieve X}
    (x : Presieve.FamilyOfElements (rings Y ⋙ forget CommRingCat) s.arrows) {Z : Object Y}
    {f f' : Z ⟶ X} (e : f = f') (hf : s f) (hf' : s f') : x f hf = x f' hf' := by
  subst e
  rfl

end RingsSheaf

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The structure presheaf is a sheaf of rings. -/
theorem rings_isSheaf (Y : SmSch) : Presheaf.IsSheaf (zariski Y) (rings Y) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget (s := forget CommRingCat), isSheaf_iff_isSheaf_of_type]
  intro X s hs x hx
  rw [covering_iff] at hs
  have hsc := hx.to_sieveCompatible
  obtain ⟨a, ha⟩ := site_glue (X := X)
    (fun V => ∃ h : V ≤ X.W, s (inclusion X.index h)) (fun V h => h.1)
    (fun y hy => by
      obtain ⟨V, hV, hyV, hsV⟩ := hs y hy
      exact ⟨V, ⟨hV, hsV⟩, hyV⟩)
    (fun V h => x (inclusion X.index h.1) h.2) (fun V₁ V₂ h₁ h₂ => by
      rw [← hsc, ← hsc]
      exact family_congr x ((inclusion_comp _ _ _).trans (inclusion_comp _ _ _).symm) _ _)
  refine ⟨a, ?_, ?_⟩
  · intro X' f hf
    apply site_ext
    intro y hy
    obtain ⟨V, hV, hyV, hsV⟩ := hs _ (f.over hy)
    let g : (⟨X'.index, X'.W ⊓ (thickening Y).map f.index ⁻¹ᵁ V⟩ : Object Y) ⟶ ⟨X.index, V⟩ :=
      ⟨f.index, inf_le_right⟩
    have key : inclusion X'.index (inf_le_left : X'.W ⊓ (thickening Y).map f.index ⁻¹ᵁ V ≤ X'.W) ≫ f =
        g ≫ inclusion X.index hV := by
      apply Object.Hom.ext
      change 𝟙 X'.index ≫ f.index = f.index ≫ 𝟙 X.index
      rw [Category.id_comp, Category.comp_id]
    refine ⟨X'.W ⊓ (thickening Y).map f.index ⁻¹ᵁ V, inf_le_left, ⟨hy, hyV⟩, ?_⟩
    rw [← rings_map_comp, key, rings_map_comp, ha V ⟨hV, hsV⟩, ← hsc, ← hsc]
    exact family_congr x key.symm _ _
  · intro b hb
    apply site_ext
    intro y hy
    obtain ⟨V, hV, hyV, hsV⟩ := hs y hy
    refine ⟨V, hV, hyV, ?_⟩
    rw [hb _ hsV]
    exact (ha V ⟨hV, hsV⟩).symm

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The structure sheaf of the labelled site. -/
def structureSheaf (Y : SmSch) : Sheaf (zariski Y) CommRingCat := ⟨rings Y, rings_isSheaf Y⟩

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The scalar on an open comes from its
finite coefficient ring by restriction of global sections of its spectrum. -/
def scalars (X : Object Y) : Sh →+* (rings Y).obj (op X) :=
  (Scheme.Γ.map X.W.ι.op).hom.comp ((Scheme.ΓSpecIso X.index.stage.ring).inv.hom.comp
    (algebraMap Sh X.index.stage.algebra))

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The structural scalar on a chart is
the restriction of its image in the coordinate ring. -/
theorem scalars_apply (X : Object Y) (s : Sh) :
    scalars X s = X.W.ι.appTop
      ((Scheme.ΓSpecIso X.index.stage.ring).inv (algebraMap Sh X.index.stage.algebra s)) :=
  by rfl

section ScalarsPow

/-- The completed scalar h acts on a finite stage nilpotently, with exponent the
parameter precision. -/
private theorem stage_parameter_pow (t : Stage) :
    algebraMap Sh t.algebra (algebraMap (Polynomial ℤ) Sh h) ^ t.m.val = 0 := by
  let Yr := OrderRing.localD t.presentation.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩
  have hpar : Yr.completedBaseMap (algebraMap (Polynomial ℤ) Sh h) = parameter Yr.HLimit := by
    let B := t.presentation.Bf t.presentation.J
    have hmap : AdicCompletion.mapₐ (I := Ideal.span {h}) (I' := Ideal.span {parameter B})
        ((algebraMap _ B).comp (algebraMap (Polynomial ℤ) _)).toIntAlgHom
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_singleton _))))
        (AdicCompletion.of (Ideal.span {h}) (Polynomial ℤ) h) = toCompletion B (parameter B) :=
      AdicCompletion.mapₐ_of _ _ h
    have hp : toCompletion B (parameter B) = parameter (completed B) :=
      (toCompletion B).commutes (algebraMap (Polynomial ℤ) _ h)
    exact congrArg Yr.HSystem.of (hmap.trans hp)
  have e1 : algebraMap Sh t.algebra (algebraMap (Polynomial ℤ) Sh h) =
      t.projection (parameter Yr.HLimit) := by
    rw [← hpar]
    rfl
  have hc := (CompletionPair.localPolynomial t.presentation.toPresentation
    ⟨_, ⟨AlgEquiv.refl⟩⟩).mixedEquiv.commutes (algebraMap (Polynomial ℤ) _ h)
  have e2 : t.projection (parameter Yr.HLimit) =
      Ideal.Quotient.mk (t.orderRing.mixedIdeal (t.m.val, t.n.val)) (parameter _) :=
    congrArg (fun z => z.val (t.m.val, t.n.val)) hc
  have e3 : (Ideal.Quotient.mk (t.orderRing.mixedIdeal (t.m.val, t.n.val))
      (parameter (t.presentation.Bf t.presentation.J))) ^ t.m.val = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_left (Ideal.pow_mem_pow (Ideal.subset_span rfl) _)
  rw [e1, e2]
  exact e3

end ScalarsPow

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. On W the structure map factors through
the base at precision m. -/
theorem scalars_pow (X : Object Y) :
    scalars X (algebraMap (Polynomial ℤ) Sh h) ^ X.index.m.val = 0 := by
  rw [← map_pow]
  have h0 := stage_parameter_pow X.index.stage
  rw [← map_pow] at h0
  unfold scalars
  exact (congrArg (fun y : X.index.stage.ring =>
    (Scheme.Γ.map X.W.ι.op).hom ((Scheme.ΓSpecIso X.index.stage.ring).inv.hom y)) h0).trans
    ((congrArg (Scheme.Γ.map X.W.ι.op).hom
      (map_zero (Scheme.ΓSpecIso X.index.stage.ring).inv.hom)).trans (map_zero _))

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The finite base S/(hᵐ). -/
@[expose] def parameterBase (m : ℕ+) : CommRingCat.{0} :=
  CommRingCat.of (Polynomial ℤ ⧸ level h m.val)

section BaseSquare
open scoped TensorProduct

/-- The augmentation kills the parameter h. -/
private theorem augmentation_parameter (t : Stage) : t.augmentation (Ideal.Quotient.mk _
    (parameter (t.presentation.Bf t.presentation.J))) = 0 := by
  rw [Stage.augmentation_mk]
  obtain ⟨e, he⟩ := t.presentation.toPresentation.localRho_factors ⟨_, ⟨AlgEquiv.refl⟩⟩
  have hrho : t.orderRing.rho (parameter (t.presentation.Bf t.presentation.J)) =
      algebraMap (MvPolynomial (Fin ((t.a.len + 1) * t.V.val.card)) (Polynomial ℤ))
        t.presentation.C (algebraMap (Polynomial ℤ) _ h) := by
    have hg := (toCompletion (t.presentation.toAmbient.Bf t.presentation.J)).commutes
      (algebraMap (Polynomial ℤ) _ h)
    show (t.presentation.toPresentation.localRho ⟨_, ⟨AlgEquiv.refl⟩⟩)
      ((toCompletion (t.presentation.toAmbient.Bf t.presentation.J)) _) = _
    refine (congrArg (t.presentation.toPresentation.localRho ⟨_, ⟨AlgEquiv.refl⟩⟩) hg).trans ?_
    rw [he, RingHom.comp_apply]
    exact e.commutes _
  rw [hrho]
  have hs := congrArg (fun φ => φ (algebraMap (Polynomial ℤ)
    (MvPolynomial (Fin ((t.a.len + 1) * t.V.val.card)) (Polynomial ℤ)) h))
    t.presentation.specialAug_spec.1
  simp only [RingHom.comp_apply] at hs
  rw [hs, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  have h0 : (Ideal.Quotient.mk (level (algebraMap (Polynomial ℤ) (Polynomial ℤ ⊗[ℤ] t.A.obj) h) 1))
      (algebraMap (Polynomial ℤ) _ h) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, level, pow_one]
    exact Ideal.subset_span rfl
  rw [h0, map_zero, map_zero]

/-- The completed parameter acts on a finite stage through its algebraic parameter. -/
private theorem stage_parameter_eq (t : Stage) :
    algebraMap Sh t.algebra (algebraMap (Polynomial ℤ) Sh h) =
      Ideal.Quotient.mk _ (parameter (t.presentation.Bf t.presentation.J)) := by
  let Yr := OrderRing.localD t.presentation.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩
  have hpar : Yr.completedBaseMap (algebraMap (Polynomial ℤ) Sh h) = parameter Yr.HLimit := by
    let B := t.presentation.Bf t.presentation.J
    have hmap : AdicCompletion.mapₐ (I := Ideal.span {h}) (I' := Ideal.span {parameter B})
        ((algebraMap _ B).comp (algebraMap (Polynomial ℤ) _)).toIntAlgHom
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_singleton _))))
        (AdicCompletion.of (Ideal.span {h}) (Polynomial ℤ) h) = toCompletion B (parameter B) :=
      AdicCompletion.mapₐ_of _ _ h
    have hp : toCompletion B (parameter B) = parameter (completed B) :=
      (toCompletion B).commutes (algebraMap (Polynomial ℤ) _ h)
    exact congrArg Yr.HSystem.of (hmap.trans hp)
  have e1 : algebraMap Sh t.algebra (algebraMap (Polynomial ℤ) Sh h) =
      t.projection (parameter Yr.HLimit) := by
    rw [← hpar]
    rfl
  have hc := (CompletionPair.localPolynomial t.presentation.toPresentation
    ⟨_, ⟨AlgEquiv.refl⟩⟩).mixedEquiv.commutes (algebraMap (Polynomial ℤ) _ h)
  exact e1.trans (congrArg (fun z => z.val (t.m.val, t.n.val)) hc)

/-- On the residue the scalar h restricts to zero. -/
private theorem closed_scalars_h (X : Object Y) :
    X.closed.appTop.hom (scalars X (algebraMap (Polynomial ℤ) Sh h)) = 0 := by
  have hc : X.closed ≫ X.W.ι = X.residue.ι ≫ X.index.immersion := Scheme.Hom.resLE_comp_ι _ _
  have h3 : ∀ y : X.index.stage.ring, X.index.immersion.appTop.hom
      ((Scheme.ΓSpecIso X.index.stage.ring).inv.hom y) =
      (Scheme.ΓSpecIso X.index.stage.A.obj).inv.hom (X.index.stage.augmentation y) := by
    intro y
    rw [Index.immersion_def]
    exact (congrArg (fun k => k.hom y)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom X.index.stage.augmentation))).symm
  have hy : X.index.stage.augmentation
      (algebraMap Sh X.index.stage.algebra (algebraMap (Polynomial ℤ) Sh h)) = 0 := by
    rw [stage_parameter_eq]
    exact augmentation_parameter _
  have hc' := congrArg (fun k => k.appTop.hom ((Scheme.ΓSpecIso X.index.stage.ring).inv.hom
    (algebraMap Sh X.index.stage.algebra (algebraMap (Polynomial ℤ) Sh h)))) hc
  simp only [Scheme.Hom.comp_appTop] at hc'
  refine hc'.trans ((CommRingCat.comp_apply _ _ _).trans ?_)
  refine (congrArg X.residue.ι.appTop.hom ((h3 _).trans
    (congrArg (Scheme.ΓSpecIso X.index.stage.A.obj).inv.hom hy))).trans ?_
  rw [map_zero, map_zero]

end BaseSquare

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The two scalar maps from Sₘ are the
given coefficients on W and evaluation at q = 1 on the residue. The two
paths in the marked-point diagram agree as scheme morphisms. -/
theorem Object.base_square (X : Object Y) :
    ∃ (g : parameterBase X.index.m →+* (rings Y).obj (op X))
      (e : parameterBase X.index.m →+* ℤ),
      (∀ p, g (Ideal.Quotient.mk _ p) = scalars X (algebraMap (Polynomial ℤ) Sh p)) ∧
      (∀ p, e (Ideal.Quotient.mk _ p) = Polynomial.eval 1 p) ∧
      X.closed ≫ X.W.toScheme.toSpecΓ ≫ Scheme.Spec.map (CommRingCat.ofHom
        (show parameterBase X.index.m →+* Γ(X.W.toScheme, ⊤) from g)).op =
        X.marking ≫ specZIsTerminal.from Y.obj ≫ Spec.map (CommRingCat.ofHom e) := by
  have hg : level h X.index.m.val ≤
      RingHom.ker ((scalars X).comp (algebraMap (Polynomial ℤ) Sh)) := by
    rw [level, Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      RingHom.mem_ker, RingHom.comp_apply, map_pow, map_pow]
    exact scalars_pow X
  have he : level h X.index.m.val ≤ RingHom.ker (Polynomial.evalRingHom (1 : ℤ)) := by
    rw [level, Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      RingHom.mem_ker, map_pow, Polynomial.coe_evalRingHom, h, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_pow X.index.m.ne_zero]
  let g := Ideal.Quotient.lift (level h X.index.m.val) _ (fun a ha => hg ha)
  let e := Ideal.Quotient.lift (level h X.index.m.val) _ (fun a ha => he ha)
  refine ⟨g, e, fun p => Ideal.Quotient.lift_mk _ _ _, fun p => Ideal.Quotient.lift_mk _ _ _, ?_⟩
  let G := CommRingCat.ofHom (show parameterBase X.index.m →+* Γ(X.W.toScheme, ⊤) from g)
  let ι : CommRingCat.of ℤ ⟶ Γ(X.residue.toScheme, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv ≫ (specZIsTerminal.from X.residue.toScheme).appTop
  have hL : X.closed ≫ X.W.toScheme.toSpecΓ ≫ Spec.map G =
      X.residue.toScheme.toSpecΓ ≫ Spec.map (G ≫ X.closed.appTop) := by
    rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, Spec.map_comp]
  have hR : X.marking ≫ specZIsTerminal.from Y.obj ≫ Spec.map (CommRingCat.ofHom e) =
      X.residue.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom e ≫ ι) := by
    rw [← Category.assoc, Spec.map_comp, ← Category.assoc]
    congr 1
    exact specZIsTerminal.hom_ext _ _
  have hring : G ≫ X.closed.appTop = CommRingCat.ofHom e ≫ ι := by
    ext1
    apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext' (RingHom.ext_int _ _)
    have hX : (Polynomial.X : Polynomial ℤ) = h + 1 := by rw [h, sub_add_cancel]
    have hs : scalars X (algebraMap (Polynomial ℤ) Sh Polynomial.X) =
        scalars X (algebraMap (Polynomial ℤ) Sh h) + 1 := by
      rw [hX, map_add, map_one, map_add, map_one]
    show X.closed.appTop.hom (scalars X (algebraMap (Polynomial ℤ) Sh Polynomial.X)) =
      ι.hom (Polynomial.eval 1 Polynomial.X)
    refine (congrArg X.closed.appTop.hom hs).trans ((map_add _ _ _).trans ?_)
    rw [closed_scalars_h, zero_add, Polynomial.eval_X, map_one]
    exact map_one X.closed.appTop.hom
  exact hL.trans ((congrArg (fun k => X.residue.toScheme.toSpecΓ ≫ Spec.map k) hring).trans hR.symm)

section ScalarsNatural

/-- Global sections of opens of affine schemes are natural in maps over a ring map. -/
private theorem gamma_spec_natural {R R' : CommRingCat.{0}} (φ : R ⟶ R') (U : (Spec R).Opens)
    (U' : (Spec R').Opens) (g : U'.toScheme ⟶ U.toScheme) (hg : g ≫ U.ι = U'.ι ≫ Spec.map φ)
    (x : R) :
    (Scheme.Γ.map g.op).hom ((Scheme.Γ.map U.ι.op).hom ((Scheme.ΓSpecIso R).inv.hom x)) =
      (Scheme.Γ.map U'.ι.op).hom ((Scheme.ΓSpecIso R').inv.hom (φ.hom x)) := by
  have hmor : (Scheme.ΓSpecIso R).inv ≫ U.ι.appTop ≫ g.appTop =
      φ ≫ (Scheme.ΓSpecIso R').inv ≫ U'.ι.appTop := by
    rw [← Scheme.Hom.comp_appTop, hg, Scheme.Hom.comp_appTop, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  exact congrArg (fun k => k.hom x) hmor

/-- The scalar maps are compatible with the restriction maps of the structure presheaf. -/
private theorem scalars_natural {X Z : Object Y} (f : X ⟶ Z) (s : Sh) :
    ((rings Y).map f.op).hom (scalars Z s) = scalars X s := by
  let φ : Z.index.stage.ring ⟶ X.index.stage.ring :=
    (forget₂ (CommAlgCat.{0} Sh) CommRingCat).map (Index.subst f.index).map
  have h1 : (middle Y).map f ≫ Z.W.ι = X.W.ι ≫ (thickening Y).map f.index :=
    Scheme.Hom.resLE_comp_ι _ _
  have h3 : φ.hom (algebraMap Sh Z.index.stage.algebra s) = algebraMap Sh X.index.stage.algebra s :=
    (Index.subst f.index).map.hom.commutes s
  have key := gamma_spec_natural φ Z.W X.W ((middle Y).map f) h1
    (algebraMap Sh Z.index.stage.algebra s)
  rw [h3] at key
  exact key

end ScalarsNatural

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The open structure algebras form a
presheaf over the completed base with the given ring maps and scalar actions. -/
theorem exists_openAlgebras (Y : SmSch) :
    ∃ (F : (Object Y)ᵒᵖ ⥤ CommAlgCat.{0} Sh)
      (e : F ⋙ forget₂ _ CommRingCat ≅ rings Y), ∀ (X : Object Y) (s : Sh),
        e.hom.app (op X) (algebraMap Sh (F.obj (op X)) s) = scalars X s := by
  let F : (Object Y)ᵒᵖ ⥤ CommAlgCat.{0} Sh :=
    { obj := fun X => letI := (scalars X.unop).toAlgebra; CommAlgCat.of Sh ((rings Y).obj X)
      map := fun {X Z} f => letI := (scalars X.unop).toAlgebra; letI := (scalars Z.unop).toAlgebra
        CommAlgCat.ofHom { ((rings Y).map f).hom with commutes' := fun s => scalars_natural f.unop s }
      map_id := fun X => by
        let _ := (scalars X.unop).toAlgebra
        apply CommAlgCat.hom_ext
        apply AlgHom.ext
        intro x
        exact congrArg (fun g => g.hom x) ((rings Y).map_id X)
      map_comp := fun {X _ Z} f g => by
        let _ := (scalars X.unop).toAlgebra
        let _ := (scalars Z.unop).toAlgebra
        apply CommAlgCat.hom_ext
        apply AlgHom.ext
        intro x
        exact congrArg (fun k => k.hom x) ((rings Y).map_comp f g) }
  refine ⟨F, NatIso.ofComponents (fun X => Iso.refl _) ?_, fun X s => rfl⟩
  intro X Z f
  rfl

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. Sections with their completed-base algebra structure. -/
def openAlgebras (Y : SmSch) := (exists_openAlgebras Y).choose

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. On forgetting the scalar structure the
chosen algebra presheaf is naturally the ring of sections on the open schemes. -/
theorem openAlgebras_spec (Y : SmSch) : ∃ e : openAlgebras Y ⋙ forget₂ _ CommRingCat ≅ rings Y,
    ∀ (X : Object Y) (s : Sh), e.hom.app (op X) (algebraMap Sh ((openAlgebras Y).obj (op X)) s) =
      scalars X s :=
  (exists_openAlgebras Y).choose_spec

section LineWitness
open Masullo.ADII.Affine

/-- The spectrum of a smooth integral algebra is a smooth ℤ-scheme. -/
private theorem line_spec_smooth (A : smoothRings.FullSubcategory) :
    smoothSchemes (Spec A.obj) := by
  have hA : Algebra.Smooth ℤ A.obj := A.property
  change Smooth _
  rw [show specZIsTerminal.from (Spec A.obj) = Spec.map (CommRingCat.ofHom (algebraMap ℤ A.obj))
    from specZIsTerminal.hom_ext _ _]
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr hA)

/-- Images of generators under the global-sections isomorphism generate. -/
private theorem line_gen_image (A : smoothRings.FullSubcategory) (V : generatingSets A.obj)
    [DecidableEq Γ(Spec A.obj, ⊤)] :
    (V.val.image (Scheme.ΓSpecIso A.obj).inv.hom : Finset _) ∈
      generatingSets Γ(Spec A.obj, ⊤) := by
  change Algebra.adjoin ℤ _ = ⊤
  rw [Finset.coe_image]
  have := Algebra.adjoin_image ℤ (Scheme.ΓSpecIso A.obj).inv.hom.toIntAlgHom (V.val : Set A.obj)
  rw [RingHom.toIntAlgHom_coe] at this
  rw [this, V.property, Algebra.map_top, AlgHom.range_eq_top]
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A.obj).inv).2

end LineWitness

/-- Paper: ADII Example 8.1.1, p. 18. A nonempty proper principal open of the thickened
line carries the restricted residue point, its maximal covering sieve, and a
nonconstant regular function from the finite algebra. -/
theorem open_line_witness : ∃ (Y : SmSch) (X : Object Y) (v : X.index.V.val)
    (j : Fin (X.index.a.len+1)) (e : X.index.stage.A.obj ≃+* Polynomial ℤ),
    e v.val = Polynomial.X ∧ X.W = PrimeSpectrum.basicOpen (X.index.stage.variableAt j v) ∧
    X.W ≠ ⊥ ∧ X.W ≠ ⊤ ∧ ContainsCover X ⊤ ∧
    Nonempty X.residue ∧ Nontrivial ((openAlgebras Y).obj (op X)) := by
  classical
  obtain ⟨t, e, v, -, -, -, -, hv, -, -, -⟩ := Stage.line_witness
  let Y : SmSch := ⟨Spec t.A.obj, line_spec_smooth t.A⟩
  let U : Y.obj.affineOpens := ⟨⊤, isAffineOpen_top (Spec t.A.obj)⟩
  let V' : Masullo.ADII.Affine.generatingSets Γ(Y.obj, U.val) := ⟨_, line_gen_image t.A t.V⟩
  let i : Index Y := ⟨U, V', t.a, t.m, t.n⟩
  let w : i.stage.V.val :=
    ⟨(Scheme.ΓSpecIso t.A.obj).inv.hom v.val, Finset.mem_image_of_mem _ v.property⟩
  let X : Object Y := ⟨i, PrimeSpectrum.basicOpen (i.stage.variableAt 0 w)⟩
  let e' : i.stage.A.obj ≃+* Polynomial ℤ :=
    (Scheme.ΓSpecIso t.A.obj).commRingCatIsoToRingEquiv.trans e
  have hw : e' w.val = Polynomial.X := by
    show e ((Scheme.ΓSpecIso t.A.obj).hom.hom ((Scheme.ΓSpecIso t.A.obj).inv.hom v.val)) = _
    rw [Iso.inv_hom_id_apply]
    exact hv
  have haug : i.stage.augmentation (i.stage.variableAt 0 w) = w.val :=
    Stage.augmentation_variable _ _ _
  have hwX : ¬ IsNilpotent w.val := fun hn => by
    have hn' := hn.map e'
    rw [hw] at hn'
    exact Polynomial.X_ne_zero hn'.eq_zero
  have hwU : ¬ IsUnit w.val := fun hu => Polynomial.not_isUnit_X (hw ▸ hu.map e')
  obtain ⟨p, hp, hwp⟩ : ∃ p : Ideal i.stage.A.obj, p.IsPrime ∧ w.val ∉ p := by
    by_contra! hcon
    exact hwX (nilpotent_iff_mem_prime.mpr hcon)
  let x : PrimeSpectrum i.stage.A.obj := ⟨p, hp⟩
  have hx : x ∈ X.residue := by
    change x ∈ X.index.immersion ⁻¹ᵁ X.W
    rw [Index.immersion_def]
    show PrimeSpectrum.comap i.stage.augmentation x ∈
      PrimeSpectrum.basicOpen (i.stage.variableAt 0 w)
    rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, haug]
    exact hwp
  have hWtop : X.W ≠ ⊤ := fun h => by
    have h' : (⨆ _ : Unit, PrimeSpectrum.basicOpen (i.stage.variableAt 0 w)) = ⊤ := by
      rw [iSup_const]
      exact h
    rw [PrimeSpectrum.iSup_basicOpen_eq_top_iff, Set.range_const,
      Ideal.span_singleton_eq_top] at h'
    exact hwU (haug ▸ h'.map i.stage.augmentation)
  have hWbot : X.W ≠ ⊥ := fun h => hwX (haug ▸
    ((PrimeSpectrum.basicOpen_eq_bot_iff _).mp h).map i.stage.augmentation)
  have hne : Nonempty (⊤ : X.W.toScheme.Opens) := ⟨⟨⟨_, hx⟩, trivial⟩⟩
  have hnt : Nontrivial ((rings Y).obj (op X)) := Scheme.component_nontrivial X.W.toScheme ⊤
  obtain ⟨eo, -⟩ := openAlgebras_spec Y
  refine ⟨Y, X, w, 0, e', hw, rfl, hWbot, hWtop, fun y hy => ⟨X.W, le_rfl, hy, trivial⟩,
    ⟨⟨x, hx⟩⟩, ?_⟩
  exact (eo.app (op X)).commRingCatIsoToRingEquiv.toEquiv.nontrivial

end Masullo.ADII.Site
