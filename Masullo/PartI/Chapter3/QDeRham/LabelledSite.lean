module

public import Masullo.PartI.Chapter3.QDeRham.LabelledThickenings
import Masullo.PartI.Chapter3.QDeRham.LabelledSite_Imports

/-! The indexing category and the geometric arrows of the labelled site. -/

public section
noncomputable section
namespace Masullo.ADII.Site
open CategoryTheory AlgebraicGeometry Opposite Masullo.ADII.Affine Descent
local notation "SmSch" => smoothSchemes.FullSubcategory
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)

variable {Y : SmSch}

/-- Paper: ADII §8.1, p. 17. The coordinate ring of an affine open in a smooth
ℤ-scheme is smooth over ℤ. -/
theorem smooth_open (Y : SmSch) (U : Y.obj.affineOpens) : smoothRings Γ(Y.obj, U.val) := by
  have hY : Smooth (specZIsTerminal.from Y.obj) := Y.property
  have h := HasRingHomProperty.appLE @Smooth (specZIsTerminal.from Y.obj) hY
    ⟨⊤, isAffineOpen_top _⟩ U le_top
  have h2 := (RingHom.Smooth.of_bijective
    (Scheme.ΓSpecIso (CommRingCat.of ℤ)).commRingCatIsoToRingEquiv.symm.bijective).comp h
  refine RingHom.smooth_algebraMap.mp ?_
  convert h2 using 1
  exact Subsingleton.elim _ _

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. All indices of the ambient thickening,
including the chosen affine open in the base. -/
structure Index (Y : SmSch) where
  U : Y.obj.affineOpens
  V : generatingSets Γ(Y.obj, U.val)
  a : SimplexCategory
  m : ℕ+
  n : ℕ+

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The algebraic stage belonging to this affine open. -/
@[expose] def Index.stage (i : Index Y) : Stage :=
  ⟨⟨_, smooth_open Y i.U⟩, i.V, i.a, i.m, i.n⟩

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. An arrow of ambient thickenings restricts
the base, relabels all variables, acts on endpoints, and reduces both precisions. -/
@[ext] structure Index.Hom (i j : Index Y) where
  inc : i.U.val ≤ j.U.val
  labels : ∀ v ∈ j.V.val, (Y.obj.presheaf.map (homOfLE inc).op) v ∈ i.V.val
  θ : j.a ⟶ i.a
  parameterLE : i.m ≤ j.m
  factorialLE : i.n ≤ j.n

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. Identities preserve labels. -/
theorem Index.labels_id (i : Index Y) : ∀ v ∈ i.V.val,
    (Y.obj.presheaf.map (homOfLE (le_refl i.U.val)).op) v ∈ i.V.val := by
  intro v hv
  have : homOfLE (le_refl i.U.val) = 𝟙 _ := Subsingleton.elim _ _
  rw [this, op_id, Y.obj.presheaf.map_id]
  exact hv

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. Compatible label restrictions compose. -/
theorem Index.labels_comp {i j k : Index Y} (f : i.Hom j) (g : j.Hom k) :
    ∀ v ∈ k.V.val, (Y.obj.presheaf.map (homOfLE (f.inc.trans g.inc)).op) v ∈ i.V.val := by
  intro v hv
  have : homOfLE (f.inc.trans g.inc) = homOfLE f.inc ≫ homOfLE g.inc := Subsingleton.elim _ _
  rw [this, op_comp, Y.obj.presheaf.map_comp]
  exact f.labels _ (g.labels v hv)

instance instCategoryIndexSec8 : Category (Index Y) where
  Hom := Index.Hom
  id i := ⟨le_rfl, i.labels_id, 𝟙 _, le_rfl, le_rfl⟩
  comp f g := ⟨f.inc.trans g.inc, Index.labels_comp f g, g.θ ≫ f.θ,
    f.parameterLE.trans g.parameterLE, f.factorialLE.trans g.factorialLE⟩

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 55. The ring substitution of an index morphism. -/
@[expose] def Index.subst {i j : Index Y} (f : i ⟶ j) : j.stage.Substitution i.stage :=
  ⟨ObjectProperty.homMk (Y.obj.presheaf.map (homOfLE f.inc).op), f.labels, f.θ,
    f.parameterLE, f.factorialLE⟩

section

-- Transport `stageMap` along an equality of base maps (the label proofs differ).
private theorem stageMap_congr {A B : smoothRings.FullSubcategory} (f g : A ⟶ B) (hfg : f = g)
    (V : generatingSets A.obj) (W : generatingSets B.obj) (hf : ∀ x ∈ V.val, f.hom.hom x ∈ W.val)
    (hg : ∀ x ∈ V.val, g.hom.hom x ∈ W.val) : stageMap f V W hf = stageMap g V W hg := by
  subst hfg; rfl

end

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The identity index map fixes the finite ring. -/
theorem Index.map_id (i : Index Y) : (subst (𝟙 i)).map = 𝟙 _ := by
  refine (Stage.exists_map _).unique (Stage.Substitution.map_projection _) ?_
  intro z
  have hb : (Index.subst (𝟙 i)).base = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    change Y.obj.presheaf.map (homOfLE (le_refl i.U.val)).op = 𝟙 _
    rw [show homOfLE (le_refl i.U.val) = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Y.obj.presheaf.map_id]
  rw [stageMap_congr _ _ hb _ _ _ (fun _ hx => hx), stageMap_id, NatTrans.id_app,
    show (Index.subst (𝟙 i)).θ = 𝟙 _ from rfl, CategoryTheory.Functor.map_id,
    ConcreteCategory.id_apply, ConcreteCategory.id_apply]
  rfl

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. Finite pullbacks compose in ring order. -/
theorem Index.map_comp {i j k : Index Y} (f : i ⟶ j) (g : j ⟶ k) :
    (subst (f ≫ g)).map = (subst g).map ≫ (subst f).map := by
  refine ((Stage.exists_map _).unique ?_ (Stage.Substitution.map_projection _)).symm
  intro z
  have hb : (Index.subst (f ≫ g)).base = (Index.subst g).base ≫ (Index.subst f).base := by
    apply ObjectProperty.hom_ext
    rw [ObjectProperty.FullSubcategory.comp_hom]
    change Y.obj.presheaf.map (homOfLE (f.inc.trans g.inc)).op =
      Y.obj.presheaf.map (homOfLE g.inc).op ≫ Y.obj.presheaf.map (homOfLE f.inc).op
    rw [← Y.obj.presheaf.map_comp, ← op_comp]
    rfl
  have key := (stageMap (Index.subst f).base j.stage.V i.stage.V (Index.subst f).labels).naturality
    (Index.subst g).θ
  have hc := stageMap_comp (Index.subst g).base (Index.subst f).base k.stage.V j.stage.V i.stage.V
    (Index.subst g).labels (Index.subst f).labels
  rw [stageMap_congr _ _ hb _ _ _
      (fun x hx => (Index.subst f).labels _ ((Index.subst g).labels x hx)),
    ← hc, show (Index.subst (f ≫ g)).θ = (Index.subst g).θ ≫ (Index.subst f).θ from rfl,
    CategoryTheory.Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine Eq.trans (b := (Index.subst f).map ((Index.subst g).map (k.stage.projection z))) rfl ?_
  rw [Stage.Substitution.map_projection, Stage.Substitution.map_projection,
    ConcreteCategory.comp_apply]
  have key' := ConcreteCategory.congr_hom key
    ((stageMap (Index.subst g).base k.stage.V j.stage.V (Index.subst g).labels).app k.stage.a z)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at key'
  rw [key']

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The contravariant diagram of finite coefficient algebras. -/
@[expose] def finiteDiagram (Y : SmSch) : (Index Y)ᵒᵖ ⥤ CommAlgCat.{0} Sh where
  obj i := i.unop.stage.algebra
  map f := (Index.subst f.unop).map
  map_id i := Index.map_id i.unop
  map_comp f g := Index.map_comp g.unop f.unop

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. Taking spectra gives the ambient diagram of thickenings. -/
@[expose] def thickening (Y : SmSch) : Index Y ⥤ Scheme :=
  ((finiteDiagram Y) ⋙ forget₂ _ CommRingCat).rightOp ⋙ Scheme.Spec

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The marked closed immersion of the affine
base into the indexed thickening. -/
def Index.immersion (i : Index Y) : Spec i.stage.A.obj ⟶ (thickening Y).obj i :=
  Spec.map (CommRingCat.ofHom i.stage.augmentation)

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. Characterizing lemma: the marked immersion
is the spectrum of the finite augmentation. -/
theorem Index.immersion_def (i : Index Y) :
    i.immersion = Spec.map (CommRingCat.ofHom i.stage.augmentation) := by rfl

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. An object is an arbitrary Zariski open of
its specified thickening. -/
structure Object (Y : SmSch) where
  index : Index Y
  W : ((thickening Y).obj index).Opens

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The residue open is the inverse image of W
along the augmentation immersion. -/
@[expose] def Object.residue (X : Object Y) := X.index.immersion ⁻¹ᵁ X.W

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The specified residue point takes values in Y. -/
def Object.marking (X : Object Y) : X.residue.toScheme ⟶ Y.obj :=
  X.residue.ι ≫ X.index.U.property.fromSpec

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. Characterizing lemma: the marking is the
residue inclusion followed by the affine-open structure map to Y. -/
theorem Object.marking_def (X : Object Y) :
    X.marking = X.residue.ι ≫ X.index.U.property.fromSpec := by rfl

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 55. The open in the source must map into the
open in the target under the specified ambient morphism. -/
@[ext] structure Object.Hom (X Z : Object Y) where
  index : X.index ⟶ Z.index
  over : X.W ≤ (thickening Y).map index ⁻¹ᵁ Z.W

instance instCategoryObjectSec8 : Category (Object Y) where
  Hom := Object.Hom
  id X := ⟨𝟙 _, by simp⟩
  comp f g := ⟨f.index ≫ g.index, by
    rw [Functor.map_comp]
    exact fun _ hx => g.over (f.over hx)⟩

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 55. The geometric part of a site morphism is
the restriction of the ambient scheme map. -/
@[expose] def middle (Y : SmSch) : Object Y ⥤ Scheme where
  obj X := X.W
  map {X Z} f := ((thickening Y).map f.index).resLE Z.W X.W f.over
  map_id X := by
    change Scheme.Hom.resLE ((thickening Y).map (𝟙 _)) _ _ _ = _
    apply (cancel_mono X.W.ι).mp
    simp
  map_comp f g := by
    change Scheme.Hom.resLE ((thickening Y).map (f.index ≫ g.index)) _ _ _ = _
    simp [Scheme.Hom.resLE_comp_resLE]

section

-- A map compatible with augmentations through a bijection is surjective on spectra
-- whenever the source augmentation is.
private theorem comap_surjective_of_square {R T A A' : Type*} [CommRing R] [CommRing T]
    [CommRing A] [CommRing A'] (φ : R →+* T) (aR : R →+* A) (aT : T →+* A') (b : A →+* A')
    (hb : Function.Bijective b) (hsq : aT.comp φ = b.comp aR)
    (hR : Function.Surjective (PrimeSpectrum.comap aR)) :
    Function.Surjective (PrimeSpectrum.comap φ) := by
  intro p
  obtain ⟨q, rfl⟩ := hR p
  let e := RingEquiv.ofBijective b hb
  refine ⟨PrimeSpectrum.comap aT (PrimeSpectrum.comap e.symm.toRingHom q), ?_⟩
  have : e.symm.toRingHom.comp b = RingHom.id _ := by
    ext x; exact e.symm_apply_apply x
  rw [← PrimeSpectrum.comap_comp_apply, hsq, PrimeSpectrum.comap_comp_apply,
    ← PrimeSpectrum.comap_comp_apply b, this, PrimeSpectrum.comap_id]

end

/-- Paper: ADII Example 8.1.1, p. 18. Every index morphism over the same base open,
including a reduction of precision, maps onto the whole underlying space. -/
theorem precision_surjective {i j : Index Y} (f : i ⟶ j) (sameOpen : i.U = j.U) :
    Function.Surjective ((thickening Y).map f) := by
  let b : Γ(Y.obj, j.U.val) ⟶ Γ(Y.obj, i.U.val) := Y.obj.presheaf.map (homOfLE f.inc).op
  have : IsIso (homOfLE f.inc) :=
    ⟨homOfLE (sameOpen ▸ le_refl i.U.val), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have haug : i.stage.augmentation.comp (Index.subst f).map.hom.toRingHom =
      b.hom.comp j.stage.augmentation := by
    ext x
    exact Stage.Substitution.map_augmentation _ x
  exact comap_surjective_of_square _ _ _ b.hom (ConcreteCategory.bijective_of_isIso b) haug
    (Stage.homeomorph j.stage).surjective

section

-- The spectrum of a smooth integral algebra is a smooth ℤ-scheme.
private theorem spec_smooth (A : smoothRings.FullSubcategory) : smoothSchemes (Spec A.obj) := by
  have hA : Algebra.Smooth ℤ A.obj := A.property
  change Smooth _
  rw [show specZIsTerminal.from (Spec A.obj) = Spec.map (CommRingCat.ofHom (algebraMap ℤ A.obj))
    from specZIsTerminal.hom_ext _ _]
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr hA)

-- Images of generators under the global-sections isomorphism generate.
private theorem gen_image (A : smoothRings.FullSubcategory) (V : generatingSets A.obj)
    [DecidableEq Γ(Spec A.obj, ⊤)] :
    (V.val.image (Scheme.ΓSpecIso A.obj).inv.hom : Finset _) ∈ generatingSets Γ(Spec A.obj, ⊤) := by
  change Algebra.adjoin ℤ _ = ⊤
  rw [Finset.coe_image]
  have := Algebra.adjoin_image ℤ (Scheme.ΓSpecIso A.obj).inv.hom.toIntAlgHom (V.val : Set A.obj)
  rw [RingHom.toIntAlgHom_coe] at this
  rw [this, V.property, Algebra.map_top, AlgHom.range_eq_top]
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A.obj).inv).2

end

/-- Paper: ADII Example 8.1.1, p. 18. Both cofaces have the codegeneracy as a
retraction in ring order. The two index arrows remain distinct on the line. -/
theorem endpoints_witness : ∃ (Y : SmSch) (i j : Index Y) (f g : j ⟶ i) (s : i ⟶ j),
    Nonempty (i.stage.A.obj ≃+* Polynomial ℤ) ∧ i.U = j.U ∧ i.a.len = 0 ∧ j.a.len = 1 ∧
    f ≠ g ∧ s ≫ f = 𝟙 i ∧ s ≫ g = 𝟙 i ∧ (Index.subst f).map ≠ (Index.subst g).map := by
  classical
  obtain ⟨t, e, v, j₀, k₀, hlen, -, -, hne, -, -⟩ := Stage.line_witness
  let Y : SmSch := ⟨Spec t.A.obj, spec_smooth t.A⟩
  let U : Y.obj.affineOpens := ⟨⊤, isAffineOpen_top (Spec t.A.obj)⟩
  let ι := (Scheme.ΓSpecIso t.A.obj).inv
  let V' : generatingSets Γ(Y.obj, U.val) := ⟨_, gen_image t.A t.V⟩
  let i : Index Y := ⟨U, V', SimplexCategory.mk 0, t.m, t.n⟩
  let j : Index Y := ⟨U, V', t.a, t.m, t.n⟩
  have hid : ∀ x, Y.obj.presheaf.map (homOfLE (le_refl U.val)).op x = x := by
    intro x
    rw [show homOfLE (le_refl U.val) = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Y.obj.presheaf.map_id]
    rfl
  have hlab : ∀ v ∈ V'.val, Y.obj.presheaf.map (homOfLE (le_refl U.val)).op v ∈ V'.val :=
    fun v hv => (hid v).symm ▸ hv
  let mk (θ : t.a ⟶ SimplexCategory.mk 0) : i ⟶ j := ⟨le_refl U.val, hlab, θ, le_rfl, le_rfl⟩
  let mk' (θ : SimplexCategory.mk 0 ⟶ t.a) : j ⟶ i := ⟨le_refl U.val, hlab, θ, le_rfl, le_rfl⟩
  have hjk : j₀ ≠ k₀ := fun h => hne (h ▸ rfl)
  refine ⟨Y, i, j, mk' (SimplexCategory.const _ _ j₀), mk' (SimplexCategory.const _ _ k₀),
    mk (SimplexCategory.const _ _ 0),
    ⟨(Scheme.ΓSpecIso t.A.obj).commRingCatIsoToRingEquiv.trans e⟩, rfl, rfl, hlen, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hjk
    have := congrArg (fun φ : j ⟶ i => φ.θ.toOrderHom 0) h
    rwa [SimplexCategory.const_apply, SimplexCategory.const_apply] at this
  · exact Index.Hom.ext (Subsingleton.elim _ _)
  · exact Index.Hom.ext (Subsingleton.elim _ _)
  · intro h
    have hinv : ∀ y : t.A.obj, (Scheme.ΓSpecIso t.A.obj).hom.hom (ι.hom y) = y := fun y =>
      Iso.inv_hom_id_apply (Scheme.ΓSpecIso t.A.obj) y
    let ψ : Stage.Substitution j.stage t := ⟨ObjectProperty.homMk (Scheme.ΓSpecIso t.A.obj).hom,
      fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact (hinv y).symm ▸ hy,
      𝟙 t.a, le_rfl, le_rfl⟩
    have key : ∀ (l : Fin (t.a.len + 1)) (x : V'.val), x.val = ι.hom v.val →
        ψ.map (j.stage.variableAt l x) = t.variableAt l v := by
      intro l x hx
      refine (Stage.Substitution.map_variable ψ l x).trans ?_
      congr 1
      exact Subtype.ext ((congrArg _ hx).trans (hinv v.val))
    let w : V'.val := ⟨ι.hom v.val, Finset.mem_image_of_mem _ v.property⟩
    have h1 := (Stage.Substitution.map_variable
        (Index.subst (mk' (SimplexCategory.const _ _ j₀))) 0 w).symm.trans
      ((ConcreteCategory.congr_hom h (i.stage.variableAt 0 w)).trans
        (Stage.Substitution.map_variable (Index.subst (mk' (SimplexCategory.const _ _ k₀))) 0 w))
    have h2 := congrArg ψ.map h1
    exact hne ((key _ _ (by exact hid w.val)).symm.trans (h2.trans (key _ _ (by exact hid w.val))))

end Masullo.ADII.Site
