module

public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.AffineFibres.Restriction
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.AffineFibres.Acyclic
import Mathlib.Algebra.Homology.Functor
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-!
# Derived sections on the affine fibres of the labelled site

ADII v1, Theorem 8.2.1, Equation (8.2.2), p. 18, lines 1122–1144.
The module sheaf is resolved on the total site. We evaluate this single resolution
on every whole thickening and prove that its augmentation is a quasi-isomorphism
in the category of diagrams. All coefficient modules are in universe zero.

`chosen_fiber_resolution` uses Sec8d's chosen complex. The theorem
`derivedSections_finiteDiagram` computes its derived sections over the completed base. `exists_structure_finite_resolution` gives the full computation
for a sheaf built with the explicit chart scalars, and
`chosen_sections_finiteDiagram_forget` compares the chosen complex with the finite
diagram on forgetting scalars.
-/

public section
noncomputable section
namespace Masullo.ADII.Site
open CategoryTheory Limits Opposite AlgebraicGeometry Descent
local notation "SmSch" => smoothSchemes.FullSubcategory
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "ModS" => (ModuleCat Sh : Type 1)
local notation "Ab" => (AddCommGrpCat : Type 1)
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] HasDerivedCategory.standard

namespace AffineFibres
open HomologicalComplex

/-- On one fibre the geometric map of a basic inclusion is the inclusion
of the corresponding open subschemes. -/
theorem middle_inclusion {Y : SmSch} (i : Index Y) {U V : ((thickening Y).obj i).Opens}
    (h : U ≤ V) :
    (middle Y).map (inclusion i h) = ((thickening Y).obj i).homOfLE h := by
  have key : ∀ g : (thickening Y).obj i ⟶ (thickening Y).obj i, g = 𝟙 _ →
      ∀ h' : U ≤ g ⁻¹ᵁ V, g.resLE V U h' = ((thickening Y).obj i).homOfLE h := by
    rintro g rfl h'
    exact Scheme.Hom.resLE_id _
  exact key _ ((thickening Y).map_id i) _

/-- The canonical identifications of the sections of open subschemes
commute with restriction. -/
theorem topIso_naturality {X : Scheme.{0}} {U V : X.Opens} (h : U ≤ V) :
    (X.homOfLE h).appTop ≫ U.topIso.hom =
      V.topIso.hom ≫ X.presheaf.map (homOfLE h).op := by
  erw [Scheme.homOfLE_appTop, Scheme.Opens.topIso_hom, Scheme.Opens.topIso_hom,
    ← X.presheaf.map_comp, ← X.presheaf.map_comp]
  rfl

/-- Paper: ADII Equation (8.2.2), p. 18. On all opens in a fibre the underlying
rings recover the structure sheaf of its affine spectrum. -/
theorem fiber_rings {Y : SmSch} (i : Index Y) :
    Nonempty ((fiberOpens i).op ⋙ rings Y ≅ ((thickening Y).obj i).presheaf) := by
  refine ⟨NatIso.ofComponents (fun U => U.unop.topIso) ?_⟩
  intro U V f
  change ((middle Y).map (inclusion i (leOfHom f.unop))).appTop ≫ _ = _
  rw [middle_inclusion]
  exact topIso_naturality (leOfHom f.unop)

/-- Paper: ADII Equation (8.2.2), p. 18. The restricted structure sheaf is
the additive structure sheaf after forgetting the base action. -/
theorem fiber_modules {Y : SmSch} (i : Index Y)
    (E : Sheaf (zariski Y) ModS)
    (e : E.obj ⋙ forget₂ ModS Ab ≅ rings Y ⋙ forget₂ _ RingCat ⋙ forget₂ _ Ab) :
    Nonempty (((restrictModules Sh i).obj E).obj ⋙ forget₂ ModS Ab ≅
      ((thickening Y).obj i).presheaf ⋙ forget₂ _ RingCat ⋙ forget₂ _ Ab) := by
  obtain ⟨a⟩ := fiber_rings i
  exact ⟨Functor.isoWhiskerLeft (fiberOpens i).op e ≪≫
    Functor.isoWhiskerRight a (forget₂ _ RingCat ⋙ forget₂ _ Ab)⟩

/-- Paper: ADII Equation (8.2.2), p. 18. The actual map of the resolution evaluated
on a whole thickening is a quasi-isomorphism of completed-base modules. -/
theorem quasiIso_fiber {Y : SmSch} {E : Sheaf (zariski Y) ModS}
    (e : E.obj ⋙ forget₂ ModS Ab ≅ rings Y ⋙ forget₂ _ RingCat ⋙ forget₂ _ Ab)
    (I : InjectiveResolution E) (i : Index Y) :
    QuasiIso (((sheafToPresheaf (zariski Y) ModS ⋙
      (evaluation _ _).obj (op ((whole Y).obj i))).mapHomologicalComplex upN).map I.ι) := by
  have : Module.Flat ℤ Sh := Module.Flat.trans ℤ (Polynomial ℤ) Sh
  have : IsAffine ((thickening Y).obj i) := inferInstanceAs (IsAffine (Spec i.stage.ring))
  let F := restrictModules Sh i
  have : F.PreservesHomology := restrictModules_exact Sh i
  have : F.PreservesInjectiveObjects := restrictModules_injectives Sh i
  let G := sheafToPresheaf (Opens.grothendieckTopology ((thickening Y).obj i).carrier) ModS ⋙
    (evaluation _ _).obj (op ⊤)
  obtain ⟨φ⟩ := fiber_modules i E e
  exact quasiIso_map_of_mapInjectiveResolution I F G
    (quasiIso_affine_augmentation Sh _ (F.mapInjectiveResolution I) φ)

/-- Paper: ADII Equation (8.2.2), p. 18. The same resolution map is a quasi-isomorphism
of diagrams, including all changes of index. -/
theorem quasiIso_diagram {Y : SmSch} {E : Sheaf (zariski Y) ModS}
    (e : E.obj ⋙ forget₂ ModS Ab ≅ rings Y ⋙ forget₂ _ RingCat ⋙ forget₂ _ Ab)
    (I : InjectiveResolution E) :
    QuasiIso (((moduleFiberSections Sh Y).mapHomologicalComplex upN).map I.ι) := by
  rw [quasiIso_iff_evaluation]
  exact fun i => quasiIso_fiber e I i.unop

/-- Paper: ADII Equation (8.2.2), p. 18. On forgetting scalars the chosen
structure sheaf has precisely the prescribed additive restrictions. -/
theorem structure_additive (Y : SmSch) :
    Nonempty ((openAlgebras Y ⋙ modules) ⋙ forget₂ ModS Ab ≅
      rings Y ⋙ forget₂ _ RingCat ⋙ forget₂ _ Ab) := by
  obtain ⟨e, -⟩ := openAlgebras_spec Y
  exact ⟨Functor.isoWhiskerRight e (forget₂ _ RingCat ⋙ forget₂ _ Ab)⟩

end AffineFibres

open AffineFibres

/-- Paper: ADII Equation (8.2.2), p. 18. The structure sheaf resolution on the
total site restricts on every affine fibre to a resolution computing ordinary
sections in degree zero. -/
theorem structure_fiber_quasiIso (Y : SmSch)
    (I : InjectiveResolution (⟨_, modules_isSheaf Y⟩ : Sheaf (zariski Y) ModS))
    (i : Index Y) :
    QuasiIso (((sheafToPresheaf (zariski Y) ModS ⋙
      (evaluation _ _).obj (op ((whole Y).obj i))).mapHomologicalComplex upN).map I.ι) :=
  quasiIso_fiber (structure_additive Y).some I i

namespace AffineFibres
open HomologicalComplex

/-- Paper: ADII Equation (8.2.2), p. 18. An injective resolution of any diagram
identified with the whole-fibre sections. Its terms and differentials are
the actual restrictions, and its augmentation uses the given identification. -/
@[expose] def diagramResolution {Y : SmSch} {E : Sheaf (zariski Y) ModS}
    (e : E.obj ⋙ forget₂ ModS Ab ≅ rings Y ⋙ forget₂ _ RingCat ⋙ forget₂ _ Ab)
    (I : InjectiveResolution E) {D : (Index Y)ᵒᵖ ⥤ ModS}
    (r : D ≅ (moduleFiberSections Sh Y).obj E) : InjectiveResolution D where
  cocomplex := ((moduleFiberSections Sh Y).mapHomologicalComplex upN).obj I.cocomplex
  injective n := injective_moduleFiberSections Sh Y (I.cocomplex.X n)
  ι := (CochainComplex.single₀ _).map r.hom ≫
    (singleMapHomologicalComplex (moduleFiberSections Sh Y) upN 0).inv.app E ≫
    ((moduleFiberSections Sh Y).mapHomologicalComplex upN).map I.ι
  quasiIso := by
    have := quasiIso_diagram e I
    exact quasiIso_comp _ _

/-- Paper: ADII Equation (8.2.2), p. 18. In degree zero the augmentation at
each index is the prescribed identification followed by the original sheaf map. -/
theorem diagramResolution_ι_zero {Y : SmSch} {E : Sheaf (zariski Y) ModS}
    (e : E.obj ⋙ forget₂ ModS Ab ≅ rings Y ⋙ forget₂ _ RingCat ⋙ forget₂ _ Ab)
    (I : InjectiveResolution E) {D : (Index Y)ᵒᵖ ⥤ ModS}
    (r : D ≅ (moduleFiberSections Sh Y).obj E) (i : Index Y) :
    ((diagramResolution e I r).ι.f 0).app (op i) =
      r.hom.app (op i) ≫ (I.ι.f 0).hom.app (op ((whole Y).obj i)) := by
  simp only [diagramResolution, comp_f, CochainComplex.single₀_map_f_zero,
    singleMapHomologicalComplex_inv_app_self, CochainComplex.single₀ObjXSelf,
    Iso.refl_hom, Iso.refl_inv, Category.id_comp]
  rfl

/-- Paper: ADII Equation (8.2.2), p. 18. Taking the limit of this resolution
is already an isomorphism of cochain complexes with sections on the total site. -/
theorem diagramResolution_limit {Y : SmSch} {E : Sheaf (zariski Y) ModS}
    (e : E.obj ⋙ forget₂ ModS Ab ≅ rings Y ⋙ forget₂ _ RingCat ⋙ forget₂ _ Ab)
    (I : InjectiveResolution E) {D : (Index Y)ᵒᵖ ⥤ ModS}
    (r : D ≅ (moduleFiberSections Sh Y).obj E) :
    Nonempty ((((sheafToPresheaf (zariski Y) ModS ⋙ lim).mapHomologicalComplex upN).obj I.cocomplex) ≅
      ((lim.mapHomologicalComplex upN).obj (diagramResolution e I r).cocomplex)) :=
  limit_moduleFiberSections Sh Y I.cocomplex

/-- Passing to the derived category makes the computation independent of the
injective resolution of the diagram. -/
theorem diagramResolution_compare {Y : SmSch} {E : Sheaf (zariski Y) ModS}
    (e : E.obj ⋙ forget₂ ModS Ab ≅ rings Y ⋙ forget₂ _ RingCat ⋙ forget₂ _ Ab)
    (I : InjectiveResolution E) {D : (Index Y)ᵒᵖ ⥤ ModS}
    (r : D ≅ (moduleFiberSections Sh Y).obj E) (J : InjectiveResolution D) :
    Nonempty (DerivedCategory.Q.obj
      ((((sheafToPresheaf (zariski Y) ModS ⋙ lim).mapHomologicalComplex upN).obj I.cocomplex).extend
        ComplexShape.embeddingUpNat) ≅
      DerivedCategory.Q.obj (((lim.mapHomologicalComplex upN).obj J.cocomplex).extend
        ComplexShape.embeddingUpNat)) := by
  obtain ⟨s⟩ := diagramResolution_limit e I r
  let L : ((Index Y)ᵒᵖ ⥤ ModS) ⥤ ModS := lim
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  let k := L.mapHomotopyEquiv ((diagramResolution e I r).homotopyEquiv J)
  let Q := ComplexShape.embeddingUpNat.extendFunctor ModS ⋙ DerivedCategory.Q
  have : IsIso (Q.map k.hom) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((quasiIso_extendMap_iff _ _).mpr k.quasiIso_hom)
  exact ⟨Q.mapIso s ≪≫ asIso (Q.map k.hom)⟩

end AffineFibres

/-- Paper: ADII Equation (8.2.2), p. 18. The restricted total-site resolution
resolves the diagram of actual sections of the chosen structure sheaf. -/
theorem structure_fiber_resolution (Y : SmSch)
    (I : InjectiveResolution (⟨_, modules_isSheaf Y⟩ : Sheaf (zariski Y) ModS)) :
    ∃ J : InjectiveResolution ((whole Y).op ⋙ openAlgebras Y ⋙ modules),
      J.cocomplex = ((moduleFiberSections Sh Y).mapHomologicalComplex upN).obj I.cocomplex ∧
      Nonempty ((((sheafToPresheaf (zariski Y) ModS ⋙ lim).mapHomologicalComplex upN).obj I.cocomplex) ≅
        ((lim.mapHomologicalComplex upN).obj J.cocomplex)) :=
  let e := (structure_additive Y).some
  ⟨diagramResolution e I (Iso.refl _), rfl, diagramResolution_limit e I (Iso.refl _)⟩

namespace AffineFibres

/-- Paper: ADII Equation (8.2.2), p. 18. Restrict a finite coefficient to
an open of its spectrum. The square is natural for every site arrow. -/
theorem coefficient_naturality {Y : SmSch} {X Z : Object Y} (f : X ⟶ Z) :
    let φ := (forget₂ (CommAlgCat.{0} Sh) CommRingCat).map ((finiteDiagram Y).map f.index.op)
    φ ≫ (Scheme.ΓSpecIso X.index.stage.ring).inv ≫ X.W.ι.appTop =
      (Scheme.ΓSpecIso Z.index.stage.ring).inv ≫ Z.W.ι.appTop ≫ (rings Y).map f.op := by
  intro φ
  have hsq : (middle Y).map f ≫ Z.W.ι = X.W.ι ≫ Spec.map φ := Scheme.Hom.resLE_comp_ι _ _
  change _ = _ ≫ Z.W.ι.appTop ≫ ((middle Y).map f).appTop
  erw [← Scheme.Hom.comp_appTop, hsq, Scheme.Hom.comp_appTop, ← Category.assoc,
    ← Category.assoc, Scheme.ΓSpecIso_inv_naturality φ]
  rfl

/-- Paper: ADII Equation (8.2.2), p. 18. The affine rings of all whole
thickenings with their geometric maps recover the finite ring diagram. -/
theorem whole_ring_iso (Y : SmSch) :
    ∃ r : finiteDiagram Y ⋙ forget₂ _ CommRingCat ≅ (whole Y).op ⋙ rings Y,
      ∀ i : Index Y, r.hom.app (op i) =
        (Scheme.ΓSpecIso i.stage.ring).inv ≫ ((whole Y).obj i).W.ι.appTop := by
  let k (i : Index Y) : i.stage.ring ≅ (rings Y).obj (op ((whole Y).obj i)) :=
    (Scheme.ΓSpecIso i.stage.ring).symm ≪≫
      Scheme.Γ.mapIso ((thickening Y).obj i).topIso.op
  refine ⟨NatIso.ofComponents (fun i => k i.unop) ?_, fun _ => rfl⟩
  intro i j f
  exact coefficient_naturality ((whole Y).map f.unop)

/-- A ring diagram isomorphism preserving scalars is an algebra diagram
isomorphism. The component maps are unchanged. -/
theorem lift_ring_iso {C : Type} [SmallCategory C] {R : Type} [CommRing R]
    {A B : C ⥤ CommAlgCat.{0} R}
    (r : A ⋙ forget₂ _ CommRingCat ≅ B ⋙ forget₂ _ CommRingCat)
    (h : ∀ i : C, ∀ s : R, r.hom.app i (algebraMap R (A.obj i) s) =
      algebraMap R (B.obj i) s) :
    ∃ e : A ≅ B, ∀ i, (forget₂ _ CommRingCat).map (e.hom.app i) = r.hom.app i := by
  let a (i : C) : (A.obj i) ≃ₐ[R] (B.obj i) :=
    AlgEquiv.ofCommutes (r.app i).commRingCatIsoToRingEquiv (h i)
  refine ⟨NatIso.ofComponents (fun i => CommAlgCat.isoMk (a i)) ?_, fun _ => rfl⟩
  intro i j f
  apply (forget₂ _ CommRingCat).map_injective
  rw [Functor.map_comp, Functor.map_comp]
  exact r.hom.naturality f

/-- Paper: ADII Equation (8.2.2), p. 18. An algebra lift of the geometric rings with
the prescribed scalar action on whole thickenings has precisely the finite
coefficient algebras and substitutions as its diagram of whole sections. -/
theorem whole_algebra_iso {Y : SmSch} {F : (Object Y)ᵒᵖ ⥤ CommAlgCat.{0} Sh}
    (e : F ⋙ forget₂ _ CommRingCat ≅ rings Y)
    (h : ∀ (i : Index Y) (s : Sh),
      e.hom.app (op ((whole Y).obj i)) (algebraMap Sh (F.obj (op ((whole Y).obj i))) s) =
        ((whole Y).obj i).W.ι.appTop
          ((Scheme.ΓSpecIso i.stage.ring).inv (algebraMap Sh i.stage.algebra s))) :
    Nonempty (finiteDiagram Y ≅ (whole Y).op ⋙ F) := by
  obtain ⟨r, hr⟩ := whole_ring_iso Y
  let k : finiteDiagram Y ⋙ forget₂ _ CommRingCat ≅
      ((whole Y).op ⋙ F) ⋙ forget₂ _ CommRingCat :=
    r ≪≫ Functor.isoWhiskerLeft (whole Y).op e.symm
  suffices hs : ∀ i : (Index Y)ᵒᵖ, ∀ s : Sh,
      k.hom.app i (algebraMap Sh ((finiteDiagram Y).obj i) s) =
        algebraMap Sh (((whole Y).op ⋙ F).obj i) s from
    ⟨(lift_ring_iso k hs).choose⟩
  rintro ⟨i⟩ s
  change e.inv.app (op ((whole Y).obj i))
    (r.hom.app (op i) (algebraMap Sh i.stage.algebra s)) = _
  rw [hr]
  exact (congrArg (e.inv.app (op ((whole Y).obj i))) (h i s).symm).trans
    (Iso.hom_inv_id_apply (e.app (op ((whole Y).obj i))) _)

end AffineFibres

/-- Paper: ADII Equation (8.2.2), p. 18. The chosen resolution used in the
definition of derived sections gives a chain-level comparison with the
limit of a resolution of the whole-open modules. -/
theorem chosen_fiber_resolution (Y : SmSch) :
    ∃ J : InjectiveResolution ((whole Y).op ⋙ openAlgebras Y ⋙ modules),
      J.cocomplex = ((moduleFiberSections Sh Y).mapHomologicalComplex upN).obj
        (exists_resolution Y).choose ∧
      Nonempty ((((sheafToPresheaf (zariski Y) ModS ⋙ lim).mapHomologicalComplex upN).obj
        (exists_resolution Y).choose) ≅ ((lim.mapHomologicalComplex upN).obj J.cocomplex)) := by
  obtain ⟨u, hq, hi⟩ := (exists_resolution Y).choose_spec
  exact structure_fiber_resolution Y
    { cocomplex := (exists_resolution Y).choose, ι := u, quasiIso := hq, injective := hi }

/-- Paper: ADII Equation (8.2.2), p. 18. Restricting the chosen sheaf resolution to the
whole thickenings gives an injective resolution of the finite module diagram. -/
theorem finite_fiber_resolution (Y : SmSch) :
    ∃ J : InjectiveResolution (finiteDiagram Y ⋙ modules),
      J.cocomplex = ((moduleFiberSections Sh Y).mapHomologicalComplex upN).obj
        (exists_resolution Y).choose ∧
      Nonempty ((((sheafToPresheaf (zariski Y) ModS ⋙ lim).mapHomologicalComplex upN).obj
        (exists_resolution Y).choose) ≅ ((lim.mapHomologicalComplex upN).obj J.cocomplex)) := by
  obtain ⟨e, he⟩ := openAlgebras_spec Y
  obtain ⟨r⟩ := whole_algebra_iso e fun i s => (he _ s).trans (scalars_apply _ s)
  obtain ⟨u, hq, hi⟩ := (exists_resolution Y).choose_spec
  let I : InjectiveResolution (⟨_, modules_isSheaf Y⟩ : Sheaf (zariski Y) ModS) :=
    { cocomplex := (exists_resolution Y).choose, ι := u, quasiIso := hq, injective := hi }
  let e' := (structure_additive Y).some
  let a := Functor.isoWhiskerRight r modules
  exact ⟨diagramResolution e' I a, rfl, diagramResolution_limit e' I a⟩

/-- Paper: ADII Equation (8.2.2), p. 18. Derived sections on the
labelled site are the derived limit computed using *any* injective resolution
of the finite module diagram. -/
theorem derivedSections_finiteDiagram (Y : SmSch)
    (J : InjectiveResolution (finiteDiagram Y ⋙ modules)) :
    Nonempty (derivedSections Y ≅
      DerivedCategory.Q.obj (((lim.mapHomologicalComplex upN).obj J.cocomplex).extend
        ComplexShape.embeddingUpNat)) := by
  obtain ⟨e, he⟩ := openAlgebras_spec Y
  obtain ⟨r⟩ := whole_algebra_iso e fun i s => (he _ s).trans (scalars_apply _ s)
  obtain ⟨u, hq, hi⟩ := (exists_resolution Y).choose_spec
  let I : InjectiveResolution (⟨_, modules_isSheaf Y⟩ : Sheaf (zariski Y) ModS) :=
    { cocomplex := (exists_resolution Y).choose, ι := u, quasiIso := hq, injective := hi }
  rw [derivedSections_def]
  exact diagramResolution_compare (structure_additive Y).some I
    (Functor.isoWhiskerRight r modules) J

namespace AffineFibres

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. The ring maps from the completed base to
the rings of all opens, expressed directly via restriction from the spectrum. -/
def coefficientCone (Y : SmSch) :
    (Functor.const _).obj (CommRingCat.of Sh) ⟶ rings Y where
  app X := CommRingCat.ofHom (algebraMap Sh X.unop.index.stage.algebra) ≫
    (Scheme.ΓSpecIso X.unop.index.stage.ring).inv ≫ X.unop.W.ι.appTop
  naturality := by
    intro X Z f
    let φ := (forget₂ (CommAlgCat.{0} Sh) CommRingCat).map
      ((finiteDiagram Y).map f.unop.index.op)
    have hφ : CommRingCat.ofHom (algebraMap Sh X.unop.index.stage.algebra) ≫ φ =
        CommRingCat.ofHom (algebraMap Sh Z.unop.index.stage.algebra) := by
      ext x
      exact ((finiteDiagram Y).map f.unop.index.op).hom.commutes x
    erw [Functor.const_obj_map, Category.id_comp, Category.assoc, Category.assoc,
      ← coefficient_naturality f.unop, ← Category.assoc _ φ, hφ]
    rfl

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. Realize the structure rings as a presheaf
of algebras over the completed base, including the formula for scalars on every
open. This uses the category of rings under the completed base. -/
theorem exists_coefficient_lift (Y : SmSch) :
    ∃ (F : (Object Y)ᵒᵖ ⥤ CommAlgCat.{0} Sh)
      (e : F ⋙ forget₂ _ CommRingCat ≅ rings Y), ∀ (X : Object Y) (s : Sh),
        e.hom.app (op X) (algebraMap Sh (F.obj (op X)) s) =
          X.W.ι.appTop ((Scheme.ΓSpecIso X.index.stage.ring).inv
            (algebraMap Sh X.index.stage.algebra s)) := by
  let F := Under.lift (rings Y) (coefficientCone Y) ⋙
    (commAlgCatEquivUnder (CommRingCat.of Sh)).inverse
  exact ⟨F, NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl), fun _ _ => rfl⟩

/-- Having the structure rings as the underlying ring presheaf implies
descent for the completed-base module presheaf. -/
theorem lift_isSheaf {Y : SmSch} {F : (Object Y)ᵒᵖ ⥤ CommAlgCat.{0} Sh}
    (e : F ⋙ forget₂ _ CommRingCat ≅ rings Y) :
    Presheaf.IsSheaf (zariski Y) (F ⋙ modules) := by
  have hr : Presheaf.IsSheaf (zariski Y) (rings Y ⋙ forget CommRingCat) :=
    Presheaf.isSheaf_comp_of_isSheaf _ _ _ (rings_isSheaf Y)
  let e' : (F ⋙ modules) ⋙ forget ModS ≅ rings Y ⋙ forget CommRingCat :=
    Functor.isoWhiskerRight e (forget CommRingCat)
  rw [Presheaf.isSheaf_iff_isSheaf_forget (s := forget ModS)]
  exact (Presheaf.isSheaf_of_iso_iff e').2 hr

end AffineFibres

/-- Paper: ADII Equation (8.2.2), p. 18. There is a structure sheaf of completed-base
modules with the exact geometric ring maps and scalar formula on every open.
For every injective resolution of this sheaf, its whole-fibre sections give
an injective resolution of the finite module diagram computing global sections. -/
theorem exists_structure_finite_resolution (Y : SmSch) :
    ∃ (F : (Object Y)ᵒᵖ ⥤ CommAlgCat.{0} Sh)
      (e : F ⋙ forget₂ _ CommRingCat ≅ rings Y)
      (hF : Presheaf.IsSheaf (zariski Y) (F ⋙ modules)),
      (∀ (X : Object Y) (s : Sh), e.hom.app (op X) (algebraMap Sh (F.obj (op X)) s) =
        X.W.ι.appTop ((Scheme.ΓSpecIso X.index.stage.ring).inv
          (algebraMap Sh X.index.stage.algebra s))) ∧
      ∀ I : InjectiveResolution (⟨_, hF⟩ : Sheaf (zariski Y) ModS),
        ∃ J : InjectiveResolution (finiteDiagram Y ⋙ modules),
          J.cocomplex = ((moduleFiberSections Sh Y).mapHomologicalComplex upN).obj I.cocomplex ∧
          Nonempty ((((sheafToPresheaf (zariski Y) ModS ⋙ lim).mapHomologicalComplex upN).obj
            I.cocomplex) ≅ ((lim.mapHomologicalComplex upN).obj J.cocomplex)) := by
  obtain ⟨F, e, he⟩ := exists_coefficient_lift Y
  obtain ⟨r⟩ := whole_algebra_iso e fun i s => he ((whole Y).obj i) s
  refine ⟨F, e, lift_isSheaf e, he, fun I => ?_⟩
  let e' := Functor.isoWhiskerRight e (forget₂ _ RingCat ⋙ forget₂ _ Ab)
  let a := Functor.isoWhiskerRight r modules
  exact ⟨diagramResolution e' I a, rfl, diagramResolution_limit e' I a⟩

/-- Paper: ADII Equation (8.2.2), p. 18. Existence of an injective resolution
of the finite diagram follows here from injectives on the total site. -/
theorem finiteDiagram_hasResolution (Y : SmSch) :
    Nonempty (InjectiveResolution (finiteDiagram Y ⋙ modules)) := by
  obtain ⟨F, _, hF, -, hI⟩ := exists_structure_finite_resolution Y
  exact ⟨(hI (injectiveResolution (⟨_, hF⟩ : Sheaf (zariski Y) ModS))).choose⟩

namespace AffineFibres
section
variable (C : Type) [SmallCategory C] (R : Type) [CommRing R]

/-- For a flat ℤ-algebra, the underlying diagram of abelian groups of an
injective module diagram is injective. -/
theorem forget_diagram_injectives [Module.Flat ℤ R] :
    ((Functor.whiskeringRight C _ _).obj (forget₂ (ModuleCat.{0} R) Ab)).PreservesInjectiveObjects := by
  obtain ⟨L, ⟨adj⟩, hL⟩ := forget_leftAdjoint R C
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (adj.whiskerRight C)

/-- An isomorphism on underlying diagrams compares the underlying derived
limits of module resolutions, without requiring the isomorphism to be linear. -/
theorem compare_underlying [Module.Flat ℤ R] {D D' : C ⥤ ModuleCat.{0} R}
    (e : D ⋙ forget₂ _ Ab ≅ D' ⋙ forget₂ _ Ab)
    (I : InjectiveResolution D) (J : InjectiveResolution D') :
    let G := lim (J := C) ⋙ forget₂ (ModuleCat.{0} R) Ab
    Nonempty (DerivedCategory.Q.obj
      (((G.mapHomologicalComplex upN).obj I.cocomplex).extend ComplexShape.embeddingUpNat) ≅
      DerivedCategory.Q.obj
      (((G.mapHomologicalComplex upN).obj J.cocomplex).extend ComplexShape.embeddingUpNat)) := by
  intro G
  let U := forget₂ (ModuleCat.{0} R) Ab
  let W := (Functor.whiskeringRight C _ _).obj U
  have : W.PreservesInjectiveObjects := forget_diagram_injectives C R
  have : W.Additive := ⟨by intros; rfl⟩
  have : W.PreservesHomology := by infer_instance
  let A := W.mapInjectiveResolution I
  let B := W.mapInjectiveResolution J
  let B' : InjectiveResolution (W.obj D) :=
    { cocomplex := B.cocomplex
      injective := B.injective
      ι := (CochainComplex.single₀ _).map e.hom ≫ B.ι }
  let L := lim (J := C) (C := Ab)
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  let k := L.mapHomotopyEquiv (A.homotopyEquiv B')
  let Q := ComplexShape.embeddingUpNat.extendFunctor Ab ⋙ DerivedCategory.Q
  have hk : IsIso (Q.map k.hom) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr k.quasiIso_hom)
  let t := NatIso.mapHomologicalComplex (preservesLimitNatIso (J := C) U) upN
  let p := @asIso _ _ _ _ _ hk
  exact ⟨Q.mapIso (t.app I.cocomplex) ≪≫ p ≪≫
    (Q.mapIso (t.app J.cocomplex)).symm⟩

end
end AffineFibres

/-- Paper: ADII Equation (8.2.2), p. 18. After forgetting scalars, the very complex
used in Sec8d for derived sections computes the derived limit of the finite
modules, for any resolution of the latter. Only the underlying ring maps are
needed for this version. -/
theorem chosen_sections_finiteDiagram_forget (Y : SmSch)
    (J : InjectiveResolution (finiteDiagram Y ⋙ modules)) :
    let U := forget₂ ModS Ab
    let Γ := sheafToPresheaf (zariski Y) ModS ⋙ lim
    let K := (Γ.mapHomologicalComplex upN).obj (exists_resolution Y).choose
    let L := (lim.mapHomologicalComplex upN).obj J.cocomplex
    Nonempty (DerivedCategory.Q.obj
      (((U.mapHomologicalComplex upN).obj K).extend ComplexShape.embeddingUpNat) ≅
      DerivedCategory.Q.obj
      (((U.mapHomologicalComplex upN).obj L).extend ComplexShape.embeddingUpNat)) := by
  intro U Γ K L
  have : Module.Flat ℤ Sh := Module.Flat.trans ℤ (Polynomial ℤ) Sh
  obtain ⟨r, -⟩ := whole_ring_iso Y
  obtain ⟨e, -⟩ := openAlgebras_spec Y
  let t := Functor.isoWhiskerRight (Functor.isoWhiskerLeft (whole Y).op e ≪≫ r.symm)
    (forget₂ _ RingCat ⋙ forget₂ _ Ab)
  obtain ⟨I, -, ⟨s⟩⟩ := chosen_fiber_resolution Y
  obtain ⟨k⟩ := compare_underlying (Index Y)ᵒᵖ Sh t I J
  let Q := ComplexShape.embeddingUpNat.extendFunctor Ab ⋙ DerivedCategory.Q
  exact ⟨Q.mapIso ((U.mapHomologicalComplex upN).mapIso s) ≪≫ k⟩

end Masullo.ADII.Site
