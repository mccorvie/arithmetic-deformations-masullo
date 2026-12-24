module

public import Masullo.PartI.Chapter3.EtaleFrames.Comparison
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Existence
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration.Fiber
import Masullo.PartI.Chapter3.EtaleFrames.DerivedQuasicategoryPilot_Imports

/-!
# Affine comparisons in the derived quasicategory

Paper: Theorem I.3.2.4.1, p. 88 (Complete, 2026-12-13, `1:thm:aff`).
We localize unbounded complexes of modules over the completed base. All diagrams
below concern the additive comparison. The multiplication is outside this construction.

* `comparisonIso` identifies the ordinary localization, without raising the universe
  of the morphisms of complexes. The nerve has values in `Type 1`.
* `diagram_contractible` and `inverseData_contractible` concern strict simplicial
  fibers. Their points fix the original diagram and the actual forward edge.
* `framedEdge` uses one simultaneous extension of the localization map.
  `prism` transports the common functor to every framed presentation at once.
  `family_contractible` applies to this entire natural equivalence.
* `pull_triangle_simplex` and `realize_pull_comp` compare composition in the nerve
  with the ordinary cocycle. The last sections treat changes of presentation.
-/

public section
noncomputable section
namespace Masullo.ADII.Affine.DerivedPilot

open CategoryTheory SSet
open scoped Simplicial

open SSet.HomotopyCategory

section Nerve

universe u v
/-- The vertices and arrows of the nerve, allowing different object and hom universes. -/
@[expose] def intoNerve (C : Type u) [Category.{v} C] : C ⥤ (nerve C).HomotopyCategory where
  obj X := .mk (nerveEquiv.symm X)
  map f := homMk (nerve.edgeMk f)
  map_id X := (congrArg homMk (nerve.edgeMk_id X)).trans (homMk_id _)
  map_comp f g := (homMk_comp_homMk ((nerve.nonempty_compStruct_iff f g _).2 rfl).some).symm

variable {C : Type u} [Category.{v} C]

instance intoNerve_isEquivalence : (intoNerve C).IsEquivalence := by
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro X Y f g hfg
    have h := (homMk_eq_homMk_iff (nerve.edgeMk f) (nerve.edgeMk g)).1 hfg
    rw [← nerve.edgeMk_id] at h
    exact (Category.id_comp f).symm.trans ((nerve.nonempty_compStruct_iff _ _ _).1 h)
  · intro X Y f
    obtain ⟨e, rfl⟩ := homMk_surjective (X := nerve C) (x := nerveEquiv.symm X) (y := nerveEquiv.symm Y) f
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
    exact ⟨g, rfl⟩
  · intro X
    induction X with
    | mk x =>
      obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective x
      exact ⟨A, ⟨Iso.refl _⟩⟩

/-- The marked one-simplices are precisely the arrows satisfying the given property. -/
@[expose] def marking (W : MorphismProperty C) : Set ((nerve C) _⦋1⦌) :=
  {w | ∃ (X Y : C) (f : X ⟶ Y), W f ∧ (nerve.edgeMk f).edge = w}

private theorem marked_class {X Y : C} (f : X ⟶ Y) :
    Arrow.mk ((intoNerve C).map f) =
      Arrow.mk (homMk (Edge.mk' (nerve.edgeMk f).edge)) :=
  SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk (nerve.edgeMk f).toTruncated
    (Edge.mk' (nerve.edgeMk f).edge).toTruncated rfl

private theorem ordinary_localization {D : SSet.{max u v}} [Quasicategory D]
    {p : nerve C ⟶ D} {W : MorphismProperty C} (hp : SSet.IsLocalization p (marking W)) :
    (intoNerve C ⋙ mapHomotopyCategory p).IsLocalization W := by
  let E := (intoNerve C).asEquivalence
  have := hp.isLocalization_mapHomotopyCategory
  refine Functor.IsLocalization.of_equivalence_source (mapHomotopyCategory p)
    (MorphismProperty.ofHoms fun w : marking W ↦ homMk (Edge.mk' w.val))
    _ _ E.symm ?_ ?_ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight E.counitIso _ ≪≫ Functor.leftUnitor _)
  · rintro _ _ _ ⟨⟨w, hw⟩⟩
    obtain ⟨X, Y, f, hf, rfl⟩ := hw
    have i : Arrow.mk f ≅ Arrow.mk (E.inverse.map (E.functor.map f)) :=
      Arrow.isoMk (E.unitIso.app X) (E.unitIso.app Y) (E.unitIso.hom.naturality f).symm
    exact ⟨X, Y, f, hf, ⟨i ≪≫ E.inverse.mapArrow.mapIso (eqToIso (marked_class f))⟩⟩
  · intro X Y f hf
    have he := hp.isEquivalence_map _ ⟨X, Y, f, hf, rfl⟩
    exact ((Edge.isEquivalence_iff_of_edge_eq (e := (Edge.mk' (nerve.edgeMk f).edge).map p)
      (e' := (nerve.edgeMk f).map p) rfl).mp he).isIso_homotopyCategoryHomMk

end Nerve

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Ch" => CochainComplex (ModuleCat Sh : Type 1) ℤ
local notation "Wq" => HomologicalComplex.quasiIso (ModuleCat Sh : Type 1) (ComplexShape.up ℤ)
attribute [local instance] HasDerivedCategory.standard

/-- The derived quasicategory of modules over the completed base. -/
def derived : SSet.{1} := (exists_isLocalization (nerve Ch) (marking Wq)).choose

/-- The localization on the entire nerve of unbounded complexes. -/
def project : nerve Ch ⟶ derived :=
  (exists_isLocalization (nerve Ch) (marking Wq)).choose_spec.choose

instance derived_quasicategory : Quasicategory derived :=
  (exists_isLocalization (nerve Ch) (marking Wq)).choose_spec.choose_spec.1

/-- The quasicategorical universal property, marking all quasi-isomorphisms. -/
theorem project_isLocalization : SSet.IsLocalization project (marking Wq) :=
  (exists_isLocalization (nerve Ch) (marking Wq)).choose_spec.choose_spec.2

/-- The induced localization on ordinary categories. -/
@[expose] def toHo : Ch ⥤ derived.HomotopyCategory := intoNerve Ch ⋙ mapHomotopyCategory project

instance toHo_isLocalization : toHo.IsLocalization Wq := by
  exact ordinary_localization project_isLocalization

/-- The comparison with Mathlib's standard derived category by uniqueness of localization. -/
def comparison : derived.HomotopyCategory ≌ DerivedCategory (ModuleCat Sh : Type 1) :=
  Localization.uniq toHo DerivedCategory.Q Wq

/-- The specified natural identification on complexes. -/
def comparisonIso : toHo ⋙ comparison.functor ≅ DerivedCategory.Q :=
  Localization.compUniqFunctor toHo DerivedCategory.Q Wq

/-- The vertex of the derived quasicategory represented by a complex. -/
@[expose] def vertex (X : Ch) : derived _⦋0⦌ := project.app _ (nerveEquiv.symm X)

/-- The edge of the derived quasicategory induced by an actual cochain map. -/
@[expose] def edge {X Y : Ch} (f : X ⟶ Y) : Edge (vertex X) (vertex Y) :=
  (nerve.edgeMk f).map project

/-- Compatibility on actual cochain maps under the canonical identification of objects. -/
theorem comparison_map {X Y : Ch} (f : X ⟶ Y) :
    comparison.functor.map (homMk (edge f)) ≫ comparisonIso.hom.app Y =
      comparisonIso.hom.app X ≫ DerivedCategory.Q.map f :=
  comparisonIso.hom.naturality f

/-- The image of a quasi-isomorphism is an equivalence edge. -/
theorem edge_equivalence {X Y : Ch} (f : X ⟶ Y) (hf : QuasiIso f) :
    (edge f).IsEquivalence :=
  (Edge.isEquivalence_iff_of_edge_eq (e := (Edge.mk' (nerve.edgeMk f).edge).map project) (e' := edge f) rfl).mp
    (project_isLocalization.isEquivalence_map _ ⟨X, Y, f, hf, rfl⟩)

section Inverses

universe u
open MonoidalClosed MorphismProperty HomotopicalAlgebra
open SSet.modelCategoryQuillen
variable {K L D : SSet.{u}} [Quasicategory D]

/-- The point of the restricted functor space given by the specified diagram. -/
@[expose] def diagramPoint (W : Set (K _⦋1⦌)) (F : K ⟶ D)
    (hF : ∀ w ∈ W, ((Edge.mk' w).map F).IsEquivalence) :
    (functorsInverting W D : SSet) _⦋0⦌ :=
  ⟨(ihomObj₀Equiv _ _).symm F, (ihomObj₀Equiv_symm_mem_functorsInverting_iff W F).2 hF⟩

/-- Vertices of the simplicial fiber are extensions with the whole diagram fixed. -/
theorem mem_extension_fiber_iff {W : Set (K _⦋1⦌)} (i : K ⟶ L)
    (hi : ∀ w ∈ W, IsIso (homMk ((Edge.mk' w).map i))) (F : K ⟶ D)
    (hF : ∀ w ∈ W, ((Edge.mk' w).map F).IsEquivalence) (G : L ⟶ D) :
    (ihomObj₀Equiv _ _).symm G ∈
        (fiber (functorsInverting.precomp i hi D) (diagramPoint W F hF)).obj (.op ⦋0⦌) ↔
      i ≫ G = F := by
  rw [mem_fiber_iff]
  have h : (⦋0⦌.const ⦋0⦌ 0) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  rw [h, op_id, CategoryTheory.Functor.map_id, types_id_apply, Subtype.ext_iff]
  have hG : (functorsInverting W D).ι.app _ ((functorsInverting.precomp i hi D).app _
      ((ihomObj₀Equiv _ _).symm G)) = (ihomObj₀Equiv _ _).symm (i ≫ G) := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, functorsInverting.precomp_ι,
      pre_app_app_ihomObj₀Equiv_symm]
  simp only [Subfunctor.ι_app] at hG
  exact ⟨fun a ↦ (ihomObj₀Equiv K D).symm.injective (hG.symm.trans a),
    fun a ↦ hG.trans (congrArg (ihomObj₀Equiv K D).symm a)⟩

/-- Restriction after attaching walking isomorphisms at all marked edges. -/
@[expose] def restrictDiagram (W : Set (K _⦋1⦌)) (D : SSet.{u}) [Quasicategory D] :=
  functorsInverting.precomp (equivalenceAttachment.ι W)
    (equivalenceAttachment.isIso_homotopyCategoryHomMk_map_ι W) D

/-- Simultaneous coherent inverse choices with the original diagram fixed form a
weakly contractible Kan complex. -/
theorem diagram_contractible (W : Set (K _⦋1⦌)) (F : K ⟶ D)
    (hF : ∀ w ∈ W, ((Edge.mk' w).map F).IsEquivalence) :
    Fibration (restrictDiagram W D) ∧
    KanComplex (fiber (restrictDiagram W D) (diagramPoint W F hF)) ∧
    IsWeaklyContractible (fiber (restrictDiagram W D) (diagramPoint W F hF)) := by
  obtain ⟨h, h'⟩ := rlp_monomorphisms_iff_fibration_and_isWeaklyContractible_fiber.mp
    (equivalenceAttachment.rlp_monomorphisms_precomp W D)
  have : Fibration (restrictDiagram W D) := h
  exact ⟨h, fiber.kanComplex _ _, h' _⟩

local notation "oneMark" => {SSet.yonedaEquiv (𝟙 Δ[1])}

/-- The generating edge becomes invertible in the walking isomorphism. -/
theorem walking_inverts : ∀ w ∈ (oneMark : Set ((Δ[1] : SSet.{u}) _⦋1⦌)),
    IsIso (homMk ((Edge.mk' w).map coherentIso.edgeInclusion)) := by
  rw [← equivalenceAttachment.ι_stdSimplexOneIso_hom]
  exact isIso_homotopyCategoryHomMk_map_comp _
    (equivalenceAttachment.isIso_homotopyCategoryHomMk_map_ι _) _

/-- Restriction along the forward arrow of the nerve of the walking isomorphism. -/
@[expose] def restrictInverse (D : SSet.{u}) [Quasicategory D] :=
  functorsInverting.precomp coherentIso.edgeInclusion walking_inverts D

/-- The one-edge attachment identifies with the walking isomorphism under the standard edge.
Consequently its actual restriction map is a trivial Kan fibration. -/
theorem restrictInverse_rlp (D : SSet.{u}) [Quasicategory D] :
    (monomorphisms SSet.{u}).rlp (restrictInverse D) := by
  have eq : restrictInverse D =
      (pre equivalenceAttachment.stdSimplexOneIso.hom).app D ≫ restrictDiagram oneMark D := by
    rw [← cancel_mono (functorsInverting oneMark D).ι, Category.assoc]
    simp only [restrictInverse, restrictDiagram, functorsInverting.precomp_ι,
      ← NatTrans.comp_app, ← pre_map, equivalenceAttachment.ι_stdSimplexOneIso_hom]
  rw [eq]
  have : IsIso (pre equivalenceAttachment.stdSimplexOneIso.{u}.hom) :=
    ⟨⟨pre equivalenceAttachment.stdSimplexOneIso.inv,
      by rw [← pre_map, Iso.inv_hom_id, pre_id], by rw [← pre_map, Iso.hom_inv_id, pre_id]⟩⟩
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (rlp_of_isIso _ _)
    (equivalenceAttachment.rlp_monomorphisms_precomp _ D)

variable {x y : D _⦋0⦌} (e : Edge x y)

theorem edge_inverts (he : e.IsEquivalence) :
    ∀ w ∈ (oneMark : Set ((Δ[1] : SSet.{u}) _⦋1⦌)), ((Edge.mk' w).map (SSet.yonedaEquiv.symm e.edge)).IsEquivalence := by
  intro w hw
  obtain rfl := Set.mem_singleton_iff.mp hw
  refine (Edge.isEquivalence_iff_of_edge_eq (e := e) ?_).mp he
  rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.id_comp,
    Equiv.apply_symm_apply]

/-- The simplicial space of coherent inverses to the fixed edge, including higher data. -/
@[expose] def inverseData (he : e.IsEquivalence) :=
  fiber (restrictInverse D)
    (diagramPoint oneMark (SSet.yonedaEquiv.symm e.edge) (edge_inverts e he))

/-- Paper: Theorem I.3.2.4.1, p. 88. Contractibility for the specified equivalence. -/
theorem inverseData_contractible (he : e.IsEquivalence) :
    Fibration (restrictInverse D) ∧ KanComplex (inverseData e he) ∧
      IsWeaklyContractible (inverseData e he) := by
  obtain ⟨h, h'⟩ := rlp_monomorphisms_iff_fibration_and_isWeaklyContractible_fiber.mp
    (restrictInverse_rlp D)
  exact ⟨h, fiber.kanComplex _ _, h' _⟩

/-- The fiber fixes the forward edge, with no quotient by homotopy. -/
theorem mem_inverseData_iff (he : e.IsEquivalence) (G : coherentIso ⟶ D) :
    (ihomObj₀Equiv _ _).symm G ∈ (inverseData e he).obj (.op ⦋0⦌) ↔
      G.app _ coherentIso.hom.edge = e.edge := by
  refine (mem_extension_fiber_iff _ walking_inverts _ (edge_inverts e he) G).trans ?_
  rw [← SSet.yonedaEquiv.injective.eq_iff, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
    coherentIso.yonedaEquiv_edgeInclusion]

end Inverses

section Simultaneous

/-- A single extension of the entire diagram of complexes supplies every inverse
used in the integral zigzags. -/
theorem exists_allInverses :
    ∃ G : (nerve Ch).equivalenceAttachment (marking Wq) ⟶ derived,
      equivalenceAttachment.ι (marking Wq) ≫ G = project := by
  have hF := project_isLocalization.isEquivalence_map
  have hc := (diagram_contractible _ project hF).2.2
  obtain ⟨⟨v, hv⟩⟩ := hc.nonempty
  obtain ⟨G, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective v
  exact ⟨G, (mem_extension_fiber_iff _ (equivalenceAttachment.isIso_homotopyCategoryHomMk_map_ι _)
    _ hF G).mp hv⟩

/-- The walking isomorphism for a quasi-isomorphism in the simultaneous extension. -/
@[expose] def walkingMap {X Y : Ch} (f : X ⟶ Y) (hf : QuasiIso f) : coherentIso ⟶ derived :=
  equivalenceAttachment.ofEdge (marking Wq) ⟨_, X, Y, f, hf, rfl⟩ ≫ exists_allInverses.choose

/-- The forward edge of this walking isomorphism is the given cochain map. -/
theorem walkingMap_hom {X Y : Ch} (f : X ⟶ Y) (hf : QuasiIso f) :
    (walkingMap f hf).app _ coherentIso.hom.edge = (edge f).edge := by
  have h := equivalenceAttachment.edgeInclusion_ofEdge_assoc (marking Wq)
    ⟨_, X, Y, f, hf, rfl⟩ exists_allInverses.choose
  rw [exists_allInverses.choose_spec] at h
  have h' := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, coherentIso.yonedaEquiv_edgeInclusion, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply] at h'
  exact h'

/-- Inverse edge and both triangles, extracted from the same coherent diagram. -/
@[expose] def inverse {X Y : Ch} (f : X ⟶ Y) (hf : QuasiIso f) : (edge f).InvStruct :=
  coherentIso.invStructOfEqMapHom (g := walkingMap f hf) (walkingMap_hom f hf).symm

end Simultaneous

section Ordinary

variable {X Y Z : Ch}

/-- The object identification with both endpoints given explicitly. -/
def atVertex (X : Ch) : comparison.functor.obj (.mk (vertex X)) ≅ DerivedCategory.Q.obj X :=
  comparisonIso.app X

/-- The ordinary map represented by an edge, using the specified comparison isomorphism. -/
@[expose] def realize (e : Edge (vertex X) (vertex Y)) :
    DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y :=
  (atVertex X).inv ≫ comparison.functor.map (homMk e) ≫ (atVertex Y).hom

theorem realize_congr {e f : Edge (vertex X) (vertex Y)} (h : homMk e = homMk f) :
    realize e = realize f := by
  rw [realize, realize, h]

theorem realize_faithful {e f : Edge (vertex X) (vertex Y)} (h : realize e = realize f) :
    homMk e = homMk f := by
  rw [realize, realize, cancel_epi, cancel_mono] at h
  exact comparison.functor.map_injective h

theorem realize_edge (f : X ⟶ Y) : realize (edge f) = DerivedCategory.Q.map f := by
  rw [realize, Iso.inv_comp_eq]
  exact comparison_map f

theorem realize_triangle {e : Edge (vertex X) (vertex Y)} {f : Edge (vertex Y) (vertex Z)}
    {g : Edge (vertex X) (vertex Z)} (t : Edge.CompStruct e f g) :
    realize e ≫ realize f = realize g := by
  rw [realize, realize, realize, ← homMk_comp_homMk t, comparison.functor.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

theorem realize_comp (e : Edge (vertex X) (vertex Y)) (f : Edge (vertex Y) (vertex Z)) :
    realize (e.comp f) = realize e ≫ realize f :=
  (realize_triangle (e.compStruct f)).symm

theorem realize_id (X : Ch) : realize (X := X) (Edge.id (vertex X)) = 𝟙 _ := by
  rw [realize, homMk_id, comparison.functor.map_id, Category.id_comp, Iso.inv_hom_id]

theorem realize_inverse (f : X ⟶ Y) (hf : QuasiIso f) :
    DerivedCategory.Q.map f ≫ realize (inverse f hf).inv = 𝟙 _ := by
  rw [← realize_edge, realize_triangle (inverse f hf).homInvId, realize_id]

private theorem comp_equiv {D : SSet} [Quasicategory D] {x y z : D _⦋0⦌}
    {e : Edge x y} {f : Edge y z} (he : e.IsEquivalence) (hf : f.IsEquivalence) :
    (e.comp f).IsEquivalence := by
  have := he.isIso_homotopyCategoryHomMk
  have := hf.isIso_homotopyCategoryHomMk
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, ← homMk_comp_homMk (e.compStruct f)]
  infer_instance

end Ordinary

local notation "ChN" => CochainComplex (ModuleCat Sh : Type 1) ℕ
local notation "extZ" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1)
local notation "completeN" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
local notation "SmoothZ" => smoothRings.FullSubcategory

section Zigzag

variable {R : Type} [CommRing R] [Algebra S R] {d k : ℕ}
  (F : FramedPresentation d k R) (A : SmoothZ) (φ : red(R) ≃+* A.obj)

/-- The extension by zero of an integral quasi-isomorphism is marked. -/
theorem extended_marked {X Y : ChN} (f : X ⟶ Y) (hf : QuasiIso f) :
    QuasiIso ((extZ).map f) :=
  (HomologicalComplex.quasiIso_extendMap_iff f _).mpr hf

/-- Paper: Theorem I.3.2.4.1, p. 88. All four edges of the displayed integral zigzag
are equivalences after extension by zero and localization. -/
theorem zigzag_equivalences :
    (edge ((extZ).map ((completeN).map F.comparison))).IsEquivalence ∧
    (edge ((extZ).map ((completeN).map F.presentation.eta))).IsEquivalence ∧
    (edge ((extZ).map ((completeN).map F.presentation.iota))).IsEquivalence ∧
    (edge ((extZ).map (lastArrow F.presentation A φ))).IsEquivalence := by
  obtain ⟨hc, ha, hi, hb⟩ := affine_zigzag F A φ
  exact ⟨edge_equivalence _ (extended_marked _ hc), edge_equivalence _ (extended_marked _ ha),
    edge_equivalence _ (extended_marked _ hi), edge_equivalence _ (extended_marked _ hb)⟩

/-- Paper: Theorem I.3.2.4.1, p. 88. Compose the four actual edges, taking the inverse
of the incoming Čech augmentation from the simultaneous walking-isomorphism extension. -/
@[expose] def framedEdge :
    Edge (vertex ((extZ).obj ((completeN).obj F.L))) (vertex ((extZ).obj (cochains.obj A))) :=
  (edge ((extZ).map ((completeN).map F.comparison))).comp
    ((edge ((extZ).map ((completeN).map F.presentation.eta))).comp
      ((inverse _ (extended_marked _ (affine_zigzag F A φ).2.2.1)).inv.comp
        (edge ((extZ).map (lastArrow F.presentation A φ)))))

theorem framedEdge_equivalence : (framedEdge F A φ).IsEquivalence := by
  obtain ⟨hc, ha, _, hb⟩ := zigzag_equivalences F A φ
  exact comp_equiv hc (comp_equiv ha (comp_equiv
    (inverse _ (extended_marked _ (affine_zigzag F A φ).2.2.1)).invStructInv.isEquivalence hb))

/-- The class of the higher comparison is the previously specified ordinary map. -/
theorem realize_framedEdge : realize (framedEdge F A φ) = (framedEquiv F A φ).hom := by
  obtain ⟨m, hm, he⟩ := framedEquiv_spec F A φ
  rw [framedEdge, realize_comp, realize_comp, realize_comp, realize_edge, realize_edge,
    realize_edge, he]
  have hi := extended_marked _ (affine_zigzag F A φ).2.2.1
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hi
  have eq : realize (inverse _ hi).inv ≫
      DerivedCategory.Q.map ((extZ).map (lastArrow F.presentation A φ)) = m := by
    rw [← cancel_epi (DerivedCategory.Q.map ((extZ).map ((completeN).map F.presentation.iota))),
      ← Category.assoc, realize_inverse, Category.id_comp]
    exact hm.symm
  rw [eq]
  rfl

end Zigzag

section Transport

universe u
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed MorphismProperty
variable {K D : SSet.{u}} {I : Type u}

private def points (p : I → K _⦋0⦌) :
    (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj I ⟶ K where
  app n := ↾fun i ↦ K.map (n.unop.const _ 0).op (p i)
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro i
    exact (NatTrans.naturality_apply (SSet.const (X :=
      (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj I) (p i)) f i)

private theorem points_comp (p : I → K _⦋0⦌) (f : K ⟶ D) :
    points p ≫ f = points (fun i ↦ f.app _ (p i)) := by
  ext n i
  exact (NatTrans.naturality_apply f (n.unop.const _ 0).op (p i))

private theorem points_zero (p : I → K _⦋0⦌) (i : I) : (points p).app (.op ⦋0⦌) i = p i := by
  change K.map (⦋0⦌.const ⦋0⦌ 0).op (p i) = _
  rw [show ⦋0⦌.const ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    CategoryTheory.Functor.map_id, types_id_apply]

private theorem mono_points (p : I → K _⦋0⦌) (hp : Function.Injective p) : Mono (points p) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro i j hij
  let a := (⦋0⦌.const n.unop 0).op
  apply hp
  have hi := NatTrans.naturality_apply (points p) a i
  have hj := NatTrans.naturality_apply (points p) a j
  exact (points_zero p i).symm.trans (hi.trans ((congrArg (K.map a) hij).trans
    (hj.symm.trans (points_zero p j))))

/-- The two ends of an interval of diagrams. -/
@[expose] def endpoint (H : Δ[1] ⊗ K ⟶ D) (i : Fin 2) : K ⟶ D :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K) ≫ H

/-- The vertical arrow at a specific vertex. -/
@[expose] def component (H : Δ[1] ⊗ K ⟶ D) (x : K _⦋0⦌) : Δ[1] ⟶ D :=
  lift (𝟙 _) (SSet.const x) ≫ H

/-- Transport a diagram along prescribed equivalences into its values. The single
simplicial map on the prism includes the compatibility on every simplex of the base. -/
theorem transport [Quasicategory D] (F : K ⟶ D) (p : I → K _⦋0⦌) (hp : Function.Injective p)
    {a b : I → D _⦋0⦌} (e : ∀ i, Edge (b i) (a i)) (he : ∀ i, (e i).IsEquivalence)
    (ha : ∀ i, F.app _ (p i) = a i) :
    ∃ H : Δ[1] ⊗ K ⟶ D, endpoint H 1 = F ∧
      ∀ i, component H (p i) = SSet.yonedaEquiv.symm (e i).edge := by
  have hstd : stdSimplex.edge 1 0 1 (Fin.zero_le _) =
      SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := by
    ext i
    fin_cases i <;> rfl
  let v (i : I) : (isom D : SSet) _⦋0⦌ :=
    ⟨(ihomObj₀Equiv _ _).symm (SSet.yonedaEquiv.symm (e i).edge), by
      rw [mem_isom_obj_zero_iff, Equiv.apply_symm_apply, hstd, ← SSet.yonedaEquiv_comp,
        Category.id_comp, Equiv.apply_symm_apply, Edge.isEquivalence_mk'_edge_iff]
      exact he i⟩
  have := mono_points p hp
  have := isom.rlp_evalAt (C := D) 1 (points p) (monomorphisms.infer_property _)
  have hv (i : I) : (isom D).ι.app _ (v i) =
      (ihomObj₀Equiv _ _).symm (SSet.yonedaEquiv.symm (e i).edge) := by
    simp only [Subfunctor.ι_app]
    rfl
  have sq : CommSq (points v) (points p)
      ((isom D).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) D) F := by
    constructor
    rw [points_comp, points_comp]
    congr 1
    funext i
    rw [NatTrans.comp_app, types_comp_apply, hv, evalAt_app_ihomObj₀Equiv_symm,
      Edge.yonedaEquiv_symm_edge_app_one, ha]
  refine ⟨uncurry (sq.lift ≫ (isom D).ι), ?_, fun i ↦ ?_⟩
  · have h := curry_evalAt (stdSimplex.obj₀Equiv.symm 1) (uncurry (sq.lift ≫ (isom D).ι))
    rw [curry_uncurry, Category.assoc, sq.fac_right] at h
    exact h.symm
  · have h : sq.lift.app _ (p i) = v i := by
      have h' := congrArg (fun f ↦ f.app (.op ⦋0⦌) i) sq.fac_left
      simpa only [NatTrans.comp_app, types_comp_apply, points_zero] using h'
    rw [component, ← ihomObj₀Equiv_app, NatTrans.comp_app, types_comp_apply, h, hv,
      Equiv.apply_symm_apply]

end Transport

section Squares

universe u
open MonoidalCategory SSet.HomotopyCategory
variable {K D : SSet.{u}}

private def pair {x y : K _⦋0⦌} {a b : D _⦋0⦌} (e : Edge x y) (f : Edge a b) :
    Edge (X := K ⊗ D) (x, a) (y, b) :=
  Edge.mk (e.edge, f.edge) (Prod.ext e.src_eq f.src_eq) (Prod.ext e.tgt_eq f.tgt_eq)

private theorem pair_square {x y : K _⦋0⦌} {a b : D _⦋0⦌} (e : Edge x y) (f : Edge a b) :
    homMk (pair e (.id a)) ≫ homMk (pair (.id y) f) =
    homMk (pair (.id x) f) ≫ homMk (pair e (.id b)) :=
  SSet.Truncated.HomotopyCategory.BinaryProduct.square e.toTruncated f.toTruncated

private def interval : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
    (stdSimplex.obj₀Equiv.symm 1) :=
  Edge.mk (SSet.yonedaEquiv (𝟙 _))
    (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl)

/-- The source vertex of the transported diagram. -/
theorem endpoint_zero (H : Δ[1] ⊗ K ⟶ D) {x : K _⦋0⦌} {a b : D _⦋0⦌} {e : Edge a b}
    (h : component H x = SSet.yonedaEquiv.symm e.edge) : (endpoint H 0).app _ x = a := by
  have t := congrArg (fun f ↦ f.app _ (stdSimplex.obj₀Equiv.symm 0)) h
  have h₀ (X : SSet.{u}) (z : X _⦋0⦌) :
      X.map (⦋0⦌.const ⦋0⦌ 0).op z = z := by
    rw [show ⦋0⦌.const ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id, types_id_apply]
  refine Eq.trans ?_ (t.trans e.yonedaEquiv_symm_edge_app_zero)
  exact congrArg (H.app _) (Prod.ext (h₀ Δ[1] _) (h₀ K x).symm)

/-- A commutative square in the homotopy category, with the four sides specified
as edges. The two triangles are the two halves of the image of the prism. -/
theorem square (H : Δ[1] ⊗ K ⟶ D) {x y : K _⦋0⦌} (f : Edge x y)
    {a b c d : D _⦋0⦌} (l : Edge a b) (r : Edge c d) (s : Edge a c) (t : Edge b d)
    (hl : component H x = SSet.yonedaEquiv.symm l.edge)
    (hr : component H y = SSet.yonedaEquiv.symm r.edge)
    (hs : (endpoint H 0).app _ f.edge = s.edge)
    (ht : (endpoint H 1).app _ f.edge = t.edge) :
    homMk s ≫ homMk r = homMk l ≫ homMk t := by
  have h := congrArg (mapHomotopyCategory H).map (pair_square interval f)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at h
  have vert (z : K _⦋0⦌) : ((pair interval (.id z)).map H).edge =
      SSet.yonedaEquiv (component H z) := by
    rw [component, SSet.yonedaEquiv_comp]
    exact congrArg (H.app _) (Prod.ext rfl (σ_zero_eq_yonedaEquiv_const z))
  have left : ((pair interval (.id x)).map H).edge = l.edge :=
    (vert x).trans ((congrArg SSet.yonedaEquiv hl).trans (Equiv.apply_symm_apply _ _))
  have right : ((pair interval (.id y)).map H).edge = r.edge :=
    (vert y).trans ((congrArg SSet.yonedaEquiv hr).trans (Equiv.apply_symm_apply _ _))
  have ha : (H.app _ (stdSimplex.obj₀Equiv.symm 0, x)) = a :=
    (Edge.src_eq ((pair interval (.id x)).map H)).symm.trans
      ((congrArg (D.δ 1) left).trans l.src_eq)
  have hb : (H.app _ (stdSimplex.obj₀Equiv.symm 1, x)) = b :=
    (Edge.tgt_eq ((pair interval (.id x)).map H)).symm.trans
      ((congrArg (D.δ 0) left).trans l.tgt_eq)
  have hc : (H.app _ (stdSimplex.obj₀Equiv.symm 0, y)) = c :=
    (Edge.src_eq ((pair interval (.id y)).map H)).symm.trans
      ((congrArg (D.δ 1) right).trans r.src_eq)
  have hd : (H.app _ (stdSimplex.obj₀Equiv.symm 1, y)) = d :=
    (Edge.tgt_eq ((pair interval (.id y)).map H)).symm.trans
      ((congrArg (D.δ 0) right).trans r.tgt_eq)
  subst a b c d
  have hl' : (pair interval (.id x)).map H = l := Edge.ext left
  have hr' : (pair interval (.id y)).map H = r := Edge.ext right
  have hs' : (pair (.id (stdSimplex.obj₀Equiv.symm 0)) f).map H = s := Edge.ext hs
  have ht' : (pair (.id (stdSimplex.obj₀Equiv.symm 1)) f).map H = t := Edge.ext ht
  rw [← hs', ← ht', ← hl', ← hr']
  exact h.symm

end Squares

section Family

open MonoidalCategory

/-- The strict common complex on smooth lifts, extended by zero. -/
@[expose] def commonZ : smoothLifts.FullSubcategory ⥤ Ch :=
  specialFiber ⋙ cochains ⋙ extZ

/-- The map before extension by zero is precisely normalized substitution. -/
theorem commonZ_map {R T : smoothLifts.FullSubcategory} (f : R ⟶ T) :
    commonZ.map f = (extZ).map (normalizeMap (commonMap (specialFiber.map f))) := rfl

/-- A single functor on all smooth lifts, including their higher simplices. -/
@[expose] def commonDiagram : nerve smoothLifts.FullSubcategory ⟶ derived :=
  nerveMap commonZ ≫ project

theorem commonDiagram_map {R T : smoothLifts.FullSubcategory} (f : R ⟶ T) :
    commonDiagram.app _ (nerve.edgeMk f).edge = (edge (commonZ.map f)).edge := by
  exact congrArg (project.app _) (nerveMap_app_mk₁ commonZ f)

/-- Paper: Theorem I.3.2.4.1, p. 88. Keep every presentation of each étale frame.
Arrows are all morphisms of the underlying smooth lifts. -/
structure Framing where
  base : smoothLifts.FullSubcategory
  d : ℕ
  k : ℕ
  presentation : FramedPresentation d k base.obj

instance framingCategory : Category.{0} Framing where
  Hom P Q := P.base ⟶ Q.base
  id P := 𝟙 P.base
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

/-- Forget both the coordinates and the auxiliary list. -/
@[expose] def forgetFrame : Framing ⥤ smoothLifts.FullSubcategory where
  obj P := P.base
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The extended framed complex at a presentation. -/
@[expose] def Framing.source (P : Framing) : Ch :=
  (extZ).obj ((completeN).obj P.presentation.L)

/-- The specified edge for a framing, ending at the actual common complex. -/
@[expose] def Framing.arrow (P : Framing) :
    Edge (vertex P.source) (vertex (commonZ.obj P.base)) :=
  framedEdge P.presentation (specialFiber.obj P.base) (RingEquiv.refl _)

theorem Framing.equivalence (P : Framing) : P.arrow.IsEquivalence :=
  framedEdge_equivalence P.presentation (specialFiber.obj P.base) (RingEquiv.refl _)

/-- Paper: Theorem I.3.2.4.1, p. 88. The simultaneous comparison for the family.
The top is literally the common functor pulled back to the category of framings.
Every component is the composite of the four specified arrows. -/
theorem exists_prism :
    ∃ H : Δ[1] ⊗ nerve Framing ⟶ derived,
      endpoint H 1 = nerveMap forgetFrame ≫ commonDiagram ∧
      ∀ P : Framing, component H (nerveEquiv.symm P) = SSet.yonedaEquiv.symm P.arrow.edge := by
  refine transport _ (K := nerve Framing) (fun P ↦ nerveEquiv.symm P)
    nerveEquiv.symm.injective Framing.arrow Framing.equivalence ?_
  intro P
  exact (congrArg (commonDiagram.app (.op ⦋0⦌)) (nerveMap_app_mk₀ forgetFrame P)).trans
    (congrArg (project.app _) (nerveMap_app_mk₀ commonZ P.base))

/-- One natural equivalence over the entire nerve of the category of framed lifts. -/
def prism : Δ[1] ⊗ nerve Framing ⟶ derived := exists_prism.choose

theorem prism_top : endpoint prism 1 = nerveMap forgetFrame ≫ commonDiagram :=
  exists_prism.choose_spec.1

theorem prism_component (P : Framing) :
    component prism (nerveEquiv.symm P) = SSet.yonedaEquiv.symm P.arrow.edge :=
  exists_prism.choose_spec.2 P

/-- The coherent functor on framings obtained by transport through the common object. -/
@[expose] def framedDiagram : nerve Framing ⟶ derived := endpoint prism 0

theorem framedDiagram_obj (P : Framing) :
    framedDiagram.app (.op ⦋0⦌) (nerveEquiv.symm P) = vertex P.source :=
  endpoint_zero prism (prism_component P)

/-- Comparison along an arbitrary morphism, read off the simultaneous functor. -/
def pull {P Q : Framing} (f : P ⟶ Q) : Edge (vertex P.source) (vertex Q.source) :=
  ((nerve.edgeMk f).map framedDiagram).ofEq (framedDiagram_obj P) (framedDiagram_obj Q)

theorem pull_edge {P Q : Framing} (f : P ⟶ Q) :
    (pull f).edge = framedDiagram.app _ (nerve.edgeMk f).edge :=
  Edge.ofEq_edge _ (framedDiagram_obj P) (framedDiagram_obj Q)

theorem pull_square {P Q : Framing} (f : P ⟶ Q) :
    homMk (pull f) ≫ homMk Q.arrow =
      homMk P.arrow ≫ homMk (edge (commonZ.map (forgetFrame.map f))) := by
  refine square prism (nerve.edgeMk f) _ _ _ _ (prism_component P) (prism_component Q)
    (pull_edge f).symm ?_
  rw [prism_top, NatTrans.comp_app, types_comp_apply, nerve.edgeMk_edge, nerveMap_app_mk₁]
  exact commonDiagram_map _

end Family

/-- Every composable pair has a specified 2-simplex. Higher simplices are
given by the very same simplicial map `framedDiagram`. -/
def pull_triangle {P Q R : Framing} (f : P ⟶ Q) (g : Q ⟶ R) :
    Edge.CompStruct (pull f) (pull g) (pull (f ≫ g)) :=
  let c : Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) (nerve.edgeMk (f ≫ g)) :=
    Edge.CompStruct.mk (ComposableArrows.mk₂ f g) (nerve.δ₂_mk₂_eq f g)
      (nerve.δ₀_mk₂_eq f g) (nerve.δ₁_mk₂_eq f g)
  (c.map framedDiagram).ofEq (pull_edge f).symm (pull_edge g).symm (pull_edge _).symm

theorem pull_triangle_simplex {P Q R : Framing} (f : P ⟶ Q) (g : Q ⟶ R) :
    (pull_triangle f g).simplex = framedDiagram.app (.op ⦋2⦌) (ComposableArrows.mk₂ f g) := by
  rfl

/-- The ordinary framed isomorphism, with endpoints displayed in the unbounded category. -/
@[expose] def Framing.ordinary (P : Framing) :
    DerivedCategory.Q.obj P.source ≅ DerivedCategory.Q.obj (commonZ.obj P.base) :=
  framedEquiv P.presentation (specialFiber.obj P.base) (RingEquiv.refl _)

theorem Framing.realize_arrow (P : Framing) : realize P.arrow = P.ordinary.hom :=
  realize_framedEdge P.presentation (specialFiber.obj P.base) (RingEquiv.refl _)

/-- Paper: Theorem I.3.2.4.1, p. 88. The image of the comparison along any map
is exactly the printed composite through the common functor. -/
theorem realize_pull {P Q : Framing} (f : P ⟶ Q) :
    realize (pull f) = P.ordinary.hom ≫ DerivedCategory.Q.map (commonZ.map (X := P.base) (Y := Q.base) f) ≫
      Q.ordinary.inv := by
  erw [← Category.assoc, Iso.eq_comp_inv, ← Framing.realize_arrow, ← Framing.realize_arrow,
    ← realize_edge, ← realize_comp, ← realize_comp]
  apply realize_congr
  exact (homMk_comp_homMk ((pull f).compStruct Q.arrow)).symm.trans
    ((pull_square f).trans (homMk_comp_homMk (P.arrow.compStruct _)))

/-- Paper: Theorem I.3.2.4.1, p. 88. Agreement with the previously proved cocycle,
including the case of a succession of changes of frame over the identity. -/
theorem realize_pull_comp {P Q R : Framing} (f : P ⟶ Q) (g : Q ⟶ R) :
    realize (pull f) ≫ realize (pull g) = realize (pull (f ≫ g)) := by
  rw [realize_pull, realize_pull, realize_pull]
  exact framed_pullback_comp P.presentation Q.presentation R.presentation
    (forgetFrame.map f) (forgetFrame.map g)


section NaturalInverse

open MonoidalClosed

/-- The prism viewed as one arrow of the functor quasicategory. -/
def transformation : Δ[1] ⟶ (ihom (nerve Framing)).obj derived :=
  (ihomSwapEquiv _ _ _).symm (curry prism)

/-- The two vertices are the framed functor and the pullback of the common functor. -/
theorem transformation_ends (i : Fin 2) :
    ihomObj₀Equiv _ _ (transformation.app _ (stdSimplex.obj₀Equiv.symm i)) =
      endpoint prism i := by
  rw [← ihomSwapEquiv_evalAt, transformation, Equiv.apply_symm_apply, curry_evalAt]
  rfl

/-- Each evaluation of this arrow is the specified zigzag, including its direction. -/
theorem transformation_eval (P : Framing) :
    transformation ≫ evalAt (K := nerve Framing) (nerveEquiv.symm P) derived =
      SSet.yonedaEquiv.symm P.arrow.edge := by
  erw [← ihomObj₀Equiv_ihomSwapEquiv_app, transformation, Equiv.apply_symm_apply,
    ihomObj₀Equiv_app, uncurry_curry]
  exact prism_component P

/-- The fixed comparison is an equivalence in the functor quasicategory. -/
theorem transformation_equivalence :
    (Edge.mk' (SSet.yonedaEquiv transformation)).IsEquivalence := by
  rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  intro x
  obtain ⟨P, rfl⟩ := nerveEquiv.symm.surjective x
  refine (Edge.isEquivalence_iff_of_edge_eq (e := P.arrow) ?_).mp P.equivalence
  rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, transformation_eval,
    Equiv.apply_symm_apply]

/-- Paper: Theorem I.3.2.4.1, p. 88. The space of coherent inverses to the natural
comparison, with the entire transformation fixed, is weakly contractible. -/
theorem family_contractible :
    IsWeaklyContractible (inverseData _ transformation_equivalence) :=
  (inverseData_contractible _ transformation_equivalence).2.2

/-- One walking isomorphism of diagrams, with the given transformation as forward arrow. -/
theorem exists_familyInverse :
    ∃ G : coherentIso ⟶ (ihom (nerve Framing)).obj derived,
      coherentIso.edgeInclusion ≫ G = transformation := by
  obtain ⟨⟨v, hv⟩⟩ := family_contractible.nonempty
  obtain ⟨G, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective v
  refine ⟨G, SSet.yonedaEquiv.injective ?_⟩
  rw [SSet.yonedaEquiv_comp, coherentIso.yonedaEquiv_edgeInclusion]
  exact (mem_inverseData_iff _ transformation_equivalence G).mp hv

/-- Restricting the same inverse diagram at each framing gives its inverse edge and triangles. -/
@[expose] def Framing.back (P : Framing) : P.arrow.InvStruct :=
  coherentIso.invStructOfEqMapHom
    (g := exists_familyInverse.choose ≫ evalAt (K := nerve Framing) (nerveEquiv.symm P) derived)
    (by
      have h := congrArg SSet.yonedaEquiv ((Category.assoc coherentIso.edgeInclusion
        exists_familyInverse.choose (evalAt (K := nerve Framing) (nerveEquiv.symm P) derived)).symm.trans
        ((congrArg (· ≫ evalAt (K := nerve Framing) (nerveEquiv.symm P) derived)
          exists_familyInverse.choose_spec).trans (transformation_eval P)))
      rw [SSet.yonedaEquiv_comp, coherentIso.yonedaEquiv_edgeInclusion,
        Equiv.apply_symm_apply] at h
      exact h.symm)

/-- The arrow in the coherent functor agrees up to a 2-simplex with comparison
through the common object using that very inverse. -/
theorem pull_through_common {P Q : Framing} (f : P ⟶ Q) :
    Nonempty (Edge.CompStruct (.id (vertex P.source)) (pull f)
      (P.arrow.comp ((edge (commonZ.map (forgetFrame.map f))).comp Q.back.inv))) := by
  erw [← homMk_eq_homMk_iff, ← homMk_comp_homMk (Edge.compStruct P.arrow _),
    ← homMk_comp_homMk (Edge.compStruct _ Q.back.inv), ← Category.assoc,
    ← pull_square f, Category.assoc, homMk_comp_homMk Q.back.homInvId, homMk_id, Category.comp_id]

end NaturalInverse

section Enlargements

open Limits
variable {R : Type} [CommRing R] [Algebra S R] {d k l : ℕ}

-- The public stage factorization pins the chosen lift even though the choice
-- itself is internal to Comparison.
private theorem lift_eq (U : ToricPresentation k R) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    liftMap U A φ = (exists_liftMap U A φ).exists.choose := by
  obtain ⟨W, v, hv, _, e, _⟩ := exists_liftStage U A φ
  exact e.trans ((exists_liftMap U A φ).exists.choose_spec W v hv).symm

private theorem substitution_lift (U : ToricPresentation k R) (V : ToricPresentation l R)
    (s : Fin k → Fin l) (hs : ∀ i, V.ε (MvPolynomial.X (s i)) = U.ε (MvPolynomial.X i))
    (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    substitution U V (RingHom.id _) s (fun i ↦ congrArg (Ideal.Quotient.mk _) (hs i).symm) ≫
      liftMap V A φ = liftMap U A φ := by
  obtain ⟨W, v, hv, _, e, _⟩ := exists_liftStage V A φ
  have hu (i) : ((fiberEquiv A).symm.toRingHom.comp φ.toRingHom)
      (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
        Ideal.Quotient.mk _ ((stage A W).ε (MvPolynomial.X ((v ∘ s) i))) := by
    rw [← hs, hv, Function.comp_apply]
  erw [e, lift_eq U, (exists_liftMap U A φ).exists.choose_spec W _ hu, ← Category.assoc]
  exact congrArg (· ≫ colimit.ι (stages A) W)
    (substitution_comp_of_labels U V (stage A W) (RingHom.id _) _ _ s v _
      (fun i ↦ congrArg (Ideal.Quotient.mk _) (hs i).symm) hv hu (fun _ ↦ rfl))

private theorem last_square (U : ToricPresentation k R) (V : ToricPresentation l R)
    (s : Fin k → Fin l) (hs : ∀ i, V.ε (MvPolynomial.X (s i)) = U.ε (MvPolynomial.X i))
    (n : normalizedCochains U.cech ⟶ normalizedCochains V.cech)
    (hn : ∀ a (x : normalizedCoeff U.cech a),
      (n.f a x).val = (substitution U V (RingHom.id _) s
        (fun i ↦ congrArg (Ideal.Quotient.mk _) (hs i).symm)).app ⦋a⦌ x.val)
    (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    (completeN).map n ≫ lastArrow V A φ = lastArrow U A φ := by
  ext a z : 3
  obtain ⟨x, rfl⟩ := (U.termwise_h_complete _ (Or.inl rfl) a).2 z
  apply Subtype.ext
  change ((lastArrow V A φ).f a
    (AdicCompletion.map (Ideal.span {h}) (n.f a).hom (AdicCompletion.of _ _ x))).val = _
  rw [AdicCompletion.map_of]
  refine (lastArrow_apply_val V A φ a (n.f a x)).trans ?_
  refine Eq.trans ?_ (lastArrow_apply_val U A φ a x).symm
  refine (congrArg (fun w ↦ (liftMap V A φ).app ⦋a⦌ w) (hn a x)).trans ?_
  exact congrArg (fun f : finiteCech U ⟶ common A ↦ f.app ⦋a⦌
    (x : normalizedCoeff U.cech a).val) (substitution_lift U V s hs A φ)

/-- Paper: Theorem I.3.2.4.1, p. 88. The actual enlargement ladder commutes
before localization. In particular its image, including the substitution square,
is part of the single diagram on which the coherent inverses were chosen. -/
theorem enlargement (F : FramedPresentation d k R) (G : FramedPresentation d l R)
    (hg : F.toEtaleFrame = G.toEtaleFrame) (s : Fin (d+k) ↪o Fin (d+l))
    (hs : ∀ i, G.presentation.ε (MvPolynomial.X (s i)) = F.presentation.ε (MvPolynomial.X i))
    (hc : ∀ i, s (Fin.castAdd k i) = Fin.castAdd l i) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    ∃ (j : F.presentation.K ⟶ G.presentation.K)
      (m : F.presentation.affineTotal ⟶ G.presentation.affineTotal)
      (n : normalizedCochains F.presentation.cech ⟶ normalizedCochains G.presentation.cech),
      F.comparison ≫ j = eqToHom (congrArg EtaleFrame.L hg) ≫ G.comparison ∧
      F.presentation.eta ≫ m = j ≫ G.presentation.eta ∧
      F.presentation.iota ≫ m = n ≫ G.presentation.iota ∧
      (completeN).map n ≫ lastArrow G.presentation A φ = lastArrow F.presentation A φ ∧
      ∀ a (x : normalizedCoeff F.presentation.cech a),
        (n.f a x).val = (substitution F.presentation G.presentation (RingHom.id _) s
          (fun i ↦ congrArg (Ideal.Quotient.mk _) (hs i).symm)).app ⦋a⦌ x.val := by
  obtain ⟨j, m, n, hj, hm, hn, hv⟩ := exists_framed_transport F G hg s hs hc
  exact ⟨j, m, n, hj, hm, hn, last_square _ _ s hs n hv A φ, hv⟩

end Enlargements

section AuxiliaryChoices

variable {R : Type} [CommRing R] [Algebra S R] {d k l : ℕ}

/-- Paper: Theorem I.3.2.4.1, p. 88. For different auxiliary lists extending the
same frame, the ordinary enlargement and substitution argument lifts to a triangle
between the specified comparisons in the derived quasicategory. -/
theorem framedEdge_independent (F : FramedPresentation d k R)
    (G : FramedPresentation d l R) (hg : F.toEtaleFrame = G.toEtaleFrame)
    (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    Nonempty (Edge.CompStruct
      (edge (eqToHom (congrArg (fun E : EtaleFrame d R ↦ (extZ).obj ((completeN).obj E.L)) hg)))
      (framedEdge G A φ) (framedEdge F A φ)) := by
  let e := edge (eqToHom (congrArg (fun E : EtaleFrame d R ↦
    (extZ).obj ((completeN).obj E.L)) hg))
  have h : homMk (e.comp (framedEdge G A φ)) = homMk (framedEdge F A φ) := by
    apply realize_faithful
    rw [realize_comp, realize_framedEdge, realize_framedEdge, framedEquiv_independent F G hg]
    dsimp only [e]
    rw [realize_edge, eqToHom_map]
  exact ⟨Edge.assoc (.idComp e) (e.compStruct (framedEdge G A φ))
    ((homMk_eq_homMk_iff _ _).mp h).some⟩

end AuxiliaryChoices

section Changes

variable {d k l m : ℕ}

/-- Every frame is represented in the indexing category. -/
theorem represented (R : smoothLifts.FullSubcategory) (E : EtaleFrame d R.obj) :
    ∃ (n : ℕ) (F : FramedPresentation d n R.obj), F.toEtaleFrame = E :=
  exists_framedPresentation R.property E

/-- The identity of the smooth lift gives the change of frame, for any lists. -/
@[expose] def changeMap (R : smoothLifts.FullSubcategory)
    (F : FramedPresentation d k R.obj) (G : FramedPresentation l m R.obj) :
    Framing.mk R d k F ⟶ Framing.mk R l m G := 𝟙 R

theorem change_equivalence (R : smoothLifts.FullSubcategory)
    (F : FramedPresentation d k R.obj) (G : FramedPresentation l m R.obj) :
    (pull (changeMap R F G)).IsEquivalence := by
  have h : IsIso (changeMap R F G) :=
    ⟨changeMap R G F, Category.id_comp (𝟙 R), Category.id_comp (𝟙 R)⟩
  exact (Edge.isEquivalence_iff_of_edge_eq (e := (nerve.edgeMk (changeMap R F G)).map framedDiagram)
    (pull_edge _).symm).mp (((nerve.isEquivalence_edgeMk_iff _).mpr h).map _)

/-- On two lists for the same frame the simultaneous functor induces the identity
up to homotopy, after identifying the underlying framed complexes. -/
theorem change_same_frame (R : smoothLifts.FullSubcategory)
    (F : FramedPresentation d k R.obj) (G : FramedPresentation d l R.obj)
    (hg : F.toEtaleFrame = G.toEtaleFrame) :
    Nonempty (Edge.CompStruct (.id _) (pull (changeMap R F G))
      (edge (eqToHom (congrArg (fun E : EtaleFrame d R.obj ↦
        (extZ).obj ((completeN).obj E.L)) hg)))) := by
  rw [← homMk_eq_homMk_iff]
  let P := Framing.mk R d k F
  let Q := Framing.mk R d l G
  obtain ⟨t⟩ := framedEdge_independent F G hg (specialFiber.obj R) (RingEquiv.refl _)
  have := Q.equivalence.isIso_homotopyCategoryHomMk
  apply (cancel_mono (homMk Q.arrow)).mp
  have hi : homMk (edge (commonZ.map (𝟙 R))) = 𝟙 _ := by
    rw [commonZ.map_id]
    exact toHo.map_id _
  exact (pull_square (changeMap R F G)).trans
    ((congrArg (homMk P.arrow ≫ ·) hi).trans
      ((Category.comp_id _).trans (homMk_comp_homMk t).symm))

end Changes


end Masullo.ADII.Affine.DerivedPilot
