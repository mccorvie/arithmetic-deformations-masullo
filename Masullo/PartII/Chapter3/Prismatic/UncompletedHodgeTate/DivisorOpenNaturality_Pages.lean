module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Compare

/-! # The cohomology of the forms on the divisor fibres as a functor of `X`

Complete, Part II, §II.3.1.3, p. 176. The cohomology groups `H^i(X_D, Ω^j_{X_D/D})`, computed by the
chosen injective resolutions, are isomorphic to the étale cohomology of the sheaf `T ↦ Ω^j_{T_D/D}` on
all smooth schemes. The isomorphisms carry the geometric pullbacks along every map `Y ⟶ X` to the
restriction maps of the étale cohomology.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace HomologicalComplex
open Masullo.ADIV Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.HodgeTateSpectral
open Masullo.ADII.Scholze (smoothAlgebras)
open Masullo.ADII.Hab.PrimePower (hodgeTateFormsResolutionSections IsFormsResolutionPullback)
open scoped TensorProduct AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Global

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} (n : DivisorOrder)
  (M : Submonoid (A ⧸ G.J n.val)) (X : (smoothOver (A ⧸ G.I)).FullSubcategory) (j : ℕ)

local notation "C" => Coeff n M
local notation "V" => (ModuleCat (Coeff n M) : Type 1)
local notation "J" => smoothTopology (A ⧸ G.I)

variable (I : CochainComplex (Sheaf (smoothTopology (A ⧸ G.I)) (ModuleCat.{0} (Coeff n M))) ℕ)

/-- Paper: Complete §II.3.1.3, p. 176. The sections over `X` of a complex of étale sheaves on all
smooth schemes. -/
@[expose] def sectionsComplex : CochainComplex V ℕ :=
  ((sectionsAt X C).mapHomologicalComplex (.up ℕ)).obj I

/-- Paper: Complete §II.3.1.3, p. 176. Pullback of sections along `f`. -/
@[expose] def sectionsComplexMap {X Y : (smoothOver (A ⧸ G.I)).FullSubcategory} (f : Y ⟶ X) :
    sectionsComplex n M X I ⟶ sectionsComplex n M Y I where
  f a := (I.X a).obj.map f.op
  comm' a b _ := (I.d a b).hom.naturality f.op

private def globalIso : sectionsComplex n M X I ≅
    ((zariskiGlobal X.obj.left C).mapHomologicalComplex (.up ℕ)).obj (restrictComplex n M X I) :=
  (NatIso.mapHomologicalComplex (openRestrictGlobal X C) (.up ℕ)).app I

private theorem globalIso_naturality {X Y : (smoothOver (A ⧸ G.I)).FullSubcategory} (f : Y ⟶ X) :
    sectionsComplexMap n M I f ≫ (globalIso n M Y I).hom = (globalIso n M X I).hom ≫
      ((zariskiGlobal X.obj.left C).mapHomologicalComplex (.up ℕ)).map
        (restrictComplexMap n M f I) := by
  apply hom_ext
  intro a
  have h := openMap_incl f (le_refl (f.hom.left ⁻¹ᵁ (⊤ : X.obj.left.Opens)))
  refine ((I.X a).obj.map_comp _ _).symm.trans (Eq.trans ?_ ((I.X a).obj.map_comp _ _))
  exact congrArg (fun z => (I.X a).obj.map (Quiver.Hom.op z)) h.symm

private theorem paste {D : Type*} [Category* D] {P P' R R' S S' T T' : D} {u : P ⟶ P'} {v : R ⟶ R'}
    {x : S ⟶ S'} {y : T ⟶ T'} {a : P ⟶ R} {a' : P' ⟶ R'} {b : R ⟶ S} {b' : R' ⟶ S'} {c : T ≅ S}
    {c' : T' ≅ S'} (h : u ≫ a' = a ≫ v) (h' : v ≫ b' = b ≫ x) (h'' : y ≫ c'.hom = c.hom ≫ x) :
    u ≫ a' ≫ b' ≫ c'.inv = (a ≫ b ≫ c.inv) ≫ y := by
  have h₃ : c.inv ≫ y = x ≫ c'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h'', Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, h, Category.assoc, ← Category.assoc v, h']
  simp only [Category.assoc, h₃]

local notation "W" => Functor.obj (sheafOf (A ⧸ G.I) (Coeff n M)) (formRow n M j)
local notation "H" i:arg => DerivedCategory.homologyFunctor (ModuleCat (Coeff n M) : Type 1) (i : ℤ)

/-- Paper: Complete §II.3.1.3, p. 176. Let `I` be an injective resolution of the étale sheaf of
`T ↦ Ω^j_{T_D/D}` on all smooth schemes. The cohomology of the sections of `I` over `X` is the
cohomology of `Ω^j_{X_D/D}` on `X_D`, and the restriction maps of `I` are the geometric pullbacks of
forms, for every map `f : Y ⟶ X`. -/
theorem exists_formsHomology (w : (CochainComplex.single₀ _).obj W ⟶ I) [QuasiIso w]
    (hI : ∀ a, Injective (I.X a)) (i : ℕ) :
    ∃ e : ∀ X : (smoothOver (A ⧸ G.I)).FullSubcategory,
        (H i).obj (DerivedCategory.Q.obj
          (hodgeTateFormsResolutionSections (fibreStr n M X) j)) ≅
          (sectionsComplex n M X I).homology i,
      ∀ {X Y : (smoothOver (A ⧸ G.I)).FullSubcategory} (f : Y ⟶ X),
        (H i).map (DerivedCategory.Q.map (formsSections (fibreMap n M f) (fibreStr n M X)
            (fibreStr n M Y) (fibreMap_str n M f) j)) ≫ (e Y).hom =
          (e X).hom ≫ homologyMap (sectionsComplexMap n M I f) i := by
  choose c hc using fun X => exists_compare n M X j w hI
  let Z (X : (smoothOver (A ⧸ G.I)).FullSubcategory) :=
    (zariskiGlobal X.obj.left C).mapHomologicalComplex (.up ℕ)
  have hq (X) : QuasiIso ((Z X).map (c X)) := compare_quasiIso n M X j w hI (c X) (hc X)
  have hi (X) : IsIso (homologyMap ((Z X).map (c X)) i) := by
    have := hq X
    infer_instance
  refine ⟨fun X => resolutionHomology (fibreStr n M X) j i ≪≫
    @asIso _ _ _ _ (homologyMap ((Z X).map (c X)) i) (hi X) ≪≫
      ((homologyFunctor _ _ i).mapIso (globalIso n M X I)).symm, fun {X Y} f => ?_⟩
  obtain ⟨t⟩ := compare_homotopy n M j w f hI (c X) (hc X) (c Y) (hc Y)
  have h₁ := resolutionHomology_naturality (fibreMap n M f) (fibreStr n M X) (fibreStr n M Y)
    (fibreMap_str n M f) j i
  have h₂ := ((zariskiGlobal X.obj.left C).mapHomotopy t).homologyMap_eq i
  rw [Functor.map_comp, Functor.map_comp, homologyMap_comp, homologyMap_comp] at h₂
  have h₃ := (homologyMap_comp _ _ i).symm.trans ((congrArg (fun z => homologyMap z i)
    (globalIso_naturality n M I f)).trans (homologyMap_comp _ _ i))
  exact paste h₁ h₂ h₃

end Global

section Diagram

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} (n : DivisorOrder)
  (M : Submonoid (A ⧸ G.J n.val)) (j : ℕ)

local notation "C" => Coeff n M
local notation "V" => (ModuleCat (Coeff n M) : Type 1)
local notation "incl" => finiteTypeInclusion G
local notation "W" => Functor.obj (sheafOf (A ⧸ G.I) (Coeff n M)) (formRow n M j)
local notation "H" i:arg => DerivedCategory.homologyFunctor (ModuleCat (Coeff n M) : Type 1) (i : ℤ)

section Evaluation

variable (I : CochainComplex (Sheaf (smoothTopology (A ⧸ G.I)) (ModuleCat.{0} (Coeff n M))) ℕ)

private def evalIso (i : ℕ) (X : SmFT G) :
    (sectionsComplex n M ((incl).obj X) I).homology i ≅
      ((((diagramSections (incl) C).mapHomologicalComplex (.up ℕ)).obj I).homology i).obj (op X) :=
  ((((diagramSections (incl) C).mapHomologicalComplex (.up ℕ)).obj I).sc i).mapHomologyIso
    ((evaluation _ V).obj (op X))

private theorem evalIso_naturality (i : ℕ) {X Y : SmFT G} (f : Y ⟶ X) :
    homologyMap (sectionsComplexMap n M I ((incl).map f)) i ≫ (evalIso n M I i Y).hom =
      (evalIso n M I i X).hom ≫
        ((((diagramSections (incl) C).mapHomologicalComplex (.up ℕ)).obj I).homology i).map f.op := by
  let D := (((diagramSections (incl) C).mapHomologicalComplex (.up ℕ)).obj I).sc i
  let ev := evaluation (SmFT G)ᵒᵖ V
  have h : ShortComplex.homologyMap (D.mapNatTrans (ev.map f.op)) ≫
      (D.mapHomologyIso (ev.obj (op Y))).hom =
    (D.mapHomologyIso (ev.obj (op X))).hom ≫ (ev.map f.op).app D.homology := by
    rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  exact h

end Evaluation

/-- Paper: Complete §II.3.1.3, p. 176. The étale cohomology of the sheaf of `T ↦ Ω^j_{T_D/D}` on all
smooth schemes is the cohomology of `Ω^j_{X_D/D}` on `X_D`, compatibly with the geometric pullbacks
along every map of smooth schemes of finite type. -/
theorem exists_formsIso (i : ℕ) :
    ∃ e : ∀ X : SmFT G, (H i).obj (DerivedCategory.Q.obj
          (hodgeTateFormsResolutionSections (fibreStr n M ((incl).obj X)) j)) ≅
        ((hypercohomology (incl) C i).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj W)).obj (op X),
      ∀ {X Y : SmFT G} (f : Y ⟶ X),
        (H i).map (DerivedCategory.Q.map (formsSections (fibreMap n M ((incl).map f)) _ _
            (fibreMap_str n M ((incl).map f)) j)) ≫ (e Y).hom =
          (e X).hom ≫ ((hypercohomology (incl) C i).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj W)).map f.op := by
  obtain ⟨I, w, hw, hI⟩ := exists_injectiveComplex ((CochainComplex.single₀ _).obj W)
  obtain ⟨e, he⟩ := exists_formsHomology n M j I w hI i
  obtain ⟨a⟩ := injective_computes (diagramSections (incl) C) w hw hI i
  let b := (hypercohomology (incl) C i).mapIso (natComplexSingle W).symm ≪≫ a
  refine ⟨fun X => e ((incl).obj X) ≪≫ evalIso n M I i X ≪≫ b.symm.app (op X), fun {X Y} f => ?_⟩
  have h₂ := evalIso_naturality n M I i f
  have h₃ := b.inv.naturality f.op
  refine (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ _) (he ((incl).map f))).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (fun z => (e ((incl).obj X)).hom ≫ z) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ _) h₂).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (fun z => (evalIso n M I i X).hom ≫ z) h₃

end Diagram

end Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen
