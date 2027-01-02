module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Sheaves
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

/-! # Étale sheaves defined by smooth algebras

Complete, Part II, §II.3.1.3, p. 176. A rule `R ↦ F(R)` on smooth algebras defines an étale sheaf
on all smooth schemes. The construction is exact in `F`. Its restriction to the affine étale
charts of a smooth scheme is the sheaf associated to `Spec R ↦ F(R)` there.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen

open CategoryTheory Limits Opposite AlgebraicGeometry Functor
open Masullo.ADII.Scholze (smoothAlgebras)
open Masullo.ADIV

section

variable {k : Type} [CommRing k] (R : Type) [CommRing R]

local notation "Sm" => ObjectProperty.FullSubcategory (smoothOver k)
local notation "B" => ObjectProperty.FullSubcategory (smoothAlgebras k)
local notation "V" => (ModuleCat R : Type 1)
local notation "J" => smoothTopology k

variable (k) in
/-- Paper: Complete §II.3.1.3, p. 176. The spectrum functor on smooth algebras, read
covariantly into the opposite category of smooth schemes. -/
@[expose] def smoothSpecOp : B ⥤ (Sm)ᵒᵖ := (smoothSpec k).rightOp

local notation "Sp" => smoothSpecOp k

private theorem spec_full : (Sp).Full := by
  have := (smoothSpec_fullyFaithful k).full
  exact inferInstanceAs (smoothSpec k).rightOp.Full

private theorem spec_faithful : (Sp).Faithful := by
  have := (smoothSpec_fullyFaithful k).faithful
  exact inferInstanceAs (smoothSpec k).rightOp.Faithful

attribute [local instance] spec_full spec_faithful smoothAlgebras_essentiallySmall

private theorem spec_kan (F : B ⥤ V) : (Sp).HasPointwiseRightKanExtension F := by
  intro i
  have : HasLimitsOfShape (StructuredArrow i Sp) V := hasLimitsOfShape_of_essentiallySmall.{0} _ _
  infer_instance

attribute [local instance] spec_kan

variable (k) in
/-- Paper: Complete §II.3.1.3, p. 176. The étale sheaf on all smooth schemes attached to a rule on
smooth algebras. -/
def sheafOf : (B ⥤ V) ⥤ Sheaf J V := (Sp).ran ⋙ presheafToSheaf J V

/-- Paper: Complete §II.3.1.3, p. 176. The canonical map from the rule on smooth algebras to the
sections of its sheaf on their spectra. -/
def sheafOfUnit (F : B ⥤ V) : F ⟶ Sp ⋙ ((sheafOf k R).obj F).obj :=
  CategoryTheory.inv ((Sp).ranCounit.app F) ≫ whiskerLeft Sp (toSheafify J ((Sp).ran.obj F))

/-- Paper: Complete §II.3.1.3, p. 176. The canonical map is natural in the rule. -/
@[reassoc]
theorem sheafOfUnit_naturality {F H : B ⥤ V} (u : F ⟶ H) :
    u ≫ sheafOfUnit R H = sheafOfUnit R F ≫ whiskerLeft Sp ((sheafOf k R).map u).hom := by
  have h₁ := (Sp).ranCounit.naturality u
  have h₂ := toSheafify_naturality J ((Sp).ran.map u)
  have h₁' : CategoryTheory.inv ((Sp).ranCounit.app F) ≫ whiskerLeft Sp ((Sp).ran.map u) =
      u ≫ CategoryTheory.inv ((Sp).ranCounit.app H) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact h₁
  unfold sheafOfUnit
  rw [← Category.assoc, ← h₁', Category.assoc, Category.assoc]
  exact congrArg (fun t => CategoryTheory.inv ((Sp).ranCounit.app F) ≫ whiskerLeft Sp t) h₂

/-- Paper: Complete §II.3.1.3, p. 176. Maps from a presheaf to a sheaf are determined by their values
on smooth affine schemes. -/
theorem restrict_bijective (P : (Sm)ᵒᵖ ⥤ V) (S : Sheaf J V) :
    Function.Bijective (fun f : P ⟶ S.obj => whiskerLeft Sp f) := by
  have := (smoothSpec_fullyFaithful k).full
  have := (smoothSpec_fullyFaithful k).faithful
  have := smoothSpec_dense k
  have h := whiskerLeft_obj_map_bijective_of_isCoverDense J (smoothSpec k) P S.obj S.property
  let W := (whiskeringLeft B (Bᵒᵖᵒᵖ) V).obj (opOpEquivalence B).inverse
  have hW : Function.Bijective (fun f : (smoothSpec k).op ⋙ P ⟶ (smoothSpec k).op ⋙ S.obj =>
    W.map f) := (Functor.FullyFaithful.ofFullyFaithful W).map_bijective _ _
  exact hW.comp h

/-- Paper: Complete §II.3.1.3, p. 176. Maps out of the sheaf of a rule are the natural maps on
smooth algebras. -/
theorem sheafOf_desc (F : B ⥤ V) (S : Sheaf J V) : Function.Bijective
    (fun f : (sheafOf k R).obj F ⟶ S => sheafOfUnit R F ≫ whiskerLeft Sp f.hom) := by
  have h₁ := ((sheafificationAdjunction J V).homEquiv ((Sp).ran.obj F) S).bijective
  have h₂ := restrict_bijective R ((Sp).ran.obj F) S
  have h₃ : Function.Bijective (fun f : Sp ⋙ (Sp).ran.obj F ⟶ Sp ⋙ S.obj =>
      CategoryTheory.inv ((Sp).ranCounit.app F) ≫ f) :=
    ⟨fun _ _ h => (cancel_epi _).mp h, fun f => ⟨(Sp).ranCounit.app F ≫ f, by simp⟩⟩
  have e : (fun f : (sheafOf k R).obj F ⟶ S => sheafOfUnit R F ≫ whiskerLeft Sp f.hom) =
      (fun f : Sp ⋙ (Sp).ran.obj F ⟶ Sp ⋙ S.obj => CategoryTheory.inv ((Sp).ranCounit.app F) ≫ f) ∘
        (fun f : (Sp).ran.obj F ⟶ S.obj => whiskerLeft Sp f) ∘
          ((sheafificationAdjunction J V).homEquiv ((Sp).ran.obj F) S) := by
    funext f
    refine (Category.assoc _ _ _).trans (congrArg (fun t => CategoryTheory.inv ((Sp).ranCounit.app F) ≫ t) ?_)
    exact congrArg (fun t => whiskerLeft Sp t)
      ((sheafificationAdjunction J V).homEquiv_unit _ _ f).symm
  rw [e]
  exact h₃.comp (h₂.comp h₁)

variable (k) in
/-- Paper: Complete §II.3.1.3, p. 176. The sections of a sheaf over the spectra of smooth
algebras. -/
@[expose] def onBasis : Sheaf J V ⥤ (B ⥤ V) :=
  sheafToPresheaf J V ⋙ (whiskeringLeft _ _ V).obj Sp

variable (k) in
/-- Paper: Complete §II.3.1.3, p. 176. Passage from rules on smooth algebras to étale sheaves is
left adjoint to taking sections over spectra. -/
def sheafOfAdjunction : sheafOf k R ⊣ onBasis k R :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F S => Equiv.ofBijective _ (sheafOf_desc R F S)
      homEquiv_naturality_left_symm := fun {F H S} u v => by
        rw [Equiv.symm_apply_eq]
        let g := (Equiv.ofBijective _ (sheafOf_desc R H S)).symm v
        have hg : sheafOfUnit R H ≫ whiskerLeft Sp g.hom = v :=
          (Equiv.ofBijective _ (sheafOf_desc R H S)).apply_symm_apply v
        change u ≫ v = sheafOfUnit R F ≫ whiskerLeft Sp (((sheafOf k R).map u).hom ≫ g.hom)
        refine (congrArg (fun t => u ≫ t) hg.symm).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (fun t => t ≫ whiskerLeft Sp g.hom) (sheafOfUnit_naturality R u)).trans ?_
        exact Category.assoc _ _ _
      homEquiv_naturality_right := fun {F S T} f g => by
        change sheafOfUnit R F ≫ whiskerLeft Sp (f.hom ≫ g.hom) =
          (sheafOfUnit R F ≫ whiskerLeft Sp f.hom) ≫ whiskerLeft Sp g.hom
        rw [whiskerLeft_comp, Category.assoc] }

/-- Paper: Complete §II.3.1.3, p. 176. The unit of the adjunction is the canonical map. -/
theorem sheafOfAdjunction_homEquiv (F : B ⥤ V) (S : Sheaf J V) (f : (sheafOf k R).obj F ⟶ S) :
    (sheafOfAdjunction k R).homEquiv F S f = sheafOfUnit R F ≫ whiskerLeft Sp f.hom := by rfl

/-- Paper: Complete §II.3.1.3, p. 176. Passage from rules on smooth algebras to étale sheaves is
left exact. -/
instance instSheafOfLimits : PreservesFiniteLimits (sheafOf k R) := by
  have : PreservesLimits ((Sp).ran : (B ⥤ V) ⥤ _) := ((Sp).ranAdjunction V).rightAdjoint_preservesLimits
  have : PreservesFiniteLimits ((Sp).ran : (B ⥤ V) ⥤ _) := PreservesLimits.preservesFiniteLimits _
  unfold sheafOf
  infer_instance

/-- Paper: Complete §II.3.1.3, p. 176. Passage from rules on smooth algebras to étale sheaves is
right exact. -/
instance instSheafOfColimits : PreservesFiniteColimits (sheafOf k R) := by
  have : (sheafOf k R).IsLeftAdjoint := (sheafOfAdjunction k R).isLeftAdjoint
  infer_instance

instance instSheafOfAdditive : (sheafOf k R).Additive :=
  Functor.additive_of_preserves_binary_products _

end

section Restrict

private theorem isIso_map_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : IsIso (F.map f)) (hg : IsIso (F.map g)) :
    IsIso (F.map (f ≫ g)) := by
  rw [F.map_comp]
  infer_instance

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} (R : Type) [CommRing R]
  (Y : (smoothOver (A ⧸ G.I)).FullSubcategory)

local notation "V" => (ModuleCat R : Type 1)
local notation "J" => smoothTopology (A ⧸ G.I)
local notation "Sp" => smoothSpecOp (A ⧸ G.I)
local notation "B" => ObjectProperty.FullSubcategory (smoothAlgebras (A ⧸ G.I))
local notation "j" => Scheme.AffineEtale.topology Y.obj.left

/-- Paper: Complete §II.3.1.3, p. 176. The structure morphism of an object of the smooth site is
smooth. -/
instance instSmoothHom : Smooth Y.obj.hom := Y.property

/-- Paper: Complete §II.3.1.3, p. 176. The `A₀`-algebras of functions on the affine étale charts of
`Y`. -/
@[expose] def chartFunctor : Y.obj.left.AffineEtaleᵒᵖ ⥤ B := chartAlg Y.obj.hom

/-- Paper: Complete §II.3.1.3, p. 176. An affine étale chart of `Y` is the spectrum of its
`A₀`-algebra of functions. -/
@[expose] def chartSpec (U : Y.obj.left.AffineEtale) :
    (affineForget Y).obj U ≅ (smoothSpec (A ⧸ G.I)).obj (op ((chartFunctor Y).obj (op U))) :=
  (smoothOver (A ⧸ G.I)).isoMk (Over.isoMk (Iso.refl _) (by
    refine (Category.id_comp _).trans ?_
    exact chartHom_spec Y.obj.hom U))

/-- Paper: Complete §II.3.1.3, p. 176. The identifications of charts with spectra commute with
maps of charts. -/
theorem chartSpec_naturality {U W : Y.obj.left.AffineEtale} (u : U ⟶ W) :
    (affineForget Y).map u ≫ (chartSpec Y W).hom = (chartSpec Y U).hom ≫
      (smoothSpec (A ⧸ G.I)).map ((chartFunctor Y).map u.op).op := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Paper: Complete §II.3.1.3, p. 176. The affine étale charts of `Y` are the spectra of their
`A₀`-algebras of functions, naturally in the chart. -/
@[expose] def chartFunctorIso : chartFunctor Y ⋙ Sp ≅ (affineForget Y).op :=
  NatIso.ofComponents (fun U => (chartSpec Y U.unop).op) (fun {_ _} u =>
    congrArg Quiver.Hom.op (chartSpec_naturality Y u.unop))

/-- Paper: Complete §II.3.1.3, p. 176. On an affine étale chart `Spec T → Y`, the canonical map
from `F(T)` to the sections of the sheaf of `F` over the chart. -/
@[expose] def chartUnit (F : B ⥤ V) :
    chartFunctor Y ⋙ F ⟶ (affineForget Y).op ⋙ ((sheafOf (A ⧸ G.I) R).obj F).obj :=
  whiskerLeft (chartFunctor Y) (sheafOfUnit R F) ≫
    whiskerRight (chartFunctorIso Y).hom ((sheafOf (A ⧸ G.I) R).obj F).obj

/-- Paper: Complete §II.3.1.3, p. 176. The canonical map on one chart. -/
theorem chartUnit_app (F : B ⥤ V) (U : Y.obj.left.AffineEtaleᵒᵖ) :
    (chartUnit R Y F).app U = (sheafOfUnit R F).app ((chartFunctor Y).obj U) ≫
      ((sheafOf (A ⧸ G.I) R).obj F).obj.map (chartSpec Y U.unop).hom.op := by rfl

/-- Paper: Complete §II.3.1.3, p. 176. The canonical maps are natural in the rule. -/
@[reassoc]
theorem chartUnit_naturality {F H : B ⥤ V} (u : F ⟶ H) :
    whiskerLeft (chartFunctor Y) u ≫ chartUnit R Y H = chartUnit R Y F ≫
      whiskerLeft (affineForget Y).op ((sheafOf (A ⧸ G.I) R).map u).hom := by
  apply NatTrans.ext
  funext U
  have h := NatTrans.congr_app (sheafOfUnit_naturality R u) ((chartFunctor Y).obj U)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) h).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (fun t => _ ≫ t) (((sheafOf (A ⧸ G.I) R).map u).hom.naturality _).symm

attribute [local instance] spec_full spec_faithful smoothAlgebras_essentiallySmall spec_kan

/-- Paper: Complete §II.3.1.3, p. 176. The restriction of the sheaf of `F` to the affine étale
charts of `Y` is the sheaf associated to `Spec T ↦ F(T)`. -/
theorem chartUnit_sheafify (F : B ⥤ V) :
    IsIso ((presheafToSheaf j V).map (chartUnit R Y F)) := by
  let K := (Sp).ran.obj F
  let a : chartFunctor Y ⋙ F ⟶ (affineForget Y).op ⋙ K :=
    whiskerLeft (chartFunctor Y) (CategoryTheory.inv ((Sp).ranCounit.app F)) ≫
      whiskerRight (chartFunctorIso Y).hom K
  let b := whiskerLeft (affineForget Y).op (toSheafify J K)
  have h : chartUnit R Y F = a ≫ b := by
    apply NatTrans.ext
    funext U
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (fun t => _ ≫ t) ((toSheafify J K).naturality _).symm
  have hb : IsIso ((presheafToSheaf j V).map b) := by
    have h₁ : IsIso ((presheafToSheaf j V).map (toSheafify j ((affineForget Y).op ⋙ K))) :=
      (GrothendieckTopology.W_iff _ _).mp (GrothendieckTopology.W_toSheafify _ _)
    have h₂ := isIso_map_comp (presheafToSheaf j V) (toSheafify j ((affineForget Y).op ⋙ K))
      ((sheafToPresheaf j V).map ((restrictSheafify Y R).hom.app K)) h₁ inferInstance
    exact (congrArg (fun t => IsIso ((presheafToSheaf j V).map t))
      (restrictSheafify_unit Y R K)).mp h₂
  have ha : IsIso a := by
    have : IsIso ((Sp).ranCounit.app F) := inferInstance
    exact IsIso.comp_isIso' inferInstance inferInstance
  exact h ▸ isIso_map_comp (presheafToSheaf j V) a b inferInstance hb

end Restrict
end Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen
