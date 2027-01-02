module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.DivisorOpenNaturality_Fibre
import StacksFrontier.AlgebraicGeometry.DeRham.PullbackComplexDegreewise
import StacksFrontier.AlgebraicGeometry.DeRham.FormsDirectImageComparisonSections

/-! # Two descriptions of the forms on `X_D` as Zariski sheaves on `X`

Complete, Part II, §II.3.1.3, p. 176. The direct image of `Ω^j_{X_D/D}` to the Zariski site of `X`
maps to the restriction of the étale sheaf of `T ↦ Ω^j_{T_D/D}`. This map is an isomorphism on affine
open subsets and commutes with the pullbacks along every map of smooth `A₀`-schemes.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open Masullo.ADIV Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.HodgeTateSpectral
open Masullo.ADII.Scholze (smoothAlgebras)
open scoped TensorProduct AlgebraicGeometry

section SectionsSheaf

variable {O : Type} [CommRing O] {Z : Scheme.{0}} (g : Z ⟶ Spec (CommRingCat.of O))

/-- Paper: Complete §II.3.1.3, p. 176. Sections with the action of the base ring form a sheaf. -/
@[expose] def sectionsSheaf : _root_.SheafOfModules.{0} (formBaseRing g) ⥤
    Sheaf (Opens.grothendieckTopology Z) (ModuleCat.{0} O) where
  obj N := ⟨(sectionsPresheaf g).obj N, Presheaf.isSheaf_of_isSheaf_comp _ _
    (forget₂ (ModuleCat.{0} O) Ab) N.isSheaf⟩
  map a := ⟨(sectionsPresheaf g).map a⟩

/-- Paper: Complete §II.3.1.3, p. 176. Sections are additive. -/
instance instSectionsSheafAdditive : (sectionsSheaf g).Additive := ⟨by intros; rfl⟩

end SectionsSheaf

section Comparison

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} (n : DivisorOrder)
  (M : Submonoid (A ⧸ G.J n.val)) {X Y : (smoothOver (A ⧸ G.I)).FullSubcategory}

local notation "C" => Coeff n M

variable (X) in
/-- Paper: Complete §II.3.1.3, p. 176. Direct image along `X_D → X` to the Zariski site of `X`. -/
@[expose] def fibreSheaf : _root_.SheafOfModules.{0} (formBaseRing (fibreStr n M X)) ⥤
    Sheaf (Opens.grothendieckTopology X.obj.left) (ModuleCat.{0} C) :=
  sectionsSheaf (fibreStr n M X) ⋙ zariskiPush (fibreProj n M X) C

/-- Paper: Complete §II.3.1.3, p. 176. Direct image along `X_D → X` is additive. -/
instance instFibreSheafAdditive : (fibreSheaf n M X).Additive := ⟨by intros; rfl⟩

variable (f : Y ⟶ X)

/-- Paper: Complete §II.3.1.3, p. 176. Pullback along `f_D`, on the Zariski site of `X`. -/
@[expose] def fibreSheafMap {P : _root_.SheafOfModules.{0} (formBaseRing (fibreStr n M X))}
    {Q : _root_.SheafOfModules.{0} (formBaseRing (fibreStr n M Y))}
    (b : P ⟶ (basePush _ _ _ (fibreMap_str n M f)).obj Q) :
    (fibreSheaf n M X).obj P ⟶ (zariskiPush f.hom.left C).obj ((fibreSheaf n M Y).obj Q) :=
  ⟨{ app := fun U => overMap (fibreMap_str n M f) b
        (fibreMap_le n M f (le_refl (f.hom.left ⁻¹ᵁ U.unop)))
     naturality := fun _ _ i => overMap_naturality (fibreMap_str n M f) b _ _
        ((Opens.map (fibreProj n M X).base).op.map i)
        ((Opens.map (fibreProj n M Y).base).op.map ((Opens.map f.hom.left.base).op.map i)) }⟩

private theorem piece_le (U : X.obj.left.Opens) :
    (⊤ : (fibre n M ((openPiece X).obj U)).Opens) ≤
      fibreMap n M (openIncl X U) ⁻¹ᵁ (fibreProj n M X ⁻¹ᵁ U) :=
  fibreMap_le n M (openIncl X U) (W := ⊤) (show ⊤ ≤ U.ι ⁻¹ᵁ U from U.ι_preimage_self.ge)

/-- Paper: Complete §II.3.1.3, p. 176. Forms over `U_D ⊆ X_D` restrict to forms on the divisor fibre
of the open subscheme `U`. -/
private def pieceForms (j : ℕ) (U : X.obj.left.Opens) :
    ((fibreSheaf n M X).obj (relForms (fibreStr n M X) j)).obj.obj (op U) ⟶
      (fibreForms n M j).obj (op ((openPiece X).obj U)) :=
  fibrePull n M (openIncl X U) j (piece_le n M U)

private theorem pieceForms_restrict (j : ℕ) {U W : X.obj.left.Opens} (i : W ⟶ U) :
    ((fibreSheaf n M X).obj (relForms (fibreStr n M X) j)).obj.map i.op ≫ pieceForms n M j W =
      pieceForms n M j U ≫ (fibreForms n M j).map ((openPiece X).map i).op := by
  have h : (⊤ : (fibre n M ((openPiece X).obj W)).Opens) ≤
      fibreMap n M (openIncl X W) ⁻¹ᵁ (fibreProj n M X ⁻¹ᵁ U) :=
    (piece_le n M W).trans fun x hx => i.le hx
  have h₁ : ((fibreSheaf n M X).obj (relForms (fibreStr n M X) j)).obj.map i.op ≫
      pieceForms n M j W = fibrePull n M (openIncl X W) j h := by
    refine (overMap_naturality (fibreMap_str n M (openIncl X W)) _ h (piece_le n M W)
      ((Opens.map (fibreProj n M X).base).op.map i.op) (𝟙 _)).trans ?_
    exact (congrArg (fun z => _ ≫ z) (((sectionsPresheaf _).obj _).map_id _)).trans
      (Category.comp_id _)
  have e := openIncl_naturality X i
  rw [h₁]
  refine Eq.trans ?_ (fibrePull_comp n M ((openPiece X).map i) (openIncl X U) j
    (piece_le n M U) le_top (e.symm ▸ h)).symm
  exact overMap_relForms_congr _ _ (congrArg (fibreMap n M) e.symm) _ _ _ _ j

private theorem pieceForms_pull (j : ℕ) (U : X.obj.left.Opens) :
    (fibreSheafMap n M f (relFormsMap _ _ _ (fibreMap_str n M f) j)).hom.app (op U) ≫
      pieceForms n M j (f.hom.left ⁻¹ᵁ U) = pieceForms n M j U ≫
        (fibreForms n M j).map (openMap f (le_refl (f.hom.left ⁻¹ᵁ U))).op := by
  have e := openMap_incl f (le_refl (f.hom.left ⁻¹ᵁ U))
  have h : (⊤ : (fibre n M ((openPiece Y).obj (f.hom.left ⁻¹ᵁ U))).Opens) ≤
      fibreMap n M (openIncl Y (f.hom.left ⁻¹ᵁ U) ≫ f) ⁻¹ᵁ (fibreProj n M X ⁻¹ᵁ U) := by
    rw [fibreMap_comp]
    exact (piece_le n M (f.hom.left ⁻¹ᵁ U)).trans fun x hx =>
      fibreMap_le n M f (le_refl (f.hom.left ⁻¹ᵁ U)) hx
  refine (fibrePull_comp n M (openIncl Y (f.hom.left ⁻¹ᵁ U)) f j
    (fibreMap_le n M f (le_refl (f.hom.left ⁻¹ᵁ U))) (piece_le n M _) h).trans ?_
  refine Eq.trans ?_ (fibrePull_comp n M (openMap f (le_refl (f.hom.left ⁻¹ᵁ U))) (openIncl X U) j
    (piece_le n M U) le_top (e.symm ▸ h)).symm
  exact overMap_relForms_congr _ _ (congrArg (fibreMap n M) e.symm) _ _ _ _ j

local notation "W" j:arg => Functor.obj (sheafOf (A ⧸ G.I) (Coeff n M)) (formRow n M j)

variable (X) in
/-- Paper: Complete §II.3.1.3, p. 176. The comparison of the direct image of `Ω^j_{X_D/D}` with the
étale sheaf of the algebraic rule, on the Zariski site of `X`. -/
def formsComparison (j : ℕ) : (fibreSheaf n M X).obj (relForms (fibreStr n M X) j) ⟶
    (openRestrict X C).obj (W j) :=
  ⟨{ app := fun U => pieceForms n M j U.unop ≫
        (formsToSheaf n M j).app (op ((openPiece X).obj U.unop))
     naturality := fun U U' i => by
        have h := (formsToSheaf n M j).naturality ((openPiece X).map i.unop).op
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (fun z => z ≫ _) (pieceForms_restrict n M j i.unop)).trans ?_
        refine (Category.assoc _ _ _).trans ((congrArg (fun z => _ ≫ z) h).trans ?_)
        exact (Category.assoc _ _ _).symm }⟩

/-- Paper: Complete §II.3.1.3, p. 176. The comparison commutes with the pullbacks along every map of
smooth schemes. -/
theorem formsComparison_naturality (j : ℕ) :
    fibreSheafMap n M f (relFormsMap _ _ _ (fibreMap_str n M f) j) ≫
        (zariskiPush f.hom.left C).map (formsComparison n M Y j) =
      formsComparison n M X j ≫ (openRestrictMap f C).app (W j) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  have h := (formsToSheaf n M j).naturality (openMap f (le_refl (f.hom.left ⁻¹ᵁ U.unop))).op
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun z => z ≫ _) (pieceForms_pull n M f j U.unop)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (fun z => _ ≫ z) h).trans ?_)
  exact (Category.assoc _ _ _).symm

/-- Paper: Complete §II.3.1.3, p. 176. The map `f_D` is the base change of `f`. -/
theorem fibreMap_isPullback : IsPullback (fibreMap n M f) (fibreProj n M Y) (fibreProj n M X)
    f.hom.left := by
  have h : IsPullback (fibreStr n M Y) (fibreProj n M Y) (divisorBase n M) Y.obj.hom :=
    (IsPullback.of_hasPullback Y.obj.hom (divisorBase n M)).flip
  have h' : IsPullback (fibreMap n M f ≫ fibreStr n M X) (fibreProj n M Y) (divisorBase n M)
      (f.hom.left ≫ X.obj.hom) := by
    rw [fibreMap_str, Over.w f.hom]
    exact h
  exact IsPullback.of_right h' (fibreMap_proj n M f)
    (IsPullback.of_hasPullback X.obj.hom (divisorBase n M)).flip

private theorem pieceForms_isIso (j : ℕ) (U : X.obj.left.Opens) : IsIso (pieceForms n M j U) := by
  have hp := fibreMap_isPullback n M (openIncl X U)
  have ho : IsOpenImmersion (openIncl X U).hom.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : IsOpenImmersion (fibreMap n M (openIncl X U)) :=
    MorphismProperty.of_isPullback hp.flip ho
  refine overMap_relForms_isIso _ _ (fibreMap n M (openIncl X U)) _ (piece_le n M U) ?_ le_top j
  intro x hx
  have h := Scheme.image_preimage_eq_of_isPullback hp.flip Set.univ
  have hx' : x ∈ (fibreProj n M X).base ⁻¹' ((openIncl X U).hom.left.base '' Set.univ) := by
    refine ⟨⟨fibreProj n M X x, hx⟩, trivial, rfl⟩
  rw [← h] at hx'
  obtain ⟨y, -, hy⟩ := hx'
  exact ⟨y, hy⟩

private theorem sheaf_isIso (j : ℕ) {U : X.obj.left.Opens} (hU : IsAffineOpen U) :
    IsIso ((formsToSheaf n M j).app (op ((openPiece X).obj U))) := by
  have := hU.isOpenImmersion_fromSpec
  let c : X.obj.left.AffineEtale := Scheme.AffineEtale.mk hU.fromSpec
  let T := (chartFunctor X).obj (op c)
  let e : (openPiece X).obj U ≅ (affineForget X).obj c :=
    (smoothOver (A ⧸ G.I)).isoMk (Over.isoMk hU.isoSpec (by
      change hU.isoSpec.hom ≫ hU.fromSpec ≫ X.obj.hom = U.ι ≫ X.obj.hom
      rw [← Category.assoc, ← hU.isoSpec_inv_ι, Iso.hom_inv_id_assoc]))
  let a := (e ≪≫ chartSpec X c).op
  exact (NatTrans.isIso_app_iff_of_iso (formsToSheaf n M j) a).mp (formsToSheaf_isIso n M j T)

/-- Paper: Complete §II.3.1.3, p. 176. The comparison is an isomorphism on affine open subsets. -/
theorem formsComparison_isIso (j : ℕ) {U : X.obj.left.Opens} (hU : IsAffineOpen U) :
    IsIso ((formsComparison n M X j).hom.app (op U)) :=
  IsIso.comp_isIso' (pieceForms_isIso n M j U) (sheaf_isIso n M j hU)

end Comparison

end Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen
