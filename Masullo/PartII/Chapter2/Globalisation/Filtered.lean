module

public import Masullo.PartII.Chapter2.Globalisation.AffineForms
import Masullo.PartII.Chapter2.Globalisation.Poincare
import Masullo.PartII.Chapter2.Globalisation.Normalization
public import Masullo.PartII.Chapter2.Globalisation.Cohomologies
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Category.ModuleCat.AB

/-! # Forgetting finite sets of generators

We use the common enlargement of two presentations from GlobalMaps.
Filtered colimits are exact, and the restriction to the pairs is fully
faithful. The unit therefore acts by a quasi-isomorphism on any complex
connected by a zigzag of quasi-isomorphisms to a restricted one.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.Basis
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
universe u

section
variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

-- The manuscript's enlargement, applied to two objects at once.
private theorem gm336_join [Smooth f] {U : X.AffineEtale}
    (P Q : CostructuredArrow (Chart.toAffineEtale f) (op U)) :
    ∃ R : CostructuredArrow (Chart.toAffineEtale f) (op U),
      IsIso R.hom ∧ Nonempty (P ⟶ R) ∧ Nonempty (Q ⟶ R) := by
  classical
  obtain ⟨V⟩ : Nonempty (GeneratingSet f U) := (generatingSet_isFiltered U).nonempty
  let W := V.val ∪ (P.left.V.image P.hom.unop.left.unop ∪ Q.left.V.image Q.hom.unop.left.unop)
  have hW : Function.Surjective
      (MvPolynomial.eval₂Hom (chartScalars f U) (Subtype.val : W → U.left.unop)) := by
    intro y
    obtain ⟨x, rfl⟩ := V.property y
    refine ⟨MvPolynomial.rename (fun v : V.val => (⟨v.val, Finset.mem_union_left _ v.2⟩ : W)) x, ?_⟩
    exact MvPolynomial.eval₂Hom_rename _ _ _ _
  let C : Chart f := ⟨U, W, hW⟩
  let p : P.left ⟶ C := ⟨P.hom.unop, fun x hx => Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))⟩
  let q : Q.left ⟶ C := ⟨Q.hom.unop, fun x hx => Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩
  exact ⟨CostructuredArrow.mk (Y := C) (𝟙 (op U)), IsIso.id _,
    ⟨CostructuredArrow.homMk p (Category.comp_id _)⟩,
    ⟨CostructuredArrow.homMk q (Category.comp_id _)⟩⟩

private theorem gm336_filtered [Smooth f] (Y : X.AffineEtaleᵒᵖ) :
    IsFiltered (CostructuredArrow (Chart.toAffineEtale f) Y) := by
  obtain ⟨C, e⟩ := exists_chart (f := f) Y.unop
  have ne : Nonempty (CostructuredArrow (Chart.toAffineEtale f) Y) :=
    ⟨CostructuredArrow.mk (Y := C) (eqToHom (congrArg op e))⟩
  have h : IsFilteredOrEmpty (CostructuredArrow (Chart.toAffineEtale f) Y) := by
    constructor
    · intro P Q
      obtain ⟨R, _, ⟨p⟩, ⟨q⟩⟩ := gm336_join f P Q
      exact ⟨R, p, q, trivial⟩
    · intro P Q a b
      obtain ⟨R, hR, ⟨p⟩, _⟩ := gm336_join f Q Q
      refine ⟨R, p, CostructuredArrow.hom_ext _ _ (Chart.Hom.ext ?_)⟩
      have e' := (cancel_mono R.hom).mp
        ((CostructuredArrow.w (a ≫ p)).trans (CostructuredArrow.w (b ≫ p)).symm)
      exact congrArg Quiver.Hom.unop e'
  exact IsFiltered.mk

-- A pointwise filtered left Kan extension preserves monomorphisms.
private theorem gm336_lan_mono {C D : Type*} [Category* C] [Category* D] (v : C ⥤ D)
    [∀ Y, HasColimitsOfShape (CostructuredArrow v Y) (ModuleCat.{u} A)]
    [∀ F : C ⥤ ModuleCat.{u} A, v.HasLeftKanExtension F]
    [∀ Y, EssentiallySmall.{u} (CostructuredArrow v Y)]
    (hf : ∀ Y, IsFiltered (CostructuredArrow v Y)) :
    (v.lan : (C ⥤ ModuleCat.{u} A) ⥤ _).PreservesMonomorphisms where
  preserves {F G} φ _ := by
    have aux (Y : D) : Mono ((v.lan.map φ).app Y) := by
      let e := equivSmallModel.{u} (CostructuredArrow v Y)
      have := IsFiltered.of_equivalence e
      have : HasExactColimitsOfShape (CostructuredArrow v Y) (ModuleCat.{u} A) :=
        HasExactColimitsOfShape.of_domain_equivalence _ e.symm
      have : Mono (Functor.whiskerLeft (CostructuredArrow.proj v Y) φ) :=
        (NatTrans.mono_iff_mono_app _).mpr fun j => inferInstanceAs (Mono (φ.app j.left))
      refine colim.map_mono' (Functor.whiskerLeft (CostructuredArrow.proj v Y) φ)
        (v.isPointwiseLeftKanExtensionLeftKanExtensionUnit F Y)
        (v.isPointwiseLeftKanExtensionLeftKanExtensionUnit G Y) _ (fun j => ?_)
      have h : φ.app j.left ≫ (v.lanUnit.app G).app j.left =
          (v.lanUnit.app F).app j.left ≫ (v.lan.map φ).app (v.obj j.left) :=
        NatTrans.congr_app (v.lanUnit.naturality φ) j.left
      calc
        ((v.lanUnit.app F).app j.left ≫ (v.lan.obj F).map j.hom) ≫ (v.lan.map φ).app Y =
            (v.lanUnit.app F).app j.left ≫ (v.lan.map φ).app (v.obj j.left) ≫
              (v.lan.obj G).map j.hom := by rw [Category.assoc, NatTrans.naturality]
        _ = φ.app j.left ≫ (v.lanUnit.app G).app j.left ≫ (v.lan.obj G).map j.hom := by
          rw [← Category.assoc, ← h, Category.assoc]
    exact NatTrans.mono_of_mono_app _

variable [Smooth f]
local notation "π" => Chart.toAffineEtale f
private def chooseChart (U : X.AffineEtale) : Chart f :=
  (GeneratingSet.toChart U).obj (generatingSet_isFiltered (f := f) U).nonempty.some

private theorem pull_natural {D : Type*} [Category* D] {S T : X.AffineEtaleᵒᵖ ⥤ D}
    (α : (π) ⋙ S ⟶ (π) ⋙ T) (C B : Chart f) (g : (π).obj C ⟶ (π).obj B) :
    S.map g ≫ α.app B = α.app C ≫ T.map g := by
  let P := CostructuredArrow.mk (S := π) (Y := C) g
  let Q := CostructuredArrow.mk (S := π) (Y := B) (𝟙 (op B.U))
  obtain ⟨R,hR,⟨p⟩,⟨q⟩⟩ := gm336_join f P Q
  have e : (π).map q.left ≫ R.hom = 𝟙 _ := CostructuredArrow.w q
  have : IsIso ((π).map q.left) := by
    have h : IsIso ((π).map q.left ≫ R.hom) := e.symm ▸ (IsIso.id _)
    exact IsIso.of_isIso_comp_right _ R.hom
  have he : g ≫ (π).map q.left = (π).map p.left := by
    apply (cancel_mono R.hom).mp
    erw [Category.assoc, e, Category.comp_id, CostructuredArrow.w]
    rfl
  have hq : S.map ((π).map q.left) ≫ α.app R.left = α.app B ≫ T.map ((π).map q.left) :=
    α.naturality q.left
  apply (cancel_mono (T.map ((π).map q.left))).mp
  erw [Category.assoc, ← hq, ← Category.assoc, ← S.map_comp, Category.assoc, ← T.map_comp, he]
  exact α.naturality p.left

private theorem pull_full (D : Type*) [Category* D] :
    ((Functor.whiskeringLeft _ _ D).obj (π)).Full where
  map_surjective {S T} α := by
    let β : S ⟶ T :=
      { app := fun U => α.app (chooseChart f U.unop)
        naturality := fun {U V} g =>
          pull_natural f α (chooseChart f U.unop) (chooseChart f V.unop) g }
    refine ⟨β,NatTrans.ext (funext fun C => ?_)⟩
    have e := pull_natural f (S := S) (T := T) α C (chooseChart f C.U) (𝟙 (op C.U))
    erw [S.map_id, Category.id_comp, T.map_id, Category.comp_id] at e
    exact e

private theorem pull_faithful (D : Type*) [Category* D] :
    ((Functor.whiskeringLeft _ _ D).obj (π)).Faithful where
  map_injective h := NatTrans.ext (funext fun U => NatTrans.congr_app h (chooseChart f U.unop))

variable (R : Type u) [CommRing R]
private instance chart_colim (Y : X.AffineEtaleᵒᵖ) :
    HasColimitsOfShape (CostructuredArrow (π) Y) (ModuleCat.{u} R) :=
  hasColimitsOfShape_of_essentiallySmall.{u} _ _

private instance chart_lan (F : Chart f ⥤ ModuleCat.{u} R) :
    (π).HasLeftKanExtension F :=
  Functor.HasLeftKanExtension.mk _ (Functor.pointwiseLeftKanExtensionUnit _ F)

private instance chart_additive :
    ((π).lan : (Chart f ⥤ ModuleCat.{u} R) ⥤ _).Additive :=
  ((π).lanAdjunction _).left_adjoint_additive

private theorem chart_exact :
    ((π).lan : (Chart f ⥤ ModuleCat.{u} R) ⥤ _).PreservesHomology := by
  have := gm336_lan_mono (A := R) (π) (gm336_filtered f)
  have := ((π).lanAdjunction (ModuleCat.{u} R)).isLeftAdjoint
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels _


end

section
attribute [local instance] HasDerivedCategory.standard
open DerivedCategory
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {L : C ⥤ D} {U : D ⥤ C} (adj : L ⊣ U) [L.Additive] [U.Additive]
    [L.PreservesHomology] [U.PreservesHomology]

local notation "upN" => ComplexShape.up ℕ
local notation "η" => NatTrans.mapHomologicalComplex (Adjunction.unit adj) upN
local notation "Z" => ComplexShape.embeddingUpNat

private theorem move_unit {P T : CochainComplex C ℕ} (g : P ⟶ T) [QuasiIso g] :
    QuasiIso ((η).app P) ↔ QuasiIso ((η).app T) := by
  let F := (L ⋙ U).mapHomologicalComplex upN
  have : QuasiIso (F.map g) :=
    quasiIso_map_of_preservesHomology ((L.mapHomologicalComplex upN).map g) U
  rw [← quasiIso_iff_comp_right ((η).app P) (F.map g), ← quasiIso_iff_comp_left g ((η).app T)]
  have he : ((η).app P ≫ F.map g) = (g ≫ (η).app T) := by
    ext i : 1
    exact (adj.unit.naturality (g.f i)).symm
  rw [he]

private theorem move_form {P T : CochainComplex C ℕ} (g : P ⟶ T) [QuasiIso g]
    (L : C ⥤ D) [L.Additive] [L.PreservesHomology] :
    Nonempty (Q.obj (((L.mapHomologicalComplex upN).obj P).extend Z) ≅
      Q.obj (((L.mapHomologicalComplex upN).obj T).extend Z)) := by
  let l := extendMap ((L.mapHomologicalComplex upN).map g) Z
  have : QuasiIso l := (quasiIso_extendMap_iff _ _).mpr inferInstance
  exact ⟨asIso (Q.map l)⟩

private theorem zigzag [U.Full] [U.Faithful] {P K T : CochainComplex C ℕ}
    (M : CochainComplex D ℕ) (a : K ⟶ (U.mapHomologicalComplex upN).obj M)
    (b : K ⟶ T) (c : P ⟶ T) [QuasiIso a] [QuasiIso b] [QuasiIso c] :
    QuasiIso ((η).app P) ∧
      Nonempty (Q.obj (((L.mapHomologicalComplex upN).obj P).extend Z) ≅ Q.obj (M.extend Z)) := by
  constructor
  · rw [move_unit adj c, ← move_unit adj b, move_unit adj a]
    have : IsIso ((η).app ((U.mapHomologicalComplex upN).obj M)) := by
      refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
      intro i
      exact adj.isIso_unit_app_of_iso (Iso.refl (U.obj (M.X i)))
    infer_instance
  · obtain ⟨i⟩ := move_form c L
    obtain ⟨j⟩ := move_form b L
    obtain ⟨k⟩ := move_form a L
    let e := (NatTrans.mapHomologicalComplex adj.counit upN).app M
    have : IsIso e := by
      refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
      intro n
      exact inferInstanceAs (IsIso (adj.counit.app (M.X n)))
    exact ⟨i ≪≫ j.symm ≪≫ k ≪≫ Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso
      (asIso e))⟩

end

section
attribute [local instance] HasDerivedCategory.standard
open DerivedCategory
variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
    (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)
local notation "π" => Chart.toAffineEtale f
local notation "R₀" => A ⧸ G.I
local notation "E" => ModuleCat.extendScalars (Ideal.Quotient.mk G.I)
local notation "E₀" => Functor.obj (Functor.whiskeringRight (Scheme.AffineEtale X)ᵒᵖ _ _) E
local notation "EH" => Functor.obj (Functor.whiskeringRight (Chart f) _ _) E
local notation "U" => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R₀)) (π)
local notation "upN" => ComplexShape.up ℕ
local notation "Z" => ComplexShape.embeddingUpNat
private instance extensionAdditive :
    (ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk G.I)).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{u} _).left_adjoint_additive

private theorem reduced_unit (P : CochainComplex (Chart f ⥤ ModuleCat.{u} A) ℕ)
    (h : QuasiIso ((NatTrans.mapHomologicalComplex ((π).lanAdjunction
      (ModuleCat.{u} R₀)).unit upN).app (((EH).mapHomologicalComplex upN).obj P))) :
    QuasiIso (((EH).mapHomologicalComplex upN).map
      ((NatTrans.mapHomologicalComplex ((π).lanAdjunction (ModuleCat.{u} A)).unit upN).app P)) := by
  have : (ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk G.I)).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{u} _).isLeftAdjoint
  let e := NatIso.mapHomologicalComplex (Functor.lanCompIsoOfPreserves (E) (π)) upN
  let a := (NatTrans.mapHomologicalComplex ((π).lanAdjunction (ModuleCat.{u} R₀)).unit
    upN).app (((EH).mapHomologicalComplex upN).obj P)
  let r := ((U).mapHomologicalComplex upN).mapIso (e.app P).symm
  have he : ((EH).mapHomologicalComplex upN).map
      ((NatTrans.mapHomologicalComplex ((π).lanAdjunction (ModuleCat.{u} A)).unit upN).app P) =
      a ≫ r.hom := by
    ext n : 1
    apply NatTrans.ext
    funext C
    exact (Functor.leftKanExtensionCompIsoOfPreserves_inv_fac_app (E) (P.X n) (π) C).symm
  rw [he]
  exact quasiIso_comp _ _ (hφ := h)

private theorem reduceLan (P : CochainComplex (Chart f ⥤ ModuleCat.{u} A) ℕ) :
    let L := (π).lan (H := ModuleCat.{u} R₀)
    let L' := (π).lan (H := ModuleCat.{u} A)
    Nonempty (Q.obj (((E₀).mapHomologicalComplex _).obj
      (((L'.mapHomologicalComplex upN).obj P).extend Z)) ≅
      Q.obj (((L.mapHomologicalComplex upN).obj (((EH).mapHomologicalComplex upN).obj P)).extend Z)) := by
  intro L L'
  have : (ModuleCat.extendScalars.{u,u,u} (Ideal.Quotient.mk G.I)).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{u} _).isLeftAdjoint
  let e := NatIso.mapHomologicalComplex (Functor.lanCompIsoOfPreserves (E) (π)) upN
  exact ⟨Q.mapIso ((mapHomologicalComplexExtendIso (E₀) ((L'.mapHomologicalComplex upN).obj P)
    Z).symm ≪≫ (ComplexShape.embeddingUpNat.extendFunctor _).mapIso (e.app P))⟩

/-- Paper: Complete Theorem II.2.3.2.1, p. 167. After reduction the filtered
colimit is already computed by each presentation. The comparison with
the complex of forms is an isomorphism in the derived category of presheaves. -/
public theorem presentationForms (hc : G.IsICrystalline) :
    (∀ C : Chart f, QuasiIso (((E).mapHomologicalComplex upN).map
      (chartToAffineNat (completedLevels f N k) C))) ∧
    Nonempty (Q.obj (((E₀).mapHomologicalComplex _).obj (affineComplex f N k).obj) ≅
      Q.obj (chartForms f).obj) := by
  have := pull_full f (ModuleCat.{u} R₀)
  have := pull_faithful f (ModuleCat.{u} R₀)
  have := chart_exact f R₀
  have : PreservesFiniteLimits (U) := ⟨fun _ _ _ => by infer_instance⟩
  have : PreservesFiniteColimits (U) := ⟨fun _ _ _ => by infer_instance⟩
  obtain ⟨t, ht⟩ := normalizedReduction f N k hc
  obtain ⟨K,T,a,b,c,ha,hb,hc'⟩ := alternatingComparison f N k hc
  let P := normalizedCochains (completedLevels f N k)
  obtain ⟨hu, ⟨e⟩⟩ := zigzag ((π).lanAdjunction (ModuleCat.{u} R₀)) (chartFormsNat f)
    a b (t ≫ c)
  obtain ⟨i⟩ := reduceLan f P
  exact ⟨fun C => (quasiIso_iff_evaluation _).mp (reduced_unit f P hu) C, ⟨i ≪≫ e⟩⟩
end

end Masullo.PartII.Chapter2.Basis
