module

public import Masullo.PartII.Chapter2.UncompletedSite.Cohomology
public import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedBaseChangePlusPastingHorizontal
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.ConstantRingedSite

/-!
# The projection formula for an equivalence of coefficients

Complete, §II.3.8.1, p. 206: tensoring by an invertible module commutes with derived sections. Let
`T` be an additive self-equivalence of the category of `S`-modules and let `J` be a topology on an
essentially small category. Applying `T` to the values of a sheaf gives a sheaf, and we construct
`T(RΓ(J, K)) ≅ RΓ(J, T(K))` for every bounded below complex `K` of sheaves. It is the base change map
of the canonical isomorphism `T(lim F) ≅ lim T(F)`, it is natural in `K`, and it is compatible with
composition of two equivalences.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Stacks.Cohomology

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

variable {S : Type u} [CommRing S] {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u} C]
  (J : GrothendieckTopology C)

/-- Sheafification for modules on the site, pinned for instance search. -/
local instance (priority := 20000) tateTwist_hasSheafify : HasSheafify J (ModuleCat.{u} S) :=
  instHasSheafifyModule S J

section One

variable (T : ModuleCat.{u} S ⥤ ModuleCat.{u} S) [T.IsEquivalence]

/-- The values of a sheaf under an equivalence form a sheaf. -/
instance (priority := 20000) coefficient_hasSheafCompose : J.HasSheafCompose T :=
  ⟨fun P hP => Presheaf.isSheaf_comp_of_isSheaf J P T hP⟩

/-- Applying an equivalence to the values of sheaves is an equivalence. -/
instance coefficient_isEquivalence : (sheafCompose J T).IsEquivalence :=
  (Stacks.EtaleCohomology.sheafComposeEquivalence J T.asEquivalence).isEquivalence_functor

theorem coefficient_additive : (sheafCompose J T).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ (inferInstance : PreservesFiniteLimits _)

attribute [local instance] coefficient_additive

/-- Paper: Complete, §II.3.8.1, p. 206. An equivalence of the coefficients commutes with global
sections. -/
def sectionsCoefficient :
    globalSections S J ⋙ T ≅ sheafCompose J T ⋙ globalSections S J :=
  Functor.isoWhiskerLeft (sheafToPresheaf J (ModuleCat.{u} S)) (preservesLimitNatIso T (J := Cᵒᵖ))

/-- On components at an object of the site the comparison is the identity of the values. -/
theorem sectionsCoefficient_π (F : Sheaf J (ModuleCat.{u} S)) (W : Cᵒᵖ) :
    (sectionsCoefficient J T).hom.app F ≫ limit.π ((sheafCompose J T).obj F).obj W =
      T.map (limit.π F.obj W) :=
  preservesLimitIso_hom_π T F.obj W

theorem coefficient_acyclic (I : Sheaf J (ModuleCat.{u} S)) (hI : Injective I) :
    (globalSections S J).rightAcyclic ((sheafCompose J T).obj I) :=
  have : Injective ((sheafCompose J T).obj I) :=
    ((sheafCompose J T).asEquivalence.map_injective_iff I).mpr hI
  Functor.rightAcyclic_of_injective _ _

variable [T.Additive]

/-- Paper: Complete, §II.3.8.1, p. 206. The projection map `T(RΓ(J, K)) ⟶ RΓ(J, T(K))`. -/
def projection : derivedGlobalSections S J ⋙ T.mapDerivedCategoryPlus ⟶
    (sheafCompose J T).mapDerivedCategoryPlus ⋙ derivedGlobalSections S J :=
  DerivedBaseChangePlus.derivedBaseChangePlus (globalSections S J) (globalSections S J) T
    (sheafCompose J T) (sectionsCoefficient J T).hom

theorem projection_def : projection J T =
    DerivedBaseChangePlus.derivedBaseChangePlus (globalSections S J) (globalSections S J) T
      (sheafCompose J T) (sectionsCoefficient J T).hom := by rfl

instance projection_isIso : IsIso (projection J T) := by
  have h := DerivedBaseChangePlus.derivedBaseChangePlusIso_inv (sheafCompose J T) T
    (globalSections S J) (globalSections S J) (sectionsCoefficient J T).symm
    (coefficient_acyclic J T)
  rw [projection_def, ← Iso.symm_inv, ← h]
  exact Iso.isIso_inv _

/-- Paper: Complete, §II.3.8.1, p. 206. The projection formula: an equivalence of the coefficients
commutes with derived sections. -/
def projectionIso : derivedGlobalSections S J ⋙ T.mapDerivedCategoryPlus ≅
    (sheafCompose J T).mapDerivedCategoryPlus ⋙ derivedGlobalSections S J :=
  asIso (projection J T)

theorem projectionIso_hom : (projectionIso J T).hom = projection J T := by rfl

end One

section Two

attribute [local instance] coefficient_additive

variable {T T' T'' : ModuleCat.{u} S ⥤ ModuleCat.{u} S} [T.IsEquivalence] [T'.IsEquivalence]
  [T''.IsEquivalence] [T.Additive] [T'.Additive] [T''.Additive] (e : T ⋙ T' ≅ T'')

/-- The composition of two equivalences of the coefficients, on sheaves. -/
def sheafComp : sheafCompose J T ⋙ sheafCompose J T' ≅ sheafCompose J T'' :=
  NatIso.ofComponents (fun F => (fullyFaithfulSheafToPresheaf J (ModuleCat.{u} S)).preimageIso
    (X := (sheafCompose J T ⋙ sheafCompose J T').obj F) (Y := (sheafCompose J T'').obj F)
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F.obj e)) (fun {F F'} g => by
    ext W : 3
    have h : T'.map (T.map (g.hom.app W)) ≫ e.hom.app (F'.obj.obj W) =
        e.hom.app (F.obj.obj W) ≫ T''.map (g.hom.app W) := e.hom.naturality (g.hom.app W)
    have hc (F : Sheaf J (ModuleCat.{u} S)) :
        ((fullyFaithfulSheafToPresheaf J (ModuleCat.{u} S)).preimageIso
          (X := (sheafCompose J T ⋙ sheafCompose J T').obj F) (Y := (sheafCompose J T'').obj F)
            (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F.obj e)).hom.hom.app W =
          e.hom.app (F.obj.obj W) := Category.id_comp _
    exact (congrArg (T'.map (T.map (g.hom.app W)) ≫ ·) (hc F')).trans
      (h.trans (congrArg (· ≫ T''.map (g.hom.app W)) (hc F)).symm))

theorem sheafComp_app (F : Sheaf J (ModuleCat.{u} S)) (W : Cᵒᵖ) :
    ((sheafComp J e).hom.app F).hom.app W = e.hom.app (F.obj.obj W) :=
  Category.id_comp _

private theorem chain {D : Type*} [Category* D] {a b c d x y z : D} (i : a ⟶ b) (t : b ⟶ c)
    (s : c ⟶ d) (l : d ⟶ x) (q : x ⟶ y) (r : d ⟶ z) (e : z ⟶ y) (m : c ⟶ z) {n : b ⟶ z}
    (h₁ : l ≫ q = r ≫ e) (h₂ : s ≫ r = m) (h₃ : t ≫ m = n) :
    (i ≫ t ≫ s ≫ l) ≫ q = i ≫ n ≫ e := by
  rw [← h₃, ← h₂, Category.assoc, Category.assoc, Category.assoc, h₁, Category.assoc, Category.assoc]

/-- The comparisons on global sections compose. -/
theorem sectionsCoefficient_comp : (sectionsCoefficient J T'').hom =
    DerivedBaseChangePlus.pasteH (sectionsCoefficient J T).hom (sectionsCoefficient J T').hom e
      (sheafComp J e) := by
  ext1
  funext F
  refine limit.hom_ext fun W => ?_
  have h₁ := sectionsCoefficient_π J T F W
  have h₂ := sectionsCoefficient_π J T' ((sheafCompose J T).obj F) W
  have h₃ : lim.map ((sheafComp J e).hom.app F).hom ≫ limit.π ((sheafCompose J T'').obj F).obj W =
      limit.π ((sheafCompose J T').obj ((sheafCompose J T).obj F)).obj W ≫
        e.hom.app (F.obj.obj W) :=
    (limMap_π _ W).trans (congrArg (_ ≫ ·) (sheafComp_app J e F W))
  have hp : (DerivedBaseChangePlus.pasteH (sectionsCoefficient J T).hom
      (sectionsCoefficient J T').hom e (sheafComp J e)).app F =
        e.inv.app ((globalSections S J).obj F) ≫ T'.map ((sectionsCoefficient J T).hom.app F) ≫
          (sectionsCoefficient J T').hom.app ((sheafCompose J T).obj F) ≫
            lim.map ((sheafComp J e).hom.app F).hom := by
    simp only [DerivedBaseChangePlus.pasteH, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Category.id_comp]
    rfl
  refine (sectionsCoefficient_π J T'' F W).trans (Eq.trans ?_ (congrArg (· ≫ limit.π _ W) hp).symm)
  refine Eq.trans ?_ (chain _ (T'.map ((sectionsCoefficient J T).hom.app F)) _ _ _ _ _ _ h₃ h₂
    ((T'.map_comp _ _).symm.trans (congrArg T'.map h₁))).symm
  exact ((congrArg (e.inv.app _ ≫ ·) (e.hom.naturality (limit.π F.obj W))).trans
    (Iso.inv_hom_id_app_assoc e _ _)).symm

/-- Paper: Complete, §II.3.8.1, p. 206. The projection formula for a composition of equivalences of
the coefficients is the composition of the two projection formulas. -/
theorem projection_comp : projection J T'' =
    Functor.whiskerLeft (derivedGlobalSections S J) (Functor.mapDerivedCategoryPlusCompIsoh e).inv ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (projection J T) T'.mapDerivedCategoryPlus ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (sheafCompose J T).mapDerivedCategoryPlus (projection J T') ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (Functor.mapDerivedCategoryPlusCompIsoh (sheafComp J e)).hom
        (derivedGlobalSections S J) := by
  rw [projection_def, sectionsCoefficient_comp J e]
  exact DerivedBaseChangePlus.derivedBaseChangePlus_pasteH _ _ e (sheafComp J e)

end Two

end Masullo.ADIV.TateTwist
