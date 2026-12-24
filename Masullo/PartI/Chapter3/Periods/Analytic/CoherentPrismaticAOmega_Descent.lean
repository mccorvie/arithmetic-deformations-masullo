module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPrismaticAOmega_Limits
public import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison_Sections
public import StacksFrontier.CategoryTheory.Sites.Cocontinuous.LowerShriekExactness
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic

/-!
# Descent along a covering diagram of a site

Paper: Complete Theorem I.3.5.3.1, p. 102, and I.3.5.3.2, pp. 103–104.
For a functor `u : I ⥤ Cᵒᵖ` from a small index category whose left Kan
extension is exact and along which every sheaf satisfies the limit condition,
derived global sections are the unbounded derived limit of the coherent
diagram of derived sections over `u`. Restriction of scalars along a ring
isomorphism is built into the diagram, so the result lies in diagrams over the
small ring. We also give the two hypotheses for thin sites: a covering family
indexed by a category in which any two indices below an object have a common
refinement below it.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits Opposite DerivedCategory
open Stacks.DerivedFunctor Stacks.Cohomology.SiteCohomologyPresheaf
open Masullo.Foundations.PrismaticSite.AOmega
open Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison
attribute [local instance] HasDerivedCategory.standard

section Postcompose

variable {M N P : Type 2} [Category.{1} M] [Category.{1} N] [Category.{1} P]
    [Abelian M] [Abelian N] [Abelian P] [IsGrothendieckAbelian.{1} M]

/-- Postcomposing an unbounded right derived functor with an exact functor. -/
def coverPostExact (F : M ⥤ N) (V : N ⥤ P)
    [F.Additive] [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V] :
    totalRightDerived (F ⋙ V) ≅ totalRightDerived F ⋙ V.mapDerivedCategory := by
  have := isRightDerivedFunctor_totalRightDerived_comp (homotopyMap F) V.mapDerivedCategory
  refine Functor.rightDerivedNatIso _ _
    ((homotopyMap (F ⋙ V)).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso M (.up ℤ)))
    (totalRightDerivedCompUnit (homotopyMap F) V.mapDerivedCategory)
    (HomotopyCategory.quasiIso M (.up ℤ)) ?_
  exact Functor.isoWhiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ V))
    (.up ℤ)).symm DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ V.mapDerivedCategoryFactorsh.symm ≪≫
    (Functor.associator _ _ _).symm


/-- The inverse of `coverPostExact` on the image of the homotopy category. -/
theorem coverPostExact_inv_unit_app (F : M ⥤ N) (V : N ⥤ P)
    [F.Additive] [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    (X : HomotopyCategory M (.up ℤ)) :
    V.mapDerivedCategory.map (((homotopyMap F).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso M (.up ℤ))).app X) ≫
      (coverPostExact F V).inv.app (DerivedCategory.Qh.obj X) =
    V.mapDerivedCategoryFactorsh.hom.app ((F.mapHomotopyCategory (.up ℤ)).obj X) ≫
      DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ V)) (.up ℤ)).hom.app X) ≫
      ((homotopyMap (F ⋙ V)).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso M (.up ℤ))).app X := by
  have := isRightDerivedFunctor_totalRightDerived_comp (homotopyMap F) V.mapDerivedCategory
  have h := Functor.rightDerivedNatTrans_app _ _
    (totalRightDerivedCompUnit (homotopyMap F) V.mapDerivedCategory)
    ((homotopyMap (F ⋙ V)).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso M (.up ℤ))) (HomotopyCategory.quasiIso M (.up ℤ))
    (Functor.isoWhiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ V))
      (.up ℤ)).symm DerivedCategory.Qh ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ V.mapDerivedCategoryFactorsh.symm ≪≫
      (Functor.associator _ _ _).symm).inv X
  rw [totalRightDerivedCompUnit_app] at h
  refine h.trans ?_
  simp only [Iso.trans_inv, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
    Iso.symm_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp,
    Category.assoc]

end Postcompose

section Helper

/-- Cancel an isomorphism of functors inside a functor applied to a composite. -/
theorem coverMapInvHom {C D E : Type*} [Category* C] [Category* D] [Category* E] (T : D ⥤ E)
    {F G : C ⥤ D} (α : F ≅ G) (Y : C) {a : D} (f : a ⟶ G.obj Y) :
    T.map (f ≫ α.inv.app Y) ≫ T.map (α.hom.app Y) = T.map f := by
  rw [← T.map_comp, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

end Helper

section Site

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (A : Type 1) [CommRing A]
  {I : Type} [SmallCategory I] (u : I ⥤ Cᵒᵖ) {B : Type} [CommRing B] (φ : B ≃+* A)

local notation "M" => (ModuleCat A : Type 2)

local instance coverSheafGrothendieck : IsGrothendieckAbelian.{1} (Sheaf J M) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J M

local instance coverSiteLimits : HasLimitsOfShape Cᵒᵖ M :=
  hasLimitsOfShape_of_essentiallySmall.{1} _ _

local instance coverSiteLimAdditive : (lim : (Cᵒᵖ ⥤ M) ⥤ M).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Restriction of scalars along the ring isomorphism, on diagrams. -/
@[expose] def coverScalars : (I ⥤ ModuleCat.{1} A) ≌ (I ⥤ ModuleCat.{1} B) :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv φ :
    ModuleCat.{1} A ≌ ModuleCat.{1} B).congrRight

/-- Sections over the members of the diagram, followed by restriction of
scalars along the ring isomorphism. -/
@[expose] def coverSiteSections : Sheaf J M ⥤ (I ⥤ ModuleCat.{1} B) :=
  (sheafToPresheaf J M ⋙ (Functor.whiskeringLeft I Cᵒᵖ M).obj u) ⋙
    (coverScalars (I := I) A φ).functor

/-- The left adjoint: undo the scalar restriction, extend from the diagram,
and sheafify. -/
def coverSiteSectionsAdjunction :
    (coverScalars (I := I) A φ).inverse ⋙ u.lan ⋙ presheafToSheaf J M ⊣ coverSiteSections J A u φ :=
  (coverScalars (I := I) A φ).symm.toAdjunction.comp
    ((u.lanAdjunction M).comp (sheafificationAdjunction J M))

instance coverSiteSectionsAdditive : (coverSiteSections J A u φ).Additive := by
  have := (coverSiteSectionsAdjunction J A u φ).rightAdjoint_preservesLimits
  exact Functor.additive_of_preserves_binary_products _

/-- The diagram of sections has an exact left adjoint, hence preserves
K-injective complexes. This includes an empty index category. -/
theorem coverSiteSections_kInjective
    (hlan : PreservesFiniteLimits (u.lan : (I ⥤ M) ⥤ (Cᵒᵖ ⥤ M)))
    (K : CochainComplex (Sheaf J M) ℤ) (hK : K.IsKInjective) :
    CochainComplex.IsKInjective
      (((coverSiteSections J A u φ).mapHomologicalComplex (.up ℤ)).obj K) := by
  let adj := coverSiteSectionsAdjunction J A u φ
  have := adj.isLeftAdjoint
  have := adj.left_adjoint_additive
  exact CochainComplex.isKInjective_mapHomologicalComplex_of_exact _ _ adj K

/-- The unbounded derived diagram of sections over `u`. -/
@[expose] def coverDerivedSections :
    DerivedCategory (Sheaf J M) ⥤ DerivedCategory (I ⥤ ModuleCat.{1} B) :=
  totalRightDerived (coverSiteSections J A u φ)

/-- Under the limit condition for sheaves, restriction to the diagram is an
isomorphism on limits. -/
theorem coverRestrict_isIso (hlim : ∀ P : Sheaf J M, IsIso (limit.pre P.obj u)) :
    IsIso (Functor.whiskerLeft (sheafToPresheaf J M)
      (coverRestrict u : (lim : (Cᵒᵖ ⥤ M) ⥤ M) ⟶ _)) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun P => ?_)
  exact hlim P

/-- The limit of the diagram of sections is the scalar restriction of global sections. -/
def coverLimitIso (hlim : ∀ P : Sheaf J M, IsIso (limit.pre P.obj u)) :
    coverSiteSections J A u φ ⋙ lim ≅
      (sheafToPresheaf J M ⋙ lim) ⋙ (ModuleCat.restrictScalars.{1} φ.toRingHom) :=
  letI : (ModuleCat.restrictScalars.{1} φ.toRingHom).IsRightAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{1} φ.toRingHom).isRightAdjoint
  Functor.isoWhiskerLeft (sheafToPresheaf J M ⋙ (Functor.whiskeringLeft I Cᵒᵖ M).obj u)
      (preservesLimitNatIso (ModuleCat.restrictScalars.{1} φ.toRingHom)).symm ≪≫
    Functor.isoWhiskerRight (@asIso _ _ _ _ _ (coverRestrict_isIso J A u hlim)).symm
      (ModuleCat.restrictScalars.{1} φ.toRingHom)

/-- Paper: Complete I.3.5.3.1, p. 102. Derived global sections are the
unbounded derived limit of the coherent diagram of derived sections over `u`,
naturally in the entire sheaf complex. -/
def coverDescent (hlan : PreservesFiniteLimits (u.lan : (I ⥤ M) ⥤ (Cᵒᵖ ⥤ M)))
    (hlim : ∀ P : Sheaf J M, IsIso (limit.pre P.obj u)) :
    RΓ J A ⋙ Functor.mapDerivedCategory (ModuleCat.restrictScalars.{1} φ.toRingHom) ≅
      coverDerivedSections J A u φ ⋙ coverDerivedLimit I B :=
  Functor.isoWhiskerRight (eqToIso (RΓ_def J A)) _ ≪≫
    (coverPostExact (sheafToPresheaf J M ⋙ lim)
      (ModuleCat.restrictScalars.{1} φ.toRingHom)).symm ≪≫
    @asIso _ _ _ _ (derivedComposite (coverSiteSections J A u φ) lim _ (coverLimitIso J A u φ hlim))
      (derivedComposite_isIso _ _ _ _ (coverSiteSections_kInjective J A u φ hlan))


/-- The inverse of `coverLimitIso` on a sheaf, read on the limit projections. -/
theorem coverLimitIso_inv_app_π (hlim : ∀ P : Sheaf J M, IsIso (limit.pre P.obj u))
    (P : Sheaf J M) (i : I) :
    (coverLimitIso J A u φ hlim).inv.app P ≫ limit.π ((coverSiteSections J A u φ).obj P) i =
      (ModuleCat.restrictScalars.{1} φ.toRingHom).map (limit.π P.obj (u.obj i)) := by
  have : (ModuleCat.restrictScalars.{1} φ.toRingHom).IsRightAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{1} φ.toRingHom).isRightAdjoint
  change (ModuleCat.restrictScalars.{1} φ.toRingHom).map (limit.pre P.obj u) ≫
    (preservesLimitIso (ModuleCat.restrictScalars.{1} φ.toRingHom) (u ⋙ P.obj)).hom ≫
      limit.π ((u ⋙ P.obj) ⋙ ModuleCat.restrictScalars.{1} φ.toRingHom) i = _
  rw [preservesLimitIso_hom_π, ← Functor.map_comp, limit.pre_π]

/-- The unit equation of `coverDescent` on the homotopy category. -/
theorem coverDescent_unit_app (hlan : PreservesFiniteLimits (u.lan : (I ⥤ M) ⥤ (Cᵒᵖ ⥤ M)))
    (hlim : ∀ P : Sheaf J M, IsIso (limit.pre P.obj u))
    (X : HomotopyCategory (Sheaf J M) (.up ℤ)) :
    (ModuleCat.restrictScalars.{1} φ.toRingHom).mapDerivedCategory.map
        (((homotopyMap (sheafToPresheaf J M ⋙ lim)).totalRightDerivedUnit DerivedCategory.Qh
          (HomotopyCategory.quasiIso _ (.up ℤ))).app X ≫
          (eqToIso (RΓ_def J A)).inv.app (DerivedCategory.Qh.obj X)) ≫
      (coverDescent J A u φ hlan hlim).hom.app (DerivedCategory.Qh.obj X) =
    (ModuleCat.restrictScalars.{1} φ.toRingHom).mapDerivedCategoryFactorsh.hom.app
        (((sheafToPresheaf J M ⋙ lim).mapHomotopyCategory (.up ℤ)).obj X) ≫
      DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso
          (Iso.refl ((sheafToPresheaf J M ⋙ lim) ⋙
            ModuleCat.restrictScalars.{1} φ.toRingHom)) (.up ℤ)).hom.app X ≫
        (Functor.mapHomotopyCategoryCompIso (coverLimitIso J A u φ hlim) (.up ℤ)).inv.app X) ≫
      ((homotopyMap (lim : (I ⥤ ModuleCat.{1} B) ⥤ _)).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso _ (.up ℤ))).app
          (((coverSiteSections J A u φ).mapHomotopyCategory (.up ℤ)).obj X) ≫
      (coverDerivedLimit I B).map (((homotopyMap (coverSiteSections J A u φ)).totalRightDerivedUnit
        DerivedCategory.Qh (HomotopyCategory.quasiIso _ (.up ℤ))).app X) := by
  have hd : (coverDescent J A u φ hlan hlim).hom.app (DerivedCategory.Qh.obj X) =
      (ModuleCat.restrictScalars.{1} φ.toRingHom).mapDerivedCategory.map
        ((eqToIso (RΓ_def J A)).hom.app (DerivedCategory.Qh.obj X)) ≫
      (coverPostExact (sheafToPresheaf J M ⋙ lim)
        (ModuleCat.restrictScalars.{1} φ.toRingHom)).inv.app (DerivedCategory.Qh.obj X) ≫
      (derivedComposite (coverSiteSections J A u φ) lim _ (coverLimitIso J A u φ hlim)).app
        (DerivedCategory.Qh.obj X) := rfl
  have h := NatTrans.congr_app (derivedComposite_unit (coverSiteSections J A u φ) lim _
    (coverLimitIso J A u φ hlim)) X
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.comp_id] at h
  rw [hd]
  erw [reassoc_of% (coverMapInvHom (ModuleCat.restrictScalars.{1}
    φ.toRingHom).mapDerivedCategory (eqToIso (RΓ_def J A)) (DerivedCategory.Qh.obj X) _)]
  erw [reassoc_of% (coverPostExact_inv_unit_app (sheafToPresheaf J M ⋙ lim)
    (ModuleCat.restrictScalars.{1} φ.toRingHom) X), h]
  simp only [Functor.map_comp, Category.assoc]
  rfl

end Site

section Thin

variable {C : Type 1} [Category.{0} C] [Quiver.IsThin C] (J : GrothendieckTopology C)
  {I : Type} [SmallCategory I] [Quiver.IsThin I] (u : I ⥤ Cᵒᵖ)

private def lanEvaluation (A : Type 1) [CommRing A] (W : Cᵒᵖ) :
    (u.lan : (I ⥤ ModuleCat.{1} A) ⥤ (Cᵒᵖ ⥤ ModuleCat.{1} A)) ⋙
      (evaluation Cᵒᵖ (ModuleCat.{1} A)).obj W ≅
      (Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj (CostructuredArrow.proj u W) ⋙ colim :=
  NatIso.ofComponents (fun G =>
    IsColimit.coconePointUniqueUpToIso
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit u G W)
    (colimit.isColimit _)) (fun {G₁ G₂} φ => by
      apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit u G₁ W).hom_ext
      intro T
      have h₁ := fun (G : I ⥤ ModuleCat.{1} A) => IsColimit.comp_coconePointUniqueUpToIso_hom
        (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit u G W) (colimit.isColimit _) T
      have h₂ := congr_app (u.lanUnit.naturality φ) T.left
      dsimp at h₁ h₂ ⊢
      simp only [Category.assoc] at h₁ ⊢
      simp only [Functor.lan, Functor.lanUnit] at h₂ ⊢
      simp only [Category.assoc]
      rw [reassoc_of% h₁, NatTrans.naturality_assoc, ← reassoc_of% h₂, h₁,
        ι_colimMap, Functor.whiskerLeft_app]
      rfl)

private theorem opThin (X Y : Cᵒᵖ) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩

/-- A covering family indexed by a directed thin category satisfies the limit
condition for every sheaf. The index category may be empty. -/
theorem coverLimit_isIso {E : Type*} [Category* E] (P : Cᵒᵖ ⥤ E)
    (hp : Presheaf.IsSheaf J P) [HasLimit P] [HasLimit (u ⋙ P)]
    (hc : J.CoversTop fun i => (u.obj i).unop)
    (hd : ∀ (W : Cᵒᵖ) (i j : I) (_ : u.obj i ⟶ W) (_ : u.obj j ⟶ W),
      ∃ (k : I) (_ : i ⟶ k) (_ : j ⟶ k), Nonempty (u.obj k ⟶ W)) :
    IsIso (limit.pre P u) := by
  have := opThin (C := C)
  apply isIso_of_yoneda_map_bijective
  intro T
  constructor
  · intro a b h
    refine hc.ext ⟨P, hp⟩ (limit.isLimit P) fun i => ?_
    have he := congrArg (· ≫ limit.π (u ⋙ P) i) h
    dsimp only at he
    rw [Category.assoc, Category.assoc, limit.pre_π] at he
    exact he
  intro t
  let F := P ⋙ coyoneda.obj (op T)
  let x : Presheaf.FamilyOfElementsOnObjects F (fun i => (u.obj i).unop) :=
    fun i => t ≫ limit.π (u ⋙ P) i
  have hn {i k : I} (q : i ⟶ k) : x i ≫ P.map (u.map q) = x k :=
    (Category.assoc _ _ _).trans (congrArg (t ≫ ·) (limit.w (u ⋙ P) q))
  have hx : x.IsCompatible := by
    intro W i j a b
    obtain ⟨k, q, q', ⟨z⟩⟩ := hd (op W) i j a.op b.op
    change x i ≫ P.map a.op = x j ≫ P.map b.op
    rw [show a.op = u.map q ≫ z from Subsingleton.elim _ _,
      show b.op = u.map q' ≫ z from Subsingleton.elim _ _,
      P.map_comp, P.map_comp, ← Category.assoc, ← Category.assoc, hn, hn]
  obtain ⟨s, hs, -⟩ := hx.existsUnique_section hc ((isSheaf_iff_isSheaf_of_type _ _).mpr (hp T))
  let c : Cone P := ⟨T, ⟨s.val, fun {i j} a => (Category.id_comp _).trans (s.property a).symm⟩⟩
  refine ⟨limit.lift P c, limit.hom_ext fun i => ?_⟩
  rw [Category.assoc, limit.pre_π, limit.lift_π]
  exact hs i

/-- Left Kan extension along a directed thin diagram is exact. -/
theorem coverLan_exact (A : Type 1) [CommRing A]
    (hd : ∀ (W : Cᵒᵖ) (i j : I) (_ : u.obj i ⟶ W) (_ : u.obj j ⟶ W),
      ∃ (k : I) (_ : i ⟶ k) (_ : j ⟶ k), Nonempty (u.obj k ⟶ W)) :
    PreservesFiniteLimits (u.lan : (I ⥤ ModuleCat.{1} A) ⥤ (Cᵒᵖ ⥤ ModuleCat.{1} A)) := by
  have := opThin (C := C)
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
  intro K _ _
  apply preservesLimitsOfShape_of_evaluation _ K
  intro W
  have : HasExactColimitsOfShape (CostructuredArrow u W) (ModuleCat.{1} A) := by
    apply Stacks.Sites.LowerShriek.hasExactColimitsOfShape_of_span_and_coequalizer
    · intro _ i j a b
      obtain ⟨k, q, q', ⟨z⟩⟩ := hd W i.left j.left i.hom j.hom
      exact ⟨CostructuredArrow.mk z, CostructuredArrow.homMk q (Subsingleton.elim _ _),
        CostructuredArrow.homMk q' (Subsingleton.elim _ _),
        CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
    · exact fun _ j _ _ => ⟨j, 𝟙 _, CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
  exact preservesLimitsOfShape_of_natIso (lanEvaluation u A W).symm

end Thin

section Derived

variable {M N : Type 2} [Category.{1} M] [Category.{1} N] [Abelian M] [Abelian N]
    [IsGrothendieckAbelian.{1} M]

/-- The derived map induced by a natural transformation of additive functors. -/
@[expose] def coverDerivedMap {F G : M ⥤ N} [F.Additive] [G.Additive] (σ : F ⟶ G) :
    totalRightDerived F ⟶ totalRightDerived G :=
  Functor.rightDerivedDesc _
    ((homotopyMap F).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso M (ComplexShape.up ℤ)))
    (HomotopyCategory.quasiIso M (ComplexShape.up ℤ)) _
    (Functor.whiskerRight (NatTrans.mapHomotopyCategory σ (.up ℤ)) DerivedCategory.Qh ≫
      (homotopyMap G).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso M (ComplexShape.up ℤ)))

end Derived

section Push

variable {C B : Type 1} [Category.{0} C] [Category.{0} B] (J : GrothendieckTopology C)
  (K : GrothendieckTopology B) (A : Type 1) [CommRing A] (φ : C ⥤ B)
  [φ.IsContinuous J K] [RepresentablyFlat φ]
  {I I' : Type} [SmallCategory I] [SmallCategory I'] (uJ : I ⥤ Cᵒᵖ) (uK : I' ⥤ Bᵒᵖ)
  (w : I' ⥤ I) (θ : w ⋙ uJ ⋙ φ.op ⟶ uK) {R : Type} [CommRing R] (ψ : R ≃+* A)

local notation "pre(" w ")" =>
  Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat R : Type 2)) w

local notation "M" => (ModuleCat A : Type 2)

local instance coverPushSheafGrothendieckJ : IsGrothendieckAbelian.{1} (Sheaf J M) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J M

local instance coverPushSheafGrothendieckK : IsGrothendieckAbelian.{1} (Sheaf K M) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} K M

local instance coverPushAdditive :
    (φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Restriction of sections along the inclusions of cover opens, before deriving. -/
@[expose] def coverPushSections :
    φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K ⋙ coverSiteSections J A uJ ψ ⋙ pre(w) ⟶
      coverSiteSections K A uK ψ where
  app G :=
    { app s := (ModuleCat.restrictScalars.{1} ψ.toRingHom).map (G.obj.map (θ.app s))
      naturality s t a := by
        have h := congrArg (fun z => (ModuleCat.restrictScalars.{1} ψ.toRingHom).map
          (G.obj.map z)) (θ.naturality a)
        simp only [Functor.map_comp] at h
        exact h }
  naturality G H a := by
    ext s : 2
    exact congrArg (ModuleCat.restrictScalars.{1} ψ.toRingHom).map
      (a.hom.naturality (θ.app s)).symm

/-- Pushing forward preserves K-injectives, so derived sections of the direct image
are derived sections of the composite. -/
theorem coverPushComposite_isIso :
    IsIso (derivedComposite (φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K)
      (coverSiteSections J A uJ ψ) _ (Iso.refl _)) := by
  apply derivedComposite_isIso
  intro I hI
  have := inverseImageLex J K A φ
  let adj := φ.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  have := adj.isLeftAdjoint
  have := adj.left_adjoint_additive
  exact CochainComplex.isKInjective_mapHomologicalComplex_of_exact _ _ adj I

/-- The derived restriction from reindexed sections of the direct image to
sections over the cover of the source site. -/
@[expose] def coverPushMap :
    derivedPush J K A φ ⋙ coverDerivedSections J A uJ ψ ⋙ (pre(w)).mapDerivedCategory ⟶
      coverDerivedSections K A uK ψ :=
  have := coverPushComposite_isIso J K A φ uJ ψ
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (inv (derivedComposite (φ.sheafPushforwardContinuous
      (ModuleCat.{1} A) J K) (coverSiteSections J A uJ ψ) _ (Iso.refl _)))
      (pre(w)).mapDerivedCategory ≫
    (coverPostExact (φ.sheafPushforwardContinuous (ModuleCat.{1} A) J K ⋙
      coverSiteSections J A uJ ψ) (pre(w))).inv ≫
    coverDerivedMap (coverPushSections J K A φ uJ uK w θ ψ)

end Push

end Masullo.Foundations.PrismaticSite
